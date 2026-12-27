import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s37762 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 17181081620) (lf 57349)) (node (lf 125906229436549) (lf 819750800632234030) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182341) (lf 9371909846634584522782) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547813) (lf 137998642118676) (lf 16443547813) (lf 16443547813))) (node (node (lf 7305658333200028598407) (lf 3457357) (lf 891802890870915108) (lf 7305658333200028598407)) (node (lf 11068532865973856059428) (lf 954870336271843392) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7315529803) (lf 9297942734051098345516) (lf 7315529803) (lf 7315529803)) (node (lf 139104127639725) (lf 114359611818040) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96217938911367) (lf 3408255) (lf 13288276038) (lf 96217938911367)) (node (lf 134702322458773) (lf 7084261372214724771856) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 9298113871936450363438) (lf 134705007206597) (lf 134705007206597)) (node (lf 134706483601589) (lf 8707493781512778776584) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14429905047) (lf 864777994370547742) (lf 14429905047) (lf 14429905047)) (node (lf 4362575917) (lf 9371900831738748370960) (lf 4362575917) (lf 4362575917)) (node (lf 8523604055) (lf 9371900862525073948744) (lf 8523604055) (lf 8523604055)) (node (lf 2089087) (lf 7674593209172499939340) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1204363) (lf 3326247) (lf 7305649325995941199894) (lf 1204363)) (node (lf 127005875314855) (lf 1144009973803499566) (lf 127005875314855) (lf 127005875314855)) (node (lf 118210990497927) (lf 7379481348182792060968) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 1130538756467507222) (lf 15638257863) (lf 15638257863))) (node (node (lf 11342585993) (lf 3359067) (lf 1107975676206186532) (lf 11342585993)) (node (lf 1433647) (lf 963880282359513160) (lf 1433647) (lf 1433647)) (node (lf 16040730767) (lf 7822284272944942678060) (lf 16040730767) (lf 16040730767)) (node (lf 16040911023) (lf 1130531062973005892) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956873) (lf 810727101253836816) (lf 17181818990) (lf 9731956873)) (node (lf 93694038668630720082395158) (lf 6420241635954756255760) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 9298023803242437673012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798732086116386390102) (lf 114358336749576) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 19059081228) (lf 1144001175226966046) (lf 19059081228) (lf 19059081228)) (node (lf 1564735) (lf 9371702681051725103134) (lf 1564735) (lf 1564735)) (node (lf 193520556818512) (lf 1130480481410842632) (lf 193520556818512) (lf 193520556818512)) (node (lf 17249067233) (lf 1153029266142167052) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 9463472261) (lf 3408183) (lf 82469278122006) (lf 9463472261)) (node (lf 31338833158153) (lf 1008905283517022260) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852101) (lf 7822239234749645635624) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908967) (lf 891803996086911014) (lf 1908967) (lf 1908967))) (node (node (lf 3020038157) (lf 3342691) (lf 1044926379994841126) (lf 3020038157)) (node (lf 1071961176664227982) (lf 1008922877850550356) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436416017) (lf 9371909854331165917228) (lf 5436416017) (lf 5436416017)) (node (lf 17248936145) (lf 1130537660177088582) (lf 17248936145) (lf 17248936145))) (node (node (lf 3556941843) (lf 954870333050617872) (lf 1062963868517138488) (lf 3556941843)) (node (lf 35737953558569) (lf 8264925050528321617936) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691792317210438565960) (lf 9298023804341949300790) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204310323415) (lf 891787498916200456) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1843359) (lf 1008913530189774888) (lf 1843359) (lf 1843359)) (node (lf 12819292319) (lf 7895990176750040891422) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 1130537656016338952) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 738668410120208398) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543626759) (lf 3506497) (lf 747687704002871332) (lf 1543626759)) (node (lf 1400875) (lf 963870386754863158) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 8265096200508301541416) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960523) (lf 15570526312) (lf 7449960523) (lf 7449960523))) (node (node (lf 17043571204103) (lf 3211639) (lf 13153894456) (lf 17043571204103)) (node (lf 31339638579237) (lf 1144031966183538774) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309215443) (lf 8264961095818015064110) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 138004682096728) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650327047) (lf 756691603313459230) (lf 8560226107782356140102) (lf 30238650327047)) (node (lf 1548459) (lf 9297978747454954586128) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 8265042170506912530496) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 1153002877862707212) (lf 2072827) (lf 2072827))) (node (node (lf 29140078370853) (lf 900827139401121836) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 9371765731446508404766) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 140747891376140) (lf 7047258181) (lf 7047258181)) (node (lf 3162383) (lf 6125057704176870785044) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548871) (lf 3440927) (lf 1098959680723943444) (lf 548871)) (node (lf 8412526037914533249156) (lf 900815587817930787) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 6420241649148895789096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 1130538756333289492) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740061023700435124228) (lf 3424597) (lf 1107975676205924388) (lf 9740061023700435124228)) (node (lf 11068532865973856010252) (lf 1008911876090257472) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7315529797) (lf 7822230229749414133804) (lf 7315529797) (lf 7315529797)) (node (lf 139104127590573) (lf 138004682096696) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6420178585566483398790) (lf 98966985793588) (lf 127557308317776) (lf 6420178585566483398790)) (node (lf 1098977826827436180) (lf 8264852992934283558928) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 990909030104334484) (lf 9371909855430677545006) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443547861) (lf 90169080578056) (lf 16443547861) (lf 16443547861))) (node (node (lf 100615985488007) (lf 900827138461597726) (lf 100615985488007) (lf 100615985488007)) (node (lf 499765) (lf 9298167898639304491024) (lf 499765) (lf 499765)) (node (lf 1843423) (lf 9371954905720602493000) (lf 1843423) (lf 1843423)) (node (lf 115457101795695841518534718) (lf 114358605185036) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597587) (lf 3391789) (lf 9076536757075279380502) (lf 1597587)) (node (lf 6715398561535624495238) (lf 878301994975412276) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466154191170060422) (lf 9297942731852075089960) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 891802896575283236) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3539291) (lf 11140530214) (lf 1138699)) (node (lf 61026049777679) (lf 1135017065582231587) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040845511) (lf 9371810775139363586092) (lf 16040845511) (lf 16040845511)) (node (lf 17114718443) (lf 1130538759554515012) (lf 17114718443) (lf 17114718443))) (node (node (lf 14026940553) (lf 819744752043212816) (lf 936856480001851448) (lf 14026940553)) (node (lf 100617327796375) (lf 7379472327789397770256) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 8265042163909842763828) (lf 135804653068487) (lf 135804653068487)) (node (lf 13798732086115580952630) (lf 130851011411976) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1302559) (lf 783718705078321192) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 7084324430306089467934) (lf 8523358271) (lf 8523358271)) (node (lf 15101305041) (lf 1130494775062216712) (lf 15101305041) (lf 15101305041)) (node (lf 2105597) (lf 1153035863212032012) (lf 2105597) (lf 2105597)))) (node (node (node (lf 10000375941) (lf 3277113) (lf 891795195497594902) (lf 10000375941)) (node (lf 10920724715757726105608) (lf 1135006070465912884) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 48933166948361) (lf 7379562412976084877352) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257833) (lf 1130538757541249062) (lf 15638257833) (lf 15638257833))) (node (node (lf 368653) (lf 3309929) (lf 1153029267886997542) (lf 368653)) (node (lf 7717953587) (lf 1144030864524427348) (lf 7717953587) (lf 7717953587)) (node (lf 15101206729) (lf 6715425586424339398702) (lf 15101206729) (lf 15101206729)) (node (lf 17248886993) (lf 140754334302278) (lf 17248886993) (lf 17248886993))) (node (node (lf 5704687637) (lf 963877532305375248) (lf 7674737355146901635140) (lf 5704687637)) (node (lf 1405158271937314856) (lf 7084360451406527102992) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1549291054346960968) (lf 9298059833138968330294) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 17249001717) (lf 8560226073697495678984) (lf 17249001717) (lf 17249001717))) (node (node (lf 1843393) (lf 1144006675268616232) (lf 1843393) (lf 1843393)) (node (lf 17114325151) (lf 7084360459103108497438) (lf 17114325151) (lf 17114325151)) (node (lf 1925351) (lf 738675560435449868) (lf 1925351) (lf 1925351)) (node (lf 3416479) (lf 107761669537806) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764917767) (lf 3195205) (lf 11006312484) (lf 4764917767)) (node (lf 11745468587) (lf 1008906378532118582) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035209) (lf 9298122875837170237480) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 15973179502) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603750407) (lf 3449251) (lf 15570108472) (lf 25840603750407)) (node (lf 31339638464533) (lf 1135030264486920288) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 7822284274044454305838) (lf 1744981) (lf 1744981)) (node (lf 68727329415253) (lf 17181139032) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10256777031044682629126) (lf 878296495940796446) (lf 140750776631366) (lf 10256777031044682629126)) (node (lf 1564843) (lf 7896071233846752313360) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 8265096213702441074752) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 6125057699778824273932) (lf 2072701) (lf 2072701))) (node (node (lf 29140078338053) (lf 1008900885470511148) (lf 29140078338053) (lf 29140078338053)) (node (lf 1614019) (lf 8265006123018195828766) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 85221681070094) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 7305649324896429572116) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 8560181044298291658772) (lf 1106053)) (node (lf 30239321546759) (lf 954858789453594670) (lf 30239321546759) (lf 30239321546759)) (node (lf 12027664485213765386246) (lf 7379472340983537303592) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986864231) (lf 16845553686) (lf 7986864231) (lf 7986864231))) (node (node (lf 9740205152083120300038) (lf 3424599) (lf 8560172045895129923620) (lf 9740205152083120300038)) (node (lf 130303739076749) (lf 1135012667535679552) (lf 130303739076749) (lf 130303739076749)) (node (lf 1495239061718728716) (lf 9371756731943835041836) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 69826438291503) (lf 891820488761327684) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 44531361898505) (lf 878288798419763216) (lf 135253889826896) (lf 44531361898505)) (node (lf 31339772796967) (lf 6641584550441164013584) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 7084369478396991160372) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 747672308692598792) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237141) (lf 963857187447791646) (lf 1237141) (lf 1237141)) (node (lf 1024061) (lf 6420223629252828135454) (lf 1024061) (lf 1024061)) (node (lf 14967038111) (lf 9371909876321398472788) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099733975230) (lf 130851279847436) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1409359877) (lf 3408175) (lf 747680007421476886) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 878307492533633076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 7379508369780556333096) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 1130538757407031332) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3473761) (lf 11140792358) (lf 11476787339)) (node (lf 131403384971431) (lf 1144024264971190339) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978771065159878) (lf 9298059827641410191404) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 140203773452463) (lf 936857584546742342) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3422724115) (lf 864770297789153296) (lf 140750642249784) (lf 3422724115)) (node (lf 855784546461073558) (lf 9297933711458680799248) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1108007568553951382) (lf 8265105214304626065460) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114783975) (lf 936823494652919816) (lf 17114783975) (lf 17114783975))) (node (node (lf 1288081174635470862) (lf 878307491728326696) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4228243487) (lf 8264916051025648255006) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 1130511267736879112) (lf 843877) (lf 843877)) (node (lf 17249050817) (lf 6051198666989325418510) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221666949) (lf 3473723) (lf 936831191771381782) (lf 13221666949)) (node (lf 128104447402121) (lf 1144021519816441908) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 9298023796645367906344) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 13154607172) (lf 15638241481) (lf 15638241481))) (node (node (lf 79174300680324) (lf 3211631) (lf 936839987864404006) (lf 79174300680324)) (node (lf 12282405043) (lf 1008923970718318659) (lf 12282405043) (lf 12282405043)) (node (lf 1712273) (lf 7896017207143898185774) (lf 1712273) (lf 1712273)) (node (lf 140753462198480) (lf 1130531063778312272) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 117110136283283) (lf 1008913528579162128) (lf 936856480538820676) (lf 117110136283283)) (node (lf 1007677) (lf 8264952072126085890064) (lf 1007677) (lf 1007677)) (node (lf 1558312547588390986) (lf 9371900852629469298742) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 140753999134952) (lf 1153049057083326472) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 319523) (lf 878297596391964716) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 9297969747952281223198) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 85221546852364) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 135249460641806) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 11006574628) (lf 11208302727)) (node (lf 15772016811) (lf 1135014320695902262) (lf 15772016811) (lf 15772016811)) (node (lf 1044945627757707400) (lf 9372080988917983051816) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792478765) (lf 16509788278) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9731956875) (lf 3391869) (lf 16509747256) (lf 9731956875)) (node (lf 93089501971846011145191444) (lf 1144052854756982908) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610133) (lf 9371810776238875213870) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724936101522781798484) (lf 1130537662458789992) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10671546515) (lf 878297595452440606) (lf 1071971067906162768) (lf 10671546515)) (node (lf 1466523) (lf 7822320286348798918672) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 9298122889031309770816) (lf 15101305045) (lf 15101305045)) (node (lf 141304224719085) (lf 7305649320498383061004) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99517413531813) (lf 1135001672419401772) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 8265042151815214858270) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 747682760227078164) (lf 15906709733) (lf 15906709733)) (node (lf 3211543) (lf 747678905762365460) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 6125057705276382412822) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1135002771930857507) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430052551) (lf 9297933724652820332584) (lf 14430052551) (lf 14430052551)) (node (lf 7986798631) (lf 1130512368188047382) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490004103) (lf 3211609) (lf 8560181053094384680996) (lf 13490004103)) (node (lf 1062944631225090188) (lf 1144021520621748288) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027415695) (lf 8264961094718503436332) (lf 14027415695) (lf 14027415695)) (node (lf 1958123) (lf 107762542116932) (lf 1958123) (lf 1958123))) (node (node (lf 1225023080250851336) (lf 774698305241579536) (lf 15972810840) (lf 1225023080250851336)) (node (lf 65424767508503) (lf 7822176171160722800656) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 7379562419573154644020) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975260759) (lf 1153012773199069192) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10067542152) (lf 1134996726899245086) (lf 10067542152) (lf 10067542152)) (node (lf 12685058221) (lf 7379454321087469649950) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 9298167937122211463254) (lf 1843297) (lf 1843297)) (node (lf 17249067261) (lf 936825693676175372) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 2483134469) (lf 3326259) (lf 10067050518) (lf 2483134469)) (node (lf 57727112241189) (lf 954862082686738484) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453641) (lf 9297969753449839362088) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282128667113555558440) (lf 91269867438118) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1140957195) (lf 3195235) (lf 17181229094) (lf 1140957195)) (node (lf 855780147877691534) (lf 963886881576763476) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1071978771065127054) (lf 9298113870836938735660) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 17248936173) (lf 138001997561926) (lf 17248936173) (lf 17248936173))) (node (node (lf 12013723795) (lf 900827137522073616) (lf 1098987168514752568) (lf 12013723795)) (node (lf 1107989974220062870) (lf 7084333429808762830864) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287348821) (lf 7379562420672666271798) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 882780299661443080) (lf 16577781943) (lf 16577781943))) (node (node (lf 12819095695) (lf 954870334661230632) (lf 12819095695) (lf 12819095695)) (node (lf 12953575599) (lf 6715398556030482104350) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 137997836812296) (lf 843843) (lf 843843)) (node (lf 3195139) (lf 90169483231246) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 91270471270436) (lf 1006706695)) (node (lf 1044928033423917192) (lf 900827140072210486) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147973) (lf 8265042157312772997160) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638012073) (lf 13959913552) (lf 15638012073) (lf 15638012073))) (node (node (lf 94567664820356) (lf 3482023) (lf 1062940778773020710) (lf 94567664820356)) (node (lf 16308953267) (lf 1135024762163740739) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 7084369475098456277038) (lf 5839167571) (lf 5839167571)) (node (lf 7986896947) (lf 140754334384208) (lf 7986896947) (lf 7986896947))) (node (node (lf 954862087049461892) (lf 1144003925214478352) (lf 1062957271447437380) (lf 954862087049461892)) (node (lf 417835) (lf 7379517363785671557136) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 9371954895824997842998) (lf 2056413) (lf 2056413)) (node (lf 17181884648) (lf 81373255860236) (lf 17181884648) (lf 17181884648))) (node (node (lf 1368227) (lf 864785690750451747) (lf 1368227) (lf 1368227)) (node (lf 175926223011896) (lf 7822239229252087496734) (lf 175926223011896) (lf 175926223011896)) (node (lf 8929278100447367282850) (lf 85221547114508) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227913) (lf 6051207677487115059220) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355835527) (lf 3293511) (lf 134151425392676) (lf 13355835527)) (node (lf 24741897609229) (lf 900825483422752832) (lf 24741897609229) (lf 24741897609229)) (node (lf 614411) (lf 7379481350381815316524) (lf 614411) (lf 614411)) (node (lf 8389500973) (lf 107762541953080) (lf 8389500973) (lf 8389500973))) (node (node (lf 11745239183) (lf 3506557) (lf 13154058308) (lf 11745239183)) (node (lf 99517816152213) (lf 6346391609265000529936) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308436063486623764) (lf 9298059828740921819182) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16443662549) (lf 140753863925876) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282224791) (lf 819744752982736926) (lf 12282224791) (lf 12282224791)) (node (lf 2056347) (lf 9371846788543219826704) (lf 2056347) (lf 2056347)) (node (lf 1826911) (lf 9372081002112122585152) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 9076536751577721241612) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125906229469349) (lf 1144021519279570988) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115941660810297348) (lf 9298113863140357341214) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 85222083723284) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 8560036929110215540756) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 891794094777892884) (lf 155653)) (node (lf 6641602578041397330052) (lf 819750794189783086) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276696404162) (lf 9298167906335885885470) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15369543845) (lf 1130531059751780372) (lf 15369543845) (lf 15369543845))) (node (node (lf 1122313) (lf 3244369) (lf 90165859516452) (lf 1122313)) (node (lf 11068532857727317475340) (lf 963875879145463872) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436432397) (lf 9371729710346070769708) (lf 5436432397) (lf 5436432397)) (node (lf 16980484325) (lf 10402594872) (lf 16980484325) (lf 16980484325))) (node (node (lf 10671480967) (lf 3441023) (lf 127556637229126) (lf 10671480967)) (node (lf 846776247694688404) (lf 7379409277394614468624) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 121510330671253) (lf 9371900848231422787630) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549861) (lf 9076428662987640897544) (lf 16980549861) (lf 16980549861))) (node (node (lf 100615985488019) (lf 878307491057238046) (lf 100615985488019) (lf 100615985488019)) (node (lf 532541) (lf 8265105194513416765456) (lf 532541) (lf 532541)) (node (lf 6376054815) (lf 8265105225299742343240) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544902529086) (lf 1153012773467504652) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335435) (lf 3457321) (lf 738672808166719510) (lf 1335435)) (node (lf 127004935774343) (lf 1144009971319988270) (lf 127004935774343) (lf 127004935774343)) (node (lf 15503909063) (lf 7822203205952626606120) (lf 15503909063) (lf 15503909063)) (node (lf 15638257831) (lf 11007123492) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490069641) (lf 3391835) (lf 140748494929956) (lf 13490069641)) (node (lf 25841409253391) (lf 963880277192015939) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040681671) (lf 7896071249239915102252) (lf 16040681671) (lf 16040681671)) (node (lf 2089199) (lf 1130534361507938372) (lf 2089199) (lf 2089199))) (node (node (lf 9731940489) (lf 810737552788455440) (lf 17181868148) (lf 9731940489)) (node (lf 93696104730989123407855654) (lf 6641602564839673528336) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038389123694614) (lf 9371810779537410097204) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13798732086116386390070) (lf 9127526408) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 19059408916) (lf 1144021518340046878) (lf 19059408916) (lf 19059408916)) (node (lf 4362592311) (lf 6420241643651337650206) (lf 4362592311) (lf 4362592311)) (node (lf 193520556769360) (lf 1130484879457419272) (lf 193520556769360) (lf 193520556769360)) (node (lf 17249067201) (lf 8560181039900245147660) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 1044917583901818902) (lf 10000343173)) (node (lf 57728185999397) (lf 1008905279020490804) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874309) (lf 8264961092519480180776) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 1130512369261789222) (lf 15638257865) (lf 15638257865))) (node (node (lf 3020005381) (lf 3178857) (lf 1098969576328593446) (lf 3020005381)) (node (lf 1466419) (lf 1135023665269669972) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 9298167914032467279916) (lf 6510223377) (lf 6510223377)) (node (lf 17248919785) (lf 1130538759688732742) (lf 17248919785) (lf 17248919785))) (node (node (lf 5704425491) (lf 963849490866135056) (lf 1098992666072973368) (lf 5704425491)) (node (lf 35737953542185) (lf 9297942718657935556624) (lf 35737953542185) (lf 35737953542185)) (node (lf 1549291054346977364) (lf 9371810780636921724982) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 140204310323383) (lf 8560181037701221892104) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12953313425) (lf 1134999476013858856) (lf 12953313425) (lf 12953313425)) (node (lf 17114325175) (lf 8264925058224903012382) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 1130538755527983112) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 8560027918612425900046) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 8560036937906308562980) (lf 2617368583)) (node (lf 3154485291) (lf 963870381587324982) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035269) (lf 9298113868637915480104) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 16846225512) (lf 16040960235) (lf 16040960235))) (node (node (lf 25839664226311) (lf 3252619) (lf 13288128568) (lf 25839664226311)) (node (lf 31339638579221) (lf 1135030259721961507) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134419) (lf 9297978763947629002798) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 134148673929304) (lf 16577880243) (lf 16577880243))) (node (node (lf 47830836371463) (lf 878294296917508126) (lf 1153035867104346182) (lf 47830836371463)) (node (lf 1548443) (lf 9371765723749927010320) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 9298059838636526469184) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 6051207673089068548108) (lf 2089211) (lf 2089211))) (node (node (lf 24741763391493) (lf 954857684640038947) (lf 24741763391493) (lf 24741763391493)) (node (lf 581699) (lf 7379562407478526738462) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 140746884603916) (lf 7047258149) (lf 7047258149)) (node (lf 3244303) (lf 90169885884436) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286739) (lf 3473695) (lf 7674728321559367811092) (lf 286739)) (node (lf 8412526040113556504708) (lf 900815593925050414) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276495052932) (lf 6641602578033813061672) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986815079) (lf 1130493676490096662) (lf 7986815079) (lf 7986815079))) (node (node (lf 9740205138888510980100) (lf 3539285) (lf 140748494667812) (lf 9740205138888510980100)) (node (lf 130303739125925) (lf 1008913531800387648) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436383245) (lf 7896017206044386557996) (lf 5436383245) (lf 5436383245)) (node (lf 1135037413930598572) (lf 138005084799032) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1187857) (lf 116559171977283) (lf 129756331606096) (lf 1187857)) (node (lf 9002857884217955877012) (lf 9297870661063897497616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364884) (lf 9298167915131978907694) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443547829) (lf 738665111585325064) (lf 16443547829) (lf 16443547829))) (node (node (lf 118208171532423) (lf 954852741804097566) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107765) (lf 9371954874934276915216) (lf 8389107765) (lf 8389107765)) (node (lf 17114603743) (lf 9372081006510169096264) (lf 17114603743) (lf 17114603743)) (node (lf 141304358953199) (lf 9395961868) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 7158066364012550996100) (lf 3457325) (lf 1153011674626949142) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 864790088797028387) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1646665) (lf 9371729708147047514152) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 1130512369127571492) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739467) (lf 3318163) (lf 107763280150566) (lf 1006739467)) (node (lf 11142112669538808283150) (lf 1135017068199903304) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14966907023) (lf 7822320301741961707564) (lf 14966907023) (lf 14966907023)) (node (lf 140203773485231) (lf 140750642962500) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 936828446616682632) (lf 819734301515366416) (lf 107758045659192) (lf 936828446616682632)) (node (lf 105015642742935) (lf 7822194185559232315408) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 9298059832039456702516) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783987) (lf 134149546344456) (lf 17114783987) (lf 17114783987))) (node (node (lf 1288063580368977934) (lf 810740302842593320) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4228309039) (lf 7379472335485979164702) (lf 4228309039) (lf 4228309039)) (node (lf 17248821469) (lf 10402988040) (lf 17248821469) (lf 17248821469)) (node (lf 17249050849) (lf 1062926485121859596) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074117765) (lf 3309881) (lf 8560181045397803286550) (lf 11074117765)) (node (lf 10920940896786378440740) (lf 1135014320561684532) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729259970569) (lf 7822284270745919422504) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908965) (lf 140748629434406) (lf 1908965) (lf 1908965))) (node (node (lf 95117487743115) (lf 3342697) (lf 891803991590617126) (lf 95117487743115)) (node (lf 3691405331) (lf 1144030862041055299) (lf 3691405331) (lf 3691405331)) (node (lf 1712329) (lf 7084360467899201519662) (lf 1712329) (lf 1712329)) (node (lf 1153052362330144976) (lf 114359611883600) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10182981059645083369476) (lf 1008885487810928656) (lf 891820484265033796) (lf 10182981059645083369476)) (node (lf 516157) (lf 7379508356586416799760) (lf 516157) (lf 516157)) (node (lf 778315) (lf 9371846809433940754486) (lf 778315) (lf 778315)) (node (lf 16577896681) (lf 1153035862943596552) (lf 16577896681) (lf 16577896681))) (node (node (lf 123158188507280) (lf 1144006672785104936) (lf 123158188507280) (lf 123158188507280)) (node (lf 9371810785588483047582) (lf 7379508364282998194206) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892547) (lf 10403020812) (lf 1892547) (lf 1892547)) (node (lf 3449251) (lf 114358739402766) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 107763145932836) (lf 4765048839)) (node (lf 11611234443) (lf 1008913531129298998) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249747652) (lf 9371909852132142661672) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9224444023324234301610) (lf 16375832692) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81604190059559036492267526) (lf 3187075) (lf 15838576696) (lf 81604190059559036492267526)) (node (lf 64325255864357) (lf 1144037461594194016) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135158293) (lf 7896071250339426730030) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329415221) (lf 17180876888) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10256777044239291965458) (lf 783713199668355102) (lf 1153049061244076102) (lf 10256777044239291965458)) (node (lf 1564827) (lf 8265006115321614434320) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 9298113881832055013440) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347516) (lf 90169349013516) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88253503491431971867082756) (lf 1008900880973979692) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630403) (lf 9298023791147809767454) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1130512367651176462) (lf 7852564549) (lf 7852564549)) (node (lf 3195157) (lf 738671708655091732) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 1153030366190682132) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 1008901984982138926) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736542807803314182) (lf 7822194198753371848744) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927751) (lf 85222217941014) (lf 7449927751) (lf 7449927751))) (node (node (lf 9740205152083120300036) (lf 3490135) (lf 8781532974780047196196) (lf 9740205152083120300036)) (node (lf 130304812884109) (lf 1135014321366990912) (lf 130304812884109) (lf 130304812884109)) (node (lf 1495254454881517580) (lf 7084369473998944649260) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1648378493627318318) (lf 1130512371275055172) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 44531361882121) (lf 756694357259911184) (lf 17181573200) (lf 44531361882121)) (node (lf 31339772796951) (lf 6715371526736136437776) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426915254355) (lf 7379517383576880857140) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664330421) (lf 7674593206973476683784) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10134659209) (lf 963877533244899358) (lf 10134659209) (lf 10134659209)) (node (lf 12953559221) (lf 6641584558137745408030) (lf 12953559221) (lf 12953559221)) (node (lf 2089183) (lf 9298167936022699835476) (lf 2089183) (lf 2089183)) (node (lf 9445881521099197104318) (lf 134149814779916) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 8560036930209727168534) (lf 2483101701)) (node (lf 1384489) (lf 900818892459933748) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 7822230227550390878248) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731139051561) (lf 140748495216676) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 13624270987) (lf 3490145) (lf 127554489745446) (lf 13624270987)) (node (lf 105015105872015) (lf 1144024269602144328) (lf 105015105872015) (lf 105015105872015)) (node (lf 999913480043151502) (lf 9371846803936382615596) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16040911023) (lf 1130517868967493702) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422740499) (lf 878307490117713936) (lf 108857557303352) (lf 3422740499)) (node (lf 1107989974220161190) (lf 9371720687753653223440) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108003719927611542) (lf 9298167918430513791028) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783959) (lf 140746615619592) (lf 17114783959) (lf 17114783959))) (node (node (lf 10671546511) (lf 900812295390167080) (lf 10671546511) (lf 10671546511)) (node (lf 8523341871) (lf 9297933719155262193694) (lf 8523341871) (lf 8523341871)) (node (lf 876645) (lf 1130512367248523272) (lf 876645) (lf 876645)) (node (lf 2105569) (lf 6051207674188580175886) (lf 2105569) (lf 2105569)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 1044917583902081046) (lf 13221798021)) (node (lf 128104447385737) (lf 864791194952532022) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745161) (lf 9371810772940340330536) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241449) (lf 16845930564) (lf 15638241449) (lf 15638241449))) (node (node (lf 774698310208405636) (lf 3244399) (lf 8560226090190170095654) (lf 774698310208405636)) (node (lf 12148170899) (lf 1008923977362178134) (lf 12148170899) (lf 12148170899)) (node (lf 14027399313) (lf 8264952088618760306734) (lf 14027399313) (lf 14027399313)) (node (lf 140753462165712) (lf 1130533262801600592) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 12147925125) (lf 1134996725959720976) (lf 8560226106682844512324) (lf 12147925125)) (node (lf 516147) (lf 9297969740255699828752) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 8265105215404137693238) (lf 1827037) (lf 1827037)) (node (lf 140753999134952) (lf 6051171644292049518604) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 352291) (lf 810742501865848876) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 9371756724247253647390) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 76974068793356) (lf 1925283) (lf 1925283)) (node (lf 3383707) (lf 17181032462) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 127554355527716) (lf 13355786375)) (node (lf 15771984011) (lf 1144014371850010678) (lf 15771984011) (lf 15771984011)) (node (lf 1044949476249747592) (lf 6641611587432091074604) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8389501029) (lf 16846340214) (lf 8389501029) (lf 8389501029))) (node (node (lf 9731956871) (lf 3416479) (lf 2097208) (lf 9731956871)) (node (lf 93091568025198314593337380) (lf 1144052852273938499) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 7822320302841473335342) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781798452) (lf 140753058619496) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12282159251) (lf 810737553727979550) (lf 1107999865461997648) (lf 12282159251)) (node (lf 2056371) (lf 7896107262643771342864) (lf 2056371) (lf 2056371)) (node (lf 16980386013) (lf 9371909865326282195008) (lf 16980386013) (lf 16980386013)) (node (lf 141304224653501) (lf 738667310608580620) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 95119098552453) (lf 1135014320024813612) (lf 95119098552453) (lf 95119098552453)) (node (lf 5704851525) (lf 9298059819944828796958) (lf 5704851525) (lf 5704851525)) (node (lf 16443580645) (lf 1130494775867523092) (lf 16443580645) (lf 16443580645)) (node (lf 3277079) (lf 7231871355800711905300) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 90170020102166) (lf 1138823)) (node (lf 100617059377319) (lf 1135002774548742190) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503794375) (lf 9371720700947792756776) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 137998776336406) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731907717) (lf 3277145) (lf 8707755005684329529380) (lf 9731907717)) (node (lf 1062952877763674252) (lf 954873083104755784) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040730823) (lf 9297978762848117375020) (lf 16040730823) (lf 16040730823)) (node (lf 16040943791) (lf 107760394633284) (lf 16040943791) (lf 16040943791))) (node (node (lf 1225023080250834952) (lf 878296495001272336) (lf 2097240) (lf 1225023080250834952)) (node (lf 30239992635415) (lf 8264898028930557345808) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254295) (lf 7822284277342989189172) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975260727) (lf 9127264264) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1302683) (lf 1134993975838007326) (lf 1302683) (lf 1302683)) (node (lf 16980091061) (lf 7822176178857304195102) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457315920) (lf 9371954913417183887446) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304359002337) (lf 1062926485121597452) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2483200005) (lf 3391797) (lf 135249997512726) (lf 2483200005)) (node (lf 31338833174537) (lf 963869287243235380) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745223) (lf 9371756729744811786280) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282128667113555558440) (lf 137999849816102) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 106507) (lf 3228003) (lf 882796790993584166) (lf 106507)) (node (lf 1071961176664260774) (lf 1008922871206674467) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1071978770662473870) (lf 9371900847131911159852) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040960209) (lf 1044943975603830854) (lf 16040960209) (lf 16040960209))) (node (node (lf 14161207443) (lf 954842291477176336) (lf 140750776483896) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 7379481334988652527632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 7822284278442500816950) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577650871) (lf 8560172030501967134728) (lf 16577650871) (lf 16577650871))) (node (node (lf 8191210140077751713934) (lf 963862690173468712) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 7084333437505344225310) (lf 12953575583) (lf 12953575583)) (node (lf 942147) (lf 1130531058946473992) (lf 942147) (lf 942147)) (node (lf 3219847) (lf 738668407972724750) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 747687701855387684) (lf 1543577607)) (node (lf 1044928033423917192) (lf 954863187500105782) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 110514274869385) (lf 9298059825442386935848) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638012073) (lf 16846028880) (lf 15638012073) (lf 15638012073))) (node (node (lf 1171471) (lf 3195253) (lf 140748629147686) (lf 1171471)) (node (lf 16308920467) (lf 1135024766928781398) (lf 16308920467) (lf 16308920467)) (node (lf 14430150867) (lf 7379517380278345973806) (lf 14430150867) (lf 14430150867)) (node (lf 16577896691) (lf 127553751547992) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 1143993478645571600) (lf 140750642413636) (lf 1237015)) (node (lf 11585104751533025017898) (lf 7822239221555506102288) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1810587) (lf 9372080996614564446262) (lf 1810587) (lf 1810587)) (node (lf 17181868264) (lf 7231790286609372577804) (lf 17181868264) (lf 17181868264))) (node (node (lf 1400995) (lf 864785697394393132) (lf 1400995) (lf 1400995)) (node (lf 17248559295) (lf 7896026205547059920926) (lf 17248559295) (lf 17248559295)) (node (lf 1876069) (lf 137998105247756) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 6124994653782087483412) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208417415) (lf 3342663) (lf 135250937036836) (lf 11208417415)) (node (lf 59926403964941) (lf 900827140743299136) (lf 59926403964941) (lf 59926403964941)) (node (lf 1925323) (lf 7822203208151649861676) (lf 1925323) (lf 1925323)) (node (lf 13429788191944845590572) (lf 138001863180344) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 96217938911371) (lf 3539325) (lf 127556503011396) (lf 96217938911371)) (node (lf 134702322573477) (lf 6420178585559972954128) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308434414017740820) (lf 9371846805035894243374) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443662517) (lf 140754334679156) (lf 16443662517) (lf 16443662517))) (node (node (lf 14429708439) (lf 819741998096760862) (lf 14429708439) (lf 14429708439)) (node (lf 9224227824150015983770) (lf 7896161305839299887120) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338135) (lf 7896161336625625464904) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345000124) (lf 1153011673955860492) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99517413499013) (lf 810743593928343587) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377215173) (lf 9371900839435329765406) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 137998641856532) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 9932570644) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 548869) (lf 3359007) (lf 81369766494228) (lf 548869)) (node (lf 8412526040113757855906) (lf 864786796906020910) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 954873085387358340) (lf 9371954882630858309662) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9003074085041038983332) (lf 1130534358286712852) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 22541129293831) (lf 3375445) (lf 1044925280483213348) (lf 22541129293831)) (node (lf 11068532865973856059404) (lf 1008911876090232867) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5033730061) (lf 7084360466799689891884) (lf 5033730061) (lf 5033730061)) (node (lf 15906676909) (lf 16845045816) (lf 15906676909) (lf 15906676909))) (node (node (lf 11745222791) (lf 3506559) (lf 17181491270) (lf 11745222791)) (node (lf 1098981675319574692) (lf 7822131135164449013776) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134704470204565) (lf 8265105211006091182126) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549845) (lf 78074452492296) (lf 16980549845) (lf 16980549845))) (node (node (lf 118208171532435) (lf 900809546275553310) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389140541) (lf 9298122862643030704144) (lf 8389140541) (lf 8389140541)) (node (lf 8523603999) (lf 9298122893429356281928) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544902398014) (lf 9395699724) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597579) (lf 3244331) (lf 8560027923010472411158) (lf 1597579)) (node (lf 100617059360903) (lf 819754099167117364) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430036103) (lf 7895990182247599030312) (lf 14430036103) (lf 14430036103)) (node (lf 16577847527) (lf 16845668388) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490266249) (lf 3473755) (lf 9076843009546522525732) (lf 13490266249)) (node (lf 61026049810471) (lf 963880284506996808) (lf 61026049810471) (lf 61026049810471)) (node (lf 13624729743) (lf 8265006130714777223212) (lf 13624729743) (lf 13624729743)) (node (lf 17114718383) (lf 1130537660042870852) (lf 17114718383) (lf 17114718383))) (node (node (lf 114908697043081) (lf 810727102260609040) (lf 17181884534) (lf 114908697043081)) (node (lf 93696104730989123407855638) (lf 6715389541134645952528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 7822320306140008218676) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798732086116386258998) (lf 127552476479496) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 19059408908) (lf 774711505823563816) (lf 19059408908) (lf 19059408908)) (node (lf 4362592303) (lf 6641602572536254922782) (lf 4362592303) (lf 4362592303)) (node (lf 15101321425) (lf 1130485978969063432) (lf 15101321425) (lf 15101321425)) (node (lf 17249067233) (lf 1153030365653811212) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 11074084997) (lf 3178809) (lf 1098960780235571222) (lf 11074084997)) (node (lf 57727112224777) (lf 1008913530995081268) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 9297978760649094119464) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257833) (lf 91269867700262) (lf 15638257833) (lf 15638257833))) (node (node (lf 106501) (lf 3211625) (lf 1107976775717552166) (lf 106501)) (node (lf 3691421747) (lf 1135023662652096579) (lf 3691421747) (lf 3691421747)) (node (lf 53331750363153) (lf 9371954890327439704108) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906709713) (lf 140750777180230) (lf 15906709713) (lf 15906709713))) (node (node (lf 3556941829) (lf 963859940119330832) (lf 127550328864824) (lf 3556941829)) (node (lf 1405154423445291048) (lf 9371729694952907980816) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1549287205854937160) (lf 7896107283534492270646) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 140204310192311) (lf 1153030365385375752) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1581201) (lf 1134999473396146216) (lf 1581201) (lf 1581201)) (node (lf 12819226783) (lf 9297942726354516951070) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 140746616168456) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 91268994875406) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 9076545771971115532324) (lf 4764852231)) (node (lf 7181033515) (lf 963877534855512118) (lf 7181033515) (lf 7181033515)) (node (lf 114912455598217) (lf 9371900844932887904296) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 15838961772) (lf 15906726091) (lf 15906726091))) (node (node (lf 25840603766799) (lf 3309943) (lf 13959299128) (lf 25840603766799)) (node (lf 64324987412517) (lf 1135030262339436640) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309182611) (lf 9371765740242601426990) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 138005084799064) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832447049751) (lf 774708756708950046) (lf 1044943972181147718) (lf 47832447049751)) (node (lf 2056381) (lf 7379562399781945344016) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 9371846814931498893376) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 82472767504396) (lf 2056435) (lf 2056435))) (node (node (lf 55528357437477) (lf 954857689941966892) (lf 55528357437477) (lf 55528357437477)) (node (lf 614467) (lf 7822284265248361283614) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 747682759824424974) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 738671706507608084) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 548883) (lf 3490079) (lf 1153029266679037972) (lf 548883)) (node (lf 1368103) (lf 900827139535339566) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 6715389554328785485864) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 1130494776001740822) (lf 7047274567) (lf 7047274567))) (node (node (lf 79791760605864921497911300) (lf 3359063) (lf 7305793448880598712356) (lf 79791760605864921497911300)) (node (lf 130303739125901) (lf 1135012667535654947) (lf 130303739125901) (lf 130303739125901)) (node (lf 7315529741) (lf 8264952087519248678956) (lf 7315529741) (lf 7315529741)) (node (lf 1957999) (lf 138005219033144) (lf 1957999) (lf 1957999))) (node (node (lf 9346855575561) (lf 734173610343907344) (lf 130855843250256) (lf 9346855575561)) (node (lf 1098981675319459988) (lf 9371657637358869921808) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1098995421161226388) (lf 9371954891426951331886) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443416757) (lf 1153011673687425032) (lf 16443416757) (lf 16443416757))) (node (node (lf 118209782210711) (lf 954849988058832926) (lf 118209782210711) (lf 118209782210711)) (node (lf 499757) (lf 9372080975723843518480) (lf 499757) (lf 499757)) (node (lf 1827031) (lf 8265105231896812109908) (lf 1827031) (lf 1827031)) (node (lf 9445881521099734106334) (lf 127552744914956) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1089541) (lf 3506477) (lf 91269531746326) (lf 1089541)) (node (lf 8486285992611741450374) (lf 864790095440904244) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453701) (lf 6715425583125804515368) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 137999715860516) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3375457) (lf 108862791794726) (lf 9597722763)) (node (lf 11142328850567594852390) (lf 1135017065582231619) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040648847) (lf 7896107278036934131756) (lf 16040648847) (lf 16040648847)) (node (lf 16040943791) (lf 140750642700356) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 878301992559493136) (lf 1044942872669356088) (lf 1204243)) (node (lf 135802505322663) (lf 7895981161854204739600) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951430) (lf 9371846808334429126708) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880279) (lf 135249057988616) (lf 16577880279) (lf 16577880279))) (node (node (lf 1288081172555022350) (lf 819747502097350696) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4228309023) (lf 7822194193255813709854) (lf 4228309023) (lf 4228309023)) (node (lf 17248821457) (lf 16845438984) (lf 17248821457) (lf 17248821457)) (node (lf 17249050817) (lf 140746884317196) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 8707754997987748134934) (lf 13221601413)) (node (lf 92919941079177) (lf 1144013272338382900) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333810761) (lf 7896071247040891846696) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241481) (lf 1269816) (lf 15638241481) (lf 15638241481))) (node (node (lf 95117487743109) (lf 3195245) (lf 8560181054193896308774) (lf 95117487743109)) (node (lf 7717969971) (lf 1144030866671910996) (lf 7717969971) (lf 7717969971)) (node (lf 14027399313) (lf 7379508373079091216430) (lf 14027399313) (lf 14027399313)) (node (lf 140753462198504) (lf 114357464399952) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 12147925139) (lf 1008895936393117712) (lf 8560181070686570725444) (lf 12147925139)) (node (lf 499763) (lf 7822230214356251344912) (lf 499763) (lf 499763)) (node (lf 1007711) (lf 8265096208204882935862) (lf 1007711) (lf 1007711)) (node (lf 17249001705) (lf 1044909887320686600) (lf 17249001705) (lf 17249001705))) (node (node (lf 1335331) (lf 1144021519011135528) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 7822230222052832739358) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 9396248588) (lf 1892515) (lf 1892515)) (node (lf 3482023) (lf 9530179598) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 108862657576996) (lf 9597689991)) (node (lf 15772000427) (lf 1135007172595253302) (lf 15772000427) (lf 15772000427)) (node (lf 936859236700815496) (lf 9298167911833444024360) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941613) (lf 16846323828) (lf 1941613) (lf 1941613))) (node (node (lf 9961376916589078724614) (lf 3219847) (lf 15972810808) (lf 9961376916589078724614)) (node (lf 64325255864341) (lf 1144037459110920259) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 8265006131814288850990) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329300533) (lf 17181925464) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10256777044238822162438) (lf 783715955963707422) (lf 1044949469739286608) (lf 10256777044238822162438)) (node (lf 2056383) (lf 9298023783451228373008) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 9371900858127027437632) (lf 1663131) (lf 1663131)) (node (lf 1711436586065756220) (lf 738667308461096972) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 88255274378863047984037892) (lf 1008913530458210348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 9371810767442782191646) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 1130485979774369812) (lf 7852564517) (lf 7852564517)) (node (lf 3277077) (lf 8560027921910960783380) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 8707800032884510294036) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1008901980485607470) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 7895981175048344272936) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 137998776074262) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731907719) (lf 3539287) (lf 1153029267752779812) (lf 9731907719)) (node (lf 846771849111306380) (lf 1144019869408149568) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1495254455284170764) (lf 7379517379178834346028) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 13503584176538450182190) (lf 936856485035114564) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1224988445433233416) (lf 878294295977984016) (lf 15570108504) (lf 1224988445433233416)) (node (lf 31339772698647) (lf 7084306408210998558736) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587159) (lf 7896026217641687826484) (lf 48934106587159) (lf 48934106587159)) (node (lf 9298262528114529304756) (lf 747672310840082440) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1237129) (lf 1008893184392585246) (lf 1237129) (lf 1237129)) (node (lf 12953559213) (lf 6715371534432717832222) (lf 12953559213) (lf 12953559213)) (node (lf 1826975) (lf 9371954912317672259668) (lf 1826975) (lf 1826975)) (node (lf 9408965512754617893054) (lf 17181016076) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 8707610882799672016918) (lf 4630585349)) (node (lf 31338833174565) (lf 900818886352986164) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852103) (lf 7896017203845363302440) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621353597059760200) (lf 11141341222) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 134151559610406) (lf 7453250302387237781643)) (node (lf 131404458746023) (lf 963886879429279828) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071971074081079438) (lf 7896161321232462676012) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114718383) (lf 108862053744710) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 900809545336029200) (lf 1044943972181000248) (lf 10134659219)) (node (lf 1107989974220161174) (lf 6641611572038928285712) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1108007568553853078) (lf 9371954894725486215220) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17114783927) (lf 7305793433487435923464) (lf 17114783927) (lf 17114783927))) (node (node (lf 12819095703) (lf 900827139132686376) (lf 12819095703) (lf 12819095703)) (node (lf 8523341855) (lf 9371720695450234617886) (lf 8523341855) (lf 8523341855)) (node (lf 827459) (lf 1130517864806744072) (lf 827459) (lf 827459)) (node (lf 2105537) (lf 82472901722126) (lf 2105537) (lf 2105537)))) (node (node (node (lf 7231862348606289805445) (lf 3522875) (lf 1062931982679998486) (lf 7231862348606289805445)) (node (lf 92919873962120) (lf 864791188510081078) (lf 92919873962120) (lf 92919873962120)) (node (lf 99135164195684672269221896) (lf 7822320299542938452008) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908937) (lf 13288824902) (lf 1908937) (lf 1908937))) (node (node (lf 94567664820362) (lf 3285391) (lf 8707800042780114944038) (lf 94567664820362)) (node (lf 16308936883) (lf 1135024762163740707) (lf 16308936883) (lf 16308936883)) (node (lf 15101206673) (lf 9297969756748374245422) (lf 15101206673) (lf 15101206673)) (node (lf 140753327947984) (lf 1130537660848177232) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 14295408773) (lf 1134986279256612880) (lf 1153035866970128452) (lf 14295408773)) (node (lf 516139) (lf 9371756716550672252944) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 9371909859828724056118) (lf 1810643) (lf 1810643)) (node (lf 17181884660) (lf 78074720927756) (lf 17181884660) (lf 17181884660))) (node (node (lf 417827) (lf 810742495423397932) (lf 417827) (lf 417827)) (node (lf 175926223028284) (lf 7084369466302363254814) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990851) (lf 882790748511567884) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 936826793724870670) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134610055) (lf 3227975) (lf 129753378816036) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 1144014369366499382) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044949476249731208) (lf 6715398563727063498796) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792429613) (lf 2097307) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 96217938927759) (lf 3441021) (lf 108864805060676) (lf 96217938927759)) (node (lf 93091568025198314593337364) (lf 1144052856904466556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063486623812) (lf 7896107279136445759534) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13724904574675183108148) (lf 1130537662727225452) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14429642899) (lf 810734798842003486) (lf 140751447720016) (lf 14429642899)) (node (lf 1400987) (lf 8265042144118633463824) (lf 1400987) (lf 1400987)) (node (lf 16980353237) (lf 9298167925027583557696) (lf 16980353237) (lf 16980353237)) (node (lf 139104664527037) (lf 8560027917512914272268) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125905692598437) (lf 1144008874291871788) (lf 125905692598437) (lf 125905692598437)) (node (lf 6778691653) (lf 9371846796239801221150) (lf 6778691653) (lf 6778691653)) (node (lf 15638241477) (lf 10403086356) (lf 15638241477) (lf 15638241477)) (node (lf 3293463) (lf 7305658332095684329492) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 738672806019235862) (lf 1335431)) (node (lf 127005338443943) (lf 1135002771931029550) (lf 127005338443943) (lf 127005338443943)) (node (lf 13490512007) (lf 6715398561528040243240) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 1130531059885998102) (lf 16040927463) (lf 16040927463))) (node (node (lf 11342520453) (lf 3293529) (lf 1153030367264423972) (lf 11342520453)) (node (lf 8707709974640019669132) (lf 954873077803057219) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027382927) (lf 9371765739143089799212) (lf 14027382927) (lf 14027382927)) (node (lf 17114718439) (lf 138001863344196) (lf 17114718439) (lf 17114718439))) (node (node (lf 79724190736521) (lf 783715955024183312) (lf 17181769832) (lf 79724190736521)) (node (lf 65424633258007) (lf 9297915697060171284496) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215151174) (lf 7896071253637961613364) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975162455) (lf 107761266884616) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1269907) (lf 1135014319085289502) (lf 1269907) (lf 1269907)) (node (lf 16980091053) (lf 8264898036627138740254) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457315920) (lf 9372081014206750490710) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304359002305) (lf 140746884055052) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4630683653) (lf 3424565) (lf 17181098006) (lf 4630683653)) (node (lf 57728185999399) (lf 963869282075697204) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964745) (lf 7084369471799921393704) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621353597059530792) (lf 882796796832153638) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 3020038157) (lf 3260771) (lf 891803990382542886) (lf 3020038157)) (node (lf 1071952929991475342) (lf 1008922875703066708) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712209) (lf 8265105209906579554348) (lf 1712209) (lf 1712209)) (node (lf 17248936169) (lf 1130531063107223622) (lf 17248936169) (lf 17248936169))) (node (node (lf 7748434236364146507923) (lf 954852740864573456) (lf 114355115524152) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 7822203192758487072784) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 7896071254737473241142) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310421719) (lf 1153029265873731592) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1302673) (lf 963877533915988008) (lf 1302673) (lf 1302673)) (node (lf 17114341567) (lf 7379481342685233922078) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 1130533257969762312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227907) (lf 7231862345302922264590) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 7231871364596804927524) (lf 2617319431)) (node (lf 127554691580040) (lf 954863182198366262) (lf 127554691580040) (lf 127554691580040)) (node (lf 128107132035271) (lf 9371846801737359360040) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 1269848) (lf 7449976939) (lf 7449976939))) (node (node (lf 17043571204107) (lf 3277173) (lf 9003056034351061729318) (lf 17043571204107)) (node (lf 8929043885775664726162) (lf 1144031964036055126) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309199059) (lf 7822239238048180518958) (lf 16309199059) (lf 16309199059)) (node (lf 16443662547) (lf 138004279394392) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650327059) (lf 1144021517400522768) (lf 1153049061109858372) (lf 30238650327059)) (node (lf 1564861) (lf 7896026197850478526480) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 7822320312737077985344) (lf 1827027) (lf 1827027)) (node (lf 1024123) (lf 7674512144379207122956) (lf 1024123) (lf 1024123))) (node (node (lf 1466531) (lf 900814488306286627) (lf 1466531) (lf 1466531)) (node (lf 17248559293) (lf 8264961087021922041886) (lf 17248559293) (lf 17248559293)) (node (lf 7315726437) (lf 1130531059214909452) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 675621311724306452) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3375433) (lf 17181212708) (lf 13355901063)) (node (lf 59926403915789) (lf 954868685058244672) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663115) (lf 7895990184446622285868) (lf 1663115) (lf 1663115)) (node (lf 16980484331) (lf 108862053597240) (lf 16980484331) (lf 16980484331))) (node (node (lf 10671480971) (lf 3359103) (lf 17181474884) (lf 10671480971)) (node (lf 103915996881045) (lf 6641539514444890226704) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470319301) (lf 7896161322331974303790) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 140753998143606) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282159239) (lf 878301993499017246) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 8265096187314162008080) (lf 1548349) (lf 1548349)) (node (lf 8523620447) (lf 8265096218100487585864) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513899808129212) (lf 91268860657676) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125906229502117) (lf 810743601377476654) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853765) (lf 8265105202209998159902) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 1130511268542185492) (lf 15906676901) (lf 15906676901)) (node (lf 3440925) (lf 114359142055956) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 155655) (lf 3408159) (lf 1044916484390191124) (lf 155655)) (node (lf 8412490009117514285188) (lf 878307492130979886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026930679425286276) (lf 9372080983420424912926) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 1130537656821645332) (lf 1892455) (lf 1892455))) (node (node (lf 40134926016521) (lf 3391829) (lf 1098968476816965668) (lf 40134926016521)) (node (lf 90673421238057828838834188) (lf 1008911880586788928) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7315480589) (lf 7379508371979579588652) (lf 7315480589) (lf 7315480589)) (node (lf 16980484269) (lf 138004279394360) (lf 16980484269) (lf 16980484269))) (node (node (lf 11745353871) (lf 3539327) (lf 13959364688) (lf 11745353871)) (node (lf 1098981675319574676) (lf 7895918111459421437968) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1098999269653364932) (lf 9298122879135705120814) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549813) (lf 6125057697579801018376) (lf 16980549813) (lf 16980549813))) (node (node (lf 118209782145171) (lf 900806791725080606) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074925) (lf 9371909838938003128336) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 9298167929425630068808) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544365527102) (lf 107761535320076) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1335443) (lf 3375405) (lf 8707601875600417259542) (lf 1335443)) (node (lf 127005875364007) (lf 819754092724666420) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503777927) (lf 8264925063722461151272) (lf 15503777927) (lf 15503777927)) (node (lf 16040911047) (lf 137999715598372) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379454313395251101828) (lf 3490139) (lf 1153049058962374692) (lf 7379454313395251101828)) (node (lf 61026049810447) (lf 1008916280780783688) (lf 61026049810447) (lf 61026049810447)) (node (lf 16040681615) (lf 9298023798844391161900) (lf 16040681615) (lf 16040681615)) (node (lf 1958063) (lf 1107993268728021060) (lf 1958063) (lf 1958063))) (node (node (lf 14026940557) (lf 878300893047848976) (lf 891820483057057848) (lf 14026940557)) (node (lf 93696104730988573316399126) (lf 7084324422609508073488) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118211661586583) (lf 7896107282434980642868) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798700558169410289718) (lf 129751499767816) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 156134677839884) (lf 878296496611885096) (lf 156134677839884) (lf 156134677839884)) (node (lf 4362592287) (lf 6715389548831227346974) (lf 4362592287) (lf 4362592287)) (node (lf 17248821471) (lf 1130493675550572552) (lf 17248821471) (lf 17248821471)) (node (lf 17249067201) (lf 936825694213242892) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13221568645) (lf 3211577) (lf 1153029266813255702) (lf 13221568645)) (node (lf 57728185999369) (lf 1135006073083625524) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745221) (lf 9371765736944066543656) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257865) (lf 137999850078246) (lf 15638257865) (lf 15638257865))) (node (node (lf 3020005381) (lf 3260777) (lf 140748628885542) (lf 3020005381)) (node (lf 3557187603) (lf 1135023667417153620) (lf 3557187603) (lf 3557187603)) (node (lf 1513262256791027728) (lf 9372080991117006307372) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 17248919761) (lf 140750776918086) (lf 17248919761) (lf 17248919761))) (node (node (lf 5704425477) (lf 963849490866397200) (lf 140753058463800) (lf 5704425477)) (node (lf 1405158271937331240) (lf 6715425569931664982032) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1549291054346977352) (lf 8265042165009354391606) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 9372058511608756486326) (lf 936823495189987336) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1843345) (lf 1135014319756378152) (lf 1843345) (lf 1843345)) (node (lf 17114325167) (lf 9371729702649489375262) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 666609718919331852) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 9529917454) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3178821) (lf 1153012775078117412) (lf 2617434119)) (node (lf 90068884478223274941366282) (lf 1008906383028650038) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 8265105207707556298792) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 16846258284) (lf 15906726059) (lf 15906726059))) (node (node (lf 25840603750411) (lf 3342711) (lf 720952) (lf 25840603750411)) (node (lf 64324987412501) (lf 1135030259721961539) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929188018558074372242) (lf 7379562416274619760686) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 138005219033176) (lf 2007157) (lf 2007157))) (node (node (lf 10256632915856606773254) (lf 774706001822973982) (lf 1098987168514900038) (lf 10256632915856606773254)) (node (lf 1564851) (lf 7822284257551779889168) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 7896161332227578953792) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 7674521151578461880332) (lf 2056427) (lf 2056427))) (node (node (lf 55528894308389) (lf 954857684640227372) (lf 55528894308389) (lf 55528894308389)) (node (lf 680003) (lf 7896071241543333707806) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 10403037198) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 7231862348601457147924) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 891794095985967124) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 954858784151683107) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736550504451858498) (lf 7084324435803647606824) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274535) (lf 10403102742) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205152082650513412) (lf 3408215) (lf 882795692824231972) (lf 9740205152082650513412)) (node (lf 130304812884133) (lf 1135012670153392192) (lf 130304812884133) (lf 130304812884133)) (node (lf 7315431437) (lf 9297969755648862617644) (lf 7315431437) (lf 7315431437)) (node (lf 69826438324271) (lf 17180876856) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 44531361898509) (lf 711647910458277904) (lf 134154378182736) (lf 44531361898509)) (node (lf 1499191) (lf 6420223621556246741008) (lf 1499191) (lf 1499191)) (node (lf 1098999269653250196) (lf 9372080992216517935150) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664461525) (lf 91268592222216) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7896026205551422750854) (lf 954870333990141982) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107757) (lf 6346436652957855711262) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 9298122900026426048596) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106302) (lf 129751768203276) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 872488965) (lf 3359023) (lf 747680005273993238) (lf 872488965)) (node (lf 8486322021408760414342) (lf 864790088998453300) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933166964805) (lf 7084360464600666636328) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 1130537657895387172) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 3408225) (lf 114360350015526) (lf 13624254603)) (node (lf 96218744414351) (lf 1135017070347386952) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040845455) (lf 8265042159511796252716) (lf 16040845455) (lf 16040845455)) (node (lf 17114718439) (lf 140754334285892) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 864780748316999696) (lf 1062957271447273528) (lf 1543675923)) (node (lf 135801968320663) (lf 8264916043329066860560) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 9298113875234985246772) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880247) (lf 17180983304) (lf 16577880247) (lf 16577880247))) (node (node (lf 1288081174635470870) (lf 864783498371137576) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8523341879) (lf 7895981169550786134046) (lf 8523341879) (lf 8523341879)) (node (lf 1153045214564942032) (lf 137997836550152) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17249050849) (lf 1153049057351761932) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 1153030366324899862) (lf 11074183301)) (node (lf 128104447402149) (lf 1144013269854871604) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852041) (lf 8265006128515753967656) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241449) (lf 2056248) (lf 15638241449) (lf 15638241449))) (node (node (lf 774698310208405636) (lf 3162479) (lf 1153030367398641702) (lf 774698310208405636)) (node (lf 92487031301390908245950482) (lf 1008923970718318627) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1843409) (lf 7822230230848925761582) (lf 1843409) (lf 1843409)) (node (lf 130857723298000) (lf 138002668650576) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 14295408787) (lf 1008885487811190800) (lf 1153030369411907652) (lf 14295408787)) (node (lf 499755) (lf 7896017190651223769104) (lf 499755) (lf 499755)) (node (lf 680011) (lf 9298113876334496874550) (lf 680011) (lf 680011)) (node (lf 17248985321) (lf 140746615881736) (lf 17248985321) (lf 17248985321))) (node (node (lf 303139) (lf 783720904101576748) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 8264952079822667284510) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 16845471756) (lf 1990891) (lf 1990891)) (node (lf 3514795) (lf 127552879132686) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 114360215797796) (lf 10134560903)) (node (lf 11745452171) (lf 1135007169977540662) (lf 11745452171) (lf 11745452171)) (node (lf 8560226109437932765320) (lf 9371954888128416448552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8389501035) (lf 16510050422) (lf 8389501035) (lf 8389501035))) (node (node (lf 9961448974183116652550) (lf 3375485) (lf 16375513144) (lf 9961448974183116652550)) (node (lf 64324987297813) (lf 1144037463741677664) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972254741) (lf 9298023799943902789678) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329169461) (lf 1130533264412213352) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10256777044239291965446) (lf 783713201077731358) (lf 1062963868517204048) (lf 10256777044239291965446)) (node (lf 1466539) (lf 9371810759746200797200) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 8265105220901695832128) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1711436586065690684) (lf 7231862344203410636812) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 88255274414891845003001860) (lf 1135001675037114412) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728707) (lf 7822320294045380313118) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1130493676355878932) (lf 6778560549) (lf 6778560549)) (node (lf 3162391) (lf 91269397528596) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1044916484390453268) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 1008913530592428078) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736550504384708614) (lf 8264916056523206393896) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798663) (lf 1130511268676403222) (lf 7986798663) (lf 7986798663))) (node (node (lf 11342520455) (lf 3178841) (lf 891802892078989348) (lf 11342520455)) (node (lf 1062952877763674276) (lf 1144019866924638272) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027415751) (lf 7822239236948668891180) (lf 14027415751) (lf 14027415751)) (node (lf 17114718443) (lf 1130517868833275972) (lf 17114718443) (lf 17114718443))) (node (node (lf 1225023080250851340) (lf 774708755769425936) (lf 15838576728) (lf 1225023080250851340)) (node (lf 65424767508519) (lf 7379454313390888255504) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 8264961099116549947444) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 8560036922513145774088) (lf 2023543) (lf 2023543))) (node (node (lf 1220745) (lf 1008913529518686238) (lf 1220745) (lf 1220745)) (node (lf 16980123837) (lf 7084306415907579953182) (lf 16980123837) (lf 16980123837)) (node (lf 17114587295) (lf 9372081013107238862932) (lf 17114587295) (lf 17114587295)) (node (lf 17249067261) (lf 882782497342423052) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1409392645) (lf 3277107) (lf 10066788374) (lf 1409392645)) (node (lf 22542605918217) (lf 954862087988478004) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 8264952085320225423400) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621353597059760168) (lf 16845684774) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1155085) (lf 3539297) (lf 135251071254566) (lf 1155085)) (node (lf 131403384938639) (lf 963886874261880899) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978771065159822) (lf 8265096202707324796972) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16040960233) (lf 108859906261062) (lf 16040960233) (lf 16040960233))) (node (node (lf 14161191059) (lf 900799095143686160) (lf 1062958370958917688) (lf 14161191059)) (node (lf 1107986125593821334) (lf 6715398548333900709904) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798001593970114710) (lf 9372080995515052818484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 7674728314962298044424) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966579351) (lf 954855490918711336) (lf 14966579351) (lf 14966579351)) (node (lf 12953575607) (lf 6641611579735509680158) (lf 12953575607) (lf 12953575607)) (node (lf 942183) (lf 74775045799944) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 6125057700878335901710) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3350935) (lf 140747555405846) (lf 1105927)) (node (lf 127554691580068) (lf 900819991971561526) (lf 127554691580068) (lf 127554691580068)) (node (lf 114912455614661) (lf 7896107275837910876200) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908905) (lf 16845946950) (lf 1908905) (lf 1908905))) (node (node (lf 94567463469188) (lf 3342703) (lf 1044926379995103270) (lf 94567463469188)) (node (lf 12282388627) (lf 1135024764781297750) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 9371756733043346669614) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 140751448006736) (lf 7986913395) (lf 7986913395))) (node (node (lf 14295670933) (lf 1135014318145765392) (lf 1044942872669519940) (lf 14295670933)) (node (lf 1007679) (lf 7084369458605781860368) (lf 1007679) (lf 1007679)) (node (lf 1810635) (lf 9298167919530025418806) (lf 1810635) (lf 1810635)) (node (lf 16510779624) (lf 6051198665889813790732) (lf 16510779624) (lf 16510779624))) (node (node (lf 1351843) (lf 819749701120606252) (lf 1351843) (lf 1351843)) (node (lf 175926223028280) (lf 7379517371482252951582) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990819) (lf 1130511268005314572) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 140747018534926) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3260743) (lf 130852890460196) (lf 11208351879)) (node (lf 1417261) (lf 900825489529700416) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 7084333445201925619756) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 2097403) (lf 7315693613) (lf 7315693613))) (node (node (lf 10671497359) (lf 3473789) (lf 114362363281476) (lf 10671497359)) (node (lf 93091568025196665124454420) (lf 6198817656675055681552) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544182333624451366932) (lf 8265042160611307880494) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16980549875) (lf 1130537662861443182) (lf 16980549875) (lf 16980549875))) (node (node (lf 10671546503) (lf 878300893987373086) (lf 140753058463832) (lf 10671546503)) (node (lf 2056363) (lf 9298059812248247402512) (lf 2056363) (lf 2056363)) (node (lf 138553499295956) (lf 9371954901322555981888) (lf 138553499295956) (lf 138553499295956)) (node (lf 9445872513900345131228) (lf 8707601870102859120652) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99517145063557) (lf 1144008871808360492) (lf 99517145063557) (lf 99517145063557)) (node (lf 5704818693) (lf 8265096195010743402526) (lf 5704818693) (lf 5704818693)) (node (lf 15638241445) (lf 16845537300) (lf 15638241445) (lf 15638241445)) (node (lf 3326231) (lf 747678907909849108) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 7231862349700968775702) (lf 1597575)) (node (lf 100616656707719) (lf 1135014320159031342) (lf 100616656707719) (lf 100616656707719)) (node (lf 127008023060679) (lf 7084333443002902364200) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 1130537656955863062) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490004101) (lf 3342681) (lf 1044925280483475492) (lf 13490004101)) (node (lf 1062952877763625100) (lf 954873085252239432) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14966988943) (lf 7379562415175108132908) (lf 14966988943) (lf 14966988943)) (node (lf 1958119) (lf 1044942876092203076) (lf 1958119) (lf 1958119))) (node (node (lf 9731956877) (lf 878297594512916496) (lf 17181802604) (lf 9731956877)) (node (lf 65424633159703) (lf 9371702673355143708688) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 8265006135112823734324) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975031351) (lf 108860778528776) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1269899) (lf 1144003926154002462) (lf 1269899) (lf 1269899)) (node (lf 1135012671898681516) (lf 9297915704756752678942) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 193520556818520) (lf 9372081019704308629600) (lf 193520556818520) (lf 193520556818520)) (node (lf 2105599) (lf 882782498684698636) (lf 2105599) (lf 2105599)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 891795194289520662) (lf 4630814725)) (node (lf 57727112241161) (lf 1008905279020367907) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 7379517376979811090472) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621353596925313064) (lf 1130511269750145062) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 139277) (lf 3309923) (lf 91265371144230) (lf 139277)) (node (lf 1071961176664260750) (lf 1008922871206674499) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223433) (lf 9298122878036193493036) (lf 6510223433) (lf 6510223433)) (node (lf 16040927441) (lf 1130534361642156102) (lf 16040927441) (lf 16040927441))) (node (node (lf 1220629) (lf 954842291477438480) (lf 1044949469739221048) (lf 1220629)) (node (lf 31339772813353) (lf 7895990169053459496976) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287332425) (lf 8265006136212335362102) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310421687) (lf 7674737322161552801800) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1581215) (lf 1008898686447255592) (lf 1581215) (lf 1581215)) (node (lf 12819292335) (lf 7822203200455068467230) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 1130534357481406472) (lf 1892581) (lf 1892581)) (node (lf 3260675) (lf 7305649321597894688782) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 7305658340891777351716) (lf 4764803079)) (node (lf 127554691563656) (lf 954870335600754742) (lf 127554691563656) (lf 127554691563656)) (node (lf 114912455614601) (lf 7896161319033439420456) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742763) (lf 2056280) (lf 7315742763) (lf 7315742763))) (node (node (lf 25839664226315) (lf 3342709) (lf 1153049059096592422) (lf 25839664226315)) (node (lf 1482805) (lf 1144031961552699459) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 7896026214343152943150) (lf 14295916691) (lf 14295916691)) (node (lf 16443662515) (lf 138004547862616) (lf 16443662515) (lf 16443662515))) (node (node (lf 47830836371475) (lf 756694358199435294) (lf 936857580050448454) (lf 47830836371475)) (node (lf 1548467) (lf 8264961079325340647440) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 7896107289032050409536) (lf 1827019) (lf 1827019)) (node (lf 1040507) (lf 9002677717688710758412) (lf 1040507) (lf 1040507))) (node (node (lf 1351717) (lf 900814494413422636) (lf 1351717) (lf 1351717)) (node (lf 140750441922748) (lf 9297978755151535980574) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852597349) (lf 1130537656284774412) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 7231799298206673846292) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3391821) (lf 882795691481956388) (lf 13356032135)) (node (lf 11068316684945203691532) (lf 954868679756505152) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15772246155) (lf 8264925065921484406828) (lf 15772246155) (lf 15772246155)) (node (lf 15906726061) (lf 138001997414456) (lf 15906726061) (lf 15906726061))) (node (node (lf 11745222795) (lf 3383707) (lf 114362497499206) (lf 11745222795)) (node (lf 134702859460773) (lf 6715326490739862650896) (lf 134702859460773) (lf 134702859460773)) (node (lf 117112149942421) (lf 8265096203806836424750) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576181) (lf 76974940848136) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14429642887) (lf 864780749256523806) (lf 14429642887) (lf 14429642887)) (node (lf 4362575925) (lf 9298113855443775946768) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 9298113886230101524552) (lf 6510338079) (lf 6510338079)) (node (lf 9335178535360133824700) (lf 7231871351402665394188) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125905692565637) (lf 810743594935025710) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907571875973) (lf 9298122870339612098590) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547845) (lf 1130512368053829652) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 134150351650836) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p37762 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b9a979c39b06054b9e11d861b25ce0c5495f51d783b2475a978c0a116b14bbe04886d70e4e4b14410450f8e760cda286c50d0aaa143a976c39505294bae3fb8857113d4ba639d853288130fa420452e7a5761052972c5650abe14b2971c03d09de04bc1fc816d10ce1fbe47587eea5c30c5410b52df8aca14b296ec3e9009a101a96dc2a10d2502460e8809090d321a427788ed1132152296cc12f02d94aee95d8878a5ab0fac2f8804d25a94b5e02d808ea5ab116420352d38a4a15ba968c58d0add4b3e02480d0a59b23b443492aea5971cac2ec52c980be185a963c5b124a94b1642b88e6a4cb23b445c85bc845f0764117409383a20174048c61924c90006048800101254b0e3fd8806a4b309c41bd4729a4b221a2392c7290b6e1c92960c035255d4afe0e8861b042d185e1f186170a2e1052465c8cb10414a6618a82ed10364a6295ec60f062a4a6492b92b8a57722ac40f52b98bba18ea95bd2b10c754ad631d92b388264ac692288c2a55f0f842f584ed07f1493e3ef885710f6104a208c3e3082114d61f5845b249d14ce299855d0a694ab626d8530a5571b6c2ff85d8a55313bc1fc52a7a53e05b28d2c3e923494a9601a808ea547012493652a1863e4a62465c857119618da0b4c3e3082a05a494fc30d10ed4a76940805f1192023c94dc8ab0fb90ce6315807308510cde19b8367067148f60e7923ca533074494b47e391c61f8a94bc60f00ce085a40ec1d1025e0c5410b816d0fe72074186c8d50fe50c26186835f06114a563af857d076a1e14949d193035d4a462c684190a59475e03f91d6a51f05ec2c88530a51b164c351878ca3c30f1c8f0528ba51634841c78c84a5170e141bf8381191d4a262ac855307861e4290cc73524314a1e0eb804b04054a161d3857f24694a0e3ae80c1245e19e414288f791ee20ae46c882a816712e425880b302114a06306863aa4ff180c105527d89fe15ba118c3c1078a08c2438c3bf066107b64758871082500e60e7803904fa07b293dc0ad021149e605680d2a4ef076493ac62d046149ce1dc91e288170fa42b8840a90ab0d6c4328854a4e30c94481c903108723a4421526f852e0a7c13580d0a4db02b4068526b833e0342934c4dd0dc9236e47688daa4cf076c135802aa4ab017c92a5265862e085a931c01d0bb1498630d841387c6104a92fc3e300d6105246ec8d511b949760ec86290bb1496e8d187d4a4b323b43eb5257a346230a92ac3e308260234929c87111d61f52745ce8b05d2381a928c8f5111323a4444524f808e1022926c5d90eca1b842b7524b86b6216447f884c91e30e941e847c991e21f24924c8af0b3d491e1f1840ea48b23ac4385243839e07b23b5c75d0ed549063ae838b0ed548fe3b286dd0add48f617485e3007607ba422c5e1088e18ea40dc345103623ac42240b184d202c4084523b8e261dea91cc17b0b2206ea06cc59707921e4a06ac0d50026036291bc4c3022d48d6915859ea4671d8c2c787450f2148361d2920ca4631c3c37e85d8a45f0e3c33c876ea45b1684915c3d5245322cc45a88608b3714fc2cd5227877a1e4a290c5210f971f2c40452258b3e13c40d1477d8ec21dec3be86db0bf217623ddc05108091ee600787bb0f71488e3b1872b0f22157437252218b421e1c90fc8fd115947e6004800123f148761e38794a437178c0f6521987861e3a280c4fd0a0215ba90bc599039548563e981aca3f7002400091faa4271c343ab521187d611743108428a41f0b44199520d870a0f5244dc813108d1f063e0889b0a891e563b1879490932354424520b87d2102a904c3e903ae014c01552078bea100a902c5fb0805480e2fd840a8fd723b43f548cf91d6233a900c813118947fe3018053080d206644c881391da204a3e3c7c7103102d60cf80b4a3fb042c0e551fb8bc218ec8e583f8a3f315148e783f8a3ef231c8fac8d5113547be24e91eea3cb00840c74805a3ca20128f9c68d057d1f4e40287d323e322b42d051ef89360afa8f6c763046218a43168794a3d718b411751e983b208c28f3c107057d479647f88ac82ab053c0aa802aa3c709a415f51e18ec6164c35a8792a3bf07643178230a3bb1e643d38d748fdb23543f651db8ec21df28ecc8ed10d1475e317822e911b23fc44651d58ff622ba414c8f31051224e8ce88ae912322d444947cb8f962242436c86d1156205a8e9c65b08e947462a291cf90d223b444c51cd907a23a43fe478f8ec61e3a8e5c86911da23128e4c83d11d223d28e3c269057547163e788f8a38702dc33691bea383076c0ee837aa37f09a414d51bd86c20aea3b6c75d0ed91f363e687e9022d46ee42d87fb91e61fea8dcd1a907a146de0f891b587320a5241dc8f3107546ce1f683ef0add46c626c8520a35f04fc373850aa35b0b448d5c26907320dea8d4d19d10b5469e1d283a319b546962ff8408a34723ac40d51a1920e218e1e887d18fa2218a419c8d9106520be47f882e826b04d4015519f89b6142a8cec8f311e1466e1d383d5233306c48cbc859232b23fc4025193920a203645a880c91fb23fc47e519187320a5a8c7c3d5231b23f447f8858a3170e948c4c383230f0f5405e918590c206943e7c7cf1001460e05e81a52303045c1ecc7fb11e61f9a1ebc3d906960f5a8bfc383034545f62bf917b874e06ba8bcc47b0961) (ReplayFast.packedGroup 6 0x3d4c2458fbc81db03b4837863f1eae06547b4933b1a8a018446c8519264e3db47b18b729edb14640cb80a1038a315c6af834110e92366846848b1ee103b683781950c7e236425a8f6301da3da6847848b1ee53d8e0878f6a81db3d5c6a28061032e41b428c8b73014202540e380ed0c5208bc18788749a8b3d8c245901e91b341bc31f8f57032a01cc19c9183032e0cdc46c80611a8a423c84f90a120c23dd48414d4580c23514814810f1ede3db47bc8f751ed135168529063063e3512814d02920fe3f94844905b07c2178418f902aa05340a482e8fe120ca0f842f083192057146c9715029862a08f49788c3e91b3409480e901f205240642f0806311b13dd62f088d89eaf47b403988ff2122423c221909e9a8b146c6a2463fa67e011c0cb88f3253a101c20285ff0a1518f631f85b10c7921d628c841110ee0c3496c8fe281db065c43a810f01da02847ab901920c6418482d922f261d3d5e032926110f6208480d906925c241ca43acf631eea3da47ab8f6d1ee61fce11e83150a321fca076cb7316ea03b480c851920c103b6032926110f62084076851921064b8484f40ed90ea1f8c0328f63204602ac28b80ed205640a494a878b16f14d0e841909f047a41829a0c50523494cfe0398047267b10a42df8406a67701cc47f5339a0da10d483853378bea101a715c597037538a67148e2b0add4cd6186800ea64f41fc2458f6ca12311342209090a63b4b9c2f0803d118a47641fc509ba646426a982c47d096d4b9e2f08638a593498495d92bea57b1d6c36d8758a55717ec203529d8aba1594259528388fa00aa93ec30f0e8d48ee839922f847a416290dc629045947b68f69097085a423a8f6c441086a4232479c55311e547763f6800ea30718bc21448ff8c4210a2479c557096523ae8d9927c909b0fa4426469580c61a520b4c06902d123a621f929c91c70e348c148d98c1e4c7246ac06b25cd230611e92bc917f0e3c94148bd83b247b245dc43b2609186618b8618916b0fa495548b3839e486a455c75d245d22a63b0923a914f1e948ee41eb839e07aa0f7c1cf03dd08660e8821884270744109441587c6105210ac1d104291e0e3af87828f131d7c3c447858ebe1e1220bc3e3082d1dbe3ae876e8f0f1d7c3c34865888e4c9a407c865101d200e4328802909f22d44274857916a22ca167c857059d1f1642b87c48fbf215c3ef47c391561f0a44ec8ab113921e645588788feb22ac3fa488191b22202411c8d910451fa646c87e8907b23a441e483991e620e2412c8f3104921fe479887e90a323fc428483f91fe20fa3dfc8d50f7d099e47182669107238c44147b791d61eda2dec8c10b79229645f85bc914722f42de48a1917616f22a8c8a90aa1214e452855090a322842a8484f914e154241cc8a30aa10d6e429835a906f21441ad4825909e0d6a167c839059d1efe41b82ce84cf2094133400f8f7e003a3dec7bd001d1ede3db800e8f871f0c00747c58f8a003a95fc06b257d0ce61f58338a4ff10f4964423183b208c2934c1d724fd17a63b29268807317a401c528d8ec64a32930c06b24c148e60cd9238a47b090c91e47bb87d21eea913c763244d48161f49204a4070fa4901520787d2481a09ec19d02791b963b286e484eb076c13a478d8ec61e323c8c7630f211e4e3b18792845b0764116422b83b208aa105c1d7041508260eb8208840b075c102420783ae081a114c1d9045110161f484048cd71d9c335477b8ec21dea3bcc7610ef11dde3b0877688530fac21442dd83ba0b72273c3ef09cd080e0eb82028377066c0dd477f8ec21dfa999c3910ed9101e1f4840688070fa420151eb80f647aa97ec59325f923b631588eca4670f0c91940d98ec603628efc07f23bd47fe1f491fea663417c846860f053d4cbe1b7836906654ade01585cb0459103e30683e3256e103a92bc17100550a7e22392c4842f183c0e89257042d0a6614c8361053d4cb62ab84b6a6571a9c367529781ce059a3f9c06703a24b643f99296a553111c954532987c2178422392e2a64f00f49545325808e11aa991c5fb25b946b61df91ac900320041ad88b510a5208642b8820a5c308f497053218cc645e290ec58f24394c7e33185d8a58b00f442291cb25514a6611e92988fef4b143fb531d847a024492bd2570c7547ae0ec832f23d54c6e3dc8872a633159429b53178b1a14c2975d2eb02d94c56457888791e6221a954c3e10bc24aa2989c1a903954c468dd83cea61f146462b52ff87c64bfa3eec8ab017e1f74000527da47e15bc09d84e6826f04dc2b745038a0649f21fcc3e107f14c36251856ea617074410b52e183a2183c9705309821a023293ac07b03b20cbc93a53078c1a104a982c5df25014c0e018808ea60303fc01552ff8a321052959c60d25654bf635a921ca5a714a496952ef895615ba476c3eb00fa14ac21448b98d2616f446888ed11712076033881c909b0144203469583a21854154865d042e213434a46198476017430c92eea44315f491052fb8a060662005c6110015235e1db8334919b23b446644b987d217d40238406896b12d42af84b88fc323ac3f048d391c6234a426c82110ae235a393c8ff109a0d6a005c65d0e4e238447388ed10ae22e43fb85bd001605b2329c6530bb14be609792f789de00f40a552f58b1216ba973c51907c6)) (q (ReplayFast.packedGroup 6 0xc0a9c6c39d27194e9606693a4a74f1ad41e382bea74b032c01553a385a20c1a9d0c84f11f14e7e8dc876ca73b1c5c0ad8336a7370f448d4876ea733055c28551c9871647243b65397908620229c6c57327194e56314822aa72723f43c3539189be04f29c7c2372165222e401888aa71b1ebc9bc538b85360a542fe8208a7130e44336876ea70f07c4182538589b614ba481c20f0f0a240c1915383884617629c0c6e7060d4dfe1078322a6fb04fc184537b812e097a9bcc68723b523de47b8280a6ef0ecc1da8bbca3270ed43c29193036147268e482f4a6eb0dbc14b537386d20a5a9b8c84f12094d860649360a6df0ee415f536d8e3e1e129b5c2c50e4d0b961728286a6c30fcc9b3936109294da69b08490a6cf0e1c06493658292069a9b1c62304554d8644087fe91232244482535f8c0208129aec05125554d6e0ad871706693dde10d82b89e03032433c8f011eee09047cd53598bee08129abc205040616fc008822ca3a3030407281b1246e1fa4405403d89de00f48e883f8a6ab17dc9a9c045040d4cee230933aa5534c9c175889a90db00fc993886d255d04d603a8134a04b01dc812472980624c0c39492a8a04701dc81153518c1e21129a7c727104e0a12426c5f51099472e018844923954d3642c83d483d70ba40f553318c064cc29a5c01104110b7636f82dca137180c029909aa6934a6c0445347809e18041808208a68b013420253438c06014c905534190b60f4a92ac02f24a94cfe0c88334a61300bc02c9308a67b02fc000533988ae47fa998c0530811205640a81ee83db07b440853298bea118c96e52ef80a24d02429c88110a5428612790a09107129497747d991061f62993c2eb264d496e30a802f021a496a993c5ed03dd4c6e2198412a61f184c017811324a94bfe0ab8306a5f30b4419a489b91360d1240ac81502954bc630a805d0222496e154808d24b60852971c62f04594b86309805f005e044c929c41324a6022a968c03d05d207ba95cc067062a4c2a95ac6010411480601f843103de4804940529f85a20efc19a52978aa614c291dc399237d48be0ab919ea43705d409e51ed8bee081a437c4db25a11f1e01f85ef23960ba443787c703dd472e27783f8a14b146421a8414a143188c2fb909b845e08b410491ad040d42663018208a12f0da414d5091808e1194053508f8c06081a846c8750a321f063e08876a11304bc055803707c64c6c43a5083808a080a83fc03d07c204bc8ee92f8a0cb1634296506380e6118405348158fda2052815c04708ce029a814c05d047e4c0a813c62f01f208b2812c2b70c5247a2811c2b7243540861e083348dc71394371813c9eeb04bc0b34f579f82491a43ac06925fd1fce456859e81db3ee43f98f7504a201c4311822f061e03b42158197032a3d5c032907110ea406a80ec3b707bd20de4158836a033167c41c88ae9eeb3dd4032840d01da10ac235804720e641c4306841310ee49148fa88c31f6e41d42fd920b09d206542a2851920353fa6316822c9eeb41b483887f31eea475c18780ed08b63fa48394fed84e217627f4c197032a3fa27f5c55d0aca12da7f4d06b20d2406c7f1806110ca4ca4435863f0fda41f497c82ed0e9241e2118c2311f853f968e5863c9fc314149054fd98c1a178495a4fc38b2a06ea439d1cb0c691fce7dc905901da10ac0ca8fe120360f8c0cb87f308ce186c930906b10e621dc43d830d23ea20847ec85191f863f8a7f0c0ed032a1fcc7abc46120d91fce21587e31eae406c3f990589eaf41643f18063085641c4836845b1eae41ca7ecc06303a206540cb908320463fac18a812f007a086494b87b89f8713bc2a24fc1a3ea21da7d9c6170a2e3eca7dfc5730eed3eee47992f49f6f177431a4fb390ee47d42a34fb180ce4b827bcc8510ff121a643488649eaf18f446191a3032e183c7ab92e1203e0a7c7ec4f75814a03b27b8c5710a113db60af87b89ed310ac31e4f57a10a183c7ab4f538d4e1b420a8c151027935162ef863a91830f7c1af83308fe73db4834463fa0e2146c83d41698b2a0f040dd40ef8c7e03ba076cf691a8a03b4020819502d21fcc7d98fc11f7e1464034819702463ec47b18fbb1f6e0c5430d92d9253e10523f9c1691ed235140768041032a065c0918f6320da406c83880650a32104443b830d20d241647f1831525b105a67b48d4501da01040ca816900e21fcc7d98fc31f823efc306851900d2105492288c30246029c119863c8fe705a40388f691a8a03b402081950246029c119906d203641c403285190822491483988c30c7905a67b48d4501da06540cb812302d23ecc7d88fbb1f863edc7e087f31f7d05a625a88c1203a42047f2908320b6186c28c812f16e605a407286a719e923067b880611182417c8318fe120c21464306812f08222dcc43b830d25b20c3c0b480e50d4e3d4a460c061062a23049a1823d21323fb493085191ee721dc18692d891830c549649099212e3fa4460909b26613dc681190211fb2409480c823d0c1e498414f9245203e230c99192b9204d3db618a92c89ed301cc8c188ff01da01040918257014d3d5e83f8fe5210a0a7c8414f5399b6059467a4d45a0de3d5c6a28f529ec7094403880a69ea74ce48374d4581da0104039933c91b30b5c09e47e3a47641a231fc7e30f7903b631f906f01da) (q (ReplayFast.packedGroup 6 0x22d46a28e6a86e3399453283711b5529965328e61048e3932532c6b71cd20dc41198a6514c236ac0218bdb00fe39546bd86c5288535ee3098371046629945308dab1b9600bc021805711aa494a5edce3504763932530c04b14c129961b88dab289a388a3a2c745067529862fe8291040d0dc60ca819728fa51fc11985630ad235ec5ed846708c214bc1b88e551c1e15a42ad85091cba067c0ce807103b200ac28c8ab91bea13bc72843718ac615a4297836b06e20cc47078de9062a397472a8519013206740cf8a6114ca00aa6f4c5690ab614240ce819f1be239147208de91c792f6e119947f1af6384c7b180a700da01cc71a8e0f0ac615a4297837106d60cc41ba83150572397472a8de70a322f6c5ae4d7b9bf235ec7b180710246010a6bdce391af6384e0918095008537e67418df91c2606742b1855b0ad2067c23384610a1239e42978e7d1bd313bc28c8ab9156a02640154d7b9c26019c0e88e831bf2158c2b480a700da01cc6f4852f1cfa146430d8d7b28ca4c8c7408dd1086a42226bdce831bf2156c2b485091cf213bc2178d7aa8fb51f4a3fc0110082010aa3ece6128fa38d411e8e4ca8fb01c4021812324d551ee23580a6a8cf06740cf9466902b17b41778814a8f30dd41b1819f01a203540258296a8ef0494a3ac041014d51ce0ce819f03b201fc01547e1848e0002109c42b011503ae0e887e12346085410980eb0b7205743db54718b0a06c2a37c5dd047e18e2a36c3910edd4b8e03f92e2a8d720ac42f54698336072a8eed1dd02953b6e399852c9d77186c40e48d580860dd42b1836b0ad2372c46a8de7021a36ac037807100e6383c15c8e551cba14bc28c8bdb9c6a383c1b5837103363934198831517b6039466f48d580da01e403b80751b56395471a8e0f1cba10f446a8e4c9d3f3a7c75d8431088e3ad274fce911d3e10ec74c4ebb9db63aeaa33c5c50b8e00aaa32c5fb008e11942034edb885e3b6aa31c3eb096551861f584b0a8bb060439d8334a8b31e5c3bd545581922ca2a13c6a705754cf61ba836b033e066c08484ad05754c7e37b86e4a32716148c952af91da06626e4c033005e37223eec04f284d182e02f841484b3198c92e404384b2372c3ee8e611cba39340218dab005e091c229933d0fae4a6c8ec88131192182c1f483eb1ca2395430688448c17515472885e1255e4d44422860b1cd638d430386091cde17e436d81d9263e39a2a2ac19d033e4824a2a8e230056178c0ec863b0c1e38d2021c7dd1cc239346e5837506c6010c0eb81d9052a388c12b824301922692021c7dd1cc23974726825928b2010c0ce819f00560fa41f58e511caa17840cb81951bea383c28c803c8087011c02280431ca2388c6fa82430f8d5166223945928b9517e1f483eb08e15176215844728b74aac7285459808e3942305c60b0c75515e2f085e31ca2014c711545580a60144711923d1be9514e02f8241011d514611d808ea89f172434547dd8fba0962a25c31718594d2635b8e688fbb1b0c73a425984b239946e5944b1ca2011c6d580531c4600b41ba836b1cba1f7421e844f08a6395472c8e61093a18848f78de700b204349a48233046e08b471a47dd808e36ac0298e23289a1f7401c544d84823932a25cdcb091e3992a24c4491cb9511e02d8088a88b10ac000534980724d2440b47dd8fba205aa21d4431d62113c75a5443887210f476554418afe5042a1fc623045950f61f584ba84b30d8c1ba829b1cca372ca1e8e2304fa06740cf848d091e396472883e9005607642e38e35080e11942318dab04b208dc4d2543d9b9639940ce819f2412123c728543b874e0f4a454c575073622a23e0c5170f82185aa1cc62f00fe426aa1bc0c9034950d60ab8198a867027c04e8b16a863195c0cc804f04bd50be1f783eb0a5d50b62fd85f90a0d50ae2c8873b031a14c242ec84310b919a63b3818b8cd215ba0c2c185031600aaa14c57d0ebe20e2a13c3012801509613782bea8471a0c33e85d8a8431bfc38885d8a83f15ec2be8d72a83b502ca0dd1d50b3d5066a059417a3aa1682a0ac0870235504e2b2855f0a6150460d88289900a167a141c289069e0a0aa07c8fd232a0ed49ea81b10d1a036c25d53198b1a4c6425d540d82b64a52a05c38d017a0692a04c57d0afe2fb2a03c21b057950162df85c90d161b3a9dec0a127794f161c093c4a807173c38a54018c02082a9ffc6570eb10b06399858f0f210af6160836905794ff62c681750a614fee07c93f98d4e0afa9fbc79f0e664a329fac73325f94fce03c8428a7e3086c19b53ef8f4a4fae35293eaa7af1d149eb53eda65e0aea9f5c3c70f254fa61e893e7a31a1e129f2c62d04554f8e13188bea7c3138c09e53df872e476a9eec5550a614f6e03b8228a7b3475c25a53b791da460c19948f5a76e23d29ebc18106694f561da85850f0d4f4e0a6815300554f4623e80b4a79f17f41035381827e4e029e6c38d26ce1bbc40188fb278547ce06d91f2a797164c91353c98bfa08129e3c80d10691dfe10286010bfa1dfa9e2c26305094f0e33c876aa3931bbc8e453bf89a24efa9e0c79f0d4a48629dfc6a701f212da9dec65704bd4eee3d593b98e0e1dea9dbc88909f14ed623e80f101694ece1128870a7631a1433f85d8a75f1b9c99953ad87521e129d5c38b0dde1db29d4c1f105a6) (ReplayFast.packedGroup 6 0xb54191820d041e34349a8869b0575513699e86550eae5134662945ba816200c47d88aaa89b0b441c28399249e0c1442d81fd07aa51341d3819b18094ff634d86cca67b19541c2870b0df64ff447d87d1241a0f5468683a1074e0e8c99e8c051ab21d24a2bc2d128a705e419a5451a33a1dbaa26c39915de2bac1688739249e1d9c42d91ad241a3432a24d40b1989511e2ec8739044e0ccaa21c36f053950ce09f81a2a7fb1b9c3b653d783be0a0a39cc72f0e7217629e1c0c105094e6e34c869f0bb140861689020a67b2bbc575869b26794e1e373876aa703132c3695375814a4db60f8825ea6ab163425b5351873207f49a4c269052d4cf626586ca8d431064299469b8d361a842ec51d187624742910c75f24413a7e2c48e9e9d030ee4740487388a621ca532c61b14c922ce12688b2a673183ca375323870a4e6a92dc05d28a1480621e94528bdf17bc900406380c6496a434c44710d13f662188fd89ceb15ec73a4fb78c123eda98dc05f26354c3e1e193d6a613138c9fe52f1813650ca973c031288d4b8611e9350a5ab0e649c3502988a640a20f5c03b03d54b4621c92e0a14b01a4852502780fe409a167c1d5059d1efe0ea87be84cf074c13352cb871a50da929c58524a5487e1d7921e9cbb0e6c72e52c787220692722c5931c894b0622492c0a5770e3c9e151b18b2a46c26e8c5fd1ba136ae2ff8daaa5730faca39508f80a6423a951c25326a912e623384b8a30701fc8c1526980a649a2950c3b5232a23f42c29253035e1c5c0ad8530a4d70f1c358821d238d498e1e991bb286d495647d87d12419494e1da8784a49f0e443fd919d03464e049995243843621c290fc58126d947762c583c30f2146f62c2919511fa06bc18c8784a3630f1408381baa13715f42cf4fe19fc242262ec876505aa46aa7f0c21d0d42471a7bbc57b0b3d376e352879f01b137666ed8dd90add3db60c681688a4314840d74eb186820f5a74fc4cf1d2312dc2ab85ae9d0702ac01b91dc9d0346f41ef4e7d8b3e39e690f87849ceb14e48d84e6f877e3dda735c59707921e42734c5530aba399638693989cc305e41e083309cbb1c1c3bc4e598d46036272ac36f06be07c414b4e5187324dd41824e4d873207c49ba93869c8b1abc398878c9c570ef47158d610f4a39141de8e2b1ac2162c71a4e45877a38ac6b0858b078e339c1e48be316ca03941d085550ae6358c05f8391034a1fe48ca81b10356160c0ad8d5f0e6614c2720c3911c7b069440188fb0edd38e639987549c6b133c2d74e2b87920ef490b4e138d5217623e9c7d30361383e05f81a49bf30f1c352878e9beb1cc49654df18792165c06c87910d3a4b2a6f4c3c91c5537961d18263079e0d6c188c3110555374602582910415372e2fc825891d300d42f088e89b93047c95148738bc221cc9604dab80a23f826bdc62d045d351623084b897b700fc2f783f894cb21d495d92b8916701c4316909a8fc31bec18347d7862a085a10ac7050ef5000600082151b551ca63948eb51d62110474847298e523a6421a8e948e5310bc2168eca842b384ca3f821524d6010a10ac0991cca158c2b4872900862354039806f0a5e08547308e551c1e39743eb851916e51f5e74f94651cb210dc2268eb4842b1ca40218e650d6e01cc10a4729a8fe49aa2b6c1950a610dc601f85ef248508562b6856300da12ea046c0792679015e00f92628003015c72c8e650e52000472a821506e202346e5930f1cd21ae473a408d9cca1ca40008e55042a017c1b8819f14ca035c93582770522042c711808d0fae204c963924280af39943628056842b10ac219945a80031ca473280011cba113c2248e591b923942000c7e100f2379c1f5872928e601f47078e3500ba074404183710336085446a8dcb000200bc055925b0fae39a424d812b084a10745b98b03126e3db210ac7e107d61ca4a3980791c6a017402b8e6506e2299404787d5234608549a447e187d61ca4a398e3500ba015c1b88e65033a067c021802b14ca4b540eb8e511c4617bca24808f0fae204c5ed92428e530044021804d1ca251240088043009237d40258e23009a39441b88e4d0f8e39720f6c5ef25a1015e732805703da10ac9918d4483db398402b81ed1ba21f84026804906e239446fa88b31bce01643948e5c9167047c1b884ad1cd2182497388c5102635ec06a47e183da0faca398dd100ae0dc40cf80d724d609dc08587e11166205c94d808d00ba016408f8de48fc339940cf87e09ba3015c5328e6483db015c1b88e65033e395402f860d03da299404687d72536204c4648d7b01ae515c31c4d7b86e2399413b82911166388a532c19f14c907b602f819f021607b401680d083db042c0cf80d1021618341b8804b1c46035413b81ed11652f6e13b80d694cb00b401987e19c460a4406b405794ca3954021805711aa0dc4730843f0c1a4954306843f249e1f846e84a6594ca010c03f8bdb00f200441b88e65093637246bd8e349b93115c9554d7b9cd23724021805711aa085440f929b011a3516730844b1ca1085630a82150552379a5edc04300f201fc02b837114ca126c99c8e691ca238d46f38e611b96112c92d4a65808601e403f807d003a0dc47328e351bce39846e58e0f1cb2183c017845125e24c2473487d52536198c31391a31192122c9508e511cde)))) (q (q (ReplayFast.packedGroup 6 0x35641688307060a50cc0ef87ff105609fc1aa83d49d63562c662958110b60e04a6b4df1869e4a24ac58eb12b22042c6f894691ab14a261a78eb10216367c1e3928905a21cd419a817903954c3e32a8472a5133ac46ab8df18746561a1a7ceb12b120b441a7870707360c1c09f8df11a1a0e0c1d2954a9be31e5c39a92890ef50d3e6cf8d0b07864c3c39a83a51b320cd41998179041a300c072949310164654419885905560d3c1ea40d981b21a5c6f855a384e2532aa0ac4c128295306a60852eab4303947e9559f883211b2aced19501ca0c6c2a681b0ab1b0e0cac6559ba586383aaccc5832335565e8d9877cab2b52fc31682baab270e8c1c19473079d53b60fb8308917b22f4a7694a0ab231d8c3b08d9eaa871a8caa1558f84363982ac6c3a52905562e3cc91e0a4c70e0c9315589a962561e1c19482ab0b31b41078d0aab07216cac0c7fb2aff0e0c707557da3fe1432abdc04d0a1155e661380e5173955de0c78198aaeb54fc0e555738cb61d6aab2c419096954f60bf84210a6552be26083f3092952560ad83309d6352bca4a83851d620ea4a9e82d12aca0f52ab8d29324a555961df885910b6465447e87fb2a0254ec2c2935ba4a64d6c0d7553d9d6252bca4a810b03960ea41c283d510b61fec42c88fd2a6e487ca9f953c9d6352540858eb12aca0b4410d956b9cc2072aab2d4af070a55946ac956b289155be32b86ccaa6b055c1699534aacb5594a4a556d84fe077c184556b8746540a758d4af292a0e1475893c128921fec42d83d5074e54046025569874e540aab3c85b07a93ac6ab28c6f1ab251248dd8eb0aacb042c6ed81caaac70774a64556184d20f1c3528df9297e18b48e3555f87464c42aaac3a92aa947ce9ea91f328e154fe0bd91b0a95f52bc1d49514a9e7123c8944e3d816e38f291dd19d0ff64b1c3b780b70cda48eaa66c6b5299952bea4a94af2a2a0e9c1d18c052a023562a57d4950d4a0f1c8e381d90ec654a413494af02160e64a8a83a7074653cc5ee8a6b03365284a6f91ab0c5a07ec16a93b1052d53ce3b19469a8d246b2a4ad53f29e60e14aaf83a92929557e686920d10b61feca2454f3aa7e0e14a798d0d29eb0ea4a4154f3a9e653d2aaec4bd0231556e3b3826d06f555661cc81fd0e160c12a79c3a529e50c6e8ca882f06361c9aa54c5852951555e0728c04aaab23bc47d9553a37a218aaa8c38529fd553e32a8756a4af05dc92b554d827e552ea8181a2aa7f1a8ca9f55498e16192c3ad554783fa55163858308aa87164c3c9553fa9ea54fc8fe55418f3e4862a9fc73529411f363e6880aaa7b502c65e553ba8162ec2a9cd40b18fd54dea058c98aa6b05c49c854f1820653c2a99c1650b0654c61e7952fa32e06baa96c2c30e4d54ae1ac82a506454c061d881b0820b04149805529833a0b4c8d55527a5aa549618195238dce548609f951f8722545c0d1551d906a20340d5551b895a128423554df8202537aa7dc1fb02a60c22a62cfc727b642a299ed4fb267a5312a49c0e50762524a99ed4fb150e2a2c99e84cb0d4619543cf928d1c8a1b2c39593b0aa33383ca8bd1c526654f169e2950990561ffa9c3c66d270d53eea7d933d2a1253d2a8ac3852905544e3fd81a2a92b0f5442d87fb28165252a79c2d1070a53caa88c3d52a1f493c42d550da49e201aa85c07b045952561c2949518fd542632a879f0e6a1d62a83d19703555416a8081caaa0746ec1ea550182f246c2a7fd19707a9527e32c949ea9fb216c1eb54798612423c28648d5800223543369478a9f7527499e54f9814a53de0ad8198a9eb0e14a589483a9060f52a79c3d510b60e6492754f181fa00aa45ed275117a01dc6f446518ca253be3858756a9db409445e807b0375525ea4b94eb86de493aa4bd497053553a69d78756a9cf0b4492754e5841e0d0485454e386de0d841ba8feca9c30dbc1b08304a9bf03ec01554dd829a00aaa1ec3ed2879536e16a86e4a9b30c14183804f040d535e1d183d4a9ab27a44f685d8a9a70b5437d9222a9a31dbca67d48911f553361e3810723c54876399921ca99711ec33554c985a600aaa63d3e319d90c6e155831b03555316a2d8ca48e870e3c33c876f11f21f3ca1b473f8e861cfaa61c0b70ff64b1aa60c565096152fe15d94b9057d52f602684749fdb47047f6837aa9770e9c1d18bdca9630e94a5854b980ee08baa5bd1bb07ad52d69058474816302c493d91b6a96719543cf86d2a9630e8c67054af878e478aa56c2d506f552ae1f483eb08d552a607281b0a94f0b541855443a8860c2aa30c3ed28c15296026920a8dc31b842ec54a380e208a2a50c59707921e52358c6b10bb11cfe39f85d8a93f086c052825ca78719e49e1549d8f3e4782a4dd333293304fc373850ca92f02dc9635495a9064832a49c583036152461d381b0a91f0e8ca46d48307a5522e35286cca67b4cf469a48bf870a22ac45f88fb06aa52263e883d4a90f0f041bd53758cb24dd2a42c2d11cc1520e42d94818ff6383aa3fc1650b0606baa3ec13f0a1951be0ab850ca67b367c6bb8385267a19b43b7944d91f21f3c707533d9aee0e1499e946f1c9a3314a268d590746461aa39c85b0ff6502a0fcc1f904bd51be6bb8c6f267a19543ab8717289a35641d18eb10682216442d883f0ff651245778aeb0732493c161836706de) (q (ReplayFast.packedGroup 6 0xc0c967801b23d2065c311825e9fa30c4c1db88d523be0834058822b272a4f949ed82292946188c00d801100f60edc1dd908907420f6c7e8508999c2310c5ee80e52c553f46369810b01a23f44844962b173a555c6375089aaf203942658bf1017e021c77f4fd19a1a2f0c7f085850ff246540d781651fa1235618983670732422418983bb076e0e8405888d519c22f746ac9557a9524cfeb1f8806a477138439686fb29b541fe9d887bda9961762133c2670f793fbeaac839905be06540cb902d06060c1c7f790b103f61c3483f920b2155471e32a90b29fc30e4470748d586260eec1ed83a106ce02c41cc91c711aa3f4c7f095571a193f8618983db21720c4c1dd83a106ce02c41cc820f17861614af9924f063e58ba46ac31307b60edc06d88d51fc2343246ac0db06260f6c1dd83b7074202c499f80db041e23528e3cc27173a31bca8694a8a11307c4af582549fc3083c99f48d59786588ca384313862642243b188d5062609a4b0c95dd238e42245438a8b1fc258e2844d6192bba35dc8448be90b0a0ed41898269016258d415f868d24764f52b1acbe901b658ec0d8523ba4762402844c31304d25864aee963521120afa949c3b50b0a4a4c9ea5089950e2a2c0cd91b10d5a1acc0c89547211158fe1c89480ac7b065c12f4fe184d20e640f882970cda00047f0563ba476201ab1cc6b525fa18b4a5f5623a32a588ab1bc19906021d5ab1ac1070625471e18986a7238d58ce2568532a4770e4491d560185a20cc2afac20f1e1d514e47d876aa5ab034414a4e5591de38f647e921e8627577408596190626514cafa822103960e64168819b2ab64b540f895dd150e2a2c71e817904be395419a55f5ac32042c0e595dd2c320c4ca2981f11c7a58caa29c10b2c0258d40e595f505a208b43169452ac6b33b4627822b04524f6c311807b2c5203947e18be886275774b0c83131a7e042ca4281ca86270c4cafbc1f104aa38f60f880b10732065c71e83028627586408581cb2bba58646278ced041e0c4c85c533da9e23f0a189c0b12bba313c10790a907220eac3ae82df2c4623f499e902d06260c6439390b704c257da99ec19502f63c3c6b78087243e4cf46b055f7abba313c8548a8715160e643a68749216653ec12395f71e1d58ce12f86232bea47a2782cf051eaa044c7e556318d921af425a55198dce5462b14cf052c523f1ab17c807035d4c666d68e4f048e398a7e8d3191a093ed662195791f6a531418c8fd0ac03528c03882d12c0157d603b95f4ac5b3c1477f810f1e4158ae78294c52c53091c7e74e558db617cc2ec4e3d87220dbc72a91b70cda38f27e2cf0f1f8a04347be5625ac4a393ab13c749060d589671b823b1b59588e1c883990ff223bc0d192c7275e1dbc09f80b7060e19b41b7829aac433f14782823b1f8d587e0ad95fcac3b02fc7c2561b9f8e3ed418a8fc4ac330e64af65617883258562c684b0ac270dbc14a55c7ab8e3c62a60c58d2981584631680770459583e34684b4ac1b04fc181560b80da029c0098108ac13139c2b75607a58e0f6408a4e138b2639147098792ac0b160c1da921f02ca4a4a17cc2f906f5580e41f87f8ac0308b43168195066957fe3738756abfb04fc0cc55fb8b2a53c40dd84b702ee4a0aafcd0c71e320904833544d872219b4a26876aabef066c0ca81971f8653c4169813d0ace0deaafac07b1f8557ce3c2924f120157c616887350665579e38b8788816357746ba83992a3a02c246ac10b11aa46b2a8ec3b72bd902c6af38c03016257746ba83992a3a57be1dc95ed8f6a0f7aaf4c0db27f157063d383deaa3b342cac280e50f6a4cfe85c93db1fa5379e038822e816302c46cf81f1073257a416883032bba35d41db95e71806570468580e523261c5c99f40b1abd207c4af68255043657a416892d503e257746ba810b15d2579c1db83990ec657b412f85f304aa087c1068c0315ca342c1d880e50162379caad837b0e7e098419a82ab02b65472af6c1f107320b44af5c197060557a6af38c032bba35d46ab83ad0f6a57a2193d397064d57a660181f12bba35d41cc83df06ce0da41de83b9060646dc6cf8d0b027e02dca5495e3100d579eaee81bf1ae957967c58f23021a3f32af1c7fb03414d46215863a9fc34d4433f8fe0abc3097c12b95df80e249daaeec3cd069d576e39a8e6aabb313c43b655d784d2479a9a8c68526a1479e1e291e6abab1cec0c68334aba70dbc18155d18786550aae4d3952b91573e246876e84cb099434782acab9b4a7429755cba7ca477c114807b0a6557268ef93db0969571e78682391ea157161e495c38f3e550aac4c2d12ab246b43b29588ab830efc134839903e2086c14b91c70d6e095a45ec2ab06b20c822cbc597079222f2adfc85b24195616ac28d5686170dbc18555bd870a1db2addc82b101556e65d894a918fd56de42c83d6a3cf1a9c8f355b58e2e494aa57ccb7195e02fca5755b3810e02f465755b18d0e1ea472e55af87060ea4aa555adaa26216aad5c191236156a696194a8aa5754ac3c155a787065232ad2c383034956462658474ab130b448d683bf0ece511aac0c3bf057d53d62c69182a8f31c34a3c54d78e1a51a60ab8308a51318943a34eb18e2e1a343c4434f869e37c61c194f4869f0d3c9448df12b1633141c0839b0e0e02f4ac0885b1d62) (ReplayFast.packedGroup 6 0x55e6024804b061155b615f82b90c5208baa2cc39b0e0e5162782d62d1e0a04340888f88a70319649c0553ba31a54261c083d4a95f08341985383896e12d423d9382a90f0f04aea535b8b0a0ed48ca88fd26b53ed61818601060d23ae38b8536836f06dc47542cf859e16f243fc87f110e12442a784f49eab0b44a434d7ba9520d6e406835a91af0c142fe94d8904f030433c82828627095c12f807123d10ab632a86ca81bf0ab406f83131f6a52bc1cd87991eaa0e3405e8263104e235c16182d11af6462c393875f1aed52be7da8313055a0e6c06f87790cda52bc7aa4fb586263ed28c3c8fd24a50c4e156839b01be1ec43bc866d230e52bc0718312a95f0e3405e826327af502c4f6d50905090c4e8c380df055a0e6c3d8877b0aae154c3bc86830cfa19b445480b1198a0ecc1898807037e56e2189c0b113d227b43fd887f062652bc09f830709960b542ec939b083612c28c3c0b118fe02f4a0587ff1056037c156839b0f621de433680b118fe461c9eb8304a9db054ca765537814a196412e42adabba0ab2a95c3a907a9545e1d588fd107e54ac393550d84c609faa19c59103750ab606f80b1055a35d46768ca50eba0e3ca0580bd04c61fe43ff882b04fe077c1848153029a50cc182835d150e2a2c0859622a8931cd419a543385860b4439383ab1a7d0ab678882aca67f19543ad4827871a1fe441394332ad9235e1c68305060e077ca299432855b1ed4a86839301be02c40df9517055a0b0c168933f071a098ca9b9449180a235c3fc5537871a1d7c188c72706214cfe1568cc3198a4cfcadc5517860a0c1c0a9875b0cae47b2a86c0b101be1ed41c9964303be4f1e182918786ce0f7a7dac34f19d9037e38380de9eab02c41a78ca49e2f0e0c1d4918681bf037c37380b1069e35d40f28ca49e0f1c2c37d939a9af70eac1d98d5881bf1c1c06f48d7a32a5674a548d5890670b4446b40df837e037a405c7cf12090c461c683108fcb1b9c0f243118ff2383a06fc3930dce02c43f280e3055a3c5c06f82d1076e3d5413181e51b3e300c6bd94a9041a3c1a0f2d5172815038e1de95c081bf037c3f283930dce57b40588f172a6e0ab41c9810b06ce3d54131957903ca0c0c0a9927901c6300c1c694332b3a1fe2071c263055a1d741c7880b01c654ec7c287f9105e0c44393480b84c64f1c40588330556065c106825483cb098c15680b10216077c0fb92792a1a367c60181e5071a1d7ca548fb51f0954361ed875d2a1a43caabcc0b11e2e0f6c7e955398cae1b52a86c263055a0e3c7da93c701c654eca29d50904fd4f1e1c782632b3a52a43fc94489f6b201c405882510660c427aac0b119863314a8695b8859b090c85942659006514a06fc1bf01bd046605e960681bf58841c980df05a20edc18182650232064416896012c220cd2132c0df076e591208cc0b10dce0b3408c82ad182e31bc5ce95a928150466373826501be0b347aa962107260b4418186e7059a0ab4058819702310ab61d883b31809046615681191e093d5605886e71e2f039460195172a75037e06f8f11877a591208cc4bd09960462783d3c70555046608b95b302310c6e265930e83cb02f466140df8726037caf641e39e223c1c1218f1681c702f45d840dfac4202c41c9836707420c0c06f80db27b60794a9b831b032e083cafa9059048242a206fd62107260d9c18183a104ca02c406f80e3041a08ac114862327ca01eca51962b1f69038e0cb8f5481bf02c4abc87e52c8254dc07280e301be078a3f2c6e7059b02c4b1d42ad8fce1fec3f291952a7652a4a2441e599c234341d781e484cb042c05880d483cb34345e19539258651c20f1c1cf041e300c5d88995180a54ec3ae839104c6078c0f287f90e4e20bc16582cd04ca0ab43e286910b79590e6858c7f0cf2590ab10c6010162081c0098011008a012cb109646ac93159c2ac8508ac8f0e4caf656458f4e550ab21cc7f2a7202f43ff882b050554dea9b8d5917ba1fe41d9919529510c6e6368c17173a1d741c8940b04c60c6c3fc564181ca300ca9d8bb107221ffc05e8263105609fab10c10b076e0eec11481091eab3f147aa8c2718fe02f47c2823b1dfd3d567e29621041e305cabc80bd1ea958866218bdd01ca5882b1dcd0b18fe54e440188fb257558e631687528a4313642c185209e071aa47815623ac46072ab1ac3d9023558be93d801124d957aeaf5938fa0e64e3c79255ebabd608fc1229058ac47064499e561b8b2a46ca9d9c17d276558661b782fb052d57de0868f1aa6e74dcc1ef55f39e5e42e411b907cabd73c2411c8f0eaae30ee4aabc7b107bd549e3ce83de9fa3164c3c987910d521cfa781c6af28411c461cc87110d121de26bdc585076a0b4419996010e2e056cab84a858f621a1c36640b1ab6202c2189c0bf034102c618980b107720f148fe48d58a6601c46bd40b1862602c41de83c923f902c6189836701620e6446a81f12a4d235608588d52bba313c54292e31aee0c4c7e883c1037206d469f939527ca08a4a518533003600446b7871f096a132c0688d61017e021c78151c7827e42261c881a29fdf106c25a4a8591aa57741898fd1078234fc0da81b906ce57dc676961b01be038c627820f21522a147f795f5010e091c8e38d609fa347f446ac313076e23541b483670732042c7e881f1236e))) (q (ReplayFast.packedGroup 6 0x42c418a9038aec70e94906950917654dfe1d5937eab6f4654adb5411987a31345cb8583075a5042bb0c57f074e5042bafc56509755d761c0838516615d6e2bd851caeb333646a08b5727c6324ababd66d2eab4b0ca3f574b87625d2aad9c6f92b655d4e25b856f09ba1a6ab57c5752d5d5d461d483a718095d3e0f0907c8d67089c35982bcae9b0524b2f966cade70e443fd919d258e1dbc05b96f2ae97465441f872703560a8c1904225858a5c220bec17d044a0cdab9fd6f12e7e1762ba4c21b265e39baba3c5fd041557deafb8c43186e0cf462756dfadbe34caba2d2b5041217f43bc5743808249b2ba0c0872e211b868d986e10add5cfe02b802502115cf62c9849b244d5cee34497398e061de27ffc2eb05d23ffab9bc35d0ef55cd67be8eff047e3e32192c2c5075a0c929b2c38926c95cce0f08c4eae6315d4283572f8bf21c528d0d1a1243d5a6e38692fead330594b4c42e3ad360b8c0d3572d82b621c2b1ac0bf2c6a383ab95c2391e9157761d795dcae5353dc0d754a9876652a2b41c3bf2d055c9e9af93c90ef15c961cb83b72aad5c8e16282f4ae430e5c10a42dd855242e209cc13905b95c7e42c9508ae3b1634950571b86fe0e0464655178ebe545ab8cc42501015c5e1bf83d4ae2b0e143b757138e5a138429657119e463c9421d8f1eae1f1cb439b93b0a49b18ac926570d8ace04f2b85c3ad076a3562b84c263070e2092b83c5bf0bfa0c4ab82c3a72b0d5c0e16283a32c8221741915701a32e5902b7fc39d06f504ee09d856eace359c40d156fd83ea095ab7dc65704b90bd61c482f52cd95bc6011801d02111e561e185932de21aa43ca54af86b20b0ca5782aaadf31ccc95656f782f20cdab7ac39507bd5bce3368298a6d70eac9b5480187560b1440056f18b26176439f86af0f295bbe19e9640addb1a1ca2d8778ad030ee41ca968085e70b14179532d8aa64cb2b11c3a92c45139627286e4add75b3c3c356e98c1221caa7ec33d29f947ce8ca88fd23e55b9e1c183d4ad6f0e2470755dd8b0257720b7c39107625ada0b5c16f000e05aab72c41908e55b8e36a84a10d995a9e0d19333027e5a9ab2bc3832cad5b863fd966cadbf0cf46ab56ddacda47149d556db87aa5b668dd966cad431fecb5056d782f23f0ab67c3912d9d5b560f9809d04bd57fe38b95feada758fc48056d1817e045ab67c901120e218e9cb8862ad9b075c0ec8256ad9702fc7ca56c983ea1c52b63c73b0eb108562ba821485eb052417a56c580820342b61c2d706695b0647787f90712068c1739332ad7f0e8c1d48d58ad7b09ec3935503874650de1c69503286d500612b940104b95aee2c18d9aad731c143aa4de982f237a2b5bd59b29515ad631085d8a9070e24a415185a30a0f52b59c4bd0cda1b42b58c7050eb55abe3828776ad5b0e9493155db8f32396241bc7972bb50b8e17482e3106e09fab4dc3872d355aae4009436ad5351c4af483612399490e9218e6ead4f1b9c8cf524386de490ab52c6a7280d51cea3983d6ad471e7caed56a190b654aa9cbc391272d5a7e16b9242ad3b1b9c3ad569b8ff21ffc393882b05c15006022940085c30d64170827ead330ebc38f9271243d1f160a081450f895a5e1918789041a1a3474056858bfa5a12b4ac22505715a4e19482b8ad230a5cb47c04b2d1b17dc104568b85b25a2637c85e8acd302f4b345687ab3651c2b42c04504115a0e8ca88fd26b60dbc8f9568184d2470c480880723e559fe39d81810a1e4b8c299567d8dce1d52b3dc1810b1a4ab2b3cc5f30e2959de31194b8aceb197c13356738346422cb38c2ef266559be384875aacdb0e240a481a2a39305248e4562da36247acb16566b90b659028e1c3910ff646748e1566983c23e149439068a3e70ed48f9547f875a51fa8e1d2c723861dbab33c01b00220342b32d2a10ff1598e38b93acacc30bbc7f8509980a64262b2fc7fd107a0bc29cbc7fb233a068c1769332864b05942c18325272e06bab2ec38b067a596e1d1939eacaf0cf4a465653870a4e7aafbd5f71a2e0d0c69f55f7867e0d0468f51cd87720f7a17ad1cd05e956ce38485d8ab1f0cfc863426587220994963545b85360a5c02592b49f8f008c00b80d0914f0fbc1f485068d63012c02483028d57461c42c428187020a021a7cf852bee3f1a142c6ab0d61037e1c08284816356cc06f810b0396594cac795b302160d3c0588ca50396516c3b480df1a7e596c4538d772cae4b2ab2dd65328b61c1cb2cc6570eb5595e3fc88fd243e54fc6b756558e0e4cfab29d5b328b61ea41a78c4f0162329405e945b28161ffc3f494150e0e4cfc6b05651817a3e52b27c307009e0c127b2cf7d062a3d92b26c8d70ef1592e0128019019d46f61d791bd0ff159162c283b5035d590e1da91bca8e30ed4a384f19847a3c62b20c3a3079d4df6373937cac771064ae6c58d2b9958b6083962cac731a3406d82bcac5b1a9c15e53d9a7b20af2b15c6412c71588e8d08786ac4309bc9e8560783b6076415d559d820a5672afad0eb20d209f47c2545bab6602c41a78ca528b635d2aeec71f0f1157564058786a88f0b4438586fb288d49663b39258ab831fe496541838312060c01555b9aada01ec15c55b381be56a61dc9646ab1f0b44ac7559d857a5094112802a863b0ebc2c29253063a06baa56c7652959) (q (ReplayFast.packedGroup 6 0xaf485995e51f8a15f42d088ad116e23f43e88b0f181e1b9ca428c1f069e5362607c7571f1a1c5c05e93ad181d3f16c028b1e869f0d3c18b8fc4a9b35d64622d7cb1889307e9d68785187a0eac60f421783721e7cbc294d90d9e4cac346869f031242cc10b9802b00b314c615918b1835085e06a82171e0a2c7aa6cc5950e9a1af4a6c84b7096a0d742b28fc300fa4a3c47f511188fa12ca30cd0e51e4242bc8888619221d085ebeb8fcb2212442c79090af2442114c2ee8059075e085ac01d107222a3c8c7e6845102222c5aa6cc64b0e9e1af4a6c943d05aa1ef2bc2c7b503721954367932b0d3e062485997850caa11d4a2f908f1e0e600618497ff03223f0abffc36706ba0c120c4d395045a0f040c48fc2affb0b549cd57fb8b2a50f48d883c5284a495abfcd1df1eda460abfbd2570602066296fc5951eda475c96f84baabcb03547c591151e4643e4af2844b28a944661c68f918afa27361d4922c922b0af488c8f2321f244547e690b108960aa411f8c2083731ed40dc86bd1f224db481190b30d720e64bdb84ad0d821a343cf8599039603f40818473122a3c1c78a94fb2fed245648a89b5098a26c64d897f513995fae1d99220af6f075cbf5430b87320c2a7c8cf910b321ed4bdb57f7aac60c1abd2c72f0ead3e462cc87b503961ea43da81b9095e12b435386c10d7a11ccbd284c31f215fd61d49220aafb55f472857f38ac215ac25857f18f6a072abf6c35d29b106e63da81b9242d5f8e12e80772fc55f7ebbd8508afb70dbc16894beaf9b0e4465357a1875250da0dcd7a103715c360eb81db0529574e06881fb2ba5054626f81508e030b543805619889645427aac19b1ea9532625f893883731ed42cc81b90395127e8d993192fbd06e63d4849f073216640dc86c70aee532414c926f1b925862a64c0fd0b2a066c1cc81d703f6034414d837723665f320dcc1b30372165424f839928c25fb436794c92f9a076c7e38294a9931654a30810301fa066c0eb81fb299253c4bed95632e195fbe78597d7220d5fb63a786c31ca2075cbe65619873207eca7d9619060524d649a915708664592bf5c1db052d5efe2188f40926b10fc225914a893f1ea43da97bf126a12f424f86c9093a5e9490b57e991562f12bf2d0e71e46090483857a58b3215dc0cd97d520c25e9411997971e2a46ccbefce571b5a398c4748e52af4b06cc0dc8103020e036cbef90b32f0a3c5448a88e3134d54ae1c2952a926b24d43d497a52fb31ed490b57a5af625f6c8304935af7e1ed436786570c82192c3a7859903965f94bea81070206418411681532fb65e94103893509865f6249ac9350a7e24f2bf3c4bf16f15f96abc9278afc70974367944f23d11ef6320864b0e9e1b0ca6c81dd06de1ef2b74c66d0001486e271921a9f270e94a844f919f2212fc5944f91897e2d94bc48b3a9f1b3e347c88f871dfe5ba47c957e1a5961fec40188af11f6168c45597a3897e5e8abefd3db1fd24be2beec7cf25955f6e2ca94611e295f6683797d121ee4394790910f089221b2bebc4bf09862c5abb3d76715f15f568ff84030f7617fc18457d3a40a1b3abe8d0e51e4208ec85757cf817e2dbabe6cf1520c15f2e1d494ceaf930e0c91a57c7a86e3302be2d40b17695efebdf831aa887014ca2157c398565da45d0561987325862ae9c2970092574abbdc5532ef55f062be8e7caf7f12ac25284cb0b32195423a86cf0bf619b400084e72415582683890b1046e3c8a273c4190996005432a87a908ea17ec2bb960906ca0e64273856eac131ea4b0457bd8d06482ab04c01500a2014c2bb830306e60b54b0457bb870650eabdcd2750a595edebd081caaf6b075c0ec825aaf2f075cbcb52158afe485202ac1f700a95ece20380170bb10b4e9658ba882a30b4c0a857b18b8e174c345521b85a6486aa27c5bf289d5ebe27e8882af5b0e0cbd5c3a707a95ea68ff97a88e031c042f457a98a120c0428357a7802600440844b0f962a2c749068b0eaf4b3e2c883848b21f1469e1c191a72f4a48b42bd8d84af4b469ca6757a389862ddabd0c15720c15e7ea7f81aaaf1b5ddc88a90b1220e3c8c228978ca9e753cc8a0579da666358abcdcd4128fe35c2bccc3832309537602494dcaf2f076412a57958ff64b2abc9d15f22da10fc7a35791897e2612bc7d2df096153261cc828b03f65322bc6c23f173152962fd94a489cf1a2c2e784e6af17054c02a52cfad8a4b3c0cc5789874a50dabc3c16505114e3e0398045014d201640281ae851315fc14481aea13f324ca0e8b5683c74e3c123823d03c541860d981989e2b054cbc34f0ba13e3c2c11c82451e293c2e785823f20c1427e84f8f4d046e435abc3c14d29e1510e1cc804d00a2510abc2c9a5122626a48c589aea1675e1485490b3048e3c3abc2d7851e4a08f478d5785847e08ec874430ba4de0a6414b8049061514962928882af0705ec2974f659eca3e12968d1012232441c7c592d11e4501d603a80772c015dd632c977504bd5e068e094c9a9920deabbfc8570b4146a68d483d6aefb15fc2d0577b8aae12c2bbcc6e7299f0e14a6795bcaeef5104bb083b1075a3362bbad34308e95dce88b8f8b091a441abb8d20308e95dbe2bf83a70fa55db62bf919aaed72e441a08bb8aed30ec4a2041ad8afe06b2bb3c8ab16155d969f18ba8a073) (ReplayFast.packedGroup 6 0x9d4361944f2f62186406d80f901e608b4859811f01e219b40008599130a26cc55084ab094a10a42739770954311cca5392d09367055c386943529ae14340b99208930b42ccabb93cf29ae5dc4a53978c8c3312d49968feb02563994a52861908ea10a43dec01b0022035a30cc4b507d6163491d921b27064a0c385957884eb018c26886cf0e9e1d343258641136603e4079822d04ea0b44bf6920e84eb018c26886cf0c8226cc07c80f3045a047c07887a9037a1d3c3a6864b0caa1ed43cf82750a22163491d94610f7a0d84a6597b30bb25dcc30c9791130a26b44d789a5075a50da4c2c1d72c5211045558f0113bd09d647f9741240e4b44a53957723da0c240a68274861714f429f8ab884eb09d4b1497d108820c2cbac802b1542295cb028984aeb33c044f05577802a054cabb574182ae39a417f84b093671344367874f0e9a192c32084b51fd604ac1f589b329b655e41b080d72996008c2ec52b783b24adaa12d311034946ae16882bd077e4ae48d5942501ad56deadb9470adaf1634a30802b2437053490d562d9e4208dc85756299e3a42ac11d90e0abcb15f42bf857b180155f62ff920aaa8b0394bb455038afa15fc58654eb8ff64b1c05b839929d60a6aa6ccb91173e48345cb545f99b233c4b028ceaa887460c25a530181ca4c02941c3eb26aa1094941539987321b2436196311fd65edc1f586210c961d343a79398a87b15842b584b6a637163429752b187325edc7838188922b4d0c48a510d8aba5d7a031c0632fb143b600d8011019d3ede40285a09f1b18bc2ec4f2d9a0214e46834f299ad614e46b84f2797fe14e45fc4d4b992658146514c21874e5422587d3432a8a482a4d9c6570e9a1d3ca6d87bc922b482c6d585c30eae0c14168874686172fcc6c28d8b2c0a3522139c3b52441088e8f5852c8373091411b90d2836b09cc335418987325edc728830703fa5ff2031c063036a1ae436086bd0372088c0c4870d242639447c688f3253a5ea20c4c1b9036a018c11183990d725edc34f86a70d821af42ca936d031242cc18584b32faa0fb43b894d9273648eca53430b80c61af40dc86a70d3e06d49b681892166088c1cc86b92f6e1b041f58f071ca207f49cd923b294e600a111c3990d725edc36086bd0b2a066c18d847528be128c7838e5103fa4e6c3b282d5060e140c9a1830a82d343ec219910280cb26cc29f89b680c706e40da822300c6352c38686c702ae55f2031c1b503721654a21936d2bae088ca1e83992faa018c36397b70ee2308425d856508fa443448a81690eae1bec136860729b24db4a5383992f6e2c3cb1490ed26363c947948f271e5a3c7c7db80650a2e4ac420b531b8482091c83981fb2fed43b687490eb1e3643b487090e31f6e4ac498d54d9a9b2445487c8f231f9a440402c8fd8a9b34454791824721cd245685994a71229443691d852d0e6e09b2610c1b503721654a2182232faa4db403186c70ee20e64bdb95d7287a5fe48598c21221a529ea538c550a72315aa53c53f0a7a317aa42cc5d0a7e3192886c1b9036a088caeb97f90b2a510c9b697d51229308691d842304d91dc6385877080c7575c25a86cf2ff242ccbeb80631f96442479090af221a114c1548c2080c75f5c03182912fdd510ea1e83990d921904325874d0e9e1b0c25b97b70aca4e66a6d826ca0ff510c202477183fa1812136c5d904da41fa111c595287a132c7f78655096e11d423d82230e1a1dc296fc57d245927362be89cc9f8b3ce4bdf8f4c86033c9478e84311e3d06d618081b503721c347e286bd0d82484c7c688f3253a4e627e2c1b50e1a0c042ca81b91a961b249098f8d0ee212ea7c6c8ed286936462df84289a97165438684b70ee3055c17f4301836a16540dc84cb0e1a195423a83fb02ae0bfc25b86b90612075c8478fc504b90bfe2b285570a1506d60dc81b505fe1ae42ca86c7096e11ec25a86c30f521a2c38585fd0eae5ffc4768fc285ff1ae42ca86c7096e11eca1e86c31fde11d42fd868b0ee20e6cbde9343002e0144a53942285f70e340d142759a9614fc29e8d9080c745c48b691511f4e3f547a390d10896018a111d34330021bec38585d9002e482a103c383245906d6103865704be07dc0fc825d2f2e1ed42ca819b03721e7c7e2933125be12f4360943d2ff65fe425d85650ad611ec23e82751f1a1bec18082fb05fe17641bd8223005606d409e4f8d8b2a5fe425d847b0aca50f43ab87170c5a49d42ec8fc30a5e0b541ae83a1060e04fc7c653e5aefe24127c6c0d52bca3e348d3941f2f9e4e4e73c85a0a5bf081c32b825f2f2e09740fc8fc526621ed42ca81b90d9e4cac34c97f909660fb4783925d0eae0b5493a8fc306ba0e84183813f01aa579478291a716ca14fc5b351a78706552a7e2c4cb08e6517c367932b1e0e1a6492e97a523bd0d3e9c988ac842f15f49d642078f52085c26597d50d921b0425e87b503721e7c1a782072c5a54043ab92df23ae1b9caf28fc50a7e14f45878c5e9f8b352c2be85a1115e4674bce89cd870627326a5cd651966540c6a54207afaa4b8caf281690eae4b7c373870b181e08a40088177040e3f0c1d091a71f8a15f4a6c85a1115a22dc47e87d1243e5b9c62651a781aa2c3c8d38d631e02327a607c3c12dad2c3eba0853f0a7a2dea0b4d1eb02d24f921a7c0d52faa))))) (q (q (q (ReplayFast.packedGroup 6 0x45d2294c40d086a4f4a032c74d00ca4414091906280cb1d3488294110c96497c3a5874d07d64cec831872d0e7614a426890570242065c0e381c50a1a01949cd938280cb075c14c83090d0e57dc0328a2514b65b745365057a0c6192c99d87330e761cb4a08925f0e961d3495881212546134499d852907d6065c0e381c5061257dc82b868d27361a9c0328a73140212fcbf550578da24e0c3368065144a296c4eb84bf26c10196215806520ae0cfc29f8a3680cb26b40329056a823192c2158406a81f08d495453e7935a26bc19e89aaa7b708d485c525f8e9a43ca89dc61b24bd44c689d842f22614f4e8aa842f22c54f3e21790e2a78f04fc9dbc3a9070a552a9ccc5391eed4e561d4858127ce54aa864d047062a432282bd16911da475c82b831521b54e4e3fd9088a6e715f49f293aca6975b641e7532f8ae2141a867d0cf085e4322974cf1d085e3c7a968c58727094ade2ae85aea5631d2c0cb850ca50743b4a3a520987264f1a900c57d272546ae038822ca13b460c84ac73b23ad409e1ca93729e0f0da41ef4f0187e614fc8ad4e7da13a10bc84a4e65872e1de2728c571233d37963da933e9b1f422496181ae983f15f41c285a1115a22bc47e919d275a57fc3b64bd585a24bfa587c7ad2e412ae61e3878e95431ea4b5746478c8e11aa47ad3ab0dde23d24d9c3890345260e03b943e92e30eccbe0416982d2112c21f90f4845708ac11485bf269508161018205002216fc1174935806648021e5c383079520d61ce973a81ff03fcb1044e585b61392356c6ad2b451ae61ba80010cda0d8c14d4619906a3792075c06101d5149e2c2940e89cf0274a1844af80fa4eda0a8c3fd02a200aa255c3af19b1129e1c19424893f0ecc4b8434f8afa0d3c2cf44278b1a5e3a100c3a9074a0e8c67241fd926a5e4c0fccf3908863d320c4c30501034bbc1814063871a069202bc0570d7a1ae4346806309a21e7c04080f301e212b4239818926da408c85987b50c320e64bdb93d32561062603180570d7a020425684af01e203cc2cc81892f6a097412f902503ee109c01592090f5226cc08f80430aee127a0d0c18125d1062603184d100ae1af404084ad08e612bc25380f101e603dc06d86a70f3e408c85987b50f5226c40d094a700ca48ec90d818883432614be1859f115a22dca0787d129b106263da86bd0d721a343cf97d50c321a6434f8f070bb200ac10086048103015c34c869f0d4e1af403184d102560204bda825d26da07e412f81f70f7a035c8f480251305020603184d100ae04ac05b81bd0d321af435c879f0f5212ac1cc97b7161e42cc4c281890342167c2738f0701021d5c72881fd0e71139ea5584e70b1a529a040c05700c613443cf81bd0d7a12ac1cc86b92f6e2c3c85989850f5204ac05b81a10b3e06240658aa1038a1a7c35392b11e0e0644a6e87570102128c55c41a18d3e1a9c45787fb0a4e0684958418982ae1c3473484e703112c3e34c869f0d4e4e5411682d1003e55644c1cf070e721d5a255c06300ae13444d8812b154202dc0de81c50d3e1a9c35e879f0f7a260c06b822d0046009423e90b31e0e26143ab8ab92cfe529c239847509562c3a55ccab90e8e529c2e194b495731c5c2c696e5096652144768c1f0332240409f95e29543006455049838f3e018c02b84d1037a1af434f86a702561ef411690b3130a1ea405b859f115e1fec2938aa101ae008c78387570e2e260c1a581a49543005c78395789363055ca3c49858afa15fc5d049838b3e39f44579795183524561ae83348c3326d425f89b08a4f007c11690b3258e271a273c3ed28c512ae0a98191066e5804315835d0852245423a43cb871a5f320d0c13f034109d65ea921f17d907ee0fd8d850a7235fa0fdc53d0a7e363a02bc27500ae195c9b6405780c609d41cc87b509a21e7c02b86c327321954320874d0e9e03e4079822d03f60b4499783071b920a6a146c30b154a14e454f41fba9f603c407980f901ee036c1cc97b7023e0a6c1b7969b060e05340c8802b07d65304146830b2eee07ec4b1428d954a29645599605131107eebbb90e712fa0d044c1405780c61e7c26887b504ea1b3c33f868500ae03c407980f901ee1ea41cc811f2e1a0a34168967f1366109c1e590b303f6482c015847507d626d4a5384bf2f2507ee1cc815303f60c0a1e5d027256e11cc90283ca884f05340b98198879707ecbc5428d81b619b400093db21660a34b6b83cb0cda5794255842729ae482c273442787320a2ca5684272686139e23a94a68957167cbbb9411115e2e7c1c29450884f1c34ba092130c561d1a146d4fb03f655dcbc5870d2dca481202bc66d00020e6425a943d025606f453080cd01960a3425592e300ae0d9c1e597ff06061d240c8833680af0facbc094ad084e015a255d43d096a46ac9ec42758f52018c26882750cae5ed4b7d81f9277a1b3c34581f70ba211ec255807f09ce03e407897e3005626cc90d97752305139e9968feb02564d5473294a508ea460a255c4d10d9e07e434585d12f6a12d48bc80f901e603c42ae97e30056558c0a68173027909d613a866d00021ea4bd8944f0d86018c26885990c3203cc078811f0956163490d96e528c200ac0a9819909ce15dc902978b0bfa1a2c3b391790a4e220a273c70d2e8214ac90944ab8f6a1ea403181bd09a2) (ReplayFast.packedGroup 6 0x21e418788c90e8e4b8430f8e028a0b1954a55403d849a02d472f85eb007a18342f093470a0a211414f88c3248a21d46f686451c1247ac9308df28c8b183495945058bc218043b28e5f016a4d1c01e860d0bd6103412687670ac2159c0eb8dfd1cf614142978e1700d2146443a8a65137a21dc71f85d9061a18b496c83191d5114162f086011cbe02d49a381d7049a14142f58dfd032a10342388db100be4c0c3ea92450c8a49fc75445e1807a18342f58e5f0a0a103412680b50eca15643b087630ace075c28385e110d63a9431d88c3118e491442488751c2e206c2788dfd032611c46d8861d24fe182c16f8ea90a2239ec32283450b7e49f240dcea50ace1564283824d016a0d941b98c5508e2064c6fe881b1cf521ae01e85eb1cbe23a4306824d10d613b42778dc11c0e064c4228e1f1186491443a486b807a17ac126860d23f63f6201ec5eb1cbe1414206824d016a15842ac85671d4200f42838ef109da3154238886b032614bc70e851918bd21ae7438ef106ca0dcc701881b860e0bb4619403d8a0a3a842f58e5f081a093405a93472c92380c2778c55007a11c22f5c505263202d42f593471ca637dc12680b50a0a397c02285eb268e4ad416f803d10ca219c922886b0fda4bdc0039306807b3a8470184ef032a387428c908d0b6200f22f5ce5f0a0a093440d8ea11de250f42f58519007a065c701481b9cda206c5ca8e5f049a183460e8deb847a393a60ece3f09da42325cac81b032a383411e8e148f83145c8fc87c09037178440d85050ead206e3068e5f049a02d48f5881b10ea384240dc60d049a21e446486348c8b49143b38765136a176431692611c7d187662d8c550dde30c2049c23b012514163648e76849b10ac322824d23fe1412126c645016a0114126968d21321874a318ebc8c3b191405a824d21320114b46861d08623aca30ed4631d410936724806d0ac2007c32287670ad61d940eb881b049a3af42fb861d0bb10936724806f0c8a38640388e4300da37ac04a80b50ad615841b68373049a06ec11e831506622c4c5ca80e5183a1a9c25d481b9c920b7c03780711df610ec1268e471c360c5411e881a849b19141264efb9c9201b42b086450ad63bec731861d8c3a12ea77dce49003e1d9c3b281d7286217642fb8ea11d6710bc76e4e49816a011421580a7025210ac32291ff1b7736ec7248eb9085a3b3a724c441085e3aca6ddce931d2e10d474e4645885619148ff8e528c8b19142238e5e8c8b398c127c1d70bee51d205ac0b50c8a093c77d94a70c5e50c4a3c94851c9236eaa42c44b088e36e2a3ccdb11d42114c74e52cd8d823b2277dcefb1cae5214a3c8645049e08cc0eb8f8d0c02398c01a8e6d0c7a397c96688c4a90b394c77d864503ae5212a53cefb1cad52163018e571f1b1d9c3b283eb1f193bee05a8efb1b594ace28b92469df719141278e6304664aca6dac7650ec618b4197874694b336d42268db88c8b02d412e864514b13b0e2d68ece94b3075c2fb947528f2393c05a87670eca50c42ec8a591d2600d428282331d861d347644ec39c863b0c049881f2536496a52cc56106da1d8c1b98567290a10cc77d83331ce6196c5598a590e3e14b45524efba90a10cc2ac85670e9a1d2c32d8507153e3bb42768efaa90b5214754874d1d5d521671f82330126207c43c927f1d3951e605a8daca8eb1d9c3b283eb2d694ace21f863d087e017c959544f919218f2a12c4531c8d4a96313943128f136fe24d8dbea49b112c9524e4988923b7231bc5dd0c6d388638f8e8d1c920c5471045058a0a36e475c84331d3914162828db1087a3a4a282c42f089236ca05ad24d289e02d4282862b2862397c2238e528a0b51d472b424d9d0a10ec73f40b5832a513c926824d04a608cc05a94250856518ca3a8eb9266239fc7218e191d86146c40e8dff0a0a1d5a05ac24d032a513c92680450466075c05a8e5b089a397a05ac42b00e615842b38531085216fc30383eb06ee15ac1b9849d032e04f401580b525ba397c2238ea91c2e38fc73d8dfd0a362072a3cc49b1d2d51d621d8e5ea8c7518c218843b1d39518e75c84471d25513e1298e62a49b094c9268e62a87b065470e524da87a093411991a31c6e393c3078fb11c2249347398317257e395c0228e5f289e394c301945188b6101aa27c29f032637da926d1a31c9e3ec470892450ece15ac1bc85610ab2075c9308e5707d618ac476924d2862117c2fe8e531cb61224733543d84a608cc461863d1cc550c63b3876503ae0fa430185d8a84b18343078e428bc317842ef8ea49ca317fc7285411874e0dfc16283cf2e962162a07c36f2d254f4e1d3857f24591f4e2bf87d2a7770e6c2b993baa6c3216c43092b18ff6467442b92afa44a4cca8b1c6f511b62262032c65700c9448e95893d31e89415e028903d808e066240dc81b257d01963a68065207a0144023842b255e3cbc882843d22353c36afc823b046a3c32294c52922c6453c2209168a07b10ac3a6903d213a415a81ec06526c210ac022802d0e9a40f482bd11b20ae441281ed25f0e961d344769123217241f481e8315281d4d863a6936080cb1d34032941126c34d8487e844922354f4e8a7844922d14d863a68f2ea5634ac47a7843322b54ac6217843d1e7901963a6941100ca446c82bc42f21f914a6294915b085a)) (q (ReplayFast.packedGroup 6 0x21ce2d383eb07d236ec25e85ad1c1a10bc76445a987d60fb41f483ef136a14a42d2c5a90b4a15ba2d3c3eb07da0fa41f78873097a14a42d585a71b761ca42b74941affe483a2a5c3e907d6152c5ca8941035a375c22090f49baf0fac87f4941835a0fa421a842f21ed206e40d83eb07d225025cac949035a2e542168dd587d644025cac54b220d25261f490f89283249c79a84351e6d249e220842f1e7d21ae22284392295206e224881a8a9721ac493854b15820e441f4812912a2065ca8c850c90d721ac844880311f64ccc37387f911fa249c2a58ac1035a0fac1f48b950a1a448c2a98191270a2b4c3cf86c90f6a2bbc3ab8a8b0b02598a435c9270a962b040d6839107d60fa41f7813f10d61b9c99988ef11f246543e78b95224606642a9874902b6383c296895115a606f40e289971516160c8bd486b827e0fa4286454b89a2249c25e876900320fa401280d10a9615dc4a08fe1017e1fec4358dd71baa22bc8d985790b41152e00c802509a2034425e854b10d606b41c88e031c1e22bc2d185a10a7a15f44a4486b897a06b41f587fb100622bc47d85a328da111c217848f1f461b247d2454b897a06b443588af0b46168429e854b0afa252471fcdf31fc125264a493f712b921ae1f4886a9c77074c0ea8824924f134425e81ad1c7614fc2d188af0ff65b74493919d28da19b40d6842b0ed258fcbf094eb1235249e7f089269c775b742688a609c3b13cc5304e199d9616b47744e0d9d863bb25cac3e907de2e52702c3eb07de3b6a279c3eb07d213ca701c7fb233a4b1c247946c9bd7132c2824ddf87d60fbc6ef41ad835a132c6f54df3817e4da26f6c3eb07d2196c05284709bd714140d64ddf93263b6c4d148739bbe16b42d488729bbf0fa48aa8e971d2a26d2279c4cd09e503de1f583ed0b2a03dc2594a9f897a1412532c3a907a529864a880b1148926d62d385ab236521ae3fd919d29364222279c0a308d906b64da8aa7035a24e426189b5154e0fac27985a30b4229842bc857f0af62a7c4c48aa502f64e120d6c9b5154e06b427985a10afe06f44c444f3936a0fa445688af0ff646744359089258e4ccca36813f0dce143454f84f309d63a7453241ad835a37761c887fb233a36feae792c6835b12f44da8aa707d60fb41f78807115e36fc54f9399154a163498d84b302b6036c07b81ad131136fe25e83e907de23cc5cacb950a0d23ce1f5977b11e61a8c06d80f7156651c44c44c1d8d4612c2279c7fb233a42242799332936b071c4da4b95aa4614224dac939072200641f48025017e383c068880311f64ccc3738b95153e1ecc7d089b51f592e561f483ef265d299627487690eba0fa474c8577236615e4243885094c313a4435828d115e16842bc857f285e05ec4c449bd8cda26e605b8e40936b13b4277951e90e70fa47558eaf0b4a46ca435d19d0ff60fa499990890dce04fc278850d153d206e1f583e9089e10f48a44647808252f2322c6db24ea0cbc3a3874923c102260868088860305a4180424f8e262f5201fc03f07f102d6029803d257250e201ec0b5007a4264127860300a61c3490546398e6e14b22fed08d1c2917862749342849f00f41279342882721d470a424f816a00f484c836506e64bfa126ce571ce6145c72f411d88b647fa01ece53023a399c01e80b514c2394c2458dce823b122401ec645049e398c01e811d049a3a4c9528ea2849b047472d824d0bc2104c6df424d823a396c12685e1807a4b3475f424d823a396c24d8e89048e0fac770824d016a1d9c3b281d70bc218049a385d91c0a181c96245e19dc23bdc7f292c0823b396c08e85dd0c62093430485fd0c8a394c6d68e4f263200d4323863923b2232494d8e5f10e6219492d8e6d016a075c30093470bc1191e304865d0bba093405a88c511a218e499c82471c764b6c9714645807a395a2fec03d1cae104e05a84128bc33e346f9441388be04a49c7411d9cce1b1c73b406d86ee0db48f792e2807b00f472d85e100da1af473b406d9ca602d4244848b00da3bbc5308ddc80db1784729848b007a10342b58561096602d48118dcf1c6e012c209803d081a02d411f8dad00da0474a3d45eb9bd638da2f0c40d007a5fca209ce530826122401e8e5a8827104c01e824d0bc23b4c3228ed10c1a4c742778ece8bc3104c09f803d081a093405a87670eca075cb2485eb0c0217f432384ef18aa26e42f046478ece1d9476e86410caa26d42ec45fd816a15ac2b085590ace183414f848b1dbe29846ec45eb882604fcb24803d081a093405a85eb0c6211ac62a84ef09e63b922f5c413027e592412680b50916191c2798c551372399c05a87670eca075c53085fd1bba190c2ec4413816a15642b38413268e141c2f54647816a3bd45308dde8bd717ac209803d016a4d1c76a840d049a3b3c2768c550caa11aa322c6c31db117ae244848b016a373c5308e66882738046fd803d081a093405a83650ec20dcc0eb9649082618042fb8fb51c0e11ac30e4413881a1d9c3b285610ace104c2968e090a2e26f462b85e18c8e1762209c5e10a32104c6f6861b23d637ca2f0d649081a1d9c3b285610ace178429791eb1be617ac89d8e0310f2232497045eb8ece1d9430f85d913721d2c2768e068bc326f462b85d90c3e11aa209c7650ec6144428c8ded23d637cc03584132592) (q (ReplayFast.packedGroup 6 0x13ce854823921d1127e05f895c805300a407bc127035900a6346892d09e600a407b849f0afa48842d0834b1db1127ebfa893281ef13cc496868d0b4d00a601480f70d4e13cc496857d0d1a4f949ea849f0f0d13ce0148a3101ee13cc3538a31125a15f4014868d07d612fc4c4937727aa0d3c482880d11e606c40d780db02b6573414688a70a961c1455744f389e628c60148505140f130ca64492d805224b435e8a1707d60fa4503846b1565281e1f583e9097e442487b843121fd24b650b83e9125a130c25f895d1566281c35b911f1453122487e4a0781463b22496d1130053285c01484cb038700e45594029805212f434697f5140d00a601486c10d7612f450b868d145228c42be92210b420d2c1da83af115e25f43fd81c31c1e24b2518ce5d1da928a61c9901c8b4f06fc0e28eca84e703247ca40298d761b0425e8a170d1a00a413985a7038a3b540df8eca84e75abc5148a81037e09ca514ca31115e1fec5144a318b4215f46ef81bf153128a670c922106960ebc0d18a2902922a04b928a5e945328c4b928a288053285c0148ed5097a1a34bfa40298d761b0425e868d2d5e00a4bfa8a1707d229445668149201a0fcc2658ab29de307847b54eef9e7a3d142188f509ddb0e0c774c3a507a93b8601e82969dbb0e6c9dc4edba82e4b2a76cd481115d3b562a58af484e72b34139898e9da715f42bf89a29da30e5ca934ecb8afa48842d0834b076a22bca4089109d930fac1f484cd08dd3b161c292349d870cf41bf970128fd3a8e1c983de9c3b05942904e0587064f4a701c3852509287e2a58a1e942f1e7c2c98a169baf1b9c4a84c1d8072375a577c88111612b4e35294069583036c25e976e942f4fac1f5801f07da009450b49f3a4520f4a4abc957281627ca553d795115d2a2e3cc95d0942f1a8c25d8a171cb2042250bc4d1142d29ae2a5899c942f0fac1f68593183928368ca9300927324e44f0898923a228324e0c3c128ad265e1f583ef1d4525461ce86870ef1222e1ce9378835b387470281ad0e0a2b0401c8aa71bda27044a883892cda2a2c3fd899706864d02185d66d111613e20d6ce05035a380c56041ad9c0a1ea41c481ad03461fec42d87fd11122544545899709d2285c1a1833d267e27045358aa70cae5b1c569830b09b20fcc27b4a1792a20f3c5454997874a0ea41d38a1715de376c4cb4ebd874e552a014c02900320fa41f781590e0a5cc2757c1af258659b2574c2d11d5d29862ba8a458f621a1c9ef49519d862ba41cb8ebd142e29845228389035a068c3fc91950f6a038c1ef8aef0776265ca5489509d871da47024ebd9c0a0e5c75e91cc9d7f1a1c9a44ebd8a961ec45744a6185be298275dc1c5014d3ace1c993a29d5f1c1c1cd83069d570b441e194489d431a8c36841ad80723a840d68ae89d4304fc7508ac102923872754c38b23724eaa751c5912f05387601c8e1d154d3a861f483ef0aea142274cc6550da93a5e06489e09d2b0ea4be04951838a2542530c1c514c13a26457919d27553a1e1a183d69bc3167c6f085a09cfb0d04b204de1953e0a326efc5790afa15fc2bd8dde972b0f0caf84ac789861682549c8fd0afa2e52538c15b22f926d65498de1158e14e456d89b515ea15f41f581a114e200e45578ded138e0d041c1964110b223f45cad3ad0e2e2e526f0c3e914f71c34a374a078d4e48841d98a068b5300e46f58a7a824f049c32a85a884a7094c104479b8ae6162c3cd85ae8b530fac1f481270b4b132423541278072049c0e48a7a824f00e42d481270b4a1d846eb41278b5a007c00c8025024e24e406880bf1bc1049e09380428b530fac1f685890966036c2d48039003e00941c181c70382262408486b5156616148cd4dd78a962aba6eac7150eb5226e16291c89037161c29745a78a962a4a0f6c54b12ad00e601c881b086a169c0f683e921ed07b601c881b0876169c1f490fb0d9207b240dc5a707d60fa487a45a7807210bc2208dd703da00e4223842f07d61b2488141ed903610ac00f80191baa21cc01c85a71d0e08cc01c881b07d60fa4744914f088e06540cb916b209e404c12982511cfa433c17481ed062a226a744c23307d60fa4217843b22ba06540cb8251208e403475d90ce9d0f0fac1f491308b4f00e429e85110b4e0c2c4358e058a962ba26eac3eb07d214a201cc3e91baa00e47024e498ae625262c385ae8073392440d894904a2375411990e7216200e440891a3257e065481c403987d2392440d894921f2094c8388e87222e08cc1b8803904ee3e2c092964a929337544a4843122293a1e36286c722ee0fa46ea843122b539261f5910107d2392488a843121f139261f48e050856007c40d83e928ee1b147c590f9091e445a702d107085a43e2439c129014d206e40d83e907d621cc70281689c8743e421991009c3359b45284e058d92448a439c81b1c321b244398e049c330fa41f5912290e70fac1f488731c1b10bc21d8f3a90d71c14701481b903621aa702c3eb07d23f12701c3e907de5cc2185c30b15a614ec5604b9587d60fbc83249b58b263812439cf35088e3d0a2d2c3ed07de1692435c3eb07d221ac79c8f41085a3d1a435c3eb07d221ac1f583e922a210cc8af47298afe0eb47db45a98b1251822a5c1ad0a96169e2d383eb07d221cc2d48729097a16b470c842f1d89) (ReplayFast.packedGroup 6 0x368414e8810927300f41bb856b06ca15842ac83730ace114c2258e2d1dca3a742ff92ef0d8e4b741818e011dbe0a746ec881185d209f460546b19d0a114c6d74509a84a36a21f7c03d06e60d9437383050c62096c2f5836d07de369c6dc82eb087614246d988ed0662369418a8c2c87df00f41b983650dce0c142f58453087e38b475c80330d624c9c1f7881111da468c7d88e1a925b24b409f824d0c6200f4435825b0ec617ac62e876118b639dc3da93b7189124b673b824d0bd618c401e886b04b61d8462d837306ca0c0c61886530dce0db43a48333187e1d8c62e83af0f6a312419e965290d70654496803d049a18c412b85eb1cee0d941b687610ec60dcc19887b3127230fc62d8c5d10d6316462487170e92085c1c28305120e30c43e896ee927339dc126892d0f660db41b98331007a18c412b85eb06ca065c1818e4f1cbe38dc6fb8e112bee14f440ec60f103924b63da8e7690d71d8c62e836d06e60cc461f85610ace14c47108c568d633a141758ee48c933b041758e7e87df0dcc1b683331d0a391c1f78ee68a13370c01e8da71b5e0db41b98da906660fbe11a944a849b398c2848e770d621d3c2ac8567049a17d42838e5f1cda19246d68e5309da1124692424d8eca1d9c1f7874d0d620db41b9824d03b20ccc3da81d91c9e58949f3424d80321d943b383ef0e9a1ac43a785610ace51d42ec852d0c461924126962518690fbe00c979707dd1ac601e836506e61d3c1824649807a393c71282eb1cd914267318e77032a065c284804102463d8c3a686490e9e194a324c5670ac214c401e837306ca0c0c7278e5f06da0dcc1988e111ce60c6428d8d148a1300f41b98365060639dc1bb85590ace0a5436186490972142435885f30ca6321c64483f31d3a3a942788dfc8ca700f432946b18ace15642848761007a0dcc1b283030eca1c5436486b10ca7194c7138e2f05da37ba358cc8713a651d46dd46539d160bac1778dfa8c9300f47128dcf04fa399a2d4cd8b1a5a5b746c0454b97e62f2c282d6dd17dd127e31182511bcd0fbe324865287db00f471882e91c110fae02f843d1f650fa692583d085bb5c2442d428d94b211442298ece850701c42df822c83870e9cbcc419fa41a465ca54407580320efc13482d1235a54a40cf86b90d6200ac03a9694835b0dbc1b08302824f078414140f781ee049c7d384891f3d049e246848f22a103de8b78fab0916456201cc4cd08e900a6b368bac8033285c09381ad00323b4c01488ad00722a7c2d04039805222b401c8127035a0064769854b0b3e1684557886b05ba0a32014c0390b5200a41d48127035a006476983eb232a23f410b871701ee45f40ad8533070637ac552851b246903de47e80f70b52049c0d68a93005103de09381ad0032152c4ce886b131e16a40148ed31bc2264c457921f0ff625f48bf966d027e2ba44bb4029838600644d1812701ee0fa424f8127035a16a401483eb07da1634b0b8ac109750fa62d4801913460e9c09381ad1da60fba07bc5a90706070c05180191346049c0d685a907d60fa423684bd27a5006607b89630b52152c00c892d142e0fa457a85cb14f624e45258343138d006600c854b12c6265c56d4019925a285c01c85a90a96255c2bd801912c62abc4da8ded1496271c1a181ed0a0a218425e977e92c724b40cd87610aea586a4abc86b15e90fbe2d4838300520fac1f483ef2a9648b409f84bd2fbd24e64358ded183924b62d481bd038206b450b899712ae127c1d48de1116e1f44b7345d5a13622dc3e885d187525b9a24fc1ad15c22b3429c81ad093e47547bb449f8b520e0c24f81a48b5300642d445cba13648a40f645c5a3aa426a16ec02907d60fb425e961483db0e0c5324025877a3b4200fcfd305ba448200cc0190ba2172c2e285d5038a1ed40df892d03da287cb9f95a114d5006600f83950052171400c8025150a1a1c3d88939038a258a49cc395038a574c49c49638cae08249374939a12e0f7a499c4d3126524b600f891f872a473248dc57d158d24463ce92268fc71eb472e44f3ab8e08dc12290de803f07140df892d097a049c0d6801f123624442bf8eda803f007c09381ad125a12f449c81bf0fc625a405e940b0ffe132c3f494151311007e0df892d097a049c0d6801f142e13ca00fc92d097a049c0d6857f0b4222bc3fd88ad232a24e40e294a9123e0ee48ca947101b600a42e5801f23e60af41b7935b045d1f8e4b187e30afe505a3f1d40b134d13ce4fc89a30afe5062166c7e309e608d416649e18f6a274632a8758923f247ca0589d092af15f42bd8ae09273007c2e589e112ae0edc8f481c5024e0eeca9b85cb0ba217542e2973f035a00a41f583ed097615e401c893894630e5caab4957838a24b425e8127035a06fc51883df072e255a518c92d097a049c0d687b112af29ac2bf8956940f1d7c1da8d7a92af152ca0b895693c3278449686c9077224b425e8127035a00a48e68361072e06fc9e58a6b1daa15fc8f991f093c3171400c87b5239a0e5c1c9820b04be029460e495d81f20af2499c6550da524b609381ad0a0a24b40e28a06925b24b488589330a0a1b0c01c8019004a035c74b8fa8925b141433680290da21ec401c892c926700a42e885c50da61b3c3d8868a925b278433c8aae91e71f243b748a786ee3b822d3d62d20dd)))) (q (q (ReplayFast.packedGroup 6 0x2a4e19e83248abf19f454987930aa6157c8ed83610cd52a4e1ae836923b6155c33547418e82255a540c33d2e4529ae04e81f304a9249e389922e84b30afc12c82b883fb05a40fe89271c1a3cd252fcf09048e41a210ec03d0ece1d9412b96cd043a0a3252cc2bf2c0e182a528c257059a2692525c73b2e91287e53d91ff29ad285e3ae883893f3130c9e949c7874e19e44c949b5ab9a12d40ad868d25251ad635a9272934f23a43c8473d8e821cf414649a3a31a07b24cec57f2601265e05e93d693270e14a6847c98afa1f249d5498f88324c6a4c4c7330dee1aa44ab44f98a7213642ce931509f125f61c195ad03d925de09f939292d3196c9094963a32a45f24abc58f0f1924e626492f48d5f1fec8ce9089235e1db2185c14906151aa635786a905190a2e145828f06f524d618c8315216d0c5e81d83172059026604f80990055156e3bd85530ab61e448e085d8925b4a749484019815a012400c48f58e26467a479c39b0e0e5932474c62523b6198c1f648c58e6a4772313c6630c4e0a32044c059005e02221ecc11507b2069245ac21515420d7c1ae92230f1e1a7428448a791de23e48ca87cf036221d68448e83258d21ce3d9886d8cae1b4a1b9c3730ec20d9401e83030e2920162bf88050b3904d62c9847b0d5212da00cc0190269054600c815084db0064136486b80323c52432c0192ea5204600c95b2830700640c147c78032495a3cac0192e1d1df600c87948e7f0064ace428580320a1239cc0191e051ac600c95fa8d3700649c1465380324e6a324c0191c2518f600c933c8c7700647e841058032041230ec01929e1182e00c94de8bfb00647f645ef8032538a06cc01901b117ae00c95888bc7006439f45d9803237d212cc01904b115ae00c8dca8acf00649d8456180321a6a2acc01927f9151600c8738830b00640c2415580320552284c019284512ee00c9420882700649d2440f8032499a1f7c01924610fb600c877c851b00642ec402b803200aa129c58f0e661e32126c04728a101ee022825280e315f4479406d89b223d201fc047080900ce01982331cbe00fc036828d049a18c403d8757213a08cc2b5856107da408c259931900e20fba1f6c2330ad6158425d84b100ee584407c9091263101ee00c823303b218c401e87670ad61d941b285610ec20dcc2ff92ef1f1a49742ec83030c0e1c5427483ed00f612c498c83ef808e21ca1f6c03d0ad615842ac856707da090c714908d1c150fb62fe8e7e81033fa419a8228806700fc14681d901023e342ff824d0c621d5c126803f051a07640408f8d0bfe00f41b98365060a17ec8c18e5f00da15843b087630ace23b40198d2b1a5a1cec8ef91b126922f2c64392a1053f23bc455403391da460c0ec8f8d0bfe0a7c31e88c9253600cc70f82eb1c2900ce329803307da0bac0cb8dc087db194c0cb8dae806700cc96b429f8ca600f41b98365060a144431887611c5e0a7c2a28371913a513a14fc4e92c7a1872040c0191cbe00fc036828d03b20934318803d0ece15ac3b285610ab2159c14f8e290c1a0dc404082df07da18b42ec88b50bb6194c94088c3248a21d43058e0b0326369a1f6c5670ad600f42b085591c520dc43b287610eae17fc38a84e91eae1512040c28d1cbe0a7c2b3856b007a15842ac8e2906e2093401f806d0c620d941b983ed0e2e14b469380810ead0fb600c828d1cbe0a7c2b3856b007a15842ac8e2906e2093403681d90ece1d94718862d0bb2176c2074371807a144428b85191c6236d4705429f80320934146803f00da076401e87670eca0d942b0876306e6159c2f1829f0bfe4bbc2ec83030c0e18b431d852d118a204c1b88c311a5a349c0f782210076344c38f8e0886e3006412685e3051a01b43b2876703b200fc14f85ff0bb24bbc3168e5f06e20fb428b840e87db39fc1748dfe86e30fb4746429f80320934146803f03b218c43b38765053e17ec2ec862d0ead0a7e12685e31cbe01b414f86490ca6183494088c31192491494d887506e2064470a437185d624d470f81931b810a7e01e837306ca0c14126806d0c621d5c38b829f114e321a14fc76300da34b473b87b30f6a34a468c857d075254ec9d6403f9cbe01b41268e7707de141c2f1803f1cf63a4c121860d2502231446188c91026491494d923d10ea24d46fe8e17032636c201fc5e3007e39fc306829f048a36bc31a860d118a230c8ec924510ca21d46fd81931c290a7e30685e311d24a0414f8daf118637ec0c99245082500fe121886d0a1200fc4748e56807f178c3b285610ec2159c6d98dc10bde4a0416f88c523b2204c01f837109d21c542fc87491b7a14b46e186790a2e3612284c2430f8e065c6fb4507807a38921f7c03d1c4a393c00c828d230618bc03681d9049a18c401e87670ac20db43b087630ace090c1f7825f23ae4b8c62d8c5d28561cec5cc87572542511cad988ef18624eac62a43ef849a090c036828d07de394c3e391831cee141c0cb8e068a0f1d242b385610ad90fbe01e83650ab20dcc2b386e705d621b418285071a4a13c40cb8dfc80db09341468e5f0876395c2268e5b007a0ddc8c1862f0c620db403691ef06260db41b9945c851b09343188e77007a0ddc1b283730bd621ac12d892d051a142435883ef1272369c6dc8dc1088e36c42ff92ef0d8e4b741818da31b7a) (q (ReplayFast.packedGroup 6 0x29ce53983411b492b760ed81d7236928364e48daf1385267e1c194fe87bb0e641ee4109933e2bac00e80230382071c08487a1186127d626c830a92ef1b9c42d89770611267e4fa838303b207745068add038e25646dd81c11816267c2c18e0f0ff24654a4981af2e5a28826ddc5cd0bae1d1c539834113921ecc9ff4a0d941a25140eb8dafaf961b9c9e38308941b25141c181d903ba2b5c5788581075207044cc8daf141a36ec1ae8399066227bc0ad81af100e1feca0581c712a536ee4a2838303ba075c181813f0346286e8c387f8941b2bc456b960514d927d64a281dd03ae07046058a0d1b422b744cf85831b76286c0ad81af1b1e201c09f81c70ff60c0c4ac8399281627d26ddc1d7128a28346d08add0382267c2c18c0b03ba29cc0e381651b4a363c1cc960c9437075c4a28da103b20774b00887106ba2884181813f21121fe40e3919529262562506c1c1181625141c18ad715e226642c0953102b628340b28a6c941b075c0ec81dd2c0221c41ae8a1b060604fc0d181c70ff228344a94daf8b0207640ee81d70e2e1c7c53683370666056c1ae81af0606201c09f95129b430ea41c18da09b4b29cc4fa959312b136869cf937d12f909e642c885b0e4e1fec13c806295d7162c9f74ac9870a596a533c57f2a61294629c923494271f44a9549299cc224a2508c1d903ba0f0c1994965833625924fec38313d11d16a38963927a906361e081d903ba06343a249e98afe0f4c253885910c202dc8ca88570362168406d84bd0255274e15490ae81eb07640ed83c501e9273e2be878692cb1d8c1e491c0923b0f1c0ec81db284d1aae35581ec853f0bbc7fd427d84fa0a7c1ae81dd03ae0c1418181910e0e1b9c48e81d9062e1d2cb6682cd2a42270a4a6c193062f253449a8317206d24d618f89352151253687889352075247614f827d076e0d740ee81d7123a26b418181972f2d24761ae81d907b707740eb8305059a1d3c1ddc1d903ae41f49ed90f2853f09f41dc83b7077a0eec1d089d3053e27bc5788a47133229b450d82630ebe0e1c1628825100e52a40e28952853f253413e83b9076e0ef41d0875d053e0f6c52689f514e628841c58263058a2094403899d038a25621edc3db04fa0ee400b802312ca273c0e2891d019e59424b2c29f07b609f41dc83bb03b225949ea8979038a5bc24bcc68d003d259614f8905101a52a46d28905101a52a43ae827d076e25940e2892892cb241440694a9120209f41d082c52e12368214fc75d04fa0ee41db83bb074225944b9897912da0e3c16282630e4e0a7a1edc3db04f925364e9894504fa0ee41db83bd074227a45758a67142629045728263058a0e2c3af87270ff2502c0e2894c93a7251413e83b9076e0ef41d08b0f13a627a45758a67142629046d78abc93a7005c011827d01ae009c587815907720edc1de83bb0742274c4fe8a4d14e628845648387058a098c9b380c902921fe46e3872693fb009c00b81590afa28444b989fd23a23692508c3870ebe36ec5088a5114b536ee0a480c91eb136be16283870ebe098c3938da38ff259b24e9c27d07720ef41dd89f513a625944e789e52cda1fe48ca94a91b43071448b4a51858a098cb55427d84fa0d94af643dd83ba075ca92830484fb076c0ee827d072e368213ecdaf04fa0f7432b86551b450f760ec81d714a109f66d7827d07b9368e00b801d1d750f760ed801d03ba0dec6dd804284fb0f746d78da31b763e540eb827d20f936ee00b80230246033a6d7cda31b7636f4bcb81d903ae36bcaf989a49b5f0e4c4a29797002e008c6e08daf046e07140674daf83b2075c13e8dae9b5336a4784423783b2075c7be8eff046e3daa6e0c1d903b626fc0e2891328161fe48ca81bf12be15fc9809427135136f60ed81dd1b4136ee0ed81dd07ba36861bd81c51b4136e60eb97e49b6b41e485a82371e5503d607a82b89b671d341994db1867e422a6d7cf091b5b41a46d4c23b20b1369e8348f1b046e42a26d2c1c51245368e00091c12f620f7488f4da1802e007401180cf008535ee0ed81dd072a5edcb74837a9a5b0eec1cb91c09a4f0e5400b81db03ae008c96a4aab87e62aaa692c0a31e3525164a28027002e056468ac5711a271ecc56d4c5d867a0f5a61fd39310b525160e48c3f038e2b844a28a8f12a607044cc83a72905315e07283d898ab0cf4500d6f32cd5251661f81c715c2171c00b85d700461ecc4a2892f0b1238d40688571017e1c5453e86ef02923d7a4a2c7b30eba30fc0e381d7140207044868d1312b2162c46293eb12522474162833d282247240ad8165127a2abc4a24a018f6630fc0eb8d1314020e9c62a4a018f6631742c588c527d6315c1d183a51401344e1c5952b10b61fec8ce93972ce531760e0899e98af1ecc1c588c51fc21fec42d83cf067a07044bc4c559fc21ecc61f838b15c2171c2eb87fb10b654ac1e783430b12133c2d785710e2a1d6c32b93e7118a272261fc1c715c2248c52381c9038228b41c18c3f1fc131263368992987f55a44b94c318d463a7a60ed2531499302e1d383a9133d0cee0ec81dd0782063439d833a95eb195cb664ae9867e0d0c5294ae18f5615cc56dc4cf25e92b360c0850e9583160c0ec81dd28fe06bca4a8a2495671c148cf4aaf8b1e5be2552c35d06612a7e05e89a495331cc439585091541) (ReplayFast.packedGroup 6 0x54fc000932b0d9a133c09cc4d12fe1000632b81390d4e1cb4b66800109321b1c3ad84cf0e6e54fc12c449989b64cb4a16869a84b31a9c3a485f90da617bc12c84d1043b0ee40e540018cae5b3409c873b0e6e1cb438b953f0d4e4fd42c680db01f219fcb71875b15ae1b4c33685090ace1b9c10e84bd0996133c24e8499000214049c2815b032a1ab26bdc3b5075a356a356d1230d5a35ec90a91931b1135ee5d581e517e51ab65ac8b750e522c0a33fc7b30f6a03e4aba41398cae1a9c2c692ad15ea17a46bd87670d5a19fc23d82710cda00043ac875724261ed43639401073e12dc10d82b302720dea6bdcaf509b6163429684230cae20443ab4223a3ae088a696c6d30cc61b5262ac7ab1f7d040608080fb0056060cb4f4c1d8cae2bc612e804504ad2ba6195832906f52b9609780610f6d03be03080ab01dd17de16b93e080f701ec95185f703ae4cec310923b04d929c603f8a70902b04bc40a4add8e5e0b6419a45e98aea1c143d48aa10d0619f43bd875106be19042f4828c95af192cb374ac38eaa01943ad45f18be617c43bb4ac1825e0c640b646b9833a104c35c4abd875215f4b754ab590b254aa559c73b2cf52aaeaaa95bc953f1c3499f8a1e95331e7caa087350d2e1a744088754916b1e5c54c8705116929361bf8a4c8faf019c3eb473f877e1cfa1b9c76506e50a2e01e828a91eb15d447a46458c5a191254dc367281d18de3048636916700f44594a71807a4282508c735142125262b8894894db15c449c455f8f32157a533c5751565093e1cd824e8bdf0da42f748c58f42231203dc5f700f50b8e1c682e294b71d84acb461990c218621a9c353295d293619e9702948f0e24b3847d7847a1f5a39fd6070e7d1a6e2c6869a9477481483f426d8ca609b251bc3672fb50d362f8970685c30d341704a25871e4f0a31dc3c30c7517be1bb85ee81b31e7c06c473d8b1e1cf43c8479d872e0ef43ce49a785b21b92488c4db131d1e763ce89a7122128863cb821494035a0c42c49f3877a1e8c16049e593e6167a496c39d125926de3b096fe93570e0c62a4999858a5a624c5cd7b04f925ce38b8a92925b1a1cbdb490b87060e9c2bf8e0507aa043c8cc490987065b6a19dc39d1d7d0a7605f833a8087010c1ce810b03b6075c3438fc70539010e08580170046033c02142b98afa506211bcae9145a0d04512404395ea010c0cb8237057202fc453c1d903ae3dac7be82351f090ae60eb89a5135603047b58f5905d23e1211bc1dd03ae4bca021caf504fa00740218ae102161d840ec81db03ae229c05f81cb1eb23dac11b89bf135e269426188e301b624241ae839b057226ac4d482e92d5924268e089650742242a453c8a71211242e4df89af134a27241c092de92132bd40ec8191121226b44d280c11ec9242605f8236914f09f4570810b03b20774ab547cd883224b2375ca9f1f29197e1d483a5144112069dd894487af066c3b08d2c8677267407287cc84cf14e414441cd8dda1bac2de418d872205161a083d2804f009c27481091482291c1eb818d115a22bc8ca87fb233a45fcade813f0dce0cec51d857b121207340a28973074e06c48be806102be21d20c6c3d709d2099c0c686e70cbe56f2133c1d9027e45fc0a287f9159a25cc8ca88fd14760e9c8be8ac11eee146c1e18c1c831b0f5c3ae8383031a06943fc8803232a23ec19d946d147615ec7bb85a1028a25cc8be84810a2a21420c6c3d7070606343fc8803232a23ec133833b8676136c8cf873b12e6154c5388530831b0f5c27483830cbe0634a36465f921207640e688ef232a0514566897314760e9c2bf81b122fa01840af88a687af0e0c51283a3299e0f544c9954b0dce216c430813f0ff6467442b92c7031b0634133c26714750f2629e8f7684cf15ecae785a0831b5a9c2a9818d12e61234bbe418d8b8e05ec0cc850d049a4e12013c5c70bae1c541c181d91332009c5618a472cda1fec42d88af27322b5c0c683d3067a2b345364027804e28dc1c1821112e6051451283a32a9608444b98145144a0e8c1c18267273e0f4c27893610b9615ec5268a3b05470f24399817b247258cca504267842225cc0a28a2507460e0c0ec83d510c2215ca67939909e228ec0bd903884230e0c1d380b98afe4d841ea4027804e005c0ac80b8828b07640ee8e6081735b740ec81dd017226dc0a29397067a201c4578a5b159a398455a898b1eee14f48be94f915350516b6e838303b207741338145287659044c58e6114b50516b6e875d070607640ee81d710b2216c3fd919d22fe4b1cade946d028a050417382a3037a398449e8a5b281628044f240b98686099c05c94b722fd02e61a196dd12161d741c181d9039a07740eb814502822aac84382e707ae216442d87fb233a4b1ca3682a3037a398449e8a5b281602e41d187270cbe0842151d195121607344c583a70afe299c0d8872700ce0a8c055827b2ce92aae1a182ef235256f2133c1d903ae416cb3090c28423083c1088266933304245728a412dba2af24bbc383074659044bb939e831b0e9c1d483a313322bc40c68a6c94e74f742d74a0d83ae0e0c1ea8977299d04260e381d90212251456681d729ae1ecc7e38add27ee171c00b920b03b200740eb8af5141a0b345398655014e58a46d08aab158536860ec81d71e1a3682506c1d71419))) (q (ReplayFast.packedGroup 6 0xb447da815525f11ae60588b8887d30ea43af826307020fa2358d1471ea208ec86f46a984d20d7c16b8297237e012c00e444b88964574219916a8897112c21f914e8d3736546cf96dd1a69197e48d8653a3aa5ada324c26903ae55bca2d463d83e2578231dc3e507ce20e203cc07911fd189ebff96008c3b08d48574091846a024230bc57d0afe2fea1aac35504f64612305c6870da117ae797823b217104061c28f90802f005c08045e9802e17a22f1c0171169176600b86b88baf005c3ce45d3802e1cf22e6c0171531006600b80188133005c04c45c7802e189a2b3c0170d51158600b88e88ab3005c4c44075802e01d20a8c01702a109b600b826c8a8b005c3704509802e21aa280c01710c912ee00b88108307005c0c14413802e1f1a1f7c0170f290fb600b877c850b005c14243dd802e1ce21edc0170d610eee00b869a86cb005c329431f802e1922181c0170c790a7e00b863a820b005c082428d802e187213ec0170c15036600b80d884e3005c2f54237802e178a0eec01714b5076e00b85d883b3005c2b341d7802e15820c2c0170ab1055600b85448213005c0c240f5802e0552068c0170a11033e00b84ba8087005c209402b802e0fba013c01707d9008e00b828c803b00ac00bc0d1004e005c021837d06ba0eec0ec831f03ae0b340ed86bd05761d3c3cf865f2a9a0c2200bc017004e0d741dd81d9063e075c16685c703b6077413890a901461b2435e90e505761d348738333003a110421a90e1049a438a00ec31f1416083c52b40178776076418f81d7059a08cc00b801d00461d3c021827120d242a487790632056029c37590e10856439c03584ed17b6219c92286170e9a43c2021c02706ba03441e681d9063e075c16683bb03ba36cc11b402381ea010c01380d1079a0c7c0ec801703ba075c01183990212033c45381cb017a39844f789d7068225da07ac0d1079a07640ee80f512a609f40848a0d03960e8c494427d81ea254c1dd80d103b20c7c0eb82cd0466005c00e89230e9e0d0c138906921de418c81580a70bda1bbc37590e10856439c3a687c121e103d601383bb01a20c7c00b81d700461dcc1cd839d1246033c48b83432be9009e1dd80d103b20c7c0eb82cd004e0d943a780f50086248c1a183dd20d243bc0cb829e81eb076418f81d7059a0eec3a78365004e0344119801d01ea1404491895306860f74754902b032e143449e40f583b20c7c0eb82cd07761d3c0688a9b06ca009c1198017003a1b2432a80a70b4e0f7452084c51465009e06883cd03ae077408580f50706009caa68302804f075c0ed81d9063e0b341dd86c3052e1b2406885d30b9a171c2eb8a9b0caa009c1a190e520d207844ef84bf29a9009e1dd87a9004e034606881c507b609f406881d9063e075c16683bb03b628b44a2874f150e0f740518a770d861b2414b89db03c212fc83743dd863e07640eb82711b6a0bac6d443db84fa0d960ec83db063d09f61ae8365131609f40ec831f03ae0b341dd85c7002e07743a6874f29ae0ccc1848a7d14a60f746dc8db509da58a432a840887bb07644a6427d86ba0d944c581d9063e075c16683bb03b607743a68333046e294c35e82bb2152083c50240d1802e008c13e892f01a2368213ec27d1a4e09f40218a8f07ba010c13e891303ae076c48e829706ba076418f81d7059a0eec1198017003a07743a686550666029c40a491d937a2a3a489c3bb03b20c7c0eb82cd0d860a6213ec31f002e008c13e89db019e24bc05e88a681eb03d41d283a7123a25944b64815846e09c21ddc3bb063d1bae18f81d903ae41b4856823521c5145e28b9104890313c401d8814863f2bd418f43d786fe3e4207ac3d70752302c32f80f512b10f5e4978a95076a0ecc4bf80f514090c7e18f81bd07ae26bc240831f138607640ee86eb1b5e0e8c73089ac8dd7244c49689c9002e008c067879f0dd524b624083d7135e270c1d489a489030c7c02181bd12250f5e0eb827d072a076c14b866d063e0f5c4e189b91b410c7e6dd831f135e24b413e431f92be0c7c4e485851b760e0c1d381d907aa21648ca88fd28e21d143c380db13521ea44bc431f9b760e0c4af83a703b20f5442c919509021e5c50889bf217226b48be831f28fe449439989ba9b77257c6dd89af074e270c4d2cdaf0e8626926ddc9c303b6075c13e8da1072a02dc14b866d1c8136be1c281d71b4b0f54b79885a9b43076c0eb92ed04f92a6e24081088ac70dac2b18792921b0d0c93148f781924f1496548eb825e00dc07746ad871e22ac33c88f689e713ccae39067047e429a33fc3912c6918e66df85a086ef23f48ca858506ee06ba2fec15b11d514061d483a712b225944864401a32a23f4b228377a73a494a1bad79510b509c60ec81d71b4d096626d92ad212a14ba111d08f009f013c286408d8a061004a33400180021a9c24c858d04b2088c07c808c8447136c15e827123ae088c9c242718e760efc95682bf15360d841ba837704e1126626d858d06db108c31c408d9a2a0004a9f86a70b1a023439d8499039608763da8e80811b096468a80012a7e1a9c26d858d255a14b4b3d8223011a08741b694bf06de0d84138c2712d1217f4408864b0ead0db61b68377297d126626d91d70c7252e212cd53f0d4e0764b0382bd077203e40eb94d7128a072a000c6a70cae) (q (ReplayFast.packedGroup 6 0x5d5c52187070ea9148e22a836b15a2159c4ca858307ce0f8c38b87350a4629a22b3c45510ca576c5734563ab1a28521dec0d10da10a7e22a886515ce15d414f83bc87bb0e0ca9943bd8f325cdcaa1429f88aa219457385930bae2a24387871314861bf42b3859308aa0dac568886515ce1e64aed878d053e265438b87ca86d711544328ae70f321ccc2c784550f22255c1b3835d077a0f1c5448a1506d611544328ae70ef61554372877908aa2194573866d11ee27ac344856686d711541b58abf0e66163c3c883bd151248cc534895710ca2b9c3738a8107ba290a1b5c4550e66163c3c8836b06ba255c4328ae70ec6136c2ba877b23b615bc38786fd0b8e4b920eec7630f26158c1ae81dd0ade19948ed49538d2e157a432c86508aa254c50a94cd0e8627aa4a9c4551e222a241d289532b0e253a4a9c1bd10cb11544ca88650b064fdc568486588aa3c444328a88929b06fc4ca49478fee05b24a2d5d114d11f2e5498a688a470594a3f87cb0a4524f625f85a09273263429f89869263036c25e892fa8264d523c5c4190f0e1e1434687170f1524b6212931a925748344b749298d4652ca492d25109f5248e56f853915951f361f383e526e20ed43e64919928e14e449f48e9932214e44c648a7950614e453f4895898624c227bc3e107ce13da447c3e707ca15fc80c8351250922161f383e50afe4062429c7ad0f2e2a5a3e0c69d04a51e6e1f383e50b3e1e6c456835110a11e6e1f383e513ca0d5c80c45d78aea175a29ac46722c914760398d910a6911560e381c908aa14743e08a971262221454884cf0f3514760e484550a3a29e426088528f8307243af84550a3a29e40e381c112622604260858507c20f9c1f280bf0f8122161f083e51c7d21f67bc9088907306fc4d047cd8f421df628d925288ab11549fb84550a3a162e3d2858b0d464a342678e910b5e5dec31593f288ab133c3be84550ae21ebc97a477d838214740e387cd10fa1d741f383e5107216143be487d90fa2ac23e6c7cd155921f6447895a8f9b223c4aa44558382147445384550f9a2a740e3888f127d1f360e3875f0a3a0f9c1f283831072161442887f911de45fcabf84f10f9a1db44aa48399246261a22ac8a7110a26342c2851d153a1d7c1f083e707c60f941c1888f10a220e449f87f910fa23bc40384d52b4a4b2ca3880b713ce036c9c68ac50256020cae78454910b229c1f3875f07ca23a42c288510ff21eccabf81c707ce0f843af83e510a2221427a86e70ff21474b3692cb124a225448c48e98a3a261c44788e89247223c48748a78a3a2ac4453888f8982223a48ec92513fe03944ba4917880a100c0088d9091d3071c48748a7838e256a44aca3b22b51f1e39d897a8a3b071c44a851d03821f1c4cd4895914e22546f888a70a3a23a444a851d038255fc57587fb2b7e25ba489c66d0d9523a60e089a0918b0b44a4343ff88324c6ca6095cd09c2138c35e951b06ca0ffc14648b58aaa4c6a453c51d0382243a44ac1c90a3a07044c0488f87c20f946f9957e90a7071c49848118e2e17a23e6c3e707ca071c42887f9271a4b2c48c451d8a3a1f1e2b987af12711f0642984908f430f9c1f28551101e06ba3c5d2e52c2d1ce61c2943a8d4359140d783a7152d147628e86a10f16219439c479da72a146cb22919515691e2e39c85850f16071cb82895a8f17071c39c83a70f4a1e2c5369587127d1e2e1c294cf07aa13c461f47398e721d741f383e5038e0724498879d152e1e2c3e385831506132420c89390d465dea3c5c1c90f161e763ae83e707ca161442887f911de422427893328e731e7439c8a6d03921e2e3d28a968e73161440846a1838e07244aa9705152116ae26d83e107c6106475c93851d6a452c350856e8a3b147439c851d038e5c144aa410f87ce0f942a8880f100606c408781a48a3b14741f083e30b5615c42c487c1111e106475c93851d6a452c43786a182fe05d41fe847d003916ae28e85ab0d42072454146a1883213241f1916903921e8444a8a968b5713241f083e30b565b744478419229645a444a87cd01b6229c35094c120921e2c0d0902514ea44cc18a90ca914f0e9c1c8815b2f3d1f3620c87cd2b9a12d49a181910f161d241848a4e912b0f9c1f28585136a285c06d880728e1223e1d381c72b0e251a2d5cab708320f8c44785ab22d1223e49c81c7127e223c2c287a51595223e3ae83e707ca1544401957e90d704fc433c0a3033121961d383850eba20561f383e5291215423e0c7c110231d741f383e5038e072449887c78aa2200c7f047c183520f841f185790b0a132453681c703922a0c54b84db08324a449c2914b0f1605fc0ba83fd096a0414059479d839229fa3cac41922d11df650985508ee710644da451d8b06071c28e87fb07c20f9c1f183e510721d741a88eb71d3625540d2845708b63b340898db68a3b07240e3858307ce0f8c403885b111e51fc28f851d02b61c5c3b98a6f125629549808a0325fa54ac53a4773900e23140e481c707ce0f943b98af312aa2a443af94712602154450e880309924a7c9f895a514922714087834322791dce0e383e707ca1d742a8884f100623e4a74865b0ee6471c0cc4773813e0f841f1846720c6452a39ec3e707c6059428f8895101e51fa39cc1c915211bae2c893848c9f07d4327825e8dc3) (ReplayFast.packedGroup 6 0x14ac3a684728b6b11540d4809106a213dc1e6851d0396028c2da95fd034516d614f857f000a02441a884f70a3a0c7c2d084bd0ff246540d880db2c75003604884f7000a144414f857f07ce0f942da87f90ff64654428885b035e0f4c0068e708b6b068c09f8455035202441a884f7079a072c28e80a329ee16d228ec51d0ba21e5c55845b5812213dc14f917d232a2164bd5451d8ba20a7c29f8797159500362e885bb001a00242dc8319128e1c8227bc5d110a50d4614f857f0b3e22bc3fd81a3027e0a240ad8091035211543d881cb0f2e0d4218fc8af0ff622b48ca831e86a30a7c2cf88af110e17441f083e7152e2b2c3cd849309ea293c373839b274629d41a089cb01420662048c29f01223bac442409181220f8c882431f83520a7c22a83cd22fa45fc0e5815b10d5024614f857f01220f941f385510fa2001418f97ad10f90c7e0e2831e821f17fc2014091800a0f8c76385d1053e043c1f18ec707c23ab428885d10b7600242dc82c10e6648cc1e38efd23be1c84725934311ce38cc41080911d1d0c7e00281a908aa072c4f985d1053e043e565853f08322ac2002c29f07c60d4418f855d0f2e043c7638005114e071448c973d09863b5a002c351053e0c7c08784f7035211541e681cb27a615743cb83e11d5a0f8c763851d1b8a042c0048005089e022c94d88c907c63b1c1f08ead0b7216d431a8ef308b2481a28ec0a30a39043e27b829f0afe0f9c1f285510fa25eac14f857f0c7622bc2d084f706a20c7c2ae87970ed2229c0e28919021e0eb440a44f786a20c7c2ae8797071213da2aec5d112460a7a18fc351053e15fc2e883e707ca2c3c18f85510c76203c40188af0b420df454b8adf0d420e0c1d3917f0a7a056c087813f1562219c4ad437d8e0a15d43cb8a212d5e0d741be81a3027e143428585fb0aba1e443c9866303b50c7e1a8829f063e14f40d485d10de22ac4379c7a9161e174454b83570e0a08544549573073a293c4e5890d13ed1bc63828b0f09d21da422a85bb07c2002400285b507c61e5cb578ead1d8e3be42fd81cb0de2042c46f87df011609346e2431f8e0a17441f08adf0f2e2884b578ead06be0d742fd9223063d0d4614f85d1110a21941a884e9053e22142bf859f115a22343b485d10b760f9c2dc85b507c61cf4bad872311c2236c37887051dc50d4614f888506a215fc2cf88af0ff6068c44388ad111a1da42e885bb07ce16e41f1890f0e7a5d6c39188e10fd6236c379966d15962a2c52e46f38b760f84006800507ce16d40a586f309e9243e2e8886595be1e5c77547c7a7aa51c4b2292530d1a253a2e8c9650ba20a7c2be83e707ca50a445785a10ebe40640df88650f8e24e41da810f038a24dc29f893e8f8f17440df890f12ca0f9c1f2829f285224043af857d20321c5c929878511d20ebc3e3490f93c21742432c5d110ca06fc3d6829f07ce0f942be9429100e24041a58389071a1e1438b87550e0e25d44ea9471123e071448e486587ca0f9c14f857d0ebe213c47c890f28da2594a1488af0b4212f480c890110ca2b141a593990a7e2b643c58aac921f25942e8829f0afa0f9c1f294290ebe406442788f9120225b43739333121e2194562834b0a7e1e144ac8aac921f19b42e883cd053e15f41f383e5285222bc2d08945100606fc3f1891b097e123448781a5076a0e244af8a3492db19b42e8896d0f5a39924b6c9650ba20a7c1f383e50ebe15f442788f9128a200ca1488af0f6a37945618a9d155a0e4495749658ba20a7c2be83e707ca50a445785a10ebe213c47c894510062c3c4b281a52b9e21964b6899b076a21924b6c1bf0ba1219614f85d10afa0f9c1f29429115e16843af810f10c925962e88b0f053e0f9c1f2857d285224041a5838907221e1452487170e1a1ed43aa495f8ba20f9c1f2829f285224042be878512b31c5c4f048958f521d543ac86d10dee1f3632080d08ba30a7c1f383e52852216c44a85d1053e15f41f383e5285222bc2d084bd0ebe4064403890113024f543e694712c8a494c3468a83129f036c0ad8717125d22560de829f0afa0f9c1f29429115e168444a829f07ce0f94a14885b0ba1253614f857b0afa2b7a487c981038a243a4a2c29f07ce0f943af857d0aa121f61f283e710a21fe443e88a914ce28bc09f89b290fb29fcb368763145d21960e28954902b0a7cae88a5514de27cc587855b14c62974513853909251f2e16c931e8ec748ec72e870701a21c4e39b87548ab71d84a2c8e5d07361c1c2aa85530d0619f42ad81db06ce1b943c6869d01a113de14f84f7156e28e429e8707267e2a7227bc29f0a7214fc51e96551545124eb3681490ffa222427b430b853e2b2c56f85390616124c4fb430b87ce2544ad886e70616293a249c3e107ca032496587ff0ffa2204444849309ee19b40a48e5d149d175e2f486830cfa159e39b872d0045158e137818287b7136cb8e436b86ca0f6a14fc455053e2bb41b58a890ace16142c0899515a206f4a9f8563129d159e22a836b15120e0c14f8aed07521d7c40a450f93464eb21b5c1c506d509660c0850f034253d412c452387ce0f9443e436b88aa253c1f283e708aa0a7c576875f06d621443fc80b12d6e290a1b5c455053e2bb42c2894c853f11544328ae70f2e2514291845510ca2b9c3cb836b15a2159c4ca829f157e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6fc58341338caa23fa048c1cd01224e341674091826615fc5c181cd01220f8e3d284cf06a34a34351872b1c8a0764136864b0d9504ce5c2835117060e440488aeb167e0ec40998b6929fe02445758b3f07621e940d880db18610f861e396f486a31664167c0910352088e78881ca839b04cc5b483a7286e2cb2099cf11012300140998b6906a22cfc5c38585076a250c1c191a707aa216442d919511fa1fecb2294710f0e069409780e901ce0a9c01b831d012104ce1f08133170a4e345c18687170e161452287b1223e15d44a88b7b039a2d3cb3681490ff640044578dab145216820e6c133170a56c41f04133970e0d4459f8585076a1d7c4a1822316d254ac92a838510b2216c8ca88fd2c8a51c43c2878701d21844153868f063a209409986d9000a4ccca3681cd0bca0b3a111c3e1072a0d4459f8b870b0a0ed41c88223232a23f4a388787054e547418e8b5c84470f843fc88ef04450f861a88b3f165a0f84bc48b6887c30f845c287b104e72cb406a8272863b0ed43af919511fa0c74393418b87260b44927818a84470e54963946d016e19b414d87b51e0d080e101935f04450736002838907aa216c3fd94cf13264b1c844865d01561f140e6435786c240721a8c351169e0e241508b87076a250c1f18b6907aa216442d91950ff65914a3883572b490f8e5c38351169e0f8c5c283e5872e55c21f1c389054216141da894307c62da48d3952b299e216c17687fb2b6e129c1ab953087c75a041f0c74316590d461a88b8686fb1d0c5c24363ab52072a1a8c00505420ed44a195a916d20e0c1ea885910b646543fd964528e20d44ad24357800a0d46475917e86170ed425391bd2b490a7e1ae935a8317201c48092532c8a1c5c0ad883281234cd496c4009907e20bc1d1820f1179001600485d1053e0f9c1f28351129a00142ae90190eba2bcc3d4830a800b00242e8835115be25340488a970706001414f83e707ca062c29e8ab106ae214442c83d5074a0e8c511950114e90d5e00485d10eba1bcc57943518ba200240028091152e54fc0de8a232b1a256a0c5c383053e0f9c1f2818b20310c7e3cb855a823b1fe445688ef0c710026ae28005800a174414f83e707ca2684004811d132223a42bd853d063e2164428875d0de2266a18fc005053e002408e89910a7a261c474809113020e0c2e889a1063e25ecb20833d068225d44b094d70e1a07c4ab989670f2e1d0c4cd431f800a0a7c004811d132214f44c3857b11d202444c085d113420f9c1f28735063e21443fc837d25fa24ac4cd434b83e24ef218fc0050ba226841f083e30eba266c3cb8ec71d5a11643ac411d800a17449fb89a080130014048898107060a7c0048991023a266c18f885b10c21fec8ce88572b4a573c2d1431f800a00244c8811d133602444c085d113424fd44954009800a02444c085d1053e16ec00483e70b720f8c2bd8f770f3622b4457888d0ff6147cbad917f06323dd43fa88e50e4504762e8800513420a7c2c7811d0aea0c7c2d5834a863f0474002809113020a7c2d188af0ff645fc09f8a66823b00142e889a10f3200144c6849312ea0e6c14f831f0b4604741a5c4bf130d0c7e0028091130217444d0849312ea0f841f388af0ff6221c8bf84f5027e1b9c1838367058102467888090823b0f8c3ca4091800a174441c4005853e0474442875d000a02444aa831f06a10246002829f023a22143ae831f15220d5ca2080db0afe167c4569195012250744ce89f10d6a287218fc29f023a223a0c5c35724690476048829f0afe0f9c1f2811d063e1d741c88551109e18ec40188f9115e4ccc912818b1e2229fa18fc11d0122001414f8ac50a724fdc56c411d823a1d7418f834a86a30714548434b800a2b649fb8090863f04743ae8091000a0a7c2bf853d155a0c7c8ca88ad0b4212f4494431f823a1d74002829f0a7a2ab41ab80910afe0f840d7947f02b6146c53783c30e6a2b7475383fb07d904760488005053e15fc1f383e50aa2213c40788f9063e04743739333069651fc53787350e121be41f6434b87ca0f9c14f857f109e23e418f811d0dce4ccc2a8880f0122001456c834b22fa056c557434b800a0f941f3829f0afe213c47c831f023a1b9c99980911e222a4218fc29f0afe0f941f385511006001409f85231366055c524411d853e15fc1f283e70aa2203c04880050a1a0c7c1a5838307120e443d08a911492056c7598a6f28fe2b6426d858f033251a408e852e863f0c7c1f283e7053e15fc42788f90cda51b431d88af0b4212f40488005097e24a4556431f853e15fc1f283e70a1a0bfc31d88af0b4212f442788f90122001418f946d097e2ab42c986a30d9e1164258431f853e15fc1f283e70aa2200c0d2863b115e12342d0418b87ca0f9c14f857f0aa21f44bd54091800a0a7c2bf85d107ce0f94579875d07221544427863b100623e44578638801b09340cc4005800a003426d85750f5202442c7818b285a0c7c3bd86fd06a2255c3a081dc86a315842e3852c863f163c1ae83630f2619a42e9418b8b1e136c2ba87610eee476c387835d06c6174c0c5879281231ea42e8800d1152293c1c48005161e299c54b813f1d790036048831f001a0e0c27b431f81220e9c27b400d8122001414f857f035211541a884f7079a072c28e80a3063e168425e800d0b6a) (ReplayFast.packedGroup 6 0x76438a86410ea1223627085308b4714fc2d146818e5a1a02225c44b1ddd1b9627086e4910b443498d484f83024a7a3e4c17f109d153e29f87c88923153c248487d8d0e46fa43ac41903411dc60ec826d0c961dc2435cd2f0a7e1064695486599de332c67493ab1126246a429c20f2b1d166e25f859a909f05d400e40b3816605fca60483989961e2a407c33d16251cae26583fe8c93192414e8951022e1a1c1cb95b1106a1bdc1ef836928b6195c1b28a848e4306fc08b4649853a1ec408b4237846e37e208bc29d15c2045a31ec39d042904ce3d481330d95045e08b81ca83871ea41ce868712a220d437b8648822f070c04880b11a6235bc14e95db1b360ea408b8d052bae46c465e817924c60cf46a94117aafe1fec42d80b11a62576c6cd87a907521d7c3ff87e90ff220bc05f837f079e0cf41a18d5318ce0f0460781790cae036c56e8117022a0d4c25e84c101061c9c6c1847304c64cfc20d8cbd0e0609b22afc6a32a864a34722855f06ba1cac0ed80d12e71158641a81da892b14fc1f9859d15de12520e1c80f0386024426189cc8387203c14e8091107202fc2b0958b1982070c8c4872118011586048829d0c7a576c2b097c690730a7404888390f5220d44a886f704da391427b8c009073576caeb958d1a11205637b8364901f0a7404884c3101e35cca0f865f28323474ad88ca2901f0a74aed81ca8c7b18f4ac347c581b6303a344c30d001d1a06344868100451e3e93586a5078e195c3cf948b0f1e1cac0ec47a1ad061fe2296c657257a1d6c29687588a3f18b43a343e38cae5b52156c6570eb20ab43ad92bd2d9257821f0c385272e50ea14ec3e1053a0f8c0e48d7087c7024414e87a107c30a741f08cbf012236641f1940b0ff246547888d9d0a3e0ee40df8bff28e2036c35382bf0f730d84af7451f997e502c3fc91951a0e26740df8bfe87c70a746cc83e1197e02446b883e31e2e36721f1c091053a0f8465f83e31bb6147c5ff43e187c2072414e8d71053a0f8404887a1ab0e0e9c0e08bfe87c30a740488d990f421ee41dc8269037e2ffc1f08d9d23e622b448d47c3871206923dcc7a1053a36640488d07037e2ffc4ce9195115a1ee448d8d9c8f733c443d0c29d1b3202446b887a12bae13dc5ff47a1853a0f8c6b84455933a4654456857f158d0f8e14e8d072b1a024214ec29d03920a741f18091017e390433684cf0d4e1ecc36843e3853a0f8c0e0863d0f410f8e1f18d7319d60a7404881c102de2f9a1f1c091053a33ac7f083e30ffe328c41585c6853b11541e6829c8f43561c048445588aa072a2bcc79f267d11563d08455012215e4a8a8721aa021c822bccddb08a915861d4856088ab0a740e580912b0e0ea41d283a31a125a8c66f429d81220a743d085790f7232f4a0587f9232a0ee4af78361037e2ff4af4947108a91ee62bc81bf17fa0f84b408d9a87c31e9c1f045798af21ed404880d52d9515e604884c3072a06fc2bc84b10b4115e62bc95e50f4e4faa3dbc6a10dbd1e86048829d1ade1e843a18ca28f43130caeb8be70afe1e823d2c89311551e863a085a08f371d0448d47958ff6525a31dc29b0c7652a23c9c7e51bc91e4626294188dc30e640cd82d102f20f04607955b0a121b823bbd2c3281516ee1238f18853b024414e81bf0eee16ec68293e3197916ee78885ba8eef02441ca80e30b7634145fe816f1b3516ee26187411236300468480bf01ca16ea3a0d63f115d0a760488d6f19d6130c3a0829d17cd1d066b780911fc21fec457891b2b8a35ca39ec7b32a7119be2c283a7070a264ca6783d50ce619bc42c88fd275a4f5430886d70de11c8e32b87528de31a4c46986f08e430ea41d18d548e231bd446e86a88e1f0ea41d38c00800b001457240ef800a03ba382c00510e91bfe00287c4801f001400746f3800a1eda005c00500151bc600288a08dbf001445246b5800a49922dec0050b791aa600288a28d4300143e14669800a1ee2323c26b030518f61d383a5178118eea6188068c731b4c32094be8ba70e54a8e45d18dde49022e3c263144916ee8c092c68b731e94aa145b59fd6137c08240d38c8e034c93c93048b5716b48ad4561874a34222aec6572425156e162937e8aa3580c9bf452da80218b410d87468a4700141c783b50b42488445688af11fa467492992bb0ede1b5c30885e50ce222e228fc38113f1147625e83518f3e0d4227bc90b038512c68e188ae88ab3c446cd43eda0fa420c79743e783c236c21bec3c502f22b74113833503b21aa2167c66d11ed0ab632b863d0eb1073633c88f68123073404895c5160d07360e68091160e2e1c2be81c1170507360e68b83012207045834273874a48b20e6c1cd0f5209ca0e6c1cd0f3e09ca0e6cb8706fa2cb45c2839101222c1caeb8b3f076607345b483ed1bba559a139c091160e0b3c13983e7170a0e740488b0703361a1c4a882ad167e09a41e2833b237e26dc300804b24da1b7c0eb82be855b0f9c5c28273111615d45bd86870766115425e84bf16e6124c5a7966d0ff223f43c3868d0559124e4a886870e221bfc1b2826d0c861b2a22ac3e7170a09cc445857516f61a1c2d088af0ff659b472e8b4e87cf0f9c5c380911cb22c1a1f6c3a5072248b21f3c391039a2da47c881cd16d212fc5b98ddd12024eb438b89d0859f39645c341cd8122)) (q (ReplayFast.packedGroup 6 0x6d623f81b489570e24945431b87960692084c65502120c6a059d26908e10036006839501660ee44a683de855b16340b5d1df12de4c6a059c00d072a06fc3da82ad07be0da41b3969b0ba612643ca895512f602cc37289f32a06214c287816b15f612ac59d416b927e2294beb816b2b1d214e5a28b5516c6214c58f47958cae24a418986990d6117ae457836da33a1e52156c2ad129a237a156c94d06da253488d800d129a0e5480e82ad2b9600341ca83df06d21b942c6894311d22b0c29f945b1632223c0ca85eb21e525eeb3f95ca92f3091483e4977808e482a4bad017047a3fda3cad3890f2925be8ef97b892db3f340888f22903b08f440e417f82fe24b2070c7c9131d037607080dd0d4114ae295819890df1d842ba886e92cf42cc971847292cb0dbc09e840e92c3132cb72406f80de01cc9c245f7833224b407a4187830e17da372c00d072a25348e686e4925f41c4858823922291b964a6800d072a40744b086572b961904325865507be0da41b381bf0b1a237c136872d09c21b94298945b032a1b144aa8f05222624bcbeb4961929a00343ac875b257a0fbc39b90270c0209b24afd6910535253e4a7875a92b7439c88a823d2161256688390f708923c824abd1072212111c87b4955ac5e5e9c9c546818ef21a043aa494f88d616ec23949378ace12ec3aa46b18eb224dc3ad45bb808e55f211fc6b10b763ccc11f90c6929b1ed40064947900e46543fd919d115a4aba4a2c1f129c246da49fc3b3127d250e2c686550996106436986d52e261a7c0ec493f92f2488249cd2bd1ba924de3008566925f57ccb4790b2925748fcb3c49298cae1b341f78758924f195cb7e492388a6111c79b491d8caa5b1a48ccd792f9e4b1a485c3911215243e04c9060921724049588904920715d449348ff8da61b4432081d891bf552491d88df11c31cdc13648df8eaa1d6438588cd8c8209b21ffc3a3074a2cda0b5c8a5041e5f5a084c4cb264a0422006c59903960ffc006816a914b12fc5ac486b880617fc51d4865883253021ffc16b0b32072c0bd83ff099648ecbea88930ee10ffe0b58599039605ec1ff480f8d86190445243ffa476224c13687710e16192c51d83ff0eb500360ab8a7b02f6551c00686ea8fef0ea41d18be08e570804ac347258d1a5752363c4db28551a565f2966d179119eeb3f86572d8d19866ae966d1a3108c63438aa082d708c424c84db02d6485c94785518e5a2b5c13642318b3208c40e5436d8b1a222c41a89510aaa1bdc1b6826c846305ac118854f8d0e20d44a886f704da0d9432086cc8463575c0b593f70a9e15440ff869510ca05ec44986610766130c33d92210a7e5f048ba87170a66109424e8fd704620aa486d454f82f619840bd889327ee23a42a7864b00ca1c922a8d5d702d615440bd88930afa130c2d088ad11fa085c38b928f0eb21384325826c8aa34fdc39588e106fe05eca4088af0aa2198620c84cb131e58ec18d84e3013e0a322a8c5a90986168a0b5c16b242d143e5a58afd095712fc1ed91f087c322bc45b87d107c102ce000858d0832132c32a80b32e2611ac1fd836482d705ac26d942b093200049fb858d02f61fdc94793850e2e1cb48ef826d2dfa15442878b4916de2ce45ab8b150afa12ac162833f1205143e40786610afa143a330cb55168a2d8c3638b1e8aa321ac26185510afa19822a8cd231a8633c462996b7058a0cfc2a8486b90d615f49d6890510ae2b1a435c2010e56569cac6834318551caeac68cd68d8f083c526416b8b3205ac0e546958f3635aa330c5a1095639e2302d6dd1ac507fe3028d6c82d71fdc0bd872b00661ea49fb85990aee153c0b586c70d8219840ff467b8f36358a302cd232dba35e20ffc8930e56066c2c697130a664c6c1368749221a22840ff8299268a1812330c17b1126066c2c68497093a15bc969923909c21d5c1ae836904da180414b454f91d212943308b4916ce153c5b646618afa23a4330859f115e22dc3fd87d12a56242a330c53f097e307c5bf44a591fe2e020b5c7a90fee05ecaeb84a50afa05ac26188650b420ecc45688b1244223f43f4868d0f0a1c5c49780db2da105ae2be875f02f6224c0d482770a220ea426185a12fea307c456868d11fa53043c286950e2e414489e928f0eae0c640b584d709c21c543f8901903b2176c46686610cf645ba3fbc17b11261d343258725a51e13841364695983e0f5c43544a58f5216642bb817b0e5600cc44995d703364fdc2c685a90986238429f84a52e2614ccae681d904da1d3407e88a12f2607fcb628298894b05ec828872b0066575c0d4819b0a2244f434a91730e9a12948b6469586321c943fb816a894b44f421283ef0e764b4c93b916f0946129486888df22e23f5411e86948213132c20c858d0e56042407e9110805715d423d847d005603d4285490b96fe59b45a948ff96aa5b745c648ebadba2d0a474cb7111cf2d2cb6e8b7691cb0dfcb36833d2abd226e19e889a91c335b4ac68d0284e70dfc13948dfa1a20c5489e480f91be203c58848df86860d045a348db8d9242ca059c4cb083202ca469c1f1232122f61d488ad2aa622da45ccb030a7e2c12453c555252d229633580228b7716ec35842f9807a0be2451c3a909570ecc25548a1851a138c441931a9127108c39b8532911f1a141f7853109c2) (q (ReplayFast.packedGroup 6 0x175c0ef883d1b2a052417843bd874e50da013c9531bf24fac2a98026846f092411b81bd077e1ea43df853b1a6a32345e780c9077a569229dc7a906f206f41df82370a7633145d88cb72cda0ef63fc91952c8a51c40ad80db15ba134435986a7077914ee4da8237037a157c29d834301be2e72350c4d11ea5157eba8890d18dd14ee11b81bd2ea2498a225ca0107a509262af82491a1a5e8463f42498d420924bc48c99191a0e6c3d487070ec6085499f8cbd196e32bcbea853b07e644ac1a08c170142195cb7d91df08950926350855f049233145088c98941b0cf41bf8a0c94230cf41bf83a5037a2ec4506c999197a175c9a58cb684930b7c35083a504c60922411c1e118851a862af86a12f1232343dfc7a90c8d1b660de8bce8d431a8436c46df8f520de236cc2df074a1ea41bc8cb709a215ac0078c168d430e941318383121a282c4f881df0ebe4ef4637437995420de4b5c4633837a2ec20eec79909a2164c9468feb265a12d431581dc84970284b7d42498702498c50581df03cf4ef4afb40f381e60072045c3a92341003e1c18a0c800b0e0c2c283a90ebe0f54b50885910b6217cad2917f232a23f441180bb018a59140d893d524a604bc03080050d221a3c15382a90d42003c3ea8825063a1b6436f87bf03ce0d0c12582490c66022a179c33d05e51d465ce834117b91c4e04a801c8d031c4c340415381e65c620a6c14d02a600721fbc26b27690b06160873304a60fdc1ae87510d6e1de2379cc051ab22844662416182c21bcc9734a11aeaa4b2a3f6c0c91949052e3f6814a83ab074c0ea872692bf1efc0074945ab9e120c9d048ff87e63e82435ce551155205e32081d912bd20363528df90e6252fa3d0d2c326011abe13182e489af16143af84d725411a16435947e8c33192c34286d4828b0e940a245ed87221aba287c36511fd06b60f891b7128a548c0d642cb82ca363a0f7d205240e1b5206fc7a12595031e3ae82dd0cf2098c1c283a5100e46544068829233a209442c861901be0a0495d82cb0a1e03a407380c70bda1a841a0881703dd2836b36834326211e363c688068b8f52a4add85c694170324a2992ca8aaf3b742a98557277d2816adb8a03854e0c724ffc4d106a10b761d2833d058a0b7428749f9a5c627de06d960e93e30324171926287d30cf416283e8846f1e6411b44c98992567a280c4a30a0127be8a9916d08923d22445c0f10039148629d85208e0b04bc38248558ebe0ecc4b888550e321c744ea469d84de00722b0c9531116254441a85610aa61a724c3d219172a261c7554905872219e4131899a8be30e54071423792a61a949f582370aa61a0c2f886cc8e4713442b5c6570da61b54696868302aa1d4c37b856b2801191e1cd87071cba0b44341867d11ae055439143058732066c1e082d12746593c182955b2ab20be40aa864690d7203448295dc8f1b1fec8ce886a8d3b1bdc3c6869d00451e3e3cf86a50f1e5504ab049eba8fe324a4f3d2cb190127961e195c28f471e8c80e49df993a3e4c67249c3976a3e4c5e349b785a20f040cd89b704d60e64aad89c293b71b9cade49d786de0d8418349d58f7e1aa24e9c7a91151191e32390208ac70d6417840178436307400b8e6f0ac6490a4e6c2e12e11272e9658b269393132c7d449c5a59631f24dfc9bf1a0d270e38395592c9e05540c192f8937f2c3c67e492fa5c624ba4dec4bf1abd0d5e268835686f31a0c33e815486ab1d6419a83330cae1904a85427187525c7c1c29555063a0d54a36407584e20de403a49bb937250621abc7b507724fec1ab886c937312f43fd87c687db07841f644d789ae2142436c6a710da26a607c89a88de71bcc3ea49b581f25a924d7c0f9111d26b613093fa935313449ec49a581f21a9c9ec49a3996603e4353888e823b0e4408e49a189a20d94368499ba59603244f642e5871e19e43ae92cb01921fe43ff82650e4e20ac17249978ffe099441586e7050e077c904486b8722363c963813f016e0c1c9c3829a902b12fc2618b288c17254441a88150c151dc64a1923b10d623fc34f8770844b0ecc3af8224932b1cec4f04991980e22ac5da498f9a1e22ac641498d8832149a4c5cdd10d9d26264e98fca930f18a4a854935afd22e8a2fec7b1072e1c1c72e95b11d460d9c46b452791fa46542c685272c8a494c2b285fc82131064084479789865f9a004c3410011124e265849287bb0eb41ee44f98e2e24d217ec57b09f10be617e82f88ac31e5c2b0498187324ea229ac45b0a691d8e3d4876292ff1ecc99f496f8f3e2a7a3fbc3a70fed21f61ce887c838756c40e1455f8f32157a324c00d0c911f063cf87c08f971cbc3e54955a57229c213cc38d04f118661c08618929b0e9ca98493f87224d820c6c3a3031924a61e28a58884f0e344cb4075873201d21fbc79707ed108e34f87370846109a478c3a507520e9c5e348e9874a0ea45a247c79202201c3e34537876a10642c6919511fa06c40d780db02b6559494e868d2bce14da46fc4db0b1a1064265865525225c4c23583fb0ace0d948bc4559a59632a21fbc7030ab10fd61fb83f50f6d182e3d4860a917f35044558c928fdb1fb4007488f899a5592429c8bf1905013e066829923fe013a3cac39906d9175e2eb8aa08dcb134c74c450f870223c223bc477096d11fe91d870b0045) (ReplayFast.packedGroup 6 0x344427a811b02f20cdc11083f5010a30ba392c36b02021c943dbc1bf16911c96392836b020206fc64295db27c63482392c1bf06d6040469187b71909095e12b8af12e8d1426457939886d757140de81bf06d5109e29c941c86d7040421385092b6219241b58d6d273222bc3fd89188a132dbc654838d04c6502c05e87ff105609fc0ef94d71ada2dbca0587fb115e4e6408b87631af2079437383092ffe142491c44278202109c00686e1022e0dac42a8b670e4a2d5a42ac36b2b621b843cd885486d70e640ab95350e1a5a6caa394fb143e0d9c16a84cb06d521566a08d6b0e4b1c7c29c8970884f04042138b2710aa1ea43924855964e1d0438388a91cba4cfc06a8b67240a2d9406488fe8e832c9c392c74316d9109e21387a90e81109e42a81170766109c3cd8ca70f7e324c26182c8884f0ecc2be940b0e4a109a42ac7630e831d043dbc57d0dad1d063cd8ca6884f098ca0c96b3084d1b5e26194188d6b15f43a0859e82630ecc3af8263071a3ddc1a7897100e222b445788b70d1e1c7c33a87270ff638ec42a8131034504060de81008c171ea430545c5920222bc90f939919b915861cc86f487ff0e04a864305870a24841ea42c78e3e487c4488e7481170d04045410182020b1c18283ff2b622cd21ffc38302020b1c18295b1074a19242bd823114a22d32182c2c70c920404ac695b104621ea466785610a72335c2e2957e858f04041e682c7060a2cd43df831f0f521d8c1ff8b37168a22a408b871f167a14e4be04305858e0404182978916450c161c183cd0f7e0c7c3d487631152045c1d2886c85931c7c90042c78202563416386b518e50b1e1e68763022e1efc18f84c3040215ec103410185920b1c66a8305166a130c08046b59e2e0c16ae28cd6858f0b1c37086b516860ffc3db830516891ad616386e10f6e1caa354c39906da2404457921f0792336a163c2c716861d0c59042c7ab8a0b1c42983a90c2315f4a6789932a56040437385e510b2131447e8787042e197438b86110dae1a4caa788d114121ad2163cc811e2e0b1a164c2c911ba56345a986a90c920e941c2857b299e48d49ca86e70a7a1c5caa78b4a8bd717ac9cc48ddab1a0b24324857b074a1edc46e838511e6248c5288b8092470e141cc86490af60e94a6b870d17aa07c45b18b1f031a248642d8ddd245923ce1d28305870a19242bd9235299e4e5429e86e70e2e1c7c182954f16b1237632483a5171a0e0c46e918f042d237638b871f13822d8237ac70d2d362f543aa875b05aa19043a346718a725f22164d58d05922d4c59186710d5357145aa46719f26216447e83a5132619d433894cf124215f43c382170d221b5c35488dd127e1bd2164d58d059121b62bd83d5246a216429c88fd0fdb2e0490f8b5a85930b243dbc0d90f3e5522164d75d074a0f5442d87fb233a5e245988b332b4a573c08042c7ab8a343a0f4c5850ebe0ec4131838725961fe48ca88fd0e4e591416182c9058e056c19a87170f121a4434781e88e47134443646a18eba5c7c99196bd094d189626984728b830e9c0074557a7924d64366453ba6ae42ca1a9c1732d8507e606d835283b714b40fc407780ee12d200ac0150022063a09ac79f026a076c946452d8a5a248c4f7452d888211342278f3a875f3d24bc9843b1e7d07e60fc8f4685772ec415d8bce86f317e4a01868a86630fdc00e408181020cc2143c625004506160c281e78d0e079a0a9d21b02a6025402141538196486c3e495cb02a6010a10ac0a12d0906160de828706f21efc3d481c50a5a0ebc383933f0ec60e6c10a818517d235bc6b48d6102ca1c7c290452d830a34fa1bcc287063e1c8a15eca1b2595009e013862d0579077635181dc864f1a9c4ae4287838a0a1c0c28ca4850f0a1c0e281851a3d0a1e0de82870bd22a8433685e30e461ea410a836106ba0de42eb81c50f6e2fa46b78d3f058a0c9c676852d2bee155c3469594864f0b141da875f070e098c1934287870e1ea40e282870f6e35a469f82c526ce05243fe883d0b82313cafb853a8b83195c9de81df2d3a0bda143c3870f5207143db8d690fda4d9c3ff882b0b82313c0f0950d19da0efc143866d0d410a1e1c389ad050d1ede0e281848e4707140c28d768de71ef406b80f52af51b661af8aa48cef0b5c0a7939083d3098c1c3899b141651c433b81e901d2039c3db46b3871a266a29dc1e10a751ac6a52812a8c67098c4f845c18f521c8a2afcc37058a310a112c2251201155e1da81650e3e49c4aee4327994a1fb49a742f182ca0c9ca3f42bb83c22e720a3c12f028e03ba140c5852d7509267618d58846f098c7c9946b0501079e3d4883512a21bdc4d04185849208dc3d4818503ce155c64641e78f52079c15d86570db21c1c3ad42bb8f521b643838e5d11e61a0c1b3836f05aa03440eb962b0575079eac581a903ce032418587a90aae345a0f3cd350de61d8c6cd4185846e09240c286331932562c66296bf14190616124823703ce562cb5f818505e114ee9b381492cbd0bc60de890d17390616ac587a9277a195c17886b1257a170433e818485e30b7c29641e7849208dc17882df2b161ea406480630ff24654b22815b0abe079cafb86570a7614b22afd58b2d7e498a29dc6b109ce170410542f183520dfcac58cc51ab20b1419e86f30abe4b2c6cd93bd0ffa)))) (q (q (ReplayFast.packedGroup 6 0x1712164cbc719ca51fc0b2878c835b2f146878ce31e5a340438f8e1c831b071432440b9817207140c6857f035a09c459e8c7b1a06283c29181e5098a1b9c6f28cf284e30e4c164969a835b02e40e281ad16421e6c64141ad817206342bf81c50f6a0e4c0d683b508f2242c3c2853f0e2e27843aa87e5167506b605c818d0afe07145a2941903ca13143738de519f506360e28ba307ea2beca0c81e5098a1b9c0c640b9872606b43da81c5017232046878b4328161fe48ca964502b609c468086f51222287a138cd0f038a2d0c274940b0ff615fca0c941d097a1f1c79640b9838a1ed42bf87e30e0e2c3c3b186470cda379446e83b506d602e44df8cf30a7a09c21b5c57f042209c459088d1167509c62bf84c3100a167445787fb281627140b28c74842314e429f8cf4835b2f145d18bc70fc61c1c587857d0cda2efc0648495031b37945de41019e22002a05ccb43161e2cf2005c0850202002c1cc821104e223c40d680b90a3a06341b585eb05a25a6c6818cfd1c060db4480880724a6146c8be45eb8732339466e8cdf06da1c3435489012b6a553a1b5c57f1232339466e8e6906d5063604281010016084413888f1035a14741a5857f07320db4480880710b645f439c818d06321e14615451d81720e6428e85eb05a25a6c27b8b3c8bd71cac59b451d8c920c3cb02872b16890f76051865512cd06b610880850202002c13888f1070a0e644b58bc70afa06b45df815729ae1c34b4d82ff2a8e07c45ea836f05aa2ee4bb5932315922994b11866d0cba179442c868d0cd623f401182170c0e1c6c38841ad8afa0e143d28ec5121624fc29c853f042e29945e08bbd0e2e486ca9e8043035a59fcbb5427187322eeca048cf104e233a4734870d17aa517c1b5c4db25420472138c39904e20dac66c94e7115e4e6448c8cea86d733c448593d50d1a494c38b8399061e517c1b68807115e5914a3885a102b624c2138c3990c9200349cc945f29ce22ba108c0850202002c108836b0a3a25bc3cf825306960f0c1388cdd19fa308c1a083dc84e317ac1388cde8bd70e9c2bf85eb184a24fc0c645eb8a725e1a28ec64912de0f0c2f58cdd02ca147439445eb84e219221b5c39912de1e7c1298ce90bd633aa108cbbb070a25bc3cf8253177e2f049cc88af116e46743e895bd2e2a1b9c3368e4d130e2ee4bb596408017021400594d714f6423c2ae8887242d002e3e08101010a1a5c1b583a70afe1844108800b18f6340c67e960519ba0b44b8f919511fa4d6c8be925306ba146ca73924880170e14005886d18f9002e2bf82711a12002c29f8cf50146195448592530e2e015c3ac4271870a21b2108c919042231ec681827119b9184608080850d2e1f041b583a7070a184433a886d022d18466818611167919d61b583a710a619d43088b208ceb14441d3857f001614fc3088b3b121620e2005c3a7070a15fc2cf9761051201c474a834f115e22f40308675233a002c37495bc90a7214c5a240b9870a02e23e0c08502021a5c5dd8ba3178e23c442a87c1177e22c6a6b8a7b211e1574443c24b014249d4a1a47c18afa1f0242acbbb0f4b184457d469792de1a5c3d283850afe1e7c12983c310aa33f466e947f02ca201c4a68729233a0d0425e9715184619b4a9c43c38f3e0b4439a83c306a921561c2885510db14e49424855874e15fc63e87c1927e54223d2c7a512de33a23d2cc770f3e094c67587a527311a5e34b896f177d1a5e3b4879f04a62f049cc88af233a24d20a5c57b084d040617e81012b6233bc0428bc5074e28641cc810b0296343c34b94d70e1a2f540f88ce318520d040f6872581de216234bcd0f070628640858d01069623ccb3f8d07049f4e640a3c3a70afe22b40a388ae829702145e2896f0f3e1c94129814a82030bf4042810129ae29ec84780a1286a056c1278bc519de45f440387fb13cd093e53d94d7211e0284a1a815b07362884481824f0d2e517c1d388868d2f2eec42a8ba288ff195431242538f8238e4129869708fd0406042886d05fa22c4680810b0201246639d81812cfe028432b9637277923ce1d38a190216338c077934c820333bc1d38a190afe040442c885b028f46543fd91a722fa06c40a395a491631c1c2bf87630f521efc18f933f1cba19b4a2f88b111ba58142e2979518e923766418d0319f623460648495897e1252458cd0918fa337c448c0c90615221e4cf917c90db2f145d187630f7e0c7c5e08bc725961fec2e2414b8296341a42acbc711e22f045dc87b7aa76487a392cd010a7e3cb467c873313a11c161c884f58986505c7074479871e15fc3ae859f283a22bc3fd919d249e06943b782c305a209ec59b83ad10490fd62be8f11178d0dae3a18c7682bb018438281a281df15fc8ca964322fa06c4253897d02ba03ba0a5c3a7051205944f28ce2806f00dc0a542fd810a485a164c3672bd9046ead887be81df00dc077410199de30846404085837a0214080811b037e332a08dc1bf1672130cae28cf102360034370811719b2228c164411bab8a33c42be8b390986506463b4085837a0dac08087b72b8a1c94006836b020206fc6918d1d283e1e6c6908687073a0ecc3af8a2b04621ea43bc8d1b106a1b9c37b93990a72136426180bf069e5f0417e88ad115e22c442886910d1e1c5c38c871f0286221c3f4847904da) (q (ReplayFast.packedGroup 6 0x4fd49e089eb194519d6127946c8cd70e443fd919d2bb2068a142cb2b0a7214fc04882851651051e1d383910eba15fc2cf9761051222bc3fd8e3b028e0572328cb2b164e14e44f980908c23037c1b98b311972071465383cb293a331c30885390a7e32fc2f28cb08c2315fc2cf88ad117a5a0c64d40df8e86184406f837300aa2c2c0e28beb293a1754603464787525f22322c6a50f3e1b42030c57f0b3e22bc4568289288238ec393806112bd188e1e386a50f3e4f04ab7880c8c2309bc06fc0df06e601543a18b0b17f214e429f8bff0bca2fca303c1c501461794af28c0117ce1c3c48587870d1a015c49945f188324c3a080d6832699037e2bf8373071a5274ad48743020235ac6cb8b7f01be07ec6bf83071a9e17ae45e893c81bf365cad48d6b0be2037c1a8410186e652743a182a10a7214fc06785eb074e17c46c28d8b15520c1c0808d488be30e9c1c680a313d217c406f80570e4517c60518655007236741838d5b06824d0c12f8c708bd756a46b88d630bcb195405184190c49135e051954f049e4eba0e6d295232607349294171872605c2209d4e726b6331a067d5a9019d0dcead4810b019d0cc63fb83d4860f1cec4274285a4761ccc90e8651050909be2bf8330847f0e6cab841f78afe1b5a0dbd1d7045e188c23941718f4e4732067c599039601560de8ddb2a02035406791b12b5603fc0ca841329da07dc02a870d04be196cbea40cfa36256ac0ca80cf13ae09ba067c1bf019e46c40ca80572b5654fc0838599136215dc38586fb06e6075c0db847b0046190408b857b0eb21914315823f02e212d2137c3c520c256e40cc4171897a168445787fb115a23f4183940b1836487c60640cf8ec20e6c0b882d102f24ecc7aa887104de089c0a680ce82e31c1c0b894ed2362104c06a80fe82e31c1c1cd83c5020e46c40b8817709ad171635389a88b8746743ae839128da4ccc71d87270bca19744ea45bfaf8a2c322cec38d13da018a29bd1d711a9149ea8988ae8a4710e48b2451f92da441a28ed11d12f23cba28bc51f0eb1135eab684d706de593a26bc69d2ad90f7688d8517224906de0cd81b6860f2c4c90f8b1e819f0f140cd9259019e0c1a1b6c5c30b7e1d1a1a8cd972c0a353a0e6c80b02b9063632d825e818f031ca3f401f839a063400f81cd017202140e28091059f3c44af284550dae2eba00fc1cd038a021405c82cf0ec63c4400683b10afe115400f8b3116660e4408e919511fa06c40d79253139e0a9c0ad8717063a0d4200fcf11076215fc1b695c1232a23f429381b1035e494c4e780db02b61c5c346883323be1ed400f436d88aa1d0c5c6435190662c92198d41b25950b3e0e28763001a3c4428e857d059e2be43cd8bb2859f1d0c36b8b0a859346743e3425381361c4a0e6c0b9010a094c08b8331039a0b241a582cf0afe0e94182810b15aa31a400284d106a23672164c2cf0afe0e94bc482c886d71a8c36942cf87361c1cad887a911521de499f866d11ee32d4656838306d507361678bff039a0db45d742cf87361c1cad887a90ef20b3c5d7436d87320db4adf433197ce15fc1988d71022e13443a18ca307320d2c1b68c4d115e168425f83dd1abd0cc61cd87072b621ea44548779267e328c6b3866d11a2357a164c305197d094e05c80850662135c29184550afe0e941298763070614dc48c82c909a216743af92850f8e38ecbc48005060a32e460c853f0cae092c0508cb123be18922cec57f074a5e241828cc68a6f11542bf83a50b3a14dc1828b308a6f15fc0e68f932232216425e85372f4516765c689c71665135e26b852382a6003226bc76304a6135c164851d2f1215f45d68bb3127e5d8a28ecc070e862ed226bd76310b621848ce88572ece246c4c8433184a61d8c1988455092a135c0a9c34b0592246490d815289af115424a940909a213362c684790f8e1fec8ce83cb25960694653946d023a121c26b44799af21d0c65443318ec6486c5f5847912320b244828ba90696054e268877100ae026c04a8153066112560068740835b0e440d64479801a5d9458044038722251a056c0ad00390fd65d6853f1755094e3cf825286d714fc94242c981c2287a127c8ef11f246543e781af2c3e42220d6c57f051251042cf83f5115d038626d858d08321334051846d07fa038423e80f1096502e6042800b176e06b405c8ccb049e17c42e98cd72c0a3322127c00b0172332c0c681ac817302140058bb70afe27ec1d382c90172042c1c1836b19aa04748ca88fd22fa51fc0d88cc9049e333c0ae85cd0ff6335c45792530a36167a1b5c00b0172042c16481ad13f602145db8231049e333a164c00b059233541c18085176e0e9c2bf89fb2aa245f40d8836b10b624fc1fac7fb02b90dae00580852f5a2eda164c00b035a19243d482310d0e20d466786e5199a100c78041ad801606b4665836b00160fd466a82c919a206b46658c73010a2edc2bf941d03ca14f43738de519990fd600582c919a206b46658c73010a2edc2bf8b0f199e14e40e2941d16690b2600581ad199631cc4f98cd705920dae0e28b34859302140058bb70afe50644dc940a835b02140058bb7074e50dc63941018e4a542205cc00b166a021427b8bb6801702140058393020202e43da81c52b62174cb23800d0c920d9c1b483a12bca1bd40d682c906da) (ReplayFast.packedGroup 6 0xde0b282c6801700dc16f8055003e021400580610186018c29c80e905be015400f80e30186002c0308263006e15ec04294d703be03bc1d28381245a08dc24683fe81df1ab45f540e9af122f92071c03705be015400f80850e0e018c29e85390f52274c99f8bee80c70b7c0618061006e015400f857b010a002c2cf88af116e1fec3e88062819f1954aff40c3838a3c4413882df00aa007c06185390a7a0bec0308037010a2c145f7879317f1030e16f8055003e15ec2cf88af0ff60bec0308037010a002c2df8131283a2c2a030c03705be015404280c300c225bc5d64061806e0b7c02a808500c207145d480cf17660e1400583a5003e15ec52840cf85be01540058037010a018406181c517520e9400f857b073628843388bac8187018401b82df00aa007c042800b176a030c0678ba901c622c45d640e3a73222dc3e89762819f071403040c385be015400583b3006e021438387a913a603bc99f871707ea5f02030c2df00aa02142cc81cb006e0b7c02a808515f20e4c03080e31769018601b82df00aa007c042800b04e22eb429c86b512e22ecc38b80ee806f074c01b80610186033c16f8055003e14e429e831f001615ec28883cb12de0ec4074867526661b9c14285791ab903a61d88f2903f63e4c8d380a310b204fc8ca9728819f0b7c02a806105f9030e030803703a60c7c16f805500160ec400f857b0512167c0ad8165115e22dc755919d0fa23e4c45f40619e2200de0e9831f05be0154005801f019e062c187831d006e1d0c16f8055003e14f418f800b076215ec0308f93234e216409f919511fa06bc0ad851b0332085c0518d8a80c30b7c02a801f0a7a0c7c2888f291ac61c344d880a300ae55ca01bc57b0b3e22dc3e88f93115e46743fd88ad07620a240af944101d2039c13183cb063600dc06182671af21d7499986e900c1099e1d8828902be5104073875f05fe25c20c5c0cf03a60c7c16f8055003e002c18e88b1031614e414f8266863b0b7c02a80cf05f90a7e1c1826706a20a167c991bb0d2d062e1d8857b0512167c0b288b70fa23e4c6a181311a81033e0e9831f05be015400f800b050a0a7c29c81c507260b44b4d80cf16fe062c5c0429f876e0b441c982df0016007c2bd95450b3e22b4457935b038a539c5c6428583a60b7c02a801f00160a1429c8271038a033c5c0960516b50a160e9831f05be015400583b1003e55141448165038a2d840988b6283a70b7c02a800b0762007c2bd851106e60a14755873502b60a240d7853d232a216414f96e703a6327c4b489b0853f0e4c3d1428586e60c7c16f805500160ec400f857b0a2202142cc8413053e14f429c84770706157418e8cab197217f44f18285039911de16f8055003e0a7c29c853d06e6104c18f800b076215ec0428599194e27646548c9f0722073414281ca853f0dcc209831f05be015400583b1003e15ec2cf97c9115e22b41688ca719520a7ca73441385a20c7c16f8055003e14441c9969b08263ddc9cc831d031632e2209c3b707260b444568413115d0dce18f82df00aa002c1d8801f0af614441b9896f0f3e3c4423b853d0a72074c6558cb907064cfc33a89da88ef0ec42bd944105121a9406d81651936325c3ae84d90b261344351847720310dce16f8055003e1444042859909d605c41c183730abb26c42ae888703950dce1b9928489d70b7c02a800b0762007c2888271038a0dcc275954516490c7e17d82df00aa002c00f86a913a60c7c3df8aa727325e24133c2671a751aa638382df00aa007c354853d0a72274c3d4933f19550dce288837306391aa616f805500160ec400f828902ca0c7c07787bf0e2e25c464e45fd83a613dc59542fb8f5a1c1c3ad86570bf9018e7c982d2806f0f2c0ae82fb00c62a3401b46a5876215ecaa2859f051222dc0b287d1213e3e4c59243ff9f2651ac1ff42ff8e320182067c7772925015602a81570e1a0bfc73493bf019d0d8e2cc83628d3b0284a1a467591de23e48ca87cf0ce91a5e1d3857f2e3e05744b14675835e05768ca875d036207540ae46119ae205946a0460789862cca2f8cbdf180e487c5ff45eb8f3e4faa133c3ad2c0a05941338d6c89d758140b2831d05110dce29c9605192d0c7665d85391981074e6508539194505c66a58ca880ab01541cd87070f5203bc3bc875b0c3e195c35b8a3711ad009e3528799004e2ae2077c39b0f521c1c3bd85550ef21d4ca6d87cc81bf13dc1d380ef03a60c7202ac05506e6037c0b88bb3175a2be4a4e8bb509d614e430383f489d715f41c8859f00e222bc3fd919d0346069499984eb090e50a21e3c0a30be105c60b886110afe037c1b982a105be0e441e383a7028e19d434b89e31976073438b84d7195614f465a83070bd6325a34bc67505be0a841b980df0c2205c41e38147074e15fc4858403127e14e429f917d2f76056c34b92530e2e0c6494f84d719291a5e4d18cc08ceb0b7c150837301be18440b883c7028e15fc5958b331216100c49f853924a645f4bdd809106320c1c59243c78afe0f1c0e28ca919420ed4485840324a61d14b22871702b64a7c649947f194614cca0984d729ea4efa1e3d5a9164d0a1638b84d682e3184406f837305be05c41e3857f05421a5c1d38147050a1e7c9e08df929a6552439885ef0c46203433680a10ce91a5e2bf8ca10806))) (q (ReplayFast.packedGroup 6 0x14f46b296051a7100a61c1894d0a361aaa013c029045e15fc160802719424b2c3a187f90ff635ac8ca88fd115e168425e84bf1aba07746b687732c8a494c28d8d66818709c40ce4027858200a4117857f001614fc29c82c30ff21fec40188af11f6168425e80270266030cb6e8d7127ee1332099c57f115e168425e81dd02661f1c2f28d64826723f46518ceb1abe35cc131865501464f5431286b30d1a10743368132804f002c35382c72dba009c6b889af1ac5009e353857f115e168425e802705f626bc3e38d6485f7357c3d48932858f34644d78d1c858300a4117857f0b3e22bc3fd82fb00520b1c117c02b00162f245f286952dba1fec5f588af0f524e645f382c10b42167c25e853f17c6028c32a930f00725b1c20f842124d24ef45cb822f09e50b06160940885f74b2c65042c78afe167c45787fb00160b0e96582fa853f465447e81a58efa5912014c10b00520e0c1de829f058605dc4f182c718f65a840d284d1016e06740028c12858f05dc1c182a101be325c1d389b508960d0c60942c382ee32ec3cf93f72ba24a3465a8973192d0a7e1c1800b19124a1429f853909a2321c1e38c8a81bf0e0c62e80df10b1035e1c182c501ad0a16bc480b882ef0e9c4844029805600a40bb829f05860a145d642c380520b0c142c53905090a7e0bb802b053e2eb45fd978907522efc931890d067a2e6c4da8bd8853f05dc015966d2dba14e43fd885b18ba0a7c1fa8bb3175e2e9c3d4891c853f59b43fd885b18ba1fe447e853f0a725b740058f931d0e134414f84d10d4e0b1c10b8717112a2ffc4478bf2858f30044478bf4853f2ee45e2826784ce2e420bbc02b00162f345d2853f0e862f2c5e880a30caa134c3d480390d621b92014c177053e00a47bb82c7050b59b4b6e87fb0636216c1428f9327ee2eba14fc29f2cda1fec42d88af21360bfc4e1431b8bd6009c2c78bfe85ff59b43fd885b115e31747438f770b3e426c600898514962f8217ed2cb19420beeb368c84858f2eb4161c74303ba2fe2142c1dd178900a645782850ff600a214fc6170b3e22dc40192cb175905de0058ba502ee5e243a180b917a2009e9d38361004d0a1645788b70ff61f44b368c5d1d0e3e4c5ec8b9b15a62efa138d3bd0cae262a133c7a90ad50676050812a82ef002c2ea8bd2826f59b45f240ef82b2067409b402bab8a00aa030c0d90f3e2b5a015c1bf02ee03bc0de8061022e16440bd92ad2a7e00ac261871724021cec451402b80c203bc0de81170b2205ec956953f010a244438b817700561cec2be88a3114a1e1448089070ff61f4462e89ca8057018407781bd022e066c26d859102f614bc956862b125a00ac38b817726e612520bbc1bf02ee03bc0de81172a7e099c654958d1905099e0cd806101de06f408b84db0b2205ec29792ad0c5624b4015953f02ee502c40188fb08f256344c7402b89b600ac4374177837a002c1338b3281df06f407781770c0e130c0de8815037e018400581bd16462c9c0318225164905de07784c3037e09c407784bd037a018400584bf02ee12fc3a192cb0ff21fec47e885b243e0a140bc83c1181e19dc07e8103060603d40cc92f1013e3a1c5b2428596ae2d84408821682ef02145a581070d4e16548d88743096e3fac7f7817700562d4a138c0ef098606f4005826796aa06fc5b792cb2f121fec5a2885b2a0208de62e8b62844b05e4607867701fa040c07a890e81df06fc11b857b037a096c2bd81bd00c2002c1338389044a3e44077422587122c9c9b985a10e2e22bc45b85e90449099e5918c850f364dcc4088c8e84b7002c5998131192108de2bd8eda844b1f44598939714c9074e1e48b3a83172db40318b608263194c2d040ef8016197c64240e9814a196c12d91df08e101b62f4806c81c712ec3ad40d7867a1a82061cd2111563212036c1c51ae10186ae2806d037e030c04280610cbe035c6b64061818602141c48061037e01b40de8b3d16562e045b383b31f26098c1f4875f10b620945ad82c3290d030ea9f806180c201b406181bf001635b432f8d1a8187018403681bd037e2d9a030c06d037a0f341c181170af6030c042806101ae0ea478b806318f6325c7748179078221648d382071f8623f409f84c501fa085c0cc8cab0e2e0d4c04c40d79976462c6814061818602141c1806d037a2cf44748b2b17023e4c13180610ebe216439381790782303c41781f8818701b400580c301ae3c5c64480632a02325a06bccbb23120e8ca808d50818701b40de800b17022d34031950116b501b60de806d018615f406b966d0ff21fec47e88af2732167c2d0853f097a038c39081bf09862ce45b283b30f15038ea9f872081af030c06b953f0109035e2be81bf0016045c5a484271909030e00580c30ffe1fec3f488af2732038c06b8721037e3db45b78ca901b602f491b40d78016030c3fd88af01ae0e243fc81bf19e22dbc6548d4304c60b141d587270a9a2b1a071d53f0016030c3fd88af27321c8206bc1bf1a4501b60de806d010a0524ad783cd010a59b43fd88af2732045c42d8c5d02920e0c4ef8f6d01b6035c7748c830986238a06bc8e9234d01b60de83cd00da002c2bd8539273222bc3fd8647018759b45aa940b192101b6a9f811680c7487c8c68c5c80c32e045ad82250fd9015629c806c802b00543de91e501ad) (q (ReplayFast.packedGroup 6 0x12f4117814b03ca2c0a117cb0b0572301a108cf11004d04c6005802b004e03a418f8131161e1ed410181f702965d3c5cc414b804e1ed4561814b0dce23e499941f7845e41f20a5c02b0f9e215c0a5893c82632f4c5e5813115f9052e2be85be8263131415c40e981d200ac0a58bad063e2cac2bf800b026232220a5c0e902960c7c0fb8027059e084429f8539053a27cc171966d2dba1fe44c68cb085c75b74663421184220b3e2bf802700162c8c64783910806267405c83b92bde0d84167859f0b424e6433584bd19163c443e3825a859f22b445791f3233a32443b7866d0c4507de074814b063e07dc17142678986505a0fbc0e902960c7c01387b10afe084429c826704b60b3c32f81f7132a07dc592966d267e0b143fc86e72c860bd2167c65f0121099e074814b063e009c1cb95ef042214e41e6802b13e6099c1678c7c84b7181c12d42e3804e0e5c0058377164509be29c821084cf1944108c38906b507de59483890a7e0d6a0a5c0e90056009c0e28af90f6a002c5d2966d0ff622bc06a80bf04ce130c4e48baa81d303a418f80270056002c0a5821103ee2f345fc940b03ca1fec3738f11115e379430b85a1098a0b22108c74316fd052e07480270056002c0a581f7179a197c7888bfa8297009c3d6839701d20c7c015800b160a2d34af780d5167a032417140e98422009c6f2800b0dce0c7c01580e9071e1db447c87cf01aa502c1c78de50dce1db447c87cf0f6a59b41378afc81d308440138de506e61ed40058655127218042ff85f90bb6278438b831f00560e6c0a5829d13e626541de83c701d21a9c36640e981aa009c4f9842b01d225ec05e831d1f063ebc3eb8f9c878f197c60343bd97a234dc50d940a8297002c0158027063e0dcc10889e10e2e052c1cdcb0b16a60e341ad966d0a721fe404888fd13e6494c5c64373863e08441cd8027017a03543d8837287370c7c108839b004e4d9c3fd88af019203543d881491ec227846f286db0e064e64265836503222194048439b804e03543d8802b00160dd40fb826e86ef57bc1bb426f84de14e406492cb01221fe44f989951f3a2d54b218b4686eb03540058afd017a0dce26584c31f510d6e0a4831a86a7098c503421180560d4c29f8539004e0c7c00587b504220a744f985a911ce152c1ad8da3232a23f4b22925302b61c5c3aa87590c961c5436e931686b7002c3cd8d2a8423009c005802b063e0d4c3da853f072e55c41b9821113e60dd42bf837706b61e5ca0c437788aa02e21bacbcb0cbe2fd2108c02b0a72009c167821086e70c7c06a802b001622e45a5945516760b8e6f18f9d04c60ec4171435b937659b21a9c31f004e1ed406a80c91f5909be1378afc86a34e64b7088ae863f0714013431d863a5b746bd431d8afe3aba18dc57f0a4e167a17ed1f30fe50bee9cb8c70859314145f942c7814600e632a803884ff158c13f4267897e168a117cbd103c22e7a10bcd5d1ac6346416493aa83c71954995406d9d124e62013c267045e01b401380db042e078c2bf879f2a860e840d887d3100e5e54163422f80da009c06d821701f2078c2f1822e80db009c06d821701f2078c11782fb05a651c48c987d3100e1c5c03685e9058f3774653422f8afe002c17e87f9232a06c41d095c305a5078e01380f9042e00ac5d4822f058e078c5dd42ff8afe1f4c2d083b1115e1fec14242d3876a0ec46784285817259b467442678056485a10bc02b0b32072c1c1802701b65db401380f904ce00ac142821717460e943cf82d317665b745d685cd174e1344351928d067a497c489932285a72a2c2f18ba711ca2eb210bc02b176a00ac5d1857d074a085c1828bb2842f0b4c42c885b11fa1fec10b966d0e2e17a45d642d39dda2e8a133c02b004e03e413397890e862f12133c02b09a20a141ba800b1f263a1c13382d2850b002c1428ba485a731747c98bb8858705cc33b41718afe04c62618130804f00ac2cc80270395035e1d180d6804f009c161817085830b141ad947e83c7178c4828bea82e3009c0f1802b05820b1c17d84d1281201b416983b509a200aca0481710dbe329c08e88fd06ee494c9ea87170d1a135ca21406d8056502496587430ff21fec8ca88fd07b622bcb2292530b3e1c5c28d806c85f700aca04855908f21fe43fd9195115e168425f8d6501c235cca3f86df1a850b4e2eb84cc858f00aca048ba917da2eec1d982d30e861fe45f588fd10221e120f1c02703c60b0e26881358d464cb47f5879f026a192ca1686ca83c70b0401382c301c20b1c1c1802b2bca028c26888f10216002c32a8039261e49a420d841d277a08b40f1978905f61d7cb50928527a6569424183d510b246540ea885122fa001428a8c1485f757ac60d41e38056579417d8c09190631f40f180291e150b1e05184d10056002c16397890caa00e49879269083610749de822d21662e3a163c8f1286e2e8a161c4d105820b0c17f82c72f120e0c08596a12b4a02dc0ce93d3097e30444ee8004858f0e0cbc482c719650bfe1c182fb058e31e217dc02b11e250da163c4bf27a50b0e160802b11e20e0c1619789176a2eac2be84bf24590b0e5e38ba3177a15f425f8eda8583009c00582c10146134c09586a71fd64cb4379801300421cfc13889a48583009c26883270d4e12d4000918283bb2e943a18bd08267) (ReplayFast.packedGroup 6 0x54c0998057004e05cc4ff819d1af105ce0a681530266009c02a80570afe168445789ff1af21e540ff41538266015c02a814d02a6144400f8173097a12fc10b41738b1a0ed42bf85a105fe488445680db0d1a4a842688fea82a70534099805700aa15fc0a984bd02e64654b22815d0c22067625f8ddd1abe14246ae415380aa0ed409980570afe168417f9221115e036c3fd82850d1a1344a2189888267051c099805700aa15fc01389ff1af2359425f85a1115e1fec8ce96f305ea4222099c05500ae051c2bf84d102a604cc1ed8173915a05cc2d041338f0215fc0ce85a10b3e04cc4de419d876a22b4457919511fa06c40d793d501b61844346932d1fd617b20a9c57f1566054c0ae8173823a12fc6b1415d876a465447e840103624f548c189f682a70ed42bf85a10fa6488445680db0d1a510c20041478462009a02bc0570186009a098c3a70a7a0f241f081ac80af015c02a40df8f3a4a1202bce05097a05741d38383004e27fc02b80df0146195423f81e7057a04c420c814718ca14e463541478706051c0bb886d003e30d20a3c57f18be0b4c63140df80ae009c4ff8e0502ba037c25f83a70afe16a46c08d8b003e14e476240f38172340cb6e8d0e81bf0e0c702805701be4a14b5095a502ba009c07982e302a607ea06fc0b902ee12fc67940579c0a12f401389ff02ba032c1d380df014600e432a847f13fa0ff41fd81310836107413680f5003a1be495e886702e6553c02b815b23d21c5c8be824b252a201c17d8c3a81bf009c4ff8e0502ba042c06f8147074e15fc25f83051b15051e50f80f387065a84ad284bd097e0b8c69583832d4245fc09f95a5016e009c1d3810b1552001462d80a107c606744fe819901e60cf40b98d4881bf037c25f8cfa81bf12fc05c80df074e15fc67c8cdb05fa051cb678ab3100e167c0d28cf482bb009c70284bd0c15051e45787fb22fe22b48ca917d233a0e9c1c1857f059e4ccc0a384f102b9051e1d382cf028d079e327818d23a607cc9054055804e0154061c0f904d213449fd86a70185022e07c84d1064e1a9c00082592885015601381bd01162eec0a68beb09a227fc5f694090766079c5f280551792007c29c8795249101560a493ab00aa23bc47c8be711fa215c3c5859b17c5079e01381bd01162eec4ff8bed076650240a68beb023a23f43c2871703ce27fc051803908fe237c1fd841b17ce09b4b45827483cf009c0de89ff28122fb4268814d17d6032c5f184bf0b420ecc45688af11fa46743c3933328da1a34373866d009e1b3c3258407045d05360f380268117022c12d8027037a27fc0a6857b0afa185c00f96dd17a5053601381bd13fe23c41c1814d014600e49a18da4829b23c43b4814d0172081c164801f050214f429c8bee859312fc2a5414d8ed20b2425f814c84b7096c04542b9874a0c1212dc4e9004e06f44ff825b0af615f4af2801f05722acc5e982fd29fa2f8212dc027037a27fc47880cb04b6028c01c865508fe0fec1fe841b083a09b400e86f905b60b0c27291df0e2e092c18d831d041257ac5c9431d87325a6a18dc2df2d9e08249d689ab17c1096e478838305fa559a045c08b004e06f426889ff0c16301c478857d04b62fcc05180390caa11fc9a18419277a3c9c4978b9e84b712fc103408b837a0e0c01380cb13fe08c4603825b014600e423f88df07fa10745ff801d0586477c5ef824b01162e7a12dc38304b62fca17ec0270ff64674b79917f05eb4ccc8ff949885e7228c67883ab1a8505364788206804300840a642e3a4aa573a169c29f02390b3e1c488af10c622da15ec31b2c3e0a2215ccc0101c22fea140c3a51d8909c62be82fc839b0e440e6425b897e3e4212cc0a309a21a9c07c91e302560efc4d2937504e1030e1df89a5277a07c4061414d829a2602117d11312ae25643a7809501ea1432079c0cb01e508461c4974c84070efc9f641f7871a282a052c64b014907961bf82f283bb0e9c16941718afe0a020a5c0b919a5007e16f801e8197032c1fb41318466259a074c19b114102ce1ce96ec814b1af4407402b873a1a02013c0a5004e00ac074831f026202cc2bf811d232a23f40b881dd11f2467442b85a10b3e12f4788825b0f8e052a0eed3330dce37920b8c0a5004e00ac18f80b30afe03a409888150b4222bc3fd919d1fc24ccc59486e70f6a2b0a059cf11016504c60058bb3166205c464740e9804e2c3c07440b380162e945da865f15f102963a180271e2202942bf86d7004e02cc4f08717038a02940748b0f057a2e32059c0a5004e03a418f80b3161e1d0c098414b834a0a72098c57f16ee5e8ca0c40b38e8602942bf80e9004e002c3da8ac30166195c3ac94010c5a12ec69684bd1db502ce052857f0f22002c18f80e9004e2c3c5a987b5163a080c0f083e721462d8429e8259053902960138f110262002c0598659014a097c9349590816702cc015802701d20c7c098814b0016080c0ee87b51bca1b9c99988f90f9e502cba78af683bb1ed40fb414b8056002c0ee40b381d204c4013800b072e1ec42ba877b27be1bf40688643029654dc052862f0166097a0a5c31f004e03a401580c901aa04c43d883750aea0e5c005877f1ef6078457b865f174104c6013821102620c7c074802b00162c3c3da86570eb21d6c95e8ad70dce500431680231a5a))))) (q (q (q (ReplayFast.packedGroup 6 0x7c2bd811d053e575c5804029804e007c042865f01ce14e406783890a7a15ec00f802704d22db40c58b770586527c58e8343005225f4b118057027e1a340bc8199013e24a2067c65f16fd01b61c480e70af600dc0678705006e039c2bd8389019e009c00f80850af604748ca806d003e15ec13482812bae1a9c5868ec329222d8c06d9580819f0a0427a8b8c810b0e54af740718746595a01bc0270386007a006c055010a00dc00f8281004e039c00682691eee22b447e80f301f60ee406791f300e103ee0738f77115a23f4079921f115e1fec07d93970b965adc5ab40fb81ce3ddc07988af0ff65adc0c540f381ce3ddc45688fd232a009c006828101e6033c6ad947f00e103ce0738f77115e1fec45b87d10712383c140823716dd037e32b8756819f007c324839509623dda01bc037003e0efc042802701ce09a41ca81bf07123ddc45787fb2386033c138865f1615033e1408e0f171902e607d837c810b007c01380e71eee22bc3fd87c3016e21f2038c1bf0be100de00f85992a09007e07380b90af6007c04280df006e01c2042c147019d007e00f8055019e00dc042828116722d141d48063028e2cdc5a18225059e074a067c0e7019e037c01b801f010a0a041a88d0281cf015412d40cf806e007c042805506a22cf201bc0b9006e033a06fc01f0cbe021201bc01f010a197c01b40cf806e037c06783b30afa0c12067c0df019e00dc1d98055004e19242be801f023a23f43c2921f0e2e2d5c1e08c0f02f20b0c08180fd066a0a3407a835f06de0664b6280450529033e00f8085006e0ecc2be8305019d037e01b8055004e19242be801f010a037c07382310316303c0bc82c301e6040c07e85a101ea5e8c04c819881e70dfc1d9922a81cf08c45b640df80aa009c32480cf01be0d445bf40df8f521a1c41a89510dee0d9413686410d9612f41eb40cf80aa009c324835116cd00de00f808500aa00dc3b48275053a15ec05c82b900db0a0402a806d16dd00de00f808500aa009c324857b006e033c06f828100aa08c45c640cf8af6015406780df898609ca067c28106a22e0205cc1bf003d00de1408055004e19242bd801f010a00dc0df806d85020154be782670f8500de0df8b6e803f015400f803715f60a041528bc6806f00dc036802704b21922036c01f006e01b41d980270c9215ec08e88fd243e2bfc2e98305160101b601b80270c9215ec00f82810e0a2c3201bc027006e003400f828100ae01b4118865f2b1a2f445f587b50ac101b600f8027006e0ecc3248057123622b447e921f00da56c45ef958d0ba62faa036c02700da174c3da822f17bd01b6036958d179101b645788b70ff61f44b8b813680af192458595b104621ea457e8b0502e6254201bc649003e0a045868c070d0e15ec14084c32b1a02fc2d08bed115e29843d88e650ff62fec37393650a7221fc5e983f309262fd200fc037004e192400f806d0172033c1da80df00ae246a06fd60519c613dc2e98cee819f15fc038c2810e0a343a036c455003f009c32482810b32007c5a2960500da2cda00fc01f006e033c06f80270c9213a41c8875f076215fc08e81d507221d7c1d8857f023a465447e829f2c8a51c43c387851eee01c40d6816301ce1a443478719115e19cc15e85bc81bf009c32496050b3201b45b040cf85022e3414080270c9215fc2cc811d232a51fc5b1806d8ba6072a02bc38b0ebe15fc45688af11fa0a7c0ea919d0f0e1e14038876d0e3a1c6432e86ed0de100de0138231003f0b2400f803700da033c68084f700ae009c32483952c0a547466e40cf84b609bc05c406d850203ca01bc455003f0b2400f80b911d62cf200fc2c9003e00dc5bf893b004e1924b028b5b0ba62d9c06f813124aa56f40e680cf16e100de164801f004e0ed42bf8649273200dc29c88ad115e51041448971069e057c38e8719054e0b4c03685c285a72d842e997c916d9007e2bf8281094a2e045c6800b0732007c201939928fe22bca738b628593009c2cc95b10f5208bc0e542bd8ff60e244d98e3b0dfd037e1c580de854b197c05c428589ee2d4a140d5c500aa3c4490b4275801a009a12dc649004d09662bd870484af0f040bc81f983f2303a117c9510dee20d434396f506d202cc1b2956e842f1d6c3ac94012bc2577c93a87dd0331081eaf0875883e70a940f941ff82aa1d620fdc263062106c61c482df03be4264a3e81b083e70b141d682f082e71b9c0b941e786fe59020eec12101d906c6b2f89b2834b059429041738a7227d20a9c35f122905361898257069a082c00891e882671a9c19380f9288501560e280270186015202bc0b92dba33a202ac05700aa009c09980a302e605340a989ff03ba35e46b681ff0722007c29c82bc82a705340b981330146015c02a857f004e00e432a847f2686106c20c841d277a08b40a981a50b3e3ca41c896f3023a2404403829f27aa51c469e8a0319d5069645688af232a5bccbcd415380ae054c8598c50833b465447e840128e227e49ea4173826605cc07080270196028c02b80550afe27fc118803908fe35cc6bc83fd083a047400e9195058651fc6a141738266015401380cb014600e423f83fd07f6106c20e826d01ea007437c84e50e2e5034371415380aa15fc200811c8267015c013813302a605340b98511003e27fc0ff4173829a) (ReplayFast.packedGroup 6 0xffe00595f687fb002cba843f780165c2a1fac00b2d7d0f9e00594ba87c3002cac243db801652c21ebc00b10d10f2e0058ae28793002c4a543c780162d7a1dec00b16810ec60058c7e8757002c5e1439b8016342a1c7c00b16d50e2e005854086fb002c2a143778016151a1bac00b098d0dce005854886c7002c670435b8016345a1a8c00b1a8d0d3e0058d3e869b002c6ab432580163562190c00b16f90c7e0058bf6863b002c6a6431b801635a2189c00b19fd0c460058d928617002c6ca4305801635ba17fc00b1b310bf60058d9a85f7002c5f842f580162f72178c00b179d0b9e0058be885c7002c58442db801635d2169c00b1ac10b3e0058c8c8593002c5a842c18016347a15fc00b1a650af60058d348577002c59742b980163262153c00b19850a960058bb0853f002c6524295801632da144c00b18cd0a160058c368503002c61342758016305a139c00b173909c60058c4284df002c6274267801631b212dc00b18dd09660058c608493002c58d423780163162117c00b171108960058cec843f002c60142038016361a0f9c00b1aed076e0058c0483af002c6cf41d580162e2a0e9c00b1a1907360058cc48363002c6c441ad80162dd20cec00b1a51062e0058cf682fb002c6574173a17a146481741638752129a046c01b08fa02320b0c1d70bde0afa0afc00b038e35d20aec7650ece008a0a3d25f2cfa56f20a0d7551fc104de0058b6b16be0cf45a8413582aa5bda08ec6570f525b8a063c35d212d02ee0058d9f1ab234d444d8d9480f343a4870843121c500de005800d19da06f401b89ff194a098c03c8be8806f002c0068d1f030a35bc0de8be919da35dc6ba875d071202ec01b8d3f018b1c7c1d882c103e61a1201bc00b1a3e2fa4005818509a235dc2c18d75006e35a41618163071206743fc88ef2d8226cc9638a472b9e4ccc83786e705da06c201bc75d006d02ee005800d037a2fa4676800b194a098c03ccd1f030a0ec41728d74801b002c0e38185001a01e46cc879f037a300cae8800b074e1e7c0c28d33013e355c19282c502ca51fc38b88091bf2210c190820d0496561203cc00b038e06f4006879f00f228fc6988bcf13fe57448f08c8d1a2e031c0a54079801600343cf81bd038e061405d89ff0b261a8c26894b30da61b4409a864b0d1601e499040bb80161e7c0e380bb1b1a2fdc76195d11a9902ee005879f279a27fcae88cbd17625d5c64c400d801600340e381850176367c08e800b030a34cc6cc85811b260314b3687f9026e1704636413789a202849de8657268611d40ae40bb801a06f400581c7030a1a6c00581c7021602ec09b87432dba32dc5fb8abb18c2030c0028cfe826f002c0858a3f186e2f3c00287430296030c64640bb89a202849de824b0cae4d0c23a918301760c0404540bb80160c04694408b80165b746be400d8016071c0c28383037a5d440068d331b32300c6cf85810ebe134406280bb18da0d0c1e790e721ca216442d91950ff606bc04595a4818b002c699809f1332355a05dc00b030a0b0c4da80291a16057c3198cc2801b002c0de975107061d7405d800d1a6a366c6028c6f09a2160c1a183cf10b2216c87390e5232a1fec0d792c7011714542418850801b002c0de80bb2ea20e0c3a180c5011657dc4be83d32ca60b9c42d86e703625bcc5d8800d1979022e00581bd2ea2042c0458acf17fa319c0b880050281022e0058743037a5d442c0813700165d440a08bb101162f0a0a0c00b09a25b3c9d6871709ae04cc0ae8c2710b20d0cbdd4137837a13440058137173a0d0c2539323091a439209bc2a12a56037e0ce8858818b002c0858a3f179e30dc64680050116052a05dc00b2ea202ec69a8d9b180a092400582c3136a00a468686af02be331205dc00b014208ccba8838302161d0c0b9813701be354c5678bfd067a0c2caaa84d102e225f44a680bb018a573c0a081611e61037eb678581028e037c9d6417380160284ba882c302e65b3c0be8171049e494c99980df8e2e037a0bec00b02c62ec20b9c00b191a058e014815f81960f8c00e414780164cccb2e824f17b904de0058d31179e581468b4131a152475c87140df8dce037a08ec1bd180500de0a484d9275623bc47c88510f9e00dc9b240fb8016323466193ab196d03ce0058ca5298e35d2073c1db0a5a039c4f7844522ad039e2289618819f002c65297331a3d02e600582ba8163002cb8d4077a3be01dc8f4409f80165b7a04bc6572cb2500495e8516811f1cbc4d340858016310c4358c6e801b002c64c8c17001a3312036c00b0d71015e00580b080ab10ac04740278016009a014c097005100de3778485090e24942e84029843e5bea013c8231931007e41489cc801b0cfc4cc400b803e003400595d7001a01541b1801e801b015400f8027010a00a401b879b006e039c2bd811d001a00a45a483a901ce15ec00f802704d223f490f93ad139e2d1c38b868d077e5a0c10182bf02fa02e457e4037804e003400f80371a420a14aeb8bd08053007c013800d05022d5469184f72bae2f4a006c05500da197c013801f010a003401b806d0052039c29e857b004e007c02b811d053e575c5814057801a00dc03680290ebe0e24073857b0caa015c1d48abd183e5b3c3c2868d097a144c367866d128a390202bc00d006e039c0368029004e)) (q (ReplayFast.packedGroup 6 0x22e3d4854e808b1d7c3ae81d680670e3c47483210492003c164402b8382011402b817b2a7e00ac1e08f6d0e7619ecb3f8ab3034221d407e8103093a1ea432b80e10116415c04e80e680570704022817b112654fc0df85910056175c956872d00662b5c13680f307b6561a019c02b0bae070402280572a7e06fc019813101e500ce0bd802b122201140e0953f006656340c54033838254fc0bd802b122200cc2c892ad0e9a1d2426d82ad02fe01140de80bd23fe415c203808d2bc2029a046c41f011a066205ec50d032e039c46d825d2b1a0a0203cc2c106365b7416d402b821205ec01587bb207a1012015c1c100561ea42bb81090066011402b808b02f606fc0cd80790aca11f4a09817f26361d3429284972472039c05e8367032e0ffc09e809d003901e60e0802b0f5215dc0ba953f037e011402b82a30802228c0848033011605ec44981bd0b22066c2b784e100f209b4011836501aa12ac07983d510b6217c8ce87e901f603a405287570cce195c9ac83ff2be903a6022817b0b22066c3a692d302d2068ca6080db2ab901e60e0802b0f5215dc0ba81090066011402b808b02f606fc2c8819b0c961d5c9698301034603a404e83ff00f1068e25986c1110905d6084802b0f52070402282a3037e068a05ec0bd225244ac226912c817b02f489e8443228902f62238441227d00ae08481c1008a015c0bd8893054654fc0df819b04ae195c325920712f60ffc0ae802b0aee05d437387550ace11ec969823721c24f3c873402b838206fc02282570cae015c1ff81bd017a00ac06a961c817b54fc0e081bf008a195c02b83ff04b225ec325817b11261bdc3a5826d01a202f41ed831704f1095e0848045038205ec44982a3037e4af43ad825701a21c0c011836529961b2c1b483611f86476c24e88b484af1d6c0d1c6e702eb095c02b81750582068c15f425786360c2cbe5831082eb015cb3681490ffe1ff43fd88811112216c0ba8c5d03460d320bac17505a5068ebe580ba808b068c02288df0213195420c81090996253a0d1d53f037a070433d8ab3118a1ea419082c92dba08ba022c1c1037a06b4a9f82a3037e0e3c1c183bd03aa05ec2c883c7008a0c849568a1f0e2e0b2409b8c5d058a095a022d53f037a0a8c0e083bd03aa06fc1c780450ec61ea416483e91502375c15d4045838206f4a9f82a3037e0e3c1c183bd11d208bcb6e82c92ef22b0c022813f03461fecadf4045a476486c0bd81990612275c052804506060d9c1ae9626814b504c3ab80a50ea909661378271050a0964b3681e7a376079a19ec2c9001e0c8213cc35b001e0c7212bd51710b105161c782c9077a0f1c124837f028a21742ad413182f6224c1a795d7044a164426d92ad0dd60ab4396840d04da249c13783ff041e04c205ec29f0bae0c6c13c82a303e61d7c72e953f058202f41c6822526ca0ecc13187f9105e4dac3938257069d09fe30c850e84f306f41c74269842a10dc7a641b9a0de06e4b958f12842b07bc108844d086a3d0a108c451089e148a0f7c3af2f26114c21e916083db44bc8a0848b1f3506ae0e38004828f0ea40f6965310b61b9c8ce81470eb5060e1d493e882ef0cf4162821104f231720bac4c107e602fc24884fa81c3060cb61801c819b03349748f22819b390c224843d21e9032eb8880cb2202114c88140cb887a10fc88a40c380ae0a9c0c282ba81371ffc3fe882b107a09fa042c289010a09d2032c5d30dbe0b6c2e681f3071e0e44032809b02f2303c07e810301ea066404180bf07b1026e1c8968705cd019606d8c0f05ce03941128269077e4fe2027c383074654cc10f40398bea17ec36a400593fe0012004c2d12a21001601c8185009e075c0c281bd043e0f2c004810b01860d2c1cd800504cd013e01c8383037a0ff400487952acd00e60e281f3030a07140af81bd05ce002426880c306961e54480880724a64f54b2294710e2e1a340ad80db096a4b8c19b84f9069d00260de81c50196061400482e702be0b04b6e831b13fe07cc1da8585018600dc04d80e1083e093c3e4933328da1b9c336804e8013061400481bd043e00e40de81850012087c1d382bf01960714006809b09a2136c20f817f02b606040ba8043069a04ac62e80db2a0d00e60c2817680130e140e2800d0b1a13440de80cb13fe030c1fe84230072136c559821502d6107c210815b0f920ffc06683d30256216406d919503560eac17a800904e500e626881c5001a06142bb81ef13fe100403281bd07fa0e14065826d03b2192c367868d00721c5c3a4873b0f06241c3e883e728760ffc10a864e8073192c268818526121d5c12985ff0072039c04541ef8b1a032c3b2872d09c25c4c984817f04a6010c2ec844a80cb13440c289430c32109c01981ef011624e42bb8529158601942128715261208542ec84e10086112e441812a884f186424c89370b9e09b2210c0cb014229ac3e4841e82ef0c440bb82be883f136c2fb423785a6062c11b94e506a10676112820f069d022e101808b03390856065809b84a6026c3e484e3013602540cb812327c2259420f835f042a0a6a20fc35f2c250b5616a87e0883b0004188440389a23a821f3c3e705ea0f4c62e84031c9a0bc220dc467008e1022209d18300024b8a005c00b0abd061600581848807002c3a8440180161a6a1f5c00b07d5) (q (ReplayFast.packedGroup 6 0x24441b8017136e0e7403883c103861a1c3d4823123b6154c0dd811d0065024611780710122075400b8025071e0ea409886e1059205e41e096cf275a1c5c19a835f181e312405e4091ad460092038c1bf0049005e15d8025002e376c06c879f2d460ef41e3809f0eba06fc1c782dd2a920b2200bc02503aa01c40df838f0752029400b82490186024406289c102361c5c9ca822e818b0aec12483a9121a0b22061c8c50d8e0cf2052c1d5004a01c40df838f078e0ea415d80a5026e0d0412480c30f6e0242061c3c5243605eca1984e704f902960ea8025037e0e3c04f83c707521d7c15d838d014a058cb8f9323018609eca9640c3871a035cb20950f059102960ea8025037e0e3c04f8769078e0ea409882bb071a0d841cf81832ca61c5c38f86e7022e48ec0bd80a48163487c0604071804a0ef40df80b0804b088c0ea82e30396009403880c30576174c09e40c3845e0f2409e83b7023607a4164407185c6088c0ea83b50396009403887b507220f7c1b380c3153e0c8406282bb01924b2c1318679132d031617181d5076a1614038951d078e03ec3da9559018a1c5c06d40c58f6a031207dd23b05aa024409f82ca81b709fc13684cb0e6e06b40d28090818b1d543ac86fb1199030e0e582e3004a088c0ea83b500e254741e387b507be0da41b3839105421d7c16486af018a0b1415d809101660924ae5833f041e472419080c30e2e5a2440b87588187431424c85508167195c95e875901f6081a038c39507260aec35782c8804b072c171822303aa16141da83bd077228c411787b52bde56a448f82c905760b9406492cb0cf20d6413287f90ff61b9c01287552cb20f1c38b8249067e01c2058c38f2f120aea036d66d238a1742012c36106be0ee42c283b5232a23f40d7947102b6036c19a8eb126dd003e3d78e488017003c04f806d00ae002c1ce80250f623c1c0594025813e015c012808d87120e0c1604025813e01b402b802507fe0a14138826f03ce383a012c06d013e003c02b83ff0216002c343802505323e1484c90eb091e4382012c3ff0d0e0e74b33802506760a5c114826b2d8a369a012c39d00961ea4ba2400b80ae042c005802507fe023404b80d5017e02c4778908326b20814b9a40b1853e523c15c40258016015c08580d5017e009415c82cf067e3e12012c057017e042c06a87b1072e5c9c0058ef1071a1ec41cb97271ed606fc1f28f8505e2052c1208c568017015c142827500160e1c04d8025037e0f9412d827306a60a0204bc09b059d009e013835a811b02c41c482c080db01b4007809f23fa1ec41f280570cae022c10b406d813e003c03681bf00561ea4abf80bf0ff223f408581172bb6015c32b808b012e0b3c1ad82bd2bba1a3404686cd0cda167204bc3f5012e0c9415c875f13e2098413191e706c5025e3fd94fc80db027c085800f037e00ac08b95db069e07cc0938e3d0ff1003e04f806d001d01c648088412d2d01b604b81bf00da0afc1a6807105b5025e085821f0396195c03687b5012e030c1038759257a085c07dc1f511c1030e03682bf07120d3417f959b28fd025e3da834d075a01b48f0891f012e1ed403691e103ae161448f82a70cae59643ac92bd0e2e0004b97940b009f55bc3fc868d11fa1e22007c34d013e099c03682bf067e03ec00787b507725bd4b3482a6801f0d34061821f075a01b415f833f05b6013c17f800f0839030e03682bf037e030a07dc09f04ce03ec0b481bf043d05a6133839b07c20d3403682bf067e0394a6240fb869a01b415f80c385b60dfcac18e7c80db042c036409f82d2030c09e82db045e0d343cf81d702ea027c1a582a7037a224410f409f818608bc0ba93bd03be195c0b4879f03ae04f416d834d013e0afc16d80fb0d565eec38b885b0eae20ec37381e482eb030c0b4879f027a08bc16d834d04ce0d042e2839b03ae0d3416d83a3070606f41e8821f10b21614502962282d3030c09e822f0e460e6c16d834d037a05a41338341009e0bfc4bd94e482d30284125865723be11fc0658202827b030c0e2822e8187030c0458185057604f411f80c9030a0ef4131859d0cda1f8a09ec18505760f1c1648387030a0e5c3d891cd077a009413181d525961d7c40040c3830a0f1c3d480c3026e56c438388a905764cfc19097d501aa032447f81ac818706141c787a9030a030c164813d12a218f43738a81064104f60c282bb0f520e8c06a80c9121a374c12481770cae5ac419040c38f520614ad880c30e0e22a499f832101aa0324bea81ad07e63e5a098c58100560242093c0572d6e0b0208ac02b0395042602b8078820707bc10a821104d23d0207ec2670e8609d207dc1bd043d030601581168137007c04d94730581026e00f947301365f74416409b84ee033c060801f0136052418d826f024e209c3368aa105b5026e1c3809b034d007e00f8057021654141ff401f84ee042c02b80d507fe030407d8dcd01fa0b041d281cb0f8a007a07ec10b04ee035406080fd04de3bc484193590a7503f607d8263018209dc08580d51b9a0e944f840fb8502052c1a18224803f0304131801f050a0b041c081f704820f6200fc2630182007c3f38831022a0aac11d89f104dd03ce90397d281d3038411283b303e503861d483a503a502f61b782d7052e0a6c025828c811b098413191e70295) (ReplayFast.packedGroup 6 0x41601e860300a6255495c91ff016a086c07d81170416046c20581c100fe041208dc0af0185045e01e860300a64ae412680b523fe02bc4aa80d7043603ec15a82b108ae4db417c8199022e06f409584190029045e95c807f002e102c0e08105883212a4251813b031d03ee22b86ce81af4d0c01e8053257203ec06b8603049a066401e8053257203ec03f89550366220c26d84fd09be063c081c32f0ead03ee0578571002e03e402980af0ae2005c03f91df0586222a057c03d00a64ae48ff84570c06093408580af1e0a482c07d810502064bec441410581f601fc0298603241600f495c862f049a47fc22b810b015e3c1408291df0586103c26e84ff004612b40cc94cb051e2ba2082d2b9056e16d40818199029e0412081c1b3110615c401281ca81f7180c029920b007a4ae412691ff08ae02bc782895524d250d402b840b01ce0adcbd781570b6a142a073d2752425036e159832b23bd02be02980af021649b2057c0e701b6042c01e80532572180c126934303324b3c057850281cf014c301824d23fe115c4aa80db01ce3744a1a94a481cf12a436740db816a014c301824d23fe115c28f842b0466255407380db1e49039e05a8603049a47fc22b851f085608cc0738fcb00b206447fe93030fb647d42f0837281cf02d40298603049a47fc22b851f085608cc4aa81111f9e036e90584e906e20dca06bc4ff1105033e6258149185d032607384750011031e24694f2818b061401940c3800a005a05bc36d29dd02ce2398103001100e601c8408812307b47cb84891f3101c623781fd001100861f980098042002405b80210012042c0388d6501220b4a038c00900420b4c68a802100120b4c03881c117c501c6010800900e2357c059801f1ac502ce05980090042344c16940b380120084169858701862d942aa96651fc101c601080091aba02cc03880c316ca031c0ad80c51202201ca548ce724a61c5c94f8d19003e1812062c02100123574059807101862d943fd940b193e002401087fb0cc20e6416880c505a5031e01080091aba02cc03880c316ca0b4cb2288070ff6502c3308c9f05a20e64062d3bb249e358a059c0210012030c5b281a905a65d5c68c93bb0166358a05bc0b705a5030e0048021038e0b4a010c1c9038a06b4010838d2b36072406181c90f6a06fc17d81c5035a52a40c583b92d510246004809081873c440d84021804a05f2004c00900424fdc2c540098186031c06280c900120ea40cf918913ba19ba062c0c500122ca43a180c9819e0322004cdf1001203140678b7700425b7468a8b7080130314010800903822c0a004c00900e200840628b4b019e2ddc1c2955528da4ccc3d9866d0dce051c7268341162d00260628b4b0732033c5bb838507520022067cae10041032606283a92b0e2dda063c0c50752031cac38b02818f070401040c5838e008606281ad2b0e0e8c1d483a5074e01c40d8818b00420bea062c185018a06ac0be40c58e86080a061c1b10382030c6b281b117ea071cb828b78818707240d840b78392071c5b240b382822f8a04bc555256d022e2c38a72803f1da400f8ae10015007e045867d0d061ea40ff801f0ae6022c3d486c50c82034495b87ca803f5c940c281cb0236022c34381850cfa1a0c1e08179026a2b7406882212792007a045c7a9023602ccb9286cd0cae022c9ac8097030a007a04bc0b30f52133c368401f81aa005c05f8f6b012e033c7c28343003e09d2059c7a901662b840c280b70caa1adcb57808b002e481c06a80bf1f0e3e242448f8e816f1ea43ad92bd016d02f6247848d201502ce05986f7016f1c0c1b240b38d761ea43b48e6518aa061400584a1181e072a058c19f0cdd024671585b880e301c469c81c906a101c61a8807103822f5a038c3a706a2561c0e38b5880db101c7288404809f3ec411e88ca809700340e540258f6a0092019c057002d009604f8f11006601c402b8395203a002c0df95ef2dea074c1d5836706d20e840368585004a1c5c56b8091204e031c05b804b258e013c104409182161da41f78141053901c61ca901d2bde0d8a019c395203a002c0df8f1100660bd40b7832480673c4402b8395203a002c0df96f5012200cc03882bc80670da41b38395203a0a84005839100ae06fc32b803303b602cc17e975728fe0c2c40380250eb6467495e86e70ed64a24336956e8067195c1b48367072a407402b806d004a4af456b88e1006502460df8395203a3c44005809104e605bc12d4091872a40741508057012208aca5193630a39024610790b880db0e5480e800b037e071400b8057016201b417895ef2dea02440a540b1837e0e5480e81c5002e002c18f95ef2dea0c4c048c369012218ea036c395203a002c1c881bf2cda01b40a486ef0ff21ff43369195107a57bc81381df05ee0b1417a94a906c502461ca901d001606fc3368091013f071400b409180ae01c4036816f063d01c60b782f08067002c32b9659257a1b9c944944d2add00963ac96890cae205a010c1071bd1005e01281bf004a005c019807103aa0e3c1c183c7013e02c409b83410492195c1f181f126f6008420788d30cda1dbc04888ee8163009400b803300e207541e3838f07460e0c1e980a590b2024647e80b080e30e3c1e3878f01b21e7c2cb89271cd6092438b83412a920512019c02502f2)))) (q (q (ReplayFast.packedGroup 6 0x37240cc4019809e3c24018800720360064017804f1e1241c422c906b031e1d2c83c402fa0e2013c784813502660024837906d20d61afc994849d20ee3dac7dc909d005e02ac086808920b21f5415480ea8033013c784907100323f8c0bd804f03190136838804f1e12001c80d805b20da14640a04019809e57f4003c04f1e1200c4838804f1e12034c8358009009a41cc22e906f000e122c7b5400781ae08cc838804f1e12034c8358009009a41cc22e906f00fa00d408180ed0292226444b91d90fd6233c960814f20f216cc2d885e720ea001c08581111f7206cc93d84ad05421a4c83b40078c4201f40278f09006a41c400485071c46084c003805900ba3ee482c80db003252e4a1f8fe3023e0ca415792f7002e0dec16f81c90eea0a4c1cf40ed81da41c2081d071009e3c24069906b0206002206bd071009e3c24069906b0012035c081c7db23ea03b40a440d7a0e2013c78480d320d6002403e804d20e61174837848b1ed6511408581111f7206cc256801924f641dc7f182a109de052444c889723b2233c8e585b30b621a4a069c04d20e6013c78490710bea034c06b8135026641bc83692dd093a01f47b58fb92422144404492070fb613a48fa837c81a70134839804f1e12034c0278f0920e204d4043906f099e134400b40d7809a41cc0278f0901a71164018c03120d901360278f0920e203ec318804d20d611c406480d301ae2114464929b009e3c249268059093a3ee206bc04f14bd034e318804f01923c2483880fb08e218240bf405fa53623247b4404d809e3c2483880fb00be17fc83482471ed2013c784824720e203ec018906d08ae41bc46388c923ea4a6c06b944509d2044c905804d1ed5017e0278f0920e203ec31890790bbe017c836845700fa41a412f824701a6416408181b681a7013c784907101f6183c0d7935080bf013c0188f08809f013c069845b20da119c839860d00be051483840ed89de06b2069d06b00be013c83880d320da03b40a2c1a700be051402740ed809e05f483580d308d641b430d905904a206540c1963b01d9034e027846120e641c40cb83d71fc5017e28880d302fa1444076906f009e017c836845b20d6122cba18f6a80bf017c838417d809e41c4234845f08ca41cc836906b07ae3f8c0be9071009e11a4839846520d6117c836860d07ae3f8c0c9901b02ae01a40cf417da0e214640c9901a809f41c4027906d026241cc08b84b920d5013e0279073031205f4837404f80e6013c2148511031241bc24d907720e204fc835804728ca41d4268803f014e13a4119837d23ee18da027c18920de41c4310862f20e6416409f819520d6406ca3290750bba013c8344189a0e2010c077906b1a8a41ca02fc519032a406a018d071026641c40cd80310466062c0d44031a0e200c480d8519035100c60c4819100be41c47f1803100aa1f6c8fa81ab20f213c40a441ab8336020c206874b016506260c4906b08c606aa04bc097103506ae83881a90a32406c0cd808320e641a412f824723d641640d581af91924a6c81481ad83223f8a0d5d071117641e43a4907c8353017c0a09070834f21dc8fa8156834b18340d1c157033f3f040a3414182ae225c9228140833741c41f5907a831f13b496091cf0291062e28c901b23d636b20c4c40d01060fc4238817d08d9060e309861b20ee408c82c417f893641da0bec6c920f905ee07d800920e62134835417784ea096c2e3826682df1d6c3ac816f0da5037e06f8f9282eb1d0c0e6416f8db60a1a036c04700d905a687d9103022e44520b1d0f9026243d20aec42b0c69056e215838a82af10ac1bb415188560dd20a7c42b07f105262158372828f10ac20a41458856491a0a0c42b082100262248008827f111c0044087810e002209ec4c1001104ee2228008826f110c0044135889e0022099c43d001104c621d8008825710e40044129886e0022093c435001104762198008823710c40044117885e0022082c42d001103ee229800881eb114400440ef889a0022073c2d10311013e307804e81af114c1b9400d879a0032069c12903b9033626881328197080417940c58bea106a05ed3bb018902d60ae8544815f405405e8f5c80a7002406692070195010e2208008807b4cc403840238e5a223200ec4d126550056029860300fe47fc126845701ae00548ef801d0256482c01182c30085008e00a92690c06014c905801d016a2554073869c803b00548ef80d7015e014c95c91ff08ae18bc03f89550c06005c2c4803d24161b3c25b85650cca008c16c847d003a034c93a832d02a20a2c10540d385b2180c029920b134e1c046d5820b11b20cac145403d815e005c2c4860300a6102c01e92b90c5e482c34c802309ba4c3200ac0d7015e00f402992b923fe115c05a8603049a086c077920b01a6198c00a80170816162428040158c06014c90581bd02563744148869d02ae1a2c47a801481a7180c02991ff08ae035c07780b5049a034c0958dd10522106422b824d025606f4905821b002a50d2069c05323fe115c05780ef12aa005c2c480f50522034a07ac0d72c4202bc00b85890c06014c205803d257203bc905862f00fe007426f856f0cca03d425d850a81df00f4301805312aa47fc07d824d022e082c08d840b0b1204140cc811d094603ba08ed2b9049a06642c484a30a05) (q (ReplayFast.packedGroup 6 0x12d201cc035004a015c08580592a3a00a4353869f0d3200e401e9023045a4d5c87680031e0a01e405c403daa3a0d7c1db87b511820ccc476815515ae014a01cc19523561b62014c02500ae00d402a87b50cae018c69686d32d8e0164014869f0852038c01e809d00720172031c7b50cae1b4c36a86a70d3e053202ac035037e01e402a802500c31d0c152405580160c3c04a9725006900960128034808b132c74c403580ca03441738045016a09bc00f810b00ae0ffc02a8195006a127c01591b1053a4cec0ce8173217d00d603280d105ce042c031805500c206540cb8045016a015c1ff801f008a09bc01591b1053a0674a518035217e3fc486290c102e60db41eb824d217501560658065003e0b6c02a84bd0cfd015602a80cb00ae02d403280d105ce011406c80e92cee475c003851e81d309bc00c909901d5036602a810b00c6015c03280b504de02cc0648413213204f40dc405580ca03441738045069e015c16082c5016a0ffc00f82db072209bc085805500c5032e03280d105ce01141a7805705820b1405a83ff003e0b6c1c8826f0216018c041808700ab132c32a847508e60fec02a841901b2383caeb829d0ff206740658035107e0c8a068c10b2625019605a8065008a47f2032c00b070a019402b83ff2919019607883a7074a0e8c0328ddb27820bd205ac0b50f3e034407480f187fa01141fa40e9ab0e03468fe80b50f3e07cc00f8045069e0b6c085802b053a5b4c90f40b58216072c05a810b00c6195c95e875915ae007c02280d900560d943a385c90c561a2c1f19381080e017205ac10b00c62b5c32b92bd06ca1b32052d0e505d6443a04dc8750045025610f804506990206271881a8067193436186bd036a02d2011c0230302026c68940238302008c0198115012a02840528197024604840c3825301fe4f441b48080814b0454050858d06de0b5c129847d01e24ed409284b3277e4b8c566403383021cec0a9951c804716340c0803315665b1c39d80231126229ca0981530a621d54052856912560c1c33d403381a20604559873b26120664074803302b2415c00c40e983021ceca0981a1084a224c5668ab301a216349df822d0cae139c3ab91a5019103460158138818304d409380431e6902ee89a80c5224d029606891da8043008458c407d9a5a05ba03cc4d1099e01e400b8025017e01f203cc4cf00f10236140814b07621ed41f6407989a24c4a032c3ab008a0d8a025c04b008604fc884404ba1ee03bc87d4045808a06fc0254045837e011405281bd00f20192022c1bd0066023400b801f008a540407480bf01760afc15382db0c660e6a05dc0e902f20f0496387f90ff620bc42d80bb2a56089414f81f903f502ee96387fb10b61ffc41580e9057a07cc0e981cd079e0b840fd40a580fe042c0df80638202002c01981cb01f6018c15e82c106b60294a954063802e040400587690212040400587690066072c07d80bb2dba0c7403180c082035414019801702060404160814b231601e4167410386360c4c8c580790529040607d950501d200cc046966d0ff6216c1ea8017003e042207dcf1101da57140e540ed800a03ec3cf928d2a8603b4201836706ba195c3a588d681f73c449fb95c5009600341a782e706360c14bab82c081db13441b540eb9e1e000c11a8f1a81c347dc0ae40db839a096c0f082bc81af43f488281172235035687090e3022e439a004c00922a23cdc099914880130354004811d22bd035679f81171e8d034e1df9183095e21c2063d52f066102de84192a3016e4d4a048c1ed018e0242061c0c322b645d409d8f4e8187030c8aa81351e79030e02180091e9502b67e58fc900863f3200cc01921f2441c09d8f2281371cec45340938096026c1fe8079054e087c0eb838302025e241cd4079812601e204dc1bd0065024e0de804b181e041c0709587002d01e602583fd2b0e030a025c04b003e4f042e683c300f1012e9fb96a327820f0c0254089830a005a00ac0b3002a032203fc1bd002d01f606a805a80bf1e84a05405d82d2058c08d813f2201016e3da8f9480b3007c26586550f6a379436a8d2d02de2b5c1bc405581360a7a026c6a72c150126b188fba807b097412f9183007900d60f9871f069d00c6410889e8033006409a80431e390066790800921ed001e0038f21026643fa003c127026a3c7a001c04f1e12001c80d90690032097c001830f062a41648eb80308007013c7849069003241cc123907101f6001c80d805b0006015400c907320d2013c784907101f6091c02f4003809e3c24834801920e6091c83880fb000e406c02d8003006a41ac017851920da115c8378f691186231c46487ef10924a6c0b38347068a51141bf81112b3100be9758156803341a40278f09000e406c02d9071003241ec31f83eb063241b4017815708b2117444b889f20d641bc8d187ef0fbe00d40498ac102da084c82c8fe3025a044c088807f1ed63ee402480ac805f41c40278f09000e406c00c907b07d641b48348319026a0024837906b265212747b58fb9021a00bc82c8255066e08ec13884d5162500bea7a9183255a481a00cd069009e3c248388019046608ec82c802f02664274836402f809e3c24834801904764164119861f20e2001c026845908ba475c971906b20de0cb40c790790be61b6c0b0848b1ed6) (ReplayFast.packedGroup 6 0x3486440438fee010ca678c708087475cbe58b9f0b0a010c18a80bf1efd010e1c18b9f0fee031a019c2e9185a30f49548c47017a3112015cfdf1fce3fcc7ad8235062a02fc58940218056006c021801f001601cc01c80a70082008c8eb938f032e015c0ca8011001e41bc057804309de00847c0848f21a9008611a8021188202fc18a8f668057006c00f800b00e600e405380410022003c048401b8832002e00d8003032a000400d8099263615a42b285550a66009c30f84690066002a00dc1952636155400d80550e9a14ca00dc01b000e00a601580ef005100ae015812700864532015c02b22a5006e0ca931b0aaa009c005804b009e04fc8b540138026006c0534039802200e2027c11b022e45da025d14f009604c48ae4039801e014a015c11722c100a60318131027e4522007c02b032e01440ca8015002e007c02d86c30d6e017423080230052127c00786c300b21d2c02e807b08c24fdc01c8309009e073c0328fff014a438402190e680cb2c445c98c39187602c4617405b803a1d6c2fc807c80af136c02d40518056065402385fb2416093402f402b80ae0074015920500a219544a7852b0eb1015e06486c300ae030a028c0512405018e0319151229604a48ab406380c6457c08d916c80c7041409b916480030204000406180da000202fd2d10001017604b800080b73dc4000404980920002007c00f00010166045800080af1324000405595b60002029c73d0001012e2d58000807b25fc00040379a2a0002015c949000100a64398000804f161c00040258ae2000200fc1c7000100763d98000802f0724000401583820002008c4cf000100363d58000801716bc00040078b5a0002002d1f726a1000e00084190b49000600f8017000a00ac0058015003a0004b3f80250016005400f801709a2000c8478007001a42cc051803c801b423c32a92a30031001e84792e3000e01c48f68011287d001e1419352800700940058015003e005c26880890006009c12182410052001c79291ab0c525012003c00b002a00a4971801f002e000c01380250482134432a800d000e3c82014c003004e009411a8241059a003478740258056002c00e8001002a007c00b84d1004a09bc139828104ea037c12d400d802a00ac005800d003a000416886550c824cec8d58029006e1d2c1aa80d706ba039a01bc3090326189a014c74d0e9e2502013c003006e00a478d80270caa4cec06280d4804f007c00b84d1004e007c00b80031a4a00a600f801709a2439402590e901ea0914014404b803e005c26890e50caa04d48734037801a00544d8401d801a007c00b896f01d9003600693f7003e005c015800b006d003600a802b0016007c00080172cfe00da005c04b003e005c268800b0c8a014c000801d0c961a9c07c8feb001a023c1dd401d803e005c005801c80a7007c1ab80168097007c00b800b09a2078c066400d803e005c26886d10e9e1b3a005c015003e005c2e2809b003e005c0e293c1001600341c8802505ce07cc1da85850cda0334051824f0edd00360258227077e007c00b805300ea076400682d928b9014e00f8017038a4f04005866d28da23bc01281752d060182025c01f064e005a00ac01f002a005a015c01f013d001e0038f230256440200ac4d101420052014c1510fb25112000c01f002e13440158001002b5bec9de865700290006015801f002e134400085c52b92012c02985a72bd6195401480ea80a70094139827104b65814144404b803e005c26880050056423c16380188057007c00b80050002028402585c509a25724051802b0071012e042800a8057007c00b80a1016d009e87290e701de43a2000c01f002e179426884230b1a0014000802700ee477c812929d02d5009e00f801709a2092c013802b00724a8c847803d8096256a01cc003059a12e401c803d0086439c11a90b0807b18748724039a1c200d611a90aa805700648ff80eb0b4e00a609a9608804f007c04480fc8003179426885c50d4e0004050865701e60322005c00b003e005c044802702be007c00b809b0019009e005801f0112005c049815e804b01fc00fc01f0136009a00fc027005600d43da8029004a015c0298003017201e400f83b90d4e1ee431c401f806a00a402b8025004e00ac0298003017201e43da95cb003e1b4c32a802900ae0094013802b006a014c00180b91e22036c2c28079021600e4043808d01d60394b0584b9015900e6014802504ea017c140401f8052009cae5803500ae00940158053000602e403c858d0d32007c02c864b06ca159cb8984e1095a15b400c92dd1e09007e01a802900ae0094013802b000602e400f8f11059a05dc1404027806a06fc00f810b053a00a401a8f11004a015c01c803d0d1a014c00180b9004e1a1406d4053806a00a40128057250e014a01ec0350f6a00a401280570aae00f403c80b9000500f601a8029004a015c3da85570da219b401c800b003e042c14e803500523c44012805700060e4405c802707ee05c40b2947f1b1e201c3fd919d28161dac17782ce807300d43da8029004a015c08580590072155c00180b900f200f49418053817e016a01ec7b50da254741af801f053a00f4069821d00a606649ae801880a70cbc1ee403d8f6a1b44369951d06be0edc01e88c1066623b400c84b52f4e4aaa01ed2e31306))) (q (ReplayFast.packedGroup 5 0x4c02f80c5000a0004003800d0a661194007805d002e436481890d70bba01a4306814710f223240ae4017802e434c81980210b6216dc3a490dd02ae0bb427891628043069c85240178c1a055c44b889d248a23240a38069206a17740ae400d9fee3f6c7fc8069034a04c2003c195003e00e40018013003500060028003032a007c01c801300be03140cb8511000e000485f9005208244cc8a28537025e01a4306830f001900060ca801f0072000c0098001000e02640548005263615a402f80c50a660fc40cb8511002e02ec8609007208622cc29b812f00d2421418792d9039e00ec3444017832a007c01c80030026001400b90bd0037068429b4017832a007c01c80030026001c232800500be065c288860d003614dc18785bb12ee176c00b9143208a402485280691ee5005e30681a500d2005c7ee401b8a2240bc03481a4800f00140018195003e00e4009805f018a008c29b90bf217a04c48604005800a186c03580070a22068c005c003032e0182002c003032e018400580070006065400f80390026017c06281970a221194007801b20964134307823d0bba00140ab401b80be03142888067062a006c808812f005d006e7d8803102ad002e0038195003e00e4001801300be011c1f881970a22400c81f80bb0c1e002c232800f226e177400b85bb2271005e27880e102b5002e99891a5210244e411c8480800f007c01c8003002606540cb8007001644ca009c04700e6116c053400b808e009c288800b014e01bc03980c5234a412480791652532459a005c45b0a6a412440e900e800f000c02381950a221034035861b00be0314005904120a608f40038465028e003c43c9055119217749a84007a0a6103402f91a502524144003875a8017000c0ca840d00be031430d806b032e14448738417062a083443b887b061a20840b6930b025e25d2001c0110006003c0058039032a007c4328013002d000e007800b003e000c00bd6c501ed000e0ca801f0072004c00780170d7a000a00bc05d08c21b52006d2a7028d002e01090e10042007c00580730072006c0538041005a008c8eb938f032e065400a85110056003482e901f1ede0744033812f062a05b43f887f50cd2207c0558fbd2c1612b415090930c2a0862006c01f002e00540cb81950072006c011800b0042015c9c791d700e6029c020802b27ee00d41748073014e0104016938f006600346198b1918960c2405e86e70085003603980a7005a00cc17481cf010613c40068b15019e2e5c1a480bd0286211c4258c511026037408c81ea801b475c03980a7001a012c58e8af7163e0e44555404ba3ae00340208042801b) (q (ReplayFast.packedGroup 3 0xc0048007000a0ce43ac40078006007400a801f0002195c99d8049009a001a001c001001a002c0018037240d002e00e800b0031003600e800101660324005c055004a245a000c0010016004401b801d001a0324087875a801b002c0088001006e481c00c400b8caa00044b04009808e00fc99b84070e1200743ad4007aef60152002c02900c5000e00480c10012000c79c81051e81000e004812b0276452a000c01f032a00e40018013000a001c000801b2195000601c8003032a007c009805f00164d0c0038001000a03140cb8511003643347fa905f247a20640ab40078006065c0308511032e0654001801f0072) (ReplayFast.packedGroup 0 0x400e803d000617e40224003803a0004265865500f900060088001003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37762 : (runProg 6 (evenMask 217) (s37762,get4 s37762 0) p37762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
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
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h60 h64 h76 h80 h88 h92 h102 h103 h108 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37762 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R (R (R Z7237 u24 24) u64 64) u88 88),(R u1 Z3 1)⟩,⟨Z929,Z4374,Z929,Z929⟩,⟨Z1758,Z5302,Z1758,Z1758⟩,⟨(R u113 Z2557 113),(R Z6208 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z139,Z3675,(R Z7513 u92 92),Z139⟩,⟨(R Z1117 u24 24),Z4528,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u38 Z1927 38),Z5429,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2769,(R Z6502 u92 92),Z2769,Z2769⟩⟩,⟨⟨Z343,Z3882,(R (R (R Z7653 u24 24) u88 88) u108 108),Z343⟩,⟨Z1353,Z4773,Z1353,Z1353⟩,⟨Z2179,Z5570,Z2179,Z2179⟩,⟨Z2982,Z6726,Z2982,Z2982⟩⟩,⟨⟨(R u76 Z548 76),Z4211,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1502 29),Z4888,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2394 45),Z5773,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3211,Z6963,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3506,Z7311,(R u65 Z28 65)⟩,⟨Z971,Z4418,Z971,Z971⟩,⟨Z1800,Z5330,Z1800,Z1800⟩,⟨(R u113 Z2604 113),Z6288,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3733,(R Z7550 u108 108),(R u76 Z184 76)⟩,⟨Z1148,Z4566,Z1148,Z1148⟩,⟨(R u103 Z2013 103),Z5457,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2820 120),Z6548,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u80 Z384 80),Z3997,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u80 Z384 80)⟩,⟨Z1381,Z4799,Z1381,Z1381⟩,⟨Z2212,Z5606,Z2212,Z2212⟩,⟨(R Z3020 u60 60),(R (R Z6821 u24 24) u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4251,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1553,Z5207,Z1553,Z1553⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5956,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R u124 Z3296 124),(R Z7000 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R (R Z7346 u92 92) u108 108),(R u65 Z62 65)⟩,⟨Z1003,Z4450,Z1003,Z1003⟩,⟨Z1829,Z5356,Z1829,Z1829⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6414,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u38 Z263 38),Z3774,(R Z7582 u92 92),(R u38 Z263 38)⟩,⟨(R Z1199 u88 88),Z4656,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u38 Z2043 38),Z5498,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u120 Z2874 120),Z6592,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u14 Z465 14),Z4024,(R Z7707 u92 92),(R u14 Z465 14)⟩,⟨Z1418,Z4821,Z1418,Z1418⟩,⟨(R Z2264 u12 12),Z5661,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3042,(R Z6849 u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4296,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1591 93),Z5229,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),Z6020,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3324,(R Z7088 u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3618,(R Z7494 u108 108),(R u1 Z99 1)⟩,⟨Z1042,Z4490,Z1042,Z1042⟩,⟨Z1854,Z5398,Z1854,Z1854⟩,⟨(R u49 Z2693 49),(R (R Z6470 u24 24) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z305,Z3852,(R (R (R Z7633 u24 24) u88 88) u92 92),Z305⟩,⟨Z1309,Z4692,Z1309,Z1309⟩,⟨(R u109 Z2121 109),Z5527,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),(R Z6640 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z529,Z4191,Z7770,Z529⟩,⟨(R u93 Z1486 93),Z4847,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),Z5712,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6916 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z894,Z4332,Z894,Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5257,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6098 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3382,Z7202,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3463,(R Z7245 u92 92),(R u1 Z11 1)⟩,⟨Z933,Z4381,Z933,Z933⟩,⟨Z1762,Z5313,Z1762,Z1762⟩,⟨(R u49 Z2576 49),Z6228,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3710,(R Z7520 u92 92),(R Z162 u12 12)⟩,⟨(R Z1121 u24 24),Z4535,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u38 Z1936 38),Z5436,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2778,(R Z6520 u92 92),Z2778,Z2778⟩⟩,⟨⟨Z347,Z3923,(R (R Z7661 u24 24) u88 88),Z347⟩,⟨(R Z1357 u92 92),Z4779,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2184 u108 108),Z5576,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z2986 124),(R (R Z6794 u24 24) u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z555,Z4216,Z555,Z555⟩,⟨(R u29 (R u14 Z1506 14) 29),Z4896,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5782,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3237,(R (R Z6974 u24 24) u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3528,Z7318,(R u65 Z32 65)⟩,⟨Z983,Z4424,Z983,Z983⟩,⟨Z1815,Z5338,Z1815,Z1815⟩,⟨(R u113 Z2614 113),Z6366,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z194,Z3741,(R (R (R Z7567 u24 24) u88 88) u92 92),Z194⟩,⟨Z1167,Z4581,Z1167,Z1167⟩,⟨(R u103 Z2020 103),Z5463,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2827 103),Z6564,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u80 Z397 80),Z4002,(R Z7689 u92 92),(R u80 Z397 80)⟩,⟨Z1400,Z4803,Z1400,Z1400⟩,⟨Z2232,Z5612,Z2232,Z2232⟩,⟨(R Z3024 u60 60),(R (R Z6825 u24 24) u88 88),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z724,Z4258,Z724,Z724⟩,⟨(R u29 Z1557 29),Z5211,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2476 80),Z5980,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z7015 u64 64),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3585,(R Z7363 u108 108),(R u65 Z66 65)⟩,⟨(R Z1010 u24 24),Z4463,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1833,Z5363,Z1833,Z1833⟩,⟨(R u124 Z2663 124),Z6444,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z3799,(R Z7596 u64 64),(R u38 (R u14 Z267 14) 38)⟩,⟨(R u29 Z1261 29),Z4670,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2061 103),Z5509,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u120 Z2883 120),(R Z6600 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u14 Z478 14),Z4028,Z7733,(R u14 Z478 14)⟩,⟨(R (R Z1439 u12 12) u60 60),Z4827,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R (R Z2268 u12 12) u60 60),Z5670,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u124 Z3079 124),Z6857,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4310,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1595 93),Z5236,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2511 113),Z6046,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3331,(R (R Z7108 u24 24) u88 88),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3633,(R (R (R Z7501 u24 24) u88 88) u92 92),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),Z4495,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1863,Z5406,Z1863,Z1863⟩,⟨(R u113 Z2719 113),(R (R Z6478 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z317,Z3861,(R (R (R Z7637 u24 24) u88 88) u92 92),Z317⟩,⟨Z1321,Z4704,Z1321,Z1321⟩,⟨Z2136,Z5535,Z2136,Z2136⟩,⟨Z2952,(R (R Z6650 u64 64) u108 108),Z2952,Z2952⟩⟩,⟨⟨(R Z534 u12 12),Z4196,(R (R Z7781 u64 64) u108 108),(R Z534 u12 12)⟩,⟨(R u93 Z1490 93),Z4853,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),Z5733,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,Z6946,Z3158,Z3158⟩⟩,⟨⟨Z900,Z4350,Z900,Z900⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5263,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6126 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3395,Z7206,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,Z7259,(R u65 Z19 65)⟩,⟨Z944,Z4394,Z944,Z944⟩,⟨(R Z1787 u39 39),Z5317,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2586 49),(R (R Z6248 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3719,Z7525,(R Z166 u12 12)⟩,⟨Z1140,Z4547,Z1140,Z1140⟩,⟨(R (R u38 Z1946 38) u46 46),Z5442,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨Z2805,Z6534,Z2805,Z2805⟩⟩,⟨⟨Z360,Z3984,(R (R Z7665 u24 24) u88 88),Z360⟩,⟨Z1362,Z4786,Z1362,Z1362⟩,⟨Z2189,Z5587,Z2189,Z2189⟩,⟨Z2990,(R Z6807 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4231,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5194,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2421 109),Z5842,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3260,(R (R Z6978 u24 24) u88 88),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3538,(R Z7325 u108 108),(R u1 Z37 1)⟩,⟨Z988,Z4428,Z988,Z988⟩,⟨Z1821,Z5342,Z1821,Z1821⟩,⟨Z2628,Z6396,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R (R (R Z7571 u24 24) u88 88) u108 108),(R u65 Z232 65)⟩,⟨Z1187,Z4587,Z1187,Z1187⟩,⟨(R u103 Z2024 103),Z5471,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2831,Z6570,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z414 1),Z4007,(R (R Z7696 u64 64) u92 92),(R u1 Z414 1)⟩,⟨(R Z1407 u92 92),Z4811,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2238 u108 108),Z5638,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3030 124),(R Z6831 u92 92),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4272,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),Z5217,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),Z5992,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u120 Z3305 120),Z7039,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3594,(R Z7370 u108 108),(R u65 Z70 65)⟩,⟨Z1025,Z4468,Z1025,Z1025⟩,⟨Z1837,Z5371,Z1837,Z1837⟩,⟨(R u124 Z2668 124),(R (R Z6454 u24 24) u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3820,(R Z7605 u108 108),(R (R Z295 u78 78) u102 102)⟩,⟨(R u93 Z1281 93),Z4675,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u120 (R u103 Z2066 103) 120),Z5515,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6608,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z495,Z4032,(R Z7741 u108 108),Z495⟩,⟨(R u29 Z1472 29),Z4833,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z5692,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z6873 u64 64),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4316,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5245,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R Z6058 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3339,(R (R Z7116 u24 24) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R (R (R Z7505 u24 24) u88 88) u108 108),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),Z4508,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1868 u108 108),Z5417,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2743,(R (R Z6487 u24 24) u88 88),Z2743,Z2743⟩⟩,⟨⟨(R u103 Z330 103),Z3874,(R (R (R Z7641 u24 24) u88 88) u92 92),(R u103 Z330 103)⟩,⟨Z1328,Z4730,Z1328,Z1328⟩,⟨Z2152,Z5541,Z2152,Z2152⟩,⟨(R Z2967 u60 60),Z6664,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u76 Z539 76),Z4200,(R Z7799 u108 108),(R u76 Z539 76)⟩,⟨(R u93 Z1494 93),Z4861,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z5741,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3195,Z6950,Z3195,Z3195⟩⟩,⟨⟨Z920,Z4363,Z920,Z920⟩,⟨Z1712,Z5272,Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z6182,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3424,(R Z7216 u92 92),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,Z7307,(R u65 Z23 65)⟩,⟨Z962,Z4413,Z962,Z962⟩,⟨(R u103 Z1796 103),Z5325,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2590 49),Z6260,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3726,Z7533,(R u76 Z176 76)⟩,⟨(R Z1144 u88 88),Z4552,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2007 103),Z5449,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z6542 u108 108),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3991,(R (R (R Z7669 u24 24) u88 88) u108 108),(R (R Z378 u16 16) u24 24)⟩,⟨Z1370,Z4792,Z1370,Z1370⟩,⟨Z2198,Z5598,Z2198,Z2198⟩,⟨Z3011,(R Z6817 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4246,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1531 93),Z5198,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,Z5855,Z2435,Z2435⟩,⟨(R u120 Z3292 120),(R Z6984 u92 92),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3561,(R (R (R Z7336 u24 24) u88 88) u108 108),(R u1 Z41 1)⟩,⟨Z993,Z4443,Z993,Z993⟩,⟨Z1825,Z5350,Z1825,Z1825⟩,⟨(R Z2651 u56 56),(R Z6406 u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u14 Z249 14),Z3767,(R (R (R Z7577 u24 24) u64 64) u88 88),(R u14 Z249 14)⟩,⟨(R Z1195 u88 88),Z4652,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2028 103),Z5492,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u120 Z2868 120),(R Z6576 u108 108),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4012,(R Z7702 u92 92),(R u65 Z446 65)⟩,⟨(R Z1411 u92 92),Z4815,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2243,Z5653,Z2243,Z2243⟩,⟨(R u124 Z3034 124),(R Z6841 u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u80 Z758 80),Z4288,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1581 93),Z5223,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),(R Z6004 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3319,(R (R Z7083 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R (R Z7489 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R Z1038 u88 88),Z4476,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1847,Z5377,Z1847,Z1847⟩,⟨(R u120 Z2673 120),(R (R Z6462 u24 24) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3830,(R Z7613 u108 108),(R (R Z299 u78 78) u102 102)⟩,⟨(R u93 Z1293 93),Z4687,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z5521,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2908 49),(R Z6628 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z510 u78 78),Z4046,(R Z7749 u108 108),(R Z510 u78 78)⟩,⟨(R u29 Z1477 29),Z4839,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z5701,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R Z6905 u24 24) u88 88),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4325,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5251,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6074 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3353,Z7174,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,(R (R Z7509 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1101,Z4515,Z1101,Z1101⟩,⟨(R u45 (R u38 Z1880 38) 45),Z5421,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨(R u38 Z2754 38),(R Z6494 u92 92),(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨(R u103 Z336 103),Z3878,(R (R (R Z7645 u24 24) u88 88) u108 108),(R u103 Z336 103)⟩,⟨Z1341,Z4769,Z1341,Z1341⟩,⟨(R Z2159 u46 46),Z5549,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z2975 124),(R Z6707 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u76 Z544 76),Z4206,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1498 93),Z4867,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2382,Z5752,Z2382,Z2382⟩,⟨Z3206,Z6957,Z3206,Z3206⟩⟩,⟨⟨Z924,Z4368,Z924,Z924⟩,⟨Z1736,Z5296,Z1736,Z1736⟩,⟨(R u113 Z2553 113),(R Z6190 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3451,Z7221,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,(R Z7239 u92 92),(R u1 Z5 1)⟩,⟨Z930,Z4375,Z930,Z930⟩,⟨(R Z1759 u102 102),Z5305,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2558 113),Z6212,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z141,Z3691,(R (R Z7515 u92 92) u108 108),Z141⟩,⟨(R Z1118 u24 24),Z4531,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u38 Z1928 38),Z5430,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u120 Z2771 120),(R (R Z6506 u92 92) u108 108),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u103 Z344 103),Z3883,(R (R Z7654 u24 24) u88 88),(R u103 Z344 103)⟩,⟨(R Z1354 u92 92),Z4774,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2180,Z5571,Z2180,Z2180⟩,⟨(R u124 Z2983 124),Z6729,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z550,Z4212,Z550,Z550⟩,⟨(R u29 (R u14 Z1503 14) 29),Z4889,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2395 45),Z5774,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3233 u64 64),(R Z6970 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3512,(R Z7313 u108 108),(R u65 Z29 65)⟩,⟨Z972,Z4419,Z972,Z972⟩,⟨(R u103 Z1808 103),Z5333,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2605 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3735,(R (R Z7551 u64 64) u108 108),(R u76 Z185 76)⟩,⟨Z1160,Z4567,Z1160,Z1160⟩,⟨(R u103 Z2015 103),Z5458,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u120 (R u103 Z2821 103) 120),Z6556,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R u80 Z390 80),Z3998,(R (R (R Z7686 u24 24) u64 64) u88 88),(R u80 Z390 80)⟩,⟨Z1382,Z4800,Z1382,Z1382⟩,⟨Z2215,Z5607,Z2215,Z2215⟩,⟨(R Z3021 u60 60),(R (R (R Z6822 u24 24) u88 88) u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4252,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1554 29),Z5208,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z5964,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨(R u124 Z3297 124),Z7003,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R Z7347 u92 92),(R u65 Z63 65)⟩,⟨Z1004,Z4451,Z1004,Z1004⟩,⟨Z1830,Z5358,Z1830,Z1830⟩,⟨(R u120 Z2660 120),Z6416,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u14 Z264 14),Z3793,(R Z7585 u92 92),(R u14 Z264 14)⟩,⟨Z1254,Z4666,Z1254,Z1254⟩,⟨(R u38 Z2045 38),Z5501,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u120 Z2877 120),Z6596,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u14 Z466 14),Z4025,(R Z7709 u92 92),(R u14 Z466 14)⟩,⟨Z1424,Z4824,Z1424,Z1424⟩,⟨(R (R Z2265 u12 12) u60 60),Z5662,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z3043,Z6850,Z3043,Z3043⟩⟩,⟨⟨(R u80 Z811 80),Z4306,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1592 93),Z5230,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),Z6024,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3325,Z7089,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,Z7495,(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),Z4491,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1856,Z5401,Z1856,Z1856⟩,⟨(R u113 Z2708 113),(R (R Z6472 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z306,Z3854,(R (R (R Z7634 u24 24) u88 88) u92 92),Z306⟩,⟨Z1310,Z4701,Z1310,Z1310⟩,⟨(R u109 Z2122 109),Z5530,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),(R Z6643 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z530,Z4192,(R Z7775 u64 64),Z530⟩,⟨(R u93 Z1487 93),Z4848,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),Z5715,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6918,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z895,Z4341,Z895,Z895⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5258,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6099 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3385,(R (R Z7203 u24 24) u88 88),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3464,Z7249,(R u1 Z15 1)⟩,⟨Z934,Z4382,Z934,Z934⟩,⟨(R Z1763 u102 102),Z5314,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2577 49),Z6240,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3715,(R (R Z7521 u64 64) u92 92),(R Z163 u12 12)⟩,⟨Z1128,Z4536,Z1128,Z1128⟩,⟨(R u38 Z1937 38),Z5437,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2785 u102 102),(R Z6524 u92 92),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z353,Z3947,(R (R Z7662 u24 24) u88 88),Z353⟩,⟨Z1358,Z4782,Z1358,Z1358⟩,⟨(R Z2185 u108 108),Z5579,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z2987 124),(R Z6799 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z556,Z4226,Z556,Z556⟩,⟨(R u29 Z1507 29),Z4897,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2411 109),Z5788,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3242,(R (R (R Z6975 u24 24) u88 88) u108 108),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3531,(R Z7319 u64 64),(R u65 Z34 65)⟩,⟨Z984,Z4425,Z984,Z984⟩,⟨Z1818,Z5339,Z1818,Z1818⟩,⟨(R u113 Z2615 113),Z6368,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3756,(R (R Z7568 u24 24) u88 88),(R u1 Z195 1)⟩,⟨(R Z1169 u24 24),Z4582,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2021 103),Z5466,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2828,(R Z6566 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R Z402 u88 88),Z4003,(R (R Z7690 u92 92) u108 108),(R Z402 u88 88)⟩,⟨Z1403,Z4806,Z1403,Z1403⟩,⟨Z2235,Z5615,Z2235,Z2235⟩,⟨(R u124 Z3026 124),(R (R Z6826 u24 24) u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4262,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1564 29),Z5212,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2477 80),(R (R Z5982 u24 24) u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R u124 Z3302 124),(R Z7017 u108 108),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3586,Z7364,(R u65 Z67 65)⟩,⟨(R Z1011 u24 24),Z4464,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1834,Z5366,Z1834,Z1834⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6447 u64 64),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z276,Z3800,(R Z7598 u108 108),Z276⟩,⟨(R u29 Z1266 29),Z4671,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u120 (R u103 Z2062 103) 120),Z5510,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u120 Z2887 120),(R Z6602 u108 108),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4029,(R Z7734 u108 108),(R Z483 u12 12)⟩,⟨(R u29 Z1468 29),Z4828,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2303 45),Z5671,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3080 124),(R Z6862 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4311,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1604,Z5237,Z1604,Z1604⟩,⟨(R u113 Z2513 113),(R (R Z6054 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3333,(R (R Z7110 u24 24) u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,(R (R Z7502 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),Z4496,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1865 u108 108),Z5407,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2731,(R (R Z6482 u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z321,Z3866,(R (R (R Z7638 u24 24) u88 88) u92 92),Z321⟩,⟨Z1322,Z4706,Z1322,Z1322⟩,⟨Z2146,Z5536,Z2146,Z2146⟩,⟨Z2953,(R (R Z6651 u64 64) u108 108),Z2953,Z2953⟩⟩,⟨⟨(R Z535 u12 12),Z4197,(R Z7786 u64 64),(R Z535 u12 12)⟩,⟨(R u93 Z1491 93),Z4854,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),Z5736,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3180 u64 64),(R (R Z6947 u24 24) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z904,Z4351,Z904,Z904⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5266,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z6136,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3413,(R Z7208 u108 108),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R Z7264 u64 64),(R u65 Z20 65)⟩,⟨Z957,Z4402,Z957,Z957⟩,⟨(R Z1788 u39 39),Z5320,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2587 49),(R Z6250 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3722,Z7527,(R Z167 u12 12)⟩,⟨Z1141,Z4548,Z1141,Z1141⟩,⟨(R (R u38 Z1949 38) u46 46),Z5443,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6536,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z366,Z3986,(R (R (R Z7666 u24 24) u64 64) u88 88),Z366⟩,⟨Z1363,Z4787,Z1363,Z1363⟩,⟨Z2192,Z5588,Z2192,Z2192⟩,⟨Z2991,Z6810,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z593 76),Z4232,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1527 93),Z5195,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5845,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3261,(R (R Z6979 u24 24) u88 88),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,Z7326,(R u1 Z38 1)⟩,⟨Z989,Z4430,Z989,Z989⟩,⟨Z1822,Z5345,Z1822,Z1822⟩,⟨Z2644,(R Z6399 u64 64),Z2644,Z2644⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R (R Z7572 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1191,Z4588,Z1191,Z1191⟩,⟨(R u103 Z2025 103),Z5472,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2832 103),Z6572,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u1 Z420 1),Z4008,(R (R Z7698 u92 92) u108 108),(R u1 Z420 1)⟩,⟨(R Z1408 u92 92),Z4812,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2239 u108 108),Z5645,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3031 124),(R (R Z6838 u64 64) u92 92),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4274,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1568 29),Z5220,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2491 49),Z5996,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z7054,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R Z7377 u108 108),(R u65 Z71 65)⟩,⟨Z1031,Z4470,Z1031,Z1031⟩,⟨Z1838,Z5372,Z1838,Z1838⟩,⟨(R u124 Z2669 124),(R (R Z6456 u24 24) u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z296 u102 102),Z3821,Z7606,(R Z296 u102 102)⟩,⟨(R u93 Z1286 93),Z4676,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 Z2075 120),Z5516,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6612,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u76 Z499 76),Z4042,Z7742,(R u76 Z499 76)⟩,⟨(R u29 Z1473 29),Z4836,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z5693,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),Z6887,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4318,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5246,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),(R Z6059 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3341,(R (R (R Z7117 u24 24) u64 64) u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,(R (R Z7506 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R u93 Z1088 93),Z4510,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1869 u108 108),Z5418,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u38 Z2751 38),(R (R Z6488 u24 24) u88 88),(R u38 Z2751 38),(R u38 Z2751 38)⟩⟩,⟨⟨(R u103 Z333 103),Z3875,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R u103 Z333 103)⟩,⟨Z1329,Z4731,Z1329,Z1329⟩,⟨Z2156,Z5544,Z2156,Z2156⟩,⟨(R Z2968 u60 60),(R Z6671 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u76 Z541 76),Z4202,(R Z7801 u108 108),(R u76 Z541 76)⟩,⟨(R u93 Z1495 93),Z4862,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),Z5742,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3199,(R Z6952 u108 108),Z3199,Z3199⟩⟩,⟨⟨Z921,Z4364,Z921,Z921⟩,⟨(R u38 Z1723 38),Z5275,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2550 113),Z6184,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3427,Z7217,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R (R Z7308 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z967,Z4414,Z967,Z967⟩,⟨(R u103 Z1797 103),Z5326,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2591 49),(R Z6268 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3729,Z7534,(R u76 Z178 76)⟩,⟨(R Z1145 u88 88),Z4562,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2009 103),Z5452,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u120 Z2817 120),(R Z6543 u108 108),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3992,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R (R Z379 u16 16) u24 24)⟩,⟨Z1374,Z4794,Z1374,Z1374⟩,⟨Z2199,Z5601,Z2199,Z2199⟩,⟨Z3012,(R (R (R Z6818 u24 24) u88 88) u92 92),Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4247,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1533 93),Z5201,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2456 u46 46) u64 64),Z5856,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3293,(R Z6987 u92 92),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3564,(R (R Z7341 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z997,Z4446,Z997,Z997⟩,⟨Z1826,Z5351,Z1826,Z1826⟩,⟨(R Z2652 u60 60),(R Z6408 u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u38 (R u14 Z256 14) 38),Z3769,(R Z7578 u92 92),(R u38 (R u14 Z256 14) 38)⟩,⟨(R Z1196 u88 88),Z4653,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2029 103),Z5493,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 Z2869 120),Z6578,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4021,(R (R Z7704 u64 64) u92 92),(R u65 Z447 65)⟩,⟨Z1412,Z4816,Z1412,Z1412⟩,⟨Z2244,Z5656,Z2244,Z2244⟩,⟨(R u124 Z3035 124),Z6842,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z776,Z4290,Z776,Z776⟩,⟨(R u93 Z1582 93),Z5224,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2502 49),Z6008,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3320,(R Z7084 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R Z7490 u92 92),(R u1 Z90 1)⟩,⟨(R Z1039 u92 92),Z4486,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1848,Z5380,Z1848,Z1848⟩,⟨(R u124 Z2674 124),(R (R Z6464 u24 24) u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z300,Z3843,(R (R Z7617 u64 64) u108 108),Z300⟩,⟨(R u93 Z1299 93),Z4688,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2110 109),Z5522,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2921 113),(R Z6630 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z4047,(R (R Z7753 u64 64) u108 108),Z512⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4842,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2317 109),Z5707,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),Z6907,(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4326,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1642 80),Z5252,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2522,(R Z6076 u108 108),Z2522,Z2522⟩,⟨Z3355,Z7175,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R (R Z7510 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1105,Z4516,Z1105,Z1105⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5424,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2756 u56 56),(R Z6496 u92 92),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z340,Z3879,(R (R Z7646 u24 24) u88 88),Z340⟩,⟨Z1342,Z4770,Z1342,Z1342⟩,⟨(R Z2161 u46 46),Z5550,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z2976 124),(R Z6708 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u76 Z545 76),Z4207,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1499 93),Z4883,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2383 45),Z5768,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3207,(R Z6958 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z926,Z4369,Z926,Z926⟩,⟨Z1752,Z5297,Z1752,Z1752⟩,⟨(R u113 Z2554 113),(R Z6192 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3452,(R (R (R Z7227 u24 24) u88 88) u92 92),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3460,(R (R Z7241 u92 92) u108 108),(R u1 Z7 1)⟩,⟨Z931,Z4378,Z931,Z931⟩,⟨(R Z1760 u102 102),Z5306,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2574,Z6220,Z2574,Z2574⟩⟩,⟨⟨Z147,Z3707,(R Z7516 u92 92),Z147⟩,⟨(R Z1119 u24 24),Z4533,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u38 Z1931 38),Z5432,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u120 Z2773 120),(R (R Z6508 u92 92) u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u103 Z345 103),Z3885,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u103 Z345 103)⟩,⟨(R Z1355 u92 92),Z4777,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2182,Z5572,Z2182,Z2182⟩,⟨(R u124 Z2984 124),(R (R Z6736 u24 24) u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z551,Z4214,Z551,Z551⟩,⟨(R u29 Z1504 29),Z4892,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2398 45),Z5777,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3234 u64 64),(R (R (R Z6971 u24 24) u88 88) u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3521,Z7314,(R u65 Z30 65)⟩,⟨Z979,Z4422,Z979,Z979⟩,⟨(R u103 Z1809 103),Z5334,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2612 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3738,Z7555,(R u76 Z187 76)⟩,⟨Z1161,Z4568,Z1161,Z1161⟩,⟨(R u103 Z2016 103),Z5459,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 Z2822 120),Z6560,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z392,Z3999,(R (R (R Z7687 u24 24) u64 64) u88 88),Z392⟩,⟨Z1383,Z4801,Z1383,Z1383⟩,⟨Z2229,Z5610,Z2229,Z2229⟩,⟨(R Z3022 u60 60),(R (R Z6823 u24 24) u88 88),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4254,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1555 29),Z5209,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2470 80),Z5968,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u120 Z3298 120),(R Z7008 u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3581,(R Z7350 u92 92),(R u65 Z64 65)⟩,⟨Z1005,Z4452,Z1005,Z1005⟩,⟨Z1831,Z5361,Z1831,Z1831⟩,⟨(R u120 Z2661 120),(R Z6422 u108 108),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),Z3794,(R Z7586 u92 92),(R u38 (R u14 Z265 14) 38)⟩,⟨(R u29 Z1255 29),Z4667,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2048,Z5502,Z2048,Z2048⟩,⟨(R u120 Z2878 120),(R Z6598 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u14 Z476 14),Z4026,(R (R Z7712 u92 92) u108 108),(R u14 Z476 14)⟩,⟨(R (R Z1437 u12 12) u60 60),Z4825,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5666,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3044,(R Z6855 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4307,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1593 93),Z5233,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),(R Z6027 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3327,(R (R Z7095 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,Z7499,(R u1 Z101 1)⟩,⟨(R u29 Z1057 29),Z4492,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1857,Z5402,Z1857,Z1857⟩,⟨(R u113 Z2713 113),(R (R Z6474 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z308,Z3856,(R (R (R Z7635 u24 24) u88 88) u92 92),Z308⟩,⟨Z1316,Z4702,Z1316,Z1316⟩,⟨(R u109 Z2128 109),Z5531,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2942,(R Z6644 u108 108),Z2942,Z2942⟩⟩,⟨⟨Z531,Z4194,(R Z7776 u108 108),Z531⟩,⟨(R u93 Z1488 93),Z4849,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),Z5716,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6920 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z896,Z4342,Z896,Z896⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5261,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),Z6118,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3392,(R Z7204 u92 92),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3465,(R Z7256 u64 64),(R u1 Z16 1)⟩,⟨Z936,Z4384,Z936,Z936⟩,⟨Z1765,Z5315,Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z6244,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z164,Z3716,Z7522,Z164⟩,⟨Z1131,Z4545,Z1131,Z1131⟩,⟨(R u38 Z1940 38),Z5438,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2787,(R Z6528 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z354,Z3982,(R (R Z7663 u24 24) u88 88),Z354⟩,⟨(R Z1359 u92 92),Z4783,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2186 u108 108),Z5580,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z2988 124),(R Z6805 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z557,Z4227,Z557,Z557⟩,⟨(R u29 (R u14 Z1508 14) 29),Z4903,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5838,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3258,(R (R Z6976 u24 24) u88 88),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z35,Z3533,(R (R Z7320 u24 24) u88 88),Z35⟩,⟨Z985,Z4426,Z985,Z985⟩,⟨Z1819,Z5340,Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R Z6376 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R (R Z7569 u24 24) u88 88),(R u65 Z221 65)⟩,⟨(R Z1170 u24 24),Z4583,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2022 103),Z5467,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2829 103),(R Z6567 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z406,Z4004,(R Z7691 u92 92),Z406⟩,⟨Z1404,Z4807,Z1404,Z1404⟩,⟨(R Z2236 u108 108),Z5616,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3028 124),(R (R Z6827 u24 24) u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4266,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1565 29),Z5215,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2481 80),(R (R Z5984 u24 24) u88 88),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u124 Z3303 124),(R (R Z7021 u64 64) u108 108),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,Z7365,(R u65 Z68 65)⟩,⟨Z1018,Z4466,Z1018,Z1018⟩,⟨Z1835,Z5367,Z1835,Z1835⟩,⟨(R u120 Z2666 120),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z285,Z3811,Z7599,Z285⟩,⟨(R u29 Z1267 29),Z4672,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2063 103),Z5511,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6603 u108 108),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u76 Z488 76),Z4030,Z7735,(R u76 Z488 76)⟩,⟨(R u29 Z1469 29),Z4831,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2304 45),Z5688,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z3083 124),(R Z6863 u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z830,Z4312,Z830,Z830⟩,⟨Z1606,Z5240,Z1606,Z1606⟩,⟨(R u113 Z2514 113),(R (R Z6055 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3335,(R (R (R Z7111 u24 24) u88 88) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R (R Z7503 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),Z4506,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1866 u108 108),Z5410,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2734,(R (R Z6484 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R Z322 u39 39),Z3868,(R (R (R Z7639 u24 24) u88 88) u92 92),(R Z322 u39 39)⟩,⟨Z1323,Z4707,Z1323,Z1323⟩,⟨Z2150,Z5537,Z2150,Z2150⟩,⟨Z2964,(R (R Z6652 u64 64) u108 108),Z2964,Z2964⟩⟩,⟨⟨(R Z536 u12 12),Z4198,(R Z7797 u108 108),(R Z536 u12 12)⟩,⟨(R u93 Z1492 93),Z4857,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),Z5737,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6948 u92 92),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z906,Z4352,Z906,Z906⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5267,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),Z6172,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3417,Z7209,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,Z7267,(R u65 Z21 65)⟩,⟨Z959,Z4403,Z959,Z959⟩,⟨Z1789,Z5321,Z1789,Z1789⟩,⟨(R u49 Z2588 49),(R Z6252 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3724,(R Z7530 u64 64),(R u76 Z172 76)⟩,⟨(R Z1142 u88 88),Z4550,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u38 Z1950 38) u46 46),Z5444,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R Z2813 u39 39),Z6538,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3988,(R (R (R Z7667 u24 24) u88 88) u108 108),(R (R Z374 u16 16) u24 24)⟩,⟨Z1368,Z4788,Z1368,Z1368⟩,⟨Z2193,Z5592,Z2193,Z2193⟩,⟨Z2997,(R Z6811 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4235,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1528 93),Z5196,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5846,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3263,(R (R (R Z6981 u24 24) u64 64) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,Z7327,(R u1 Z39 1)⟩,⟨Z991,Z4431,Z991,Z991⟩,⟨Z1823,Z5346,Z1823,Z1823⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z6402 u24 24) u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z244,Z3763,(R (R Z7575 u24 24) u88 88),Z244⟩,⟨Z1192,Z4650,Z1192,Z1192⟩,⟨(R u103 Z2026 103),Z5488,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2833 103),(R Z6574 u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4010,(R Z7699 u92 92),(R u65 Z434 65)⟩,⟨(R Z1409 u92 92),Z4813,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2240 u108 108),Z5646,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3032 124),Z6839,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4276,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1569 29),Z5221,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2493 49),Z6000,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z7056 u24 24) u88 88),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨Z87,Z3596,(R Z7378 u108 108),Z87⟩,⟨(R (R Z1036 u88 88) u92 92),Z4471,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1840,Z5375,Z1840,Z1840⟩,⟨(R u124 (R u120 Z2671 120) 124),(R (R Z6458 u24 24) u88 88),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3823,Z7607,(R (R Z297 u78 78) u102 102)⟩,⟨(R u93 Z1287 93),Z4685,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u120 Z2076 120),Z5519,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6620,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u76 Z500 76),Z4043,(R Z7747 u64 64),(R u76 Z500 76)⟩,⟨(R u29 Z1474 29),Z4837,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),Z5697,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R Z6889 u24 24) u88 88),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4319,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5247,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),Z6062,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3351,(R Z7145 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3645,(R (R Z7507 u24 24) u88 88),(R u65 Z125 65)⟩,⟨Z1091,Z4511,Z1091,Z1091⟩,⟨(R Z1870 u108 108),Z5419,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2752,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2752,Z2752⟩⟩,⟨⟨Z334,Z3876,(R (R Z7643 u24 24) u88 88),Z334⟩,⟨Z1330,Z4732,Z1330,Z1330⟩,⟨(R Z2157 u46 46),Z5545,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2970 u60 60),Z6680,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u76 Z542 76),Z4203,(R (R Z7802 u64 64) u108 108),(R u76 Z542 76)⟩,⟨(R u93 Z1496 93),Z4863,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2361 109),Z5745,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3202,Z6953,Z3202,Z3202⟩⟩,⟨⟨Z922,Z4366,Z922,Z922⟩,⟨(R u38 Z1729 38),Z5276,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2551 113),(R (R Z6186 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3428,Z7218,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,(R Z7309 u92 92),(R u65 Z26 65)⟩,⟨Z969,Z4415,Z969,Z969⟩,⟨(R u103 Z1798 103),Z5328,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2602 113),Z6272,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3730,(R Z7538 u64 64),(R u76 Z181 76)⟩,⟨Z1146,Z4563,Z1146,Z1146⟩,⟨(R u103 Z2010 103),Z5453,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 Z2818 120),(R Z6544 u108 108),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z380,Z3994,(R (R (R Z7677 u24 24) u64 64) u88 88),Z380⟩,⟨Z1376,Z4797,Z1376,Z1376⟩,⟨Z2210,Z5602,Z2210,Z2210⟩,⟨Z3016,(R (R Z6819 u24 24) u88 88),Z3016,Z3016⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4248,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),Z5203,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z5862,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3294,(R (R Z6991 u64 64) u92 92),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,(R (R (R Z7342 u24 24) u64 64) u88 88),(R u1 Z44 1)⟩,⟨Z998,Z4447,Z998,Z998⟩,⟨Z1827,Z5352,Z1827,Z1827⟩,⟨(R (R Z2653 u56 56) u60 60),Z6410,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u14 Z261 14),Z3771,(R Z7579 u92 92),(R u14 Z261 14)⟩,⟨(R Z1197 u88 88),Z4654,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2030,Z5494,Z2030,Z2030⟩,⟨(R u120 Z2871 120),Z6580,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z455,Z4022,(R (R Z7705 u92 92) u108 108),Z455⟩,⟨Z1414,Z4819,Z1414,Z1414⟩,⟨Z2247,Z5657,Z2247,Z2247⟩,⟨Z3037,(R Z6847 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4292,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1583 93),Z5225,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2505 49),Z6012,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3321,Z7085,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,Z7491,(R u1 Z91 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4487,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1850,Z5381,Z1850,Z1850⟩,⟨(R u49 Z2682 49),(R (R (R Z6466 u24 24) u88 88) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z302,Z3847,Z7620,Z302⟩,⟨Z1304,Z4690,Z1304,Z1304⟩,⟨(R u109 Z2115 109),Z5525,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2927 113),(R Z6632 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z524,Z4048,(R Z7758 u64 64),Z524⟩,⟨(R u93 Z1484 93),Z4843,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z5710,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6909,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4329,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1648 80),Z5253,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2523 49),Z6080,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3357,(R Z7177 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3652,(R (R (R Z7511 u24 24) u64 64) u88 88),(R u65 Z129 65)⟩,⟨Z1114,Z4526,Z1114,Z1114⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5425,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2762 120),(R Z6498 u92 92),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u103 Z341 103),Z3880,(R (R (R Z7651 u24 24) u64 64) u88 88),(R u103 Z341 103)⟩,⟨Z1350,Z4771,Z1350,Z1350⟩,⟨Z2170,Z5566,Z2170,Z2170⟩,⟨Z2978,(R Z6711 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z546 76),Z4208,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1500,Z4884,Z1500,Z1500⟩,⟨(R u45 Z2385 45),Z5769,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3208,(R (R Z6959 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z927,Z4370,Z927,Z927⟩,⟨Z1753,Z5298,Z1753,Z1753⟩,⟨(R u113 Z2555 113),Z6196,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3454,(R (R Z7230 u24 24) u88 88),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3462,(R Z7242 u92 92),(R u1 Z9 1)⟩,⟨Z932,Z4380,Z932,Z932⟩,⟨(R Z1761 u102 102),Z5312,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2575,Z6224,Z2575,Z2575⟩⟩,⟨⟨Z160,Z3708,(R Z7519 u92 92),Z160⟩,⟨Z1120,Z4534,Z1120,Z1120⟩,⟨(R u38 Z1934 38),Z5433,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u120 Z2775 120),(R Z6512 u92 92),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u103 Z346 103),Z3886,(R (R (R Z7660 u24 24) u88 88) u108 108),(R u103 Z346 103)⟩,⟨(R Z1356 u92 92),Z4778,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2183 u108 108),Z5575,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z2985 124),Z6793,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z554,Z4215,Z554,Z554⟩,⟨(R u29 Z1505 29),Z4893,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z5781,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3235 u64 64),(R (R Z6972 u24 24) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3527,Z7315,(R u65 Z31 65)⟩,⟨Z980,Z4423,Z980,Z980⟩,⟨(R u103 Z1810 103),Z5335,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2613 113),(R Z6360 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z190,Z3739,(R Z7556 u64 64),Z190⟩,⟨Z1164,Z4572,Z1164,Z1164⟩,⟨(R u103 Z2019 103),Z5462,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6563,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u80 Z394 80),Z4000,(R Z7688 u92 92),(R u80 Z394 80)⟩,⟨Z1386,Z4802,Z1386,Z1386⟩,⟨Z2230,Z5611,Z2230,Z2230⟩,⟨(R Z3023 u60 60),(R (R Z6824 u24 24) u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4256,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u29 Z1556 29),Z5210,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2471 80),Z5976,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R u120 Z3299 120),(R Z7009 u108 108),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3582,(R Z7361 u64 64),(R u65 Z65 65)⟩,⟨Z1009,Z4462,Z1009,Z1009⟩,⟨Z1832,Z5362,Z1832,Z1832⟩,⟨(R u124 Z2662 124),(R Z6424 u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u38 Z266 38),Z3797,(R (R Z7587 u64 64) u92 92),(R u38 Z266 38)⟩,⟨(R u29 Z1260 29),Z4668,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2055 u39 39) u56 56),Z5508,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u120 Z2880 120),(R Z6599 u64 64),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u14 Z477 14),Z4027,(R (R Z7722 u64 64) u92 92),(R u14 Z477 14)⟩,⟨(R (R Z1438 u12 12) u60 60),Z4826,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5667,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3051,(R Z6856 u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4308,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1594 93),Z5234,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),Z6035,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3328,(R (R (R Z7107 u24 24) u88 88) u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3632,(R Z7500 u64 64),(R u1 Z102 1)⟩,⟨Z1065,Z4494,Z1065,Z1065⟩,⟨Z1860,Z5403,Z1860,Z1860⟩,⟨(R u113 Z2714 113),(R (R Z6476 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z314,Z3857,(R (R (R (R Z7636 u24 24) u88 88) u92 92) u108 108),Z314⟩,⟨Z1317,Z4703,Z1317,Z1317⟩,⟨Z2133,Z5532,Z2133,Z2133⟩,⟨Z2946,(R Z6648 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R Z533 u12 12),Z4195,(R Z7779 u108 108),(R Z533 u12 12)⟩,⟨(R u93 Z1489 93),Z4852,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),Z5732,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6924,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z898,Z4343,Z898,Z898⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5262,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z6122 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3393,Z7205,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R Z7258 u108 108),(R u1 Z18 1)⟩,⟨Z941,Z4393,Z941,Z941⟩,⟨(R Z1786 u39 39),Z5316,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2579 49),(R (R Z6246 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3718,(R Z7524 u108 108),(R Z165 u12 12)⟩,⟨Z1139,Z4546,Z1139,Z1139⟩,⟨(R u38 Z1943 38),Z5441,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2802,(R (R Z6531 u64 64) u92 92),Z2802,Z2802⟩⟩,⟨⟨Z357,Z3983,(R (R Z7664 u24 24) u88 88),Z357⟩,⟨Z1360,Z4785,Z1360,Z1360⟩,⟨(R Z2188 u108 108),Z5586,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2989,(R (R Z6806 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z564,Z4228,Z564,Z564⟩,⟨(R u29 Z1509 29),Z5193,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2420 109),Z5841,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3259,(R (R Z6977 u24 24) u88 88),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3536,(R Z7321 u92 92),(R u1 Z36 1)⟩,⟨Z986,Z4427,Z986,Z986⟩,⟨Z1820,Z5341,Z1820,Z1820⟩,⟨(R u113 Z2617 113),Z6392,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R (R Z7570 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1186,Z4584,Z1186,Z1186⟩,⟨(R u103 Z2023 103),Z5468,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2830 103),(R Z6568 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4006,(R Z7692 u92 92),(R u1 Z408 1)⟩,⟨Z1406,Z4808,Z1406,Z1406⟩,⟨(R Z2237 u108 108),Z5636,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3029 124),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4270,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1566 29),Z5216,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2482 u108 108),(R Z5988 u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R u120 Z3304 120),(R Z7026 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,(R Z7369 u64 64),(R u65 Z69 65)⟩,⟨Z1019,Z4467,Z1019,Z1019⟩,⟨Z1836,Z5368,Z1836,Z1836⟩,⟨(R u120 Z2667 120),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z294 u78 78),Z3818,(R Z7604 u64 64),(R Z294 u78 78)⟩,⟨Z1278,Z4673,Z1278,Z1278⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5514,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6604 u108 108),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u76 Z489 76),Z4031,(R Z7740 u64 64),(R u76 Z489 76)⟩,⟨(R u29 Z1470 29),Z4832,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2306 45),Z5691,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3089 124),(R (R Z6868 u64 64) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4314,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5242,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2515 113),(R (R Z6056 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3337,(R (R Z7112 u24 24) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R (R Z7504 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),Z4507,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1867,Z5411,Z1867,Z1867⟩,⟨(R u38 Z2742 38),(R (R Z6486 u24 24) u88 88),(R u38 Z2742 38),(R u38 Z2742 38)⟩⟩,⟨⟨(R Z323 u39 39),Z3873,(R (R (R Z7640 u24 24) u88 88) u92 92),(R Z323 u39 39)⟩,⟨Z1327,Z4708,Z1327,Z1327⟩,⟨Z2151,Z5540,Z2151,Z2151⟩,⟨Z2965,Z6656,Z2965,Z2965⟩⟩,⟨⟨(R Z537 u12 12),Z4199,(R Z7798 u108 108),(R Z537 u12 12)⟩,⟨(R u93 Z1493 93),Z4858,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),Z5738,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6949,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z907,Z4362,Z907,Z907⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5270,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z6180,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3422,(R (R Z7215 u24 24) u88 88),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R Z7272 u108 108),(R u65 Z22 65)⟩,⟨Z960,Z4404,Z960,Z960⟩,⟨(R Z1791 u39 39),Z5322,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2589 49),Z6256,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3725,(R Z7532 u108 108),(R u76 Z175 76)⟩,⟨(R Z1143 u88 88),Z4551,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2004 103),Z5447,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 Z2815 120),Z6540,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3990,(R (R (R Z7668 u24 24) u88 88) u108 108),(R (R Z377 u16 16) u24 24)⟩,⟨Z1369,Z4789,Z1369,Z1369⟩,⟨Z2197,Z5593,Z2197,Z2197⟩,⟨Z2999,Z6812,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4236,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1530 93),Z5197,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2424 109),Z5852,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u124 Z3291 124),(R Z6982 u92 92),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3559,(R (R (R Z7332 u24 24) u88 88) u92 92),(R u1 Z40 1)⟩,⟨Z992,Z4442,Z992,Z992⟩,⟨Z1824,Z5347,Z1824,Z1824⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z6404 u24 24) u88 88),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z247,Z3764,(R (R Z7576 u24 24) u88 88),Z247⟩,⟨Z1193,Z4651,Z1193,Z1193⟩,⟨(R u103 Z2027 103),Z5489,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 Z2867 120),(R Z6575 u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4011,(R Z7700 u92 92),(R u65 Z441 65)⟩,⟨(R Z1410 u92 92),Z4814,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2241,Z5652,Z2241,Z2241⟩,⟨(R u124 Z3033 124),Z6840,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 Z757 80),Z4286,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1580 93),Z5222,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2496 49),(R Z6003 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3317,Z7082,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3613,(R (R Z7382 u64 64) u108 108),Z88⟩,⟨(R (R Z1037 u88 88) u92 92),Z4474,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1845,Z5376,Z1845,Z1845⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R Z6460 u24 24) u88 88),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3825,(R Z7612 u108 108),(R (R Z298 u78 78) u102 102)⟩,⟨(R u93 Z1292 93),Z4686,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,Z5520,Z2083,Z2083⟩,⟨(R u49 Z2895 49),(R Z6627 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z501 76),Z4044,(R Z7748 u108 108),(R u76 Z501 76)⟩,⟨(R u29 Z1476 29),Z4838,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2315 109),Z5700,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z6903,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4322,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5248,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2519 113),Z6064,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3352,(R (R Z7157 u64 64) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3647,(R (R Z7508 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1095,Z4514,Z1095,Z1095⟩,⟨Z1871,Z5420,Z1871,Z1871⟩,⟨(R u38 Z2753 38),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u38 Z2753 38),(R u38 Z2753 38)⟩⟩,⟨⟨(R u103 Z335 103),Z3877,(R (R Z7644 u24 24) u88 88),(R u103 Z335 103)⟩,⟨Z1332,Z4768,Z1332,Z1332⟩,⟨(R Z2158 u46 46),Z5546,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z2973 124),Z6692,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u76 Z543 76),Z4204,(R (R Z7822 u64 64) u108 108),(R u76 Z543 76)⟩,⟨(R u93 Z1497 93),Z4866,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2381 u78 78) u102 102),Z5746,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3205,Z6954,Z3205,Z3205⟩⟩,⟨⟨Z923,Z4367,Z923,Z923⟩,⟨(R u38 Z1730 38),Z5293,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2552 113),(R (R Z6188 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3430,(R Z7220 u108 108),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,Z7310,(R u65 Z27 65)⟩,⟨Z970,Z4416,Z970,Z970⟩,⟨Z1799,Z5329,Z1799,Z1799⟩,⟨(R u113 Z2603 113),Z6284,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3732,(R Z7546 u108 108),(R u76 Z182 76)⟩,⟨(R Z1147 u88 88),Z4564,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2012 103),Z5454,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6546,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u80 Z381 80),Z3996,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u80 Z381 80)⟩,⟨Z1380,Z4798,Z1380,Z1380⟩,⟨Z2211,Z5603,Z2211,Z2211⟩,⟨Z3018,(R (R Z6820 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4250,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1552 u78 78),Z5206,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z5868,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z6994 u108 108),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R Z7344 u92 92),(R u1 Z45 1)⟩,⟨Z999,Z4449,Z999,Z999⟩,⟨Z1828,Z5353,Z1828,Z1828⟩,⟨(R (R Z2654 u56 56) u60 60),Z6412,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u38 (R u14 Z262 14) 38),Z3773,(R (R Z7581 u92 92) u108 108),(R u38 (R u14 Z262 14) 38)⟩,⟨(R Z1198 u88 88),Z4655,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u38 Z2041 38),Z5497,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u120 Z2872 120),Z6588,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z459,Z4023,(R Z7706 u92 92),Z459⟩,⟨Z1415,Z4820,Z1415,Z1415⟩,⟨Z2253,Z5658,Z2253,Z2253⟩,⟨Z3038,Z6848,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4294,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1590 93),Z5228,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z6016,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3323,Z7086,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,Z7492,(R u1 Z92 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4488,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1851,Z5397,Z1851,Z1851⟩,⟨(R u49 Z2688 49),(R (R (R Z6468 u24 24) u88 88) u108 108),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z303,Z3849,(R Z7622 u64 64),Z303⟩,⟨Z1307,Z4691,Z1307,Z1307⟩,⟨(R u109 Z2116 109),Z5526,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2928 113),(R Z6636 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z525,Z4190,(R Z7769 u108 108),Z525⟩,⟨(R u93 Z1485 93),Z4844,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z5711,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6914,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z883,Z4330,Z883,Z883⟩,⟨(R (R Z1654 u88 88) u92 92),Z5256,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2524 49),Z6092,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,Z7178,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R Z7512 u92 92),(R u65 Z130 65)⟩,⟨(R Z1116 u24 24),Z4527,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1917 109),Z5426,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2764 120),(R Z6500 u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u103 Z342 103),Z3881,(R (R Z7652 u24 24) u88 88),(R u103 Z342 103)⟩,⟨Z1351,Z4772,Z1351,Z1351⟩,⟨Z2171,Z5567,Z2171,Z2171⟩,⟨Z2979,(R (R Z6719 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z547 76),Z4210,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1501 29),Z4887,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),Z5772,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3209,Z6961,Z3209,Z3209⟩⟩,⟨⟨Z928,Z4371,Z928,Z928⟩,⟨Z1754,Z5301,Z1754,Z1754⟩,⟨(R u113 Z2556 113),Z6200,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3455,(R (R Z7235 u24 24) u88 88),Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37762 ok37762)
