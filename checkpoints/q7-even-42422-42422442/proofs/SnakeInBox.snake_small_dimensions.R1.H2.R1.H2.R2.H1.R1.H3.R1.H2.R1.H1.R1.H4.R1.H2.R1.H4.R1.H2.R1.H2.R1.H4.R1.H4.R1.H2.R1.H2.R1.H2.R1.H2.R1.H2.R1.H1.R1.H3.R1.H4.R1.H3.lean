import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s28975 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 57349) (lf 57349)) (node (lf 972878684850667656) (lf 7379454313390888255504) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719529) (lf 10403037198) (lf 106115288719529) (lf 106115288719529)) (lf 794719)) (node (node (lf 13355901063) (lf 900809545336029200) (lf 13355901063) (lf 13355901063)) (node (lf 127005875314855) (lf 8264925054926368129048) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115624304824) (lf 1044942876092203076) (lf 106115624304824) (lf 106115624304824)) (lf 7449927719)) (node (node (lf 17043571204107) (lf 878301993499017246) (lf 17043571204107) (lf 17043571204107)) (node (lf 130303739125925) (lf 6420241643651337650206) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502125705) (lf 9076536752677232869390) (lf 119310502125705) (lf 119310502125705)) (lf 2007269)) (node (node (lf 86321931657349) (lf 900827139937992756) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864357) (lf 6715425586424339398702) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443285653) (lf 127557845188696) (lf 16443285653) (lf 16443285653)) (lf 3211535))) (node (node (node (lf 1597575) (lf 3440993) (lf 1597575) (lf 1597575)) (node (lf 846763051944411276) (lf 6715425569931664982032) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564861) (lf 1044920335634071572) (lf 1564861) (lf 1564861)) (lf 1585320401457315920)) (node (node (lf 92919001325703) (lf 783709902542848024) (lf 92919001325703) (lf 92919001325703)) (node (lf 7046766631) (lf 6346391615862070296604) (lf 7046766631) (lf 7046766631)) (node (lf 11953940559313576148996) (lf 1071984265065775208) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 860233)) (node (node (lf 96217938911371) (lf 878297596123529256) (lf 96217938911371) (lf 96217938911371)) (node (lf 25841409253391) (lf 8264952079822667284510) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027366541) (lf 7305649325995941199894) (lf 14027366541) (lf 14027366541)) (lf 7986913369)) (node (node (lf 30238650327059) (lf 1008913531129298998) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759956) (lf 8264961099116549947444) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 7969822192339821985828) (lf 119311441748167) (lf 119311441748167)) (lf 3359007))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 1400995) (lf 6198808653873847435288) (lf 1400995) (lf 1400995)) (node (lf 4094009373) (lf 13959913552) (lf 4094009373) (lf 4094009373)) (lf 1876131)) (node (node (lf 7379454317793767399556) (lf 1008913529116033048) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447402149) (lf 6641602571436743295004) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503777927) (lf 127552476479496) (lf 15503777927) (lf 15503777927)) (lf 1941739)) (node (node (lf 44531361882121) (lf 878297596391964716) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362461229) (lf 7379481348182792060968) (lf 4362461229) (lf 4362461229)) (node (lf 130855843971214) (lf 135250937036836) (lf 130855843971214) (lf 130855843971214)) (lf 17181802684)) (node (node (lf 100615985488007) (lf 5756068777307456864272) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107859607) (lf 8265105225299742343240) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348809) (lf 9076734924254977064998) (lf 53332287348809) (lf 53332287348809)) (lf 3326247))) (node (node (node (lf 2617319431) (lf 711647910458277904) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113757855906) (lf 8264852997332330070040) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228309039) (lf 828753601303609382) (lf 4228309039) (lf 4228309039)) (lf 7852564517)) (node (node (lf 95117487743115) (lf 963856087936163868) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154468875) (lf 8264952078723155656732) (lf 3154468875) (lf 3154468875)) (node (lf 57730333745221) (lf 8560027917512914272268) (lf 57730333745221) (lf 57730333745221)) (lf 893033)) (node (node (lf 14161191059) (lf 810743601377476654) (lf 14161191059) (lf 14161191059)) (node (lf 335889) (lf 7895990184446622285868) (lf 335889) (lf 335889)) (node (lf 123709085524113) (lf 114362363281476) (lf 123709085524113) (lf 123709085524113)) (lf 3326211)) (node (node (lf 48929945329673) (lf 6715317483540607893520) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558553) (lf 10403020812) (lf 35737953558553) (lf 35737953558553)) (lf 15101272265) (lf 3375425)))) (node (node (node (node (lf 155659) (lf 3408215) (lf 155659) (lf 155659)) (node (lf 1286299) (lf 6641602564839673528336) (lf 1286299) (lf 1286299)) (node (lf 106115288703129) (lf 891797947900542990) (lf 106115288703129) (lf 106115288703129)) (lf 778271)) (node (node (lf 22541666230281) (lf 1008895936393117712) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005338427527) (lf 7896017195049270280216) (lf 127005338427527) (lf 127005338427527)) (node (lf 140750441922744) (lf 140750642962500) (lf 140750441922744) (lf 140750441922744)) (lf 16040927463)) (node (node (lf 81604190059559036492267526) (lf 900809546275553310) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130303739076749) (lf 7379472335485979164702) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502109321) (lf 17181081620) (lf 119310502109321) (lf 119310502109321)) (lf 974963)) (node (node (lf 10268876933) (lf 1008913530995081268) (lf 10268876933) (lf 10268876933)) (node (lf 93091568025198314593337364) (lf 8264952088618760306734) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134154513055892) (lf 17181769832) (lf 134154513055892) (lf 134154513055892)) (lf 3195157))) (node (node (node (lf 1335443) (lf 3539297) (lf 1335443) (lf 1335443)) (node (lf 86441664369572064459407374) (lf 8264952072126085890064) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564851) (lf 747682760361295894) (lf 1564851) (lf 1564851)) (lf 141302345490641)) (node (node (lf 110510650499205) (lf 819744752580083736) (lf 110510650499205) (lf 110510650499205)) (node (lf 3825541157) (lf 7084261378811794538524) (lf 3825541157) (lf 3825541157)) (node (lf 13490495621) (lf 1108016360619688046) (lf 13490495621) (lf 13490495621)) (lf 128108608430249)) (node (node (lf 10671480967) (lf 819747502097350696) (lf 10671480967) (lf 10671480967)) (node (lf 96218744414351) (lf 7379562407478526738462) (lf 96218744414351) (lf 96218744414351)) (node (lf 13960249484) (lf 9076545764274534137878) (lf 13960249484) (lf 13960249484)) (lf 7852597337)) (node (node (lf 84023517546404981246148614) (lf 963875879145463872) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 7896107282434980642868) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 7305793448880598712356) (lf 122610110881943) (lf 122610110881943)) (lf 3522847))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338053) (lf 6715317487938654404632) (lf 29140078338053) (lf 29140078338053)) (node (lf 1581245) (lf 15973179502) (lf 1581245) (lf 1581245)) (lf 1990891)) (node (node (lf 9597722763) (lf 756690501989851164) (lf 9597722763) (lf 9597722763)) (node (lf 101716168319113) (lf 7895981168451274506268) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964805) (lf 7305658325498614562824) (lf 48933166964805) (lf 48933166964805)) (lf 15906676909)) (node (node (lf 114908697059469) (lf 819749693805658147) (lf 114908697059469) (lf 114908697059469)) (node (lf 385065) (lf 8264952085320225423400) (lf 385065) (lf 385065)) (node (lf 6510223433) (lf 108862791794726) (lf 6510223433) (lf 6510223433)) (lf 210014640521278)) (node (node (lf 7895918115861830975622) (lf 6420151563962208682000) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 738675560167014408) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106505241) (lf 1153056756886061112) (lf 48934106505241) (lf 48934106505241)) (lf 3424565))) (node (node (node (lf 4764852231) (lf 774708755769425936) (lf 4764852231) (lf 4764852231)) (node (lf 1368103) (lf 6420241640352802766872) (lf 1368103) (lf 1368103)) (node (lf 516143) (lf 972868789379727398) (lf 516143) (lf 516143)) (lf 15638241477)) (node (node (lf 11610988683) (lf 756694358199435294) (lf 11610988683) (lf 11610988683)) (node (lf 11611234443) (lf 8264961085922410414108) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852041) (lf 91268994875406) (lf 48933703852041) (lf 48933703852041)) (lf 16577896691)) (node (node (lf 1220629) (lf 864786796906020910) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 7379508371979579588652) (lf 12282405043) (lf 12282405043)) (node (lf 1990867) (lf 17181474884) (lf 1990867) (lf 1990867)) (lf 3514795)) (node (node (lf 10330573028832560971784) (lf 8264843985735028801552) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953542185) (lf 882790748511567884) (lf 35737953542185) (lf 35737953542185)) (lf 1008925627905540248) (lf 3522881)))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 1286173) (lf 7895981161854204739600) (lf 1286173) (lf 1286173)) (node (lf 833265998702641304) (lf 1062934733740933134) (lf 833265998702641304) (lf 833265998702641304)) (lf 1827031)) (node (node (lf 79791760533807327459983364) (lf 878287699444989976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322021408760414342) (lf 8264961083723387158552) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 614467) (lf 1071965573368102982) (lf 614467) (lf 614467)) (lf 16577847527)) (node (node (lf 96216999387275) (lf 963877533244899358) (lf 96216999387275) (lf 96216999387275)) (node (lf 1062952877763674252) (lf 6715398556030482104350) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107132035209) (lf 8560036929110215540756) (lf 128107132035209) (lf 128107132035209)) (lf 7986667575)) (node (node (lf 12147925125) (lf 878307492667850806) (lf 12147925125) (lf 12147925125)) (node (lf 103916265447573) (lf 7379562416274619760686) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 135256305746036) (lf 48934106488855) (lf 48934106488855)) (lf 3277079))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 999903581552459918) (lf 8264961079325340647440) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1466523) (lf 972862741730230294) (lf 1466523) (lf 1466523)) (lf 140752589668560)) (node (node (lf 110511187435657) (lf 864774695835664408) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999397) (lf 6346436651858344083484) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027664485213765386246) (lf 6124994647185017716744) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1049465172316979368)) (node (node (lf 1187857) (lf 900812289282998307) (lf 1187857) (lf 1187857)) (node (lf 131403384938639) (lf 8265042151815214858270) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966988999) (lf 107763145932836) (lf 14966988999) (lf 14966988999)) (lf 1693418338862825560)) (node (node (lf 87421443301511) (lf 1008911876090257472) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424633258007) (lf 7896071254737473241142) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 9002902910864219226148) (lf 135804116066455) (lf 135804116066455)) (lf 3260709))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 8264843990133075312664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12684992669) (lf 882795697320525860) (lf 12684992669) (lf 12684992669)) (lf 1990819)) (node (node (lf 1155085) (lf 783715955829489692) (lf 1155085) (lf 1155085)) (node (lf 828755251310133384) (lf 7084333436405832597532) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874311) (lf 1153056753664835592) (lf 57729796874311) (lf 57729796874311)) (lf 909359)) (node (node (lf 936828446616682632) (lf 864785697394393132) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362444841) (lf 8265006128515753967656) (lf 4362444841) (lf 4362444841)) (node (lf 1712329) (lf 135251071254566) (lf 1712329) (lf 1712329)) (lf 17248813248)) (node (node (lf 1253401) (lf 7379382255796850196496) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 936833943771676680) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288921) (lf 9076734941847163109446) (lf 6510288921) (lf 6510288921)) (lf 3424567))) (node (node (node (lf 9597689991) (lf 878297594512916496) (lf 9597689991) (lf 9597689991)) (node (lf 88858040197222780681601030) (lf 7379472332187444281368) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575583) (lf 936849887965347896) (lf 12953575583) (lf 12953575583)) (lf 16443547845)) (node (node (lf 10537279629) (lf 878296495940796446) (lf 10537279629) (lf 10537279629)) (node (lf 8633859947400709554314) (lf 7896107269240841109532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527523827993837576) (lf 17181032462) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1108019665060905138)) (node (node (lf 29139004497941) (lf 963865983540813870) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308953267) (lf 7896026213243641315372) (lf 16308953267) (lf 16308953267)) (node (lf 14564352197) (lf 130855172161606) (lf 14564352197) (lf 14564352197)) (lf 3211529)) (node (node (lf 101715094446217) (lf 6641539514444890226704) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825639465) (lf 1044920335097200652) (lf 3825639465) (lf 3825639465)) (lf 12765570287955020955674) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 1597573) (lf 1597573)) (node (lf 103914386137229) (lf 7084333429808762830864) (lf 103914386137229) (lf 103914386137229)) (node (lf 516147) (lf 698140415546802196) (lf 516147) (lf 516147)) (lf 53332555800657)) (node (node (lf 79791760605869320014209028) (lf 756694357796782104) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31338833174565) (lf 7896107267041817853976) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728707) (lf 1044949473161969744) (lf 1728707) (lf 1728707)) (lf 16577781927)) (node (node (lf 9731956871) (lf 774711497837576227) (lf 9731956871) (lf 9731956871)) (node (lf 3154468879) (lf 6715425577628246376478) (lf 3154468879) (lf 3154468879)) (node (lf 8560226109437932765320) (lf 108861718052886) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1112522164304265398)) (node (node (lf 30238247673875) (lf 963870381587324982) (lf 30238247673875) (lf 30238247673875)) (node (lf 134702859460757) (lf 8265042160611307880494) (lf 134702859460757) (lf 134702859460757)) (node (lf 103366625961301253300994070) (lf 8560036937906308562980) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3391773))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 352291) (lf 7896107262643771342864) (lf 352291) (lf 352291)) (node (lf 4362575917) (lf 11141341222) (lf 4362575917) (lf 4362575917)) (lf 1892581)) (node (node (lf 7379382255801213173892) (lf 900827138058944536) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7046766601) (lf 7379454319987958022172) (lf 7046766601) (lf 7046766601)) (node (lf 15503794375) (lf 101164197019656) (lf 15503794375) (lf 15503794375)) (lf 15906726059)) (node (node (lf 1140973577) (lf 1008898681950724136) (lf 1140973577) (lf 1140973577)) (node (lf 1071961176664260750) (lf 7379472340983537303592) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040730767) (lf 127554355527716) (lf 16040730767) (lf 16040730767)) (lf 1693417238545760312)) (node (node (lf 118207768879239) (lf 1008916274136809539) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104703966975552176150) (lf 8265105215404137693238) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076770979996205891734) (lf 9002983975657512042532) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211559))) (node (node (node (lf 7231862348606289805445) (lf 734172510832263184) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119098552453) (lf 6715326495137909162008) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592311) (lf 1071946881670430756) (lf 4362592311) (lf 4362592311)) (lf 7047258149)) (node (node (lf 24740957888517) (lf 864776894858919964) (lf 24740957888517) (lf 24740957888517)) (node (lf 1044936279962452104) (lf 6715425576528734748700) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259986953) (lf 118756651761676) (lf 57729259986953) (lf 57729259986953)) (lf 909421)) (node (node (lf 114358941221000) (lf 1008900880973791267) (lf 114358941221000) (lf 114358941221000)) (node (lf 532525) (lf 6641611587432091074604) (lf 532525) (lf 532525)) (node (lf 14027399313) (lf 130854232637496) (lf 14027399313) (lf 14027399313)) (lf 3219847)) (node (node (lf 31337759301641) (lf 6198808649475800924176) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558581) (lf 140747891343368) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564384921) (lf 1153049061915164752) (lf 14564384921) (lf 14564384921)) (lf 3391803))) (node (node (node (lf 10134610055) (lf 878301992559493136) (lf 10134610055) (lf 10134610055)) (node (lf 100617059377319) (lf 6715398552731947221016) (lf 100617059377319) (lf 100617059377319)) (node (lf 864796144030826654) (lf 140749837656120) (lf 864796144030826654) (lf 864796144030826654)) (lf 7047274567)) (node (node (lf 11610988677) (lf 810734798842003486) (lf 11610988677) (lf 11610988677)) (node (lf 3020201997) (lf 6715371534432717832222) (lf 3020201997) (lf 3020201997)) (node (lf 119311039013063) (lf 7305649321597894688782) (lf 119311039013063) (lf 119311039013063)) (lf 1675403390463279156)) (node (node (lf 99516071190675) (lf 1008901980485607470) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638579221) (lf 8265006130714777223212) (lf 31339638579221) (lf 31339638579221)) (node (lf 14161584277) (lf 127557308317776) (lf 14161584277) (lf 14161584277)) (lf 3195149)) (node (node (lf 828746454143238280) (lf 7895918111459421437968) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825541145) (lf 1107970729880502284) (lf 3825541145) (lf 3825541145)) (lf 14899888282) (lf 3211591))))) (node (node (node (node (node (lf 90117) (lf 3424585) (lf 90117) (lf 90117)) (node (lf 972878684850651272) (lf 7895963147455695224848) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288719513) (lf 738675560569667598) (lf 106115288719513) (lf 106115288719513)) (lf 6510338079)) (node (node (lf 13356032135) (lf 900827137522073616) (lf 13356032135) (lf 13356032135)) (node (lf 127004935774343) (lf 6715425574329711493144) (lf 127004935774343) (lf 127004935774343)) (node (lf 1153027620231151800) (lf 1071964473856475204) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7986798663)) (node (node (lf 17043571204103) (lf 864780749256523806) (lf 17043571204103) (lf 17043571204103)) (node (lf 130303739125901) (lf 6641602572536254922782) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147913) (lf 1153056754067488782) (lf 128106595147913) (lf 128106595147913)) (lf 16443547829)) (node (node (lf 99516339658901) (lf 963869282075697204) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864341) (lf 7084360467899201519662) (lf 64325255864341) (lf 64325255864341)) (node (lf 134154915823812) (lf 135254426697816) (lf 134154915823812) (lf 134154915823812)) (lf 3244303))) (node (node (node (lf 1204363) (lf 3473761) (lf 1204363) (lf 1204363)) (node (lf 1302559) (lf 7084360451406527102992) (lf 1302559) (lf 1302559)) (node (lf 1548467) (lf 1071941933398343700) (lf 1548467) (lf 1548467)) (lf 1585320401323098192)) (node (node (lf 110511187370119) (lf 878297595049787416) (lf 110511187370119) (lf 110511187370119)) (node (lf 31338833174537) (lf 6420178592157042720796) (lf 31338833174537) (lf 31338833174537)) (node (lf 11953940559313576148996) (lf 1099005862830047336) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 860201)) (node (node (lf 10671480971) (lf 810740302842593320) (lf 10671480971) (lf 10671480971)) (node (lf 61026049810471) (lf 7379517371482252951582) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906513037) (lf 8560027923010472411158) (lf 15906513037) (lf 15906513037)) (lf 7986815065)) (node (node (lf 47830836371475) (lf 900825483422752832) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002839869819446395028) (lf 7379562419573154644020) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 8560118002699601379364) (lf 119311441748119) (lf 119311441748119)) (lf 3408159))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 1466531) (lf 6346382606463792283672) (lf 1466531) (lf 1466531)) (node (lf 12953559221) (lf 14496784472) (lf 12953559221) (lf 12953559221)) (lf 1990887)) (node (node (lf 1138699) (lf 734173611149213724) (lf 1138699) (lf 1138699)) (node (lf 101716168335497) (lf 6715389547731715719196) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486466154191170060422) (lf 130851011411976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906726061)) (node (node (lf 5435957261) (lf 810742494416699427) (lf 5435957261) (lf 5435957261)) (node (lf 3154485265) (lf 7895990182247599030312) (lf 3154485265) (lf 3154485265)) (node (lf 130856783577230) (lf 17181212708) (lf 130856783577230) (lf 130856783577230)) (lf 16376496316)) (node (node (lf 118208171532423) (lf 5829855753602429288464) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669479) (lf 698134917183275016) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288983) (lf 9076843010646034153510) (lf 6510288983) (lf 6510288983)) (lf 3309867))) (node (node (node (lf 4764803079) (lf 878288798419763216) (lf 4764803079) (lf 4764803079)) (node (lf 8412490009117514285188) (lf 7379454317788934766616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228309023) (lf 882796796832153638) (lf 4228309023) (lf 4228309023)) (lf 6778560549)) (node (node (lf 9731940491) (lf 963877533110681628) (lf 9731940491) (lf 9731940491)) (node (lf 7181033515) (lf 7084369465202851627036) (lf 7181033515) (lf 7181033515)) (node (lf 48933166948361) (lf 6051198666989325418510) (lf 48933166948361) (lf 48933166948361)) (lf 893009)) (node (node (lf 12013723795) (lf 878300895061114926) (lf 12013723795) (lf 12013723795)) (node (lf 532497) (lf 8264925065921484406828) (lf 532497) (lf 532497)) (node (lf 1728595) (lf 118760409858116) (lf 1728595) (lf 1728595)) (lf 3350935)) (node (node (lf 48932092846101) (lf 7084252365015470014480) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362543159) (lf 738675560435449868) (lf 4362543159) (lf 4362543159)) (lf 15101272217) (lf 3408193)))) (node (node (node (node (lf 548875) (lf 3424599) (lf 548875) (lf 548875)) (node (lf 1302683) (lf 6715389541134645952528) (lf 1302683) (lf 1302683)) (node (lf 101716973658265) (lf 936833944174329870) (lf 101716973658265) (lf 101716973658265)) (lf 15101321431)) (node (node (lf 40133852274697) (lf 1008885487811190800) (lf 40133852274697) (lf 40133852274697)) (node (lf 6715398561535624495238) (lf 8264952076524132401176) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140750441906360) (lf 936857584546742342) (lf 140750441906360) (lf 140750441906360)) (lf 16577798375)) (node (node (lf 9961448974183116652550) (lf 900806791725080606) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 846771849111306380) (lf 7895981169550786134046) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595131529) (lf 7305649324896429572116) (lf 128106595131529) (lf 128106595131529)) (lf 974935)) (node (node (lf 12147957909) (lf 864791188308672547) (lf 12147957909) (lf 12147957909)) (node (lf 101716973740197) (lf 7084369475098456277038) (lf 101716973740197) (lf 101716973740197)) (node (lf 134154915709076) (lf 135255768875116) (lf 134154915709076) (lf 134154915709076)) (lf 3277077))) (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (node (lf 855771350710796430) (lf 7084369458605781860368) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564843) (lf 882790749182656534) (lf 1564843) (lf 1564843)) (lf 141302345441489)) (node (node (lf 110511187370117) (lf 819738699561877528) (lf 110511187370117) (lf 110511187370117)) (node (lf 2751766537) (lf 7379409283991684235292) (lf 2751766537) (lf 2751766537)) (node (lf 13490495621) (lf 140753998405750) (lf 13490495621) (lf 13490495621)) (lf 128108541542600)) (node (node (lf 11745222791) (lf 878301994170105896) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971431) (lf 7896071241543333707806) (lf 131403384971431) (lf 131403384971431)) (node (lf 15839395980) (lf 9076626829067826954262) (lf 15839395980) (lf 15839395980)) (lf 7852597305)) (node (node (lf 87421443301523) (lf 963877535526600768) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772698647) (lf 8265042163909842763828) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 7969876235535350530084) (lf 135804250415303) (lf 135804250415303)) (lf 3178789))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (node (lf 55528894341157) (lf 7084252369413516525592) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058221) (lf 16510050422) (lf 12685058221) (lf 12685058221)) (lf 1925315)) (node (node (lf 11476770955) (lf 756694358065217564) (lf 11476770955) (lf 11476770955)) (node (lf 128105521160357) (lf 8264916049926136627228) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 1153030365385375752) (lf 57729259987013) (lf 57729259987013)) (lf 1941677)) (node (node (lf 114908697059465) (lf 819749701120606252) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362461201) (lf 7379517376979811090472) (lf 4362461201) (lf 4362461201)) (node (lf 53331750363153) (lf 114360350015526) (lf 53331750363153) (lf 53331750363153)) (lf 210014103650366)) (node (node (lf 7896026205551489900690) (lf 6641512492847125954576) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 7010591510958326464662) (lf 747682759421771784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401625) (lf 1153030369411907652) (lf 5973401625) (lf 5973401625)) (lf 3506485))) (node (node (node (lf 2617434119) (lf 774698305241579536) (lf 2617434119) (lf 2617434119)) (node (lf 30239724216359) (lf 6641602569237720039448) (lf 30239724216359) (lf 30239724216359)) (node (lf 516127) (lf 1044926383417786406) (lf 516127) (lf 516127)) (lf 15638241445)) (node (node (lf 86321394720901) (lf 756691603313459230) (lf 86321394720901) (lf 86321394720901)) (node (lf 15772000427) (lf 7379562406379015110684) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 114358739402766) (lf 57729796874249) (lf 57729796874249)) (lf 16443662547)) (node (node (lf 15944596496403) (lf 864786790463569966) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148170899) (lf 7896017206044386557996) (lf 12148170899) (lf 12148170899)) (node (lf 1728659) (lf 114362497499206) (lf 1728659) (lf 1728659)) (lf 3547567)) (node (node (lf 84122774184073) (lf 6198817656675055681552) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542169) (lf 891797947766325260) (lf 35737953542169) (lf 35737953542169)) (lf 778333) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 10478020865789331144716) (lf 8264916043329066860560) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864792845361676440) (lf 1071941932995690510) (lf 864792845361676440) (lf 864792845361676440)) (lf 14967038111)) (node (node (lf 79791760605864921497911300) (lf 734173610880778264) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 7379562404179991855128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 1098987171132375110) (lf 680003) (lf 680003)) (lf 16040911047)) (node (node (lf 9731956875) (lf 1008895937332641822) (lf 9731956875) (lf 9731956875)) (node (lf 1062952877763625100) (lf 7084333437505344225310) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107668906121) (lf 8781478922788425629716) (lf 128107668906121) (lf 128107668906121)) (lf 135805928259798)) (node (node (lf 6641530511650192507012) (lf 900819991971561526) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 7896071250339426730030) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254295) (lf 17181884534) (lf 65426915254295) (lf 65426915254295)) (lf 3375385))) (node (node (node (lf 1409359877) (lf 3195253) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 7379562399781945344016) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1400987) (lf 1044920335768289302) (lf 1400987) (lf 1400987)) (lf 843877)) (node (node (lf 110512261177481) (lf 878307490654584856) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727112224777) (lf 6641584557038233780252) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736542807803314182) (lf 7305586267904576503816) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 128108541313192)) (node (node (lf 9346855575561) (lf 900812295390167080) (lf 9346855575561) (lf 9346855575561)) (node (lf 855780147877691534) (lf 8265105202209998159902) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16040730823) (lf 108862657576996) (lf 16040730823) (lf 16040730823)) (lf 1693418338862825528)) (node (node (lf 100615985504407) (lf 1008913531800387648) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424633159703) (lf 8265006136212335362102) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 9076689887159191650340) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309861))) (node (node (node (lf 11074183301) (lf 3539327) (lf 11074183301) (lf 11074183301)) (node (lf 88255274414891845003001860) (lf 6346391613663047041048) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548461) (lf 891802896575283236) (lf 1548461) (lf 1548461)) (lf 8929278100447367282850)) (node (node (lf 24740957888523) (lf 783712101566103580) (lf 24740957888523) (lf 24740957888523)) (node (lf 1044936279962468516) (lf 7379481341585722294300) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535120453641) (lf 78074720927756) (lf 44535120453641) (lf 44535120453641)) (lf 16040943791)) (node (node (lf 936828446616682632) (lf 900814494413422636) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3020234769) (lf 7896107275837910876200) (lf 3020234769) (lf 3020234769)) (node (lf 1843409) (lf 17181229094) (lf 1843409) (lf 1843409)) (lf 3162371)) (node (node (lf 13745439023113) (lf 7895891089861657165840) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 1044920334828765192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973286937) (lf 8560262142076933308496) (lf 5973286937) (lf 5973286937)) (lf 3506487))) (node (node (node (lf 10134560903) (lf 810737552788455440) (lf 10134560903) (lf 10134560903)) (node (lf 88859811084653856798556166) (lf 7895981166252251250712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292335) (lf 1044936279022436408) (lf 12819292335) (lf 12819292335)) (lf 16443547813)) (node (node (lf 11611021453) (lf 783715955963707422) (lf 11611021453) (lf 11611021453)) (node (lf 1417261) (lf 8265042150715703230492) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 6125057700878335901710) (lf 119310502125765) (lf 119310502125765)) (lf 2007157)) (node (node (lf 29139004465157) (lf 963877534318641198) (lf 29139004465157) (lf 29139004465157)) (node (lf 16308920467) (lf 8264961094718503436332) (lf 16308920467) (lf 16308920467)) (node (lf 16443449555) (lf 135253218738246) (lf 16443449555) (lf 16443449555)) (lf 3293449)) (node (node (lf 119307280490633) (lf 6715326490739862650896) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825639449) (lf 1062934733606715404) (lf 3825639449) (lf 3825639449)) (lf 1827027) (lf 3293509)))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 86321998758028) (lf 7379481334988652527632) (lf 86321998758028) (lf 86321998758028)) (node (lf 516123) (lf 10403086356) (lf 516123) (lf 516123)) (lf 12986944728738600517712)) (node (node (lf 84122371432583) (lf 774708756306296856) (lf 84122371432583) (lf 84122371432583)) (node (lf 22542605918217) (lf 8265042148516679974936) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 1071971070926241872) (lf 1613893) (lf 1613893)) (lf 15503777959)) (node (node (lf 96217938927759) (lf 774711505823563816) (lf 96217938927759) (lf 96217938927759)) (node (lf 3154436111) (lf 7084360459103108497438) (lf 3154436111) (lf 3154436111)) (node (lf 8560262138234951729288) (lf 135249997512726) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 135805122822326)) (node (node (lf 30238650343447) (lf 963877534855512118) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322458773) (lf 8265105211006091182126) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 9002758795676143108132) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3440925))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 417827) (lf 8265042144118633463824) (lf 417827) (lf 417827)) (node (lf 4362575901) (lf 12349300792) (lf 4362575901) (lf 4362575901)) (lf 1925349)) (node (node (lf 7379454313395251101828) (lf 963853888912908312) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57728185999369) (lf 7895963154052764991516) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512007) (lf 107761266884616) (lf 13490512007) (lf 13490512007)) (lf 16040943787)) (node (node (lf 44531361898505) (lf 1008913530189774888) (lf 44531361898505) (lf 44531361898505)) (node (lf 1071961176664227982) (lf 7895981175048344272936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040648847) (lf 129753378816036) (lf 16040648847) (lf 16040648847)) (lf 17248985325)) (node (node (lf 118209782161559) (lf 1008916280780783688) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407757334) (lf 7896107289032050409536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061472918) (lf 9076770951952484466724) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227943))) (node (node (node (lf 1105927) (lf 702640711203520528) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 7084261376612771282968) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592303) (lf 1098968479434702884) (lf 4362592303) (lf 4362592303)) (lf 7315693637)) (node (node (lf 80999653353768227677749252) (lf 878307490923020316) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 7084360458003596869660) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 135249326424076) (lf 48933703852101) (lf 48933703852101)) (lf 7449944145)) (node (node (lf 1543675923) (lf 1008900885470511148) (lf 1543675923) (lf 1543675923)) (node (lf 368657) (lf 6715398563727063498796) (lf 368657) (lf 368657)) (node (lf 15101206673) (lf 135252279214136) (lf 15101206673) (lf 15101206673)) (lf 3227907)) (node (node (lf 48929945346057) (lf 6346382602065745772560) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772813353) (lf 698136016963354636) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509769) (lf 9076897076931306881104) (lf 123709622509769) (lf 123709622509769)) (lf 3506491))) (node (node (node (lf 11208351879) (lf 864780748316999696) (lf 11208351879) (lf 11208351879)) (node (lf 96218610196615) (lf 7084333434206809341976) (lf 96218610196615) (lf 96218610196615)) (node (lf 1581121) (lf 891820488761327684) (lf 1581121) (lf 1581121)) (lf 7047274535)) (node (node (lf 11611119757) (lf 878300893987373086) (lf 11611119757) (lf 11611119757)) (node (lf 7315234853) (lf 7084306415907579953182) (lf 7315234853) (lf 7315234853)) (node (lf 128107132035271) (lf 7969732108252646506510) (lf 128107132035271) (lf 128107132035271)) (lf 2007283)) (node (node (lf 10268876947) (lf 1008913530592428078) (lf 10268876947) (lf 10268876947)) (node (lf 64325255864371) (lf 7896107278036934131756) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443449541) (lf 130855843250256) (lf 16443449541) (lf 16443449541)) (lf 3244301)) (node (node (lf 972861642219094152) (lf 8264852992934283558928) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719541) (lf 140747891376140) (lf 106115288719541) (lf 106115288719541)) (lf 6510321693) (lf 3227975))))) (node (node (node (node (node (lf 155655) (lf 3457353) (lf 155655) (lf 155655)) (node (lf 237595) (lf 8264898028930557345808) (lf 237595) (lf 237595)) (node (lf 101717107875993) (lf 747682759824424974) (lf 101717107875993) (lf 101717107875993)) (lf 778327)) (node (node (lf 7305658333200028598407) (lf 963849490866397200) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 7084360455804573614104) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151800) (lf 1098986071620747332) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7986798631)) (node (node (lf 25840603766799) (lf 864777994370547742) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915460010125) (lf 6715389548831227346974) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035269) (lf 90169885884436) (lf 128107132035269) (lf 128107132035269)) (lf 2007221)) (node (node (lf 10537345173) (lf 1008905283517022260) (lf 10537345173) (lf 10537345173)) (node (lf 64324987297813) (lf 7379508373079091216430) (lf 64324987297813) (lf 64324987297813)) (node (lf 118761350267028) (lf 17181638744) (lf 118761350267028) (lf 118761350267028)) (lf 3293455))) (node (node (node (lf 1335435) (lf 3490145) (lf 1335435) (lf 1335435)) (node (lf 10551960982613777399830) (lf 7379508356586416799760) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548459) (lf 10403102742) (lf 1548459) (lf 1548459)) (lf 123710025179345)) (node (node (lf 110512261111943) (lf 810737553325326360) (lf 110512261111943) (lf 110512261111943)) (node (lf 57728185999399) (lf 6641539521041959993372) (lf 57728185999399) (lf 57728185999399)) (node (lf 1459221259480481796) (lf 1108013062084804712) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 7047028777)) (node (node (lf 11745222795) (lf 878300894658461736) (lf 11745222795) (lf 11745222795)) (node (lf 61026049810447) (lf 7896026205547059920926) (lf 61026049810447) (lf 61026049810447)) (node (lf 15906414733) (lf 9076536757075279380502) (lf 15906414733) (lf 15906414733)) (lf 7986815033)) (node (node (lf 30238650327047) (lf 900827140743299136) (lf 30238650327047) (lf 30238650327047)) (node (lf 9002857884217955877012) (lf 7896071253637961613364) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 8781478931584518651940) (lf 122610110881991) (lf 122610110881991)) (lf 3440927))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 6420169582758764707864) (lf 1351717) (lf 1351717)) (node (lf 12953559213) (lf 15570526312) (lf 12953559213) (lf 12953559213)) (lf 1892547)) (node (node (lf 1006739467) (lf 711654507528044572) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160359) (lf 7084324429206577840156) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 135249057988616) (lf 1646665) (lf 1646665)) (lf 1941733)) (node (node (lf 5435957257) (lf 810742501865848876) (lf 5435957257) (lf 5435957257)) (node (lf 385069) (lf 8264925063722461151272) (lf 385069) (lf 385069)) (node (lf 130856783495310) (lf 101166210285606) (lf 130856783495310) (lf 130856783495310)) (lf 210014640652382)) (node (node (lf 118209782210711) (lf 6198790635077291409424) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669463) (lf 698136016694919176) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348761) (lf 1153035866164822072) (lf 53332287348761) (lf 53332287348761)) (lf 3375413))) (node (node (node (lf 1543626759) (lf 756694357259911184) (lf 1543626759) (lf 1543626759)) (node (lf 8412526037914533249156) (lf 7895963151853741735960) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 516151) (lf 891803996086911014) (lf 516151) (lf 516151)) (lf 15906709733)) (node (node (lf 95118293049483) (lf 1008892084880957468) (lf 95118293049483) (lf 95118293049483)) (node (lf 90068884478223274941366282) (lf 7379517370382741323804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 6051207674188580175886) (lf 57729259970569) (lf 57729259970569)) (lf 860241)) (node (node (lf 14161207443) (lf 819750793317302307) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 6715425585324827770924) (lf 1466419) (lf 1466419)) (node (lf 7718232147) (lf 127556503011396) (lf 7718232147) (lf 7718232147)) (lf 3449251)) (node (node (lf 48932092846089) (lf 7379400270195359711248) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825655849) (lf 747682759690207244) (lf 3825655849) (lf 3825655849)) (lf 14564270233) (lf 3473729)))) (node (node (node (node (lf 548883) (lf 3490135) (lf 548883) (lf 548883)) (node (lf 1269907) (lf 7084324422609508073488) (lf 1269907) (lf 1269907)) (node (lf 106115288604825) (lf 972862741193359374) (lf 106115288604825) (lf 106115288604825)) (lf 1843423)) (node (node (lf 40134926082057) (lf 1008913528579162128) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322024707362447522) (lf 7084369463003828371480) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 565315) (lf 972886381565771846) (lf 565315) (lf 565315)) (lf 15638257863)) (node (node (lf 9961448981879765196806) (lf 900827138461597726) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1062952877763674276) (lf 8264916051025648255006) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668971721) (lf 7969732111551181389844) (lf 128107668971721) (lf 128107668971721)) (lf 974903)) (node (node (lf 10537312389) (lf 864791194952532022) (lf 10537312389) (lf 10537312389)) (node (lf 101716973740181) (lf 7896026214343152943150) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 135255903092846) (lf 1761367) (lf 1761367)) (lf 3162391))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 999886538786652302) (lf 7379517363785671557136) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564827) (lf 891797948437413910) (lf 1564827) (lf 1564827)) (lf 123709958062288)) (node (node (lf 110512261111941) (lf 878301993096364056) (lf 110512261111941) (lf 110512261111941)) (node (lf 7046766629) (lf 7895918118056491204636) (lf 7046766629) (lf 7046766629)) (node (lf 1613957) (lf 76974940848136) (lf 1613957) (lf 1613957)) (lf 128108541542568)) (node (node (lf 11745353871) (lf 864783498371137576) (lf 11745353871) (lf 11745353871)) (node (lf 105015105872015) (lf 8265006123018195828766) (lf 105015105872015) (lf 105015105872015)) (node (lf 15839297676) (lf 91270471270436) (lf 15839297676) (lf 15839297676)) (lf 7852466233)) (node (node (lf 100615582834835) (lf 1008911876090232867) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508519) (lf 8265105214304626065460) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441649815) (lf 7969885242734605287460) (lf 119311441649815) (lf 119311441649815)) (lf 3195173))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (node (lf 88253503491431971867082756) (lf 7379400274593406222360) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685058205) (lf 2097307) (lf 12685058205) (lf 12685058205)) (lf 1925283)) (node (node (lf 11476787339) (lf 878294296783290396) (lf 11476787339) (lf 11476787339)) (node (lf 128104447385737) (lf 6641611578635998052380) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 9076734907762302648328) (lf 40136939708425) (lf 40136939708425)) (lf 1957999)) (node (node (lf 114908697043081) (lf 878301994438541356) (lf 114908697043081) (lf 114908697043081)) (node (lf 532527) (lf 7896026211044618059816) (lf 532527) (lf 532527)) (node (lf 5436416017) (lf 127554489745446) (lf 5436416017) (lf 5436416017)) (lf 1720439936224313406)) (node (node (lf 7896026202252887867526) (lf 6715299469142098378768) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 882790748243132424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288969) (lf 9076734940747651481668) (lf 6510288969) (lf 6510288969)) (lf 3359031))) (node (node (node (lf 4764917767) (lf 878296495001272336) (lf 4764917767) (lf 4764917767)) (node (lf 30239724199943) (lf 6715389545532692463640) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575607) (lf 1071947981182058534) (lf 12953575607) (lf 12953575607)) (lf 16443613413)) (node (node (lf 95117487743109) (lf 878294296917508126) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745452171) (lf 7896071240443822080028) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 130851414065166) (lf 57730333745161) (lf 57730333745161)) (lf 16443662515)) (node (node (lf 29139004465171) (lf 900815593925050414) (lf 29139004465171) (lf 29139004465171)) (node (lf 16308936883) (lf 8264952087519248678956) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 118760544075846) (lf 16309215443) (lf 16309215443)) (lf 3383707)) (node (node (lf 101715094462601) (lf 6346391609265000529936) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543157) (lf 936833944040112140) (lf 4362543157) (lf 4362543157)) (lf 761939) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 10478164998020038606868) (lf 6641611572038928285712) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516157) (lf 1098963530759962638) (lf 516157) (lf 516157)) (lf 1826975)) (node (node (lf 79791760605869319544422404) (lf 711652308504789016) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1384489) (lf 7896071238244798824472) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 1107994370387132486) (lf 1614019) (lf 1614019)) (lf 16040911015)) (node (node (lf 87420906365063) (lf 1008893184392585246) (lf 87420906365063) (lf 87420906365063)) (node (lf 1433647) (lf 7379481342685233922078) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769540) (lf 9076626827968315326484) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 135805928259766)) (node (node (lf 1237015) (lf 900827140072210486) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 8265006131814288850990) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 6789149506826970382372) (lf 65426780905495) (lf 65426780905495)) (lf 3424537))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 303139) (lf 7896071233846752313360) (lf 303139) (lf 303139)) (node (lf 855787295240175770) (lf 1071941933532561430) (lf 855787295240175770) (lf 855787295240175770)) (lf 843843)) (node (node (lf 110512261243017) (lf 900809545872900120) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825541129) (lf 6715371533333206204444) (lf 3825541129) (lf 3825541129)) (node (lf 98531217821732469624815622) (lf 90169080578056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 128108407095464)) (node (node (lf 1140973581) (lf 900827139132686376) (lf 1140973581) (lf 1140973581)) (node (lf 1071961176664260774) (lf 6420241649148895789096) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027382927) (lf 114360215797796) (lf 14027382927) (lf 14027382927)) (lf 1693418338862694456)) (node (node (lf 118208171548823) (lf 963880277192015939) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855654) (lf 7896107283534492270646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191327264458147414166) (lf 8560262117887677497380) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326245))) (node (node (node (lf 13221666949) (lf 734170311808974864) (lf 13221666949) (lf 13221666949)) (node (lf 88255274414894044026257412) (lf 6420178589958019465240) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548445) (lf 1044925283906158628) (lf 1548445) (lf 1548445)) (lf 7852597349)) (node (node (lf 15944059559941) (lf 878297595318222876) (lf 15944059559941) (lf 15944059559941)) (node (lf 1044928033423917192) (lf 7895990175650529263644) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745223) (lf 90169349013516) (lf 57730333745223) (lf 57730333745223)) (lf 16040911023)) (node (node (lf 114358941237388) (lf 900827139401121836) (lf 114358941237388) (lf 114358941237388)) (node (lf 368681) (lf 8265042157312772997160) (lf 368681) (lf 368681)) (node (lf 1712273) (lf 114361557975096) (lf 1712273) (lf 1712273)) (lf 3187075)) (node (node (lf 31337759301653) (lf 8264825971336519286800) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653868811560468630) (lf 1071941932593037320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272279) (lf 9076770976141740277840) (lf 15101272279) (lf 15101272279)) (lf 3522871))) (node (node (node (lf 11208302727) (lf 878300893047848976) (lf 11208302727) (lf 11208302727)) (node (lf 88859811120682653817520134) (lf 8264916047727113371672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292319) (lf 1098979474550980664) (lf 12819292319) (lf 12819292319)) (lf 15369543845)) (node (node (lf 95118293049477) (lf 878297595452440606) (lf 95118293049477) (lf 95118293049477)) (node (lf 3020251173) (lf 6346436652957855711262) (lf 3020251173) (lf 3020251173)) (node (lf 128106595147973) (lf 6789140487533087719438) (lf 128106595147973) (lf 128106595147973)) (lf 7852679221)) (node (node (lf 10182836929063844724740) (lf 1008901980485435427) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8929043885775664726162) (lf 7379562415175108132908) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564352149) (lf 17181491270) (lf 14564352149) (lf 14564352149)) (lf 3326217)) (node (node (lf 119309428007061) (lf 7084261372214724771856) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362543145) (lf 1071941932861472780) (lf 4362543145) (lf 4362543145)) (lf 1826971) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 103364630364308) (lf 7895990169053459496976) (lf 103364630364308) (lf 103364630364308)) (node (lf 417835) (lf 882790749048438804) (lf 417835) (lf 417835)) (lf 1585320401457348696)) (node (node (lf 92918464454791) (lf 878296495538143256) (lf 92918464454791) (lf 92918464454791)) (node (lf 3825541159) (lf 8265105198911463276568) (lf 3825541159) (lf 3825541159)) (node (lf 1459221259681833026) (lf 1044953871208480856) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 1908841)) (node (node (lf 10671497359) (lf 878296496611885096) (lf 10671497359) (lf 10671497359)) (node (lf 7449468967) (lf 7379508364282998194206) (lf 7449468967) (lf 7449468967)) (node (lf 8560262142083443753096) (lf 6125057705276382412822) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1112522164304265398)) (node (node (lf 47830836387863) (lf 1008906383028650038) (lf 47830836387863) (lf 47830836387863)) (node (lf 6936804533563976614036) (lf 7084369478396991160372) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215052822) (lf 9076545771971115532324) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3490077))) (node (node (node (lf 4630618117) (lf 3506553) (lf 4630618117) (lf 4630618117)) (node (lf 1351843) (lf 8265105194513416765456) (lf 1351843) (lf 1351843)) (node (lf 4094074925) (lf 13154607172) (lf 4094074925) (lf 4094074925)) (lf 1990885)) (node (node (lf 7379454317793297612932) (lf 963877532842246168) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716168335525) (lf 8264898035527627112476) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503909063) (lf 108860778528776) (lf 15503909063) (lf 15503909063)) (lf 130857723322538)) (node (node (lf 5435957263) (lf 783720896249823267) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959233624260750) (lf 8264916056523206393896) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130856783577286) (lf 130852890460196) (lf 130856783577286) (lf 130856783577286)) (lf 17181868268)) (node (node (lf 100615985488019) (lf 1008923970718318659) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957927) (lf 8265042170506912530496) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 9076843009546522525732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260711))) (node (node (node (lf 1006706695) (lf 878287698908119056) (lf 1006706695) (lf 1006706695)) (node (lf 99517413499013) (lf 7379409281792660979736) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592287) (lf 1107975678689460260) (lf 4362592287) (lf 4362592287)) (lf 7315693605)) (node (node (lf 9887652990688889487364) (lf 900805692213452828) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3154485291) (lf 7379508363183486566428) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 7674584201973245181964) (lf 57729796874309) (lf 57729796874309)) (lf 909417)) (node (node (lf 10134659219) (lf 1008900880973979692) (lf 10134659219) (lf 10134659219)) (node (lf 4362412049) (lf 7084333445201925619756) (lf 4362412049) (lf 4362412049)) (node (lf 14027399313) (lf 17181376568) (lf 14027399313) (lf 14027399313)) (lf 3260675)) (node (node (lf 48932092846103) (lf 6420169578360718196752) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339772813337) (lf 698139315498287116) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509721) (lf 1153056760509939822) (lf 123709622509721) (lf 123709622509721)) (lf 3522875))) (node (node (node (lf 13355835527) (lf 864770297789153296) (lf 13355835527) (lf 13355835527)) (node (lf 127005338443943) (lf 7379481339386699038744) (lf 127005338443943) (lf 127005338443943)) (node (lf 1441187619047702584) (lf 936856485035114564) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7986864231)) (node (node (lf 6346382602072256233604) (lf 819744752982736926) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7315234829) (lf 7379454321087469649950) (lf 7315234829) (lf 7315234829)) (node (lf 114912455614601) (lf 8560027918612425900046) (lf 114912455614601) (lf 114912455614601)) (lf 16443662517)) (node (node (lf 10537312403) (lf 878301994975412276) (lf 10537312403) (lf 10537312403)) (node (lf 64324987412517) (lf 8265042159511796252716) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564237461) (lf 135253889826896) (lf 14564237461) (lf 14564237461)) (lf 3293453)) (node (node (lf 972878684850667668) (lf 6346436645261274316816) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107974313) (lf 698139315632504846) (lf 101717107974313) (lf 101717107974313)) (lf 1826911) (lf 3260743))))) (node (node (node (node (node (lf 548871) (lf 3359063) (lf 548871) (lf 548871)) (node (lf 253979) (lf 6420241635954756255760) (lf 253979) (lf 253979)) (node (lf 106115288703145) (lf 882790748645785614) (lf 106115288703145) (lf 106115288703145)) (lf 6376054815)) (node (node (lf 1122313) (lf 963877532305375248) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 7379508360984463310872) (lf 127005875364007) (lf 127005875364007)) (node (lf 140750441922748) (lf 1107993270875504708) (lf 140750441922748) (lf 140750441922748)) (lf 6912794663)) (node (node (lf 25840603750411) (lf 878307491057238046) (lf 25840603750411) (lf 25840603750411)) (node (lf 130304812884133) (lf 7084324430306089467934) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906181) (lf 135249863294996) (lf 128107668906181) (lf 128107668906181)) (lf 2023543)) (node (node (lf 99516071190661) (lf 1008905279020490804) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337380) (lf 7896017207143898185774) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134154915823764) (lf 135255500439656) (lf 134154915823764) (lf 134154915823764)) (lf 3178773))) (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 10551960982613777399822) (lf 7896017190651223769104) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548443) (lf 738675561106538518) (lf 1548443) (lf 1548443)) (lf 141302345490649)) (node (node (lf 92918464454789) (lf 878300893584719896) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112241161) (lf 6715326497336932417564) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646789) (lf 1099009161364930670) (lf 1646789) (lf 1646789)) (lf 7047028777)) (node (node (lf 96217938911367) (lf 819747494782369827) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026049777679) (lf 8264961087021922041886) (lf 61026049777679) (lf 61026049777679)) (node (lf 15839396036) (lf 7305658333195195957270) (lf 15839396036) (lf 15839396036)) (lf 7986683961)) (node (node (lf 47832447049751) (lf 963875879145439267) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424645268) (lf 8265006135112823734324) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653084887) (lf 9076626836764408348708) (lf 135804653084887) (lf 135804653084887)) (lf 3490079))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 29140078370853) (lf 6641530511643681980440) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559197) (lf 15838961772) (lf 12953559197) (lf 12953559197)) (lf 1892515)) (node (node (lf 2885804043) (lf 878288799225069596) (lf 2885804043) (lf 2885804043)) (node (lf 128104447402121) (lf 7379472334386467536924) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453701) (lf 17180983304) (lf 44535120453701) (lf 44535120453701)) (lf 15906676909)) (node (node (lf 79724190736521) (lf 878300894926897196) (lf 79724190736521) (lf 79724190736521)) (node (lf 3154452497) (lf 7379508369780556333096) (lf 3154452497) (lf 3154452497)) (node (lf 1712209) (lf 107763280150566) (lf 1712209) (lf 1712209)) (lf 210014640652350)) (node (node (lf 6715326495144419672198) (lf 6346364587667236257808) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 10402988040) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401673) (lf 9076870042139403075640) (lf 5973401673) (lf 5973401673)) (lf 3391797))) (node (node (node (lf 2617368583) (lf 878294295977984016) (lf 2617368583) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 8264898033328603856920) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 936839992360697894) (lf 4228243487) (lf 4228243487)) (lf 16443580645)) (node (node (lf 10537246859) (lf 1008913529384468508) (lf 10537246859) (lf 10537246859)) (node (lf 11745468587) (lf 7896026204447548293148) (lf 11745468587) (lf 11745468587)) (node (lf 57730333810761) (lf 90169483231246) (lf 57730333810761) (lf 57730333810761)) (lf 1657385143260479568)) (node (node (lf 7748434236364146507923) (lf 819750800632234030) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 7084360466799689891884) (lf 3691421747) (lf 3691421747)) (node (lf 1761491) (lf 135253084520516) (lf 1761491) (lf 1761491)) (lf 3482023)) (node (node (lf 10330573028832560988180) (lf 7895909104260166680592) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825655833) (lf 828747552983023628) (lf 3825655833) (lf 3825655833)) (lf 123709622395033) (lf 3506497)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539287) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1269899) (lf 7379472327789397770256) (lf 1269899) (lf 1269899)) (node (lf 864792845495992472) (lf 1044920335231418382) (lf 864792845495992472) (lf 864792845495992472)) (lf 15101321375)) (node (node (lf 79790579942186610048679940) (lf 702645109250031640) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486285992611741450374) (lf 7896026202248525037592) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581699) (lf 1044943975603830854) (lf 581699) (lf 581699)) (lf 15638257831)) (node (node (lf 87420906365067) (lf 963857187447791646) (lf 87420906365067) (lf 87420906365067)) (node (lf 1062944631225090188) (lf 6641611579735509680158) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311039013001) (lf 8560027921910960783380) (lf 119311039013001) (lf 119311039013001)) (lf 7986667575)) (node (node (lf 12147990677) (lf 864791188510081078) (lf 12147990677) (lf 12147990677)) (node (lf 103916265447589) (lf 8264961095818015064110) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254343) (lf 17181818990) (lf 65426915254343) (lf 65426915254343)) (lf 3227927))) (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (node (lf 999903581552459926) (lf 7896026197850478526480) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1466539) (lf 936833944711200790) (lf 1466539) (lf 1466539)) (lf 140752589668568)) (node (node (lf 92919001391241) (lf 864780748853870616) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833158153) (lf 8264852999531353325596) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 78074452492296) (lf 1630279) (lf 1630279)) (lf 1049465172316979368)) (node (node (lf 6420178585566483398790) (lf 878307491728326696) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131404458746023) (lf 7896107270340352737310) (lf 131404458746023) (lf 131404458746023)) (node (lf 129756332327052) (lf 101166076067876) (lf 129756332327052) (lf 129756332327052)) (lf 7047159865)) (node (node (lf 118207768879251) (lf 1008911880586788928) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424767508503) (lf 7379562420672666271798) (lf 65424767508503) (lf 65424767508503)) (node (lf 118211661586583) (lf 8560181053094384680996) (lf 118211661586583) (lf 118211661586583)) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (node (lf 88255274414894044227608610) (lf 7895909108658213191704) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1548469) (lf 747687708499165220) (lf 1548469) (lf 1548469)) (lf 1990851)) (node (node (lf 765696608578928779) (lf 878296495806578716) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 128105521160329) (lf 6715398554930970476572) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933703852103) (lf 8560262102494514708488) (lf 48933703852103) (lf 48933703852103)) (lf 909419)) (node (node (lf 79724123619464) (lf 864785690750451747) (lf 79724123619464) (lf 79724123619464)) (node (lf 385041) (lf 8264961092519480180776) (lf 385041) (lf 385041)) (node (lf 6510223377) (lf 130853024677926) (lf 6510223377) (lf 6510223377)) (lf 17248821441)) (node (node (lf 7896026205551489900678) (lf 7084234350616960499728) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 891797947497889800) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287234073) (lf 1153035866970128452) (lf 53332287234073) (lf 53332287234073)) (lf 3408183))) (node (node (node (lf 4765048839) (lf 783715955024183312) (lf 4765048839) (lf 4765048839)) (node (lf 56628540203047) (lf 7084324427007554584600) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575599) (lf 1098969578946330662) (lf 12953575599) (lf 12953575599)) (lf 15906676901)) (node (node (lf 9731940485) (lf 774708756708950046) (lf 9731940485) (lf 9731940485)) (node (lf 15772016811) (lf 8265006121918684200988) (lf 15772016811) (lf 15772016811)) (node (lf 99135164195684672269221896) (lf 135249460641806) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16577880275)) (node (node (lf 15944596496389) (lf 900827139535339566) (lf 15944596496389) (lf 15944596496389)) (node (lf 12282388627) (lf 7084369473998944649260) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 127556637229126) (lf 14430134419) (lf 14430134419)) (lf 3178761)) (node (node (lf 119307280507017) (lf 6420178585559972954128) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339638497305) (lf 972862741059141644) (lf 31339638497305) (lf 31339638497305)) (lf 778267) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 10478164998020038606860) (lf 6715398548333900709904) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499763) (lf 1107970730014720014) (lf 499763) (lf 499763)) (lf 1843297)) (node (node (lf 79791760605869320014209030) (lf 878288798956634136) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 2751782949) (lf 8265006119719660945432) (lf 2751782949) (lf 2751782949)) (node (lf 1630403) (lf 972891879123910736) (lf 1630403) (lf 1630403)) (lf 16577781959)) (node (node (lf 96216999387271) (lf 1008913529518686238) (lf 96216999387271) (lf 96216999387271)) (node (lf 3154468903) (lf 8264925058224903012382) (lf 3154468903) (lf 3154468903)) (node (lf 7969930299079227113608) (lf 90170020102166) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 135805928128694)) (node (node (lf 17044108140563) (lf 963870386754863158) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702591025301) (lf 7896107279136445759534) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151174) (lf 7969741127546529169444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3375389))) (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (node (lf 319523) (lf 8265006115321614434320) (lf 319523) (lf 319523)) (node (lf 4362575925) (lf 11007123492) (lf 4362575925) (lf 4362575925)) (lf 106994141370981130044981282)) (node (node (lf 6198790635083801870468) (lf 900803493190197272) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7046897705) (lf 7084306414808068325404) (lf 7046897705) (lf 7046897705)) (node (lf 14430052551) (lf 91268592222216) (lf 14430052551) (lf 14430052551)) (lf 16040960235)) (node (node (lf 44531361898509) (lf 963877533915988008) (lf 44531361898509) (lf 44531361898509)) (node (lf 1071952929991475342) (lf 6641602578033813061672) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16040845521) (lf 118758262374436) (lf 16040845521) (lf 16040845521)) (lf 1693418338057388088)) (node (node (lf 100615582834823) (lf 963880284506996808) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407855638) (lf 8265042165009354391606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 8781623046772594769956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162407))) (node (node (node (lf 13221798021) (lf 878285499884830736) (lf 13221798021) (lf 13221798021)) (node (lf 99517413531813) (lf 6641539518842936737816) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564735) (lf 1062939682415673380) (lf 1564735) (lf 1564735)) (lf 7047258181)) (node (node (lf 24740957921293) (lf 819740898585133084) (lf 24740957921293) (lf 24740957921293)) (node (lf 1044936279962468488) (lf 8264925057125391384604) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933166964745) (lf 114358605185036) (lf 48933166964745) (lf 48933166964745)) (lf 131407344877742)) (node (node (lf 114358941237384) (lf 963877534184423468) (lf 114358941237384) (lf 114358941237384)) (node (lf 4362444817) (lf 8265105207707556298792) (lf 4362444817) (lf 4362444817)) (node (lf 15101206729) (lf 127555697705016) (lf 15101206729) (lf 15101206729)) (lf 3195139)) (node (node (lf 48929945346069) (lf 5829873768000938803216) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515577) (lf 1098963530357309448) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 1153040265822011472) (lf 14564384969) (lf 14564384969)) (lf 3359035))) (node (node (node (lf 13355786375) (lf 819744752043212816) (lf 13355786375) (lf 13355786375)) (node (lf 88859811120685952352403462) (lf 6641611576436974796824) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819226783) (lf 1107986671322202139) (lf 12819226783) (lf 12819226783)) (lf 1892455)) (node (node (lf 10537246853) (lf 810737553727979550) (lf 10537246853) (lf 10537246853)) (node (lf 3020251149) (lf 6420223629252828135454) (lf 3020251149) (lf 3020251149)) (node (lf 110514274869385) (lf 7231862345302922264590) (lf 110514274869385) (lf 110514274869385)) (lf 7852564533)) (node (node (lf 86321931657363) (lf 1008901984982138926) (lf 86321931657363) (lf 86321931657363)) (node (lf 1482805) (lf 7896071249239915102252) (lf 1482805) (lf 1482805)) (node (lf 16443400389) (lf 118761215164496) (lf 16443400389) (lf 16443400389)) (lf 3178765)) (node (node (lf 119309428007049) (lf 7379409277394614468624) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362543129) (lf 1098963530625744908) (lf 4362543129) (lf 4362543129)) (lf 1728667) (lf 3162439)))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (node (lf 103364630364300) (lf 8264925050528321617936) (lf 103364630364300) (lf 103364630364300)) (node (lf 11584834534455200006170) (lf 936833944576983060) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1585320401457348688)) (node (node (lf 110510650499207) (lf 783715955561054232) (lf 110510650499207) (lf 110510650499207)) (node (lf 2751782921) (lf 6198817663272125448220) (lf 2751782921) (lf 2751782921)) (node (lf 1459205866317692932) (lf 1071975468972752984) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 860263)) (node (node (lf 11745239183) (lf 783718705078321192) (lf 11745239183) (lf 11745239183)) (node (lf 7449468943) (lf 7896017198347805163550) (lf 7449468943) (lf 7449468943)) (node (lf 15906513093) (lf 6789140491931134230550) (lf 15906513093) (lf 15906513093)) (lf 7986913385)) (node (node (lf 47832447000599) (lf 1008906378532118582) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 7379517383576880857140) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 7305739405685070168100) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3522845))) (node (node (node (lf 2483200005) (lf 3539321) (lf 2483200005) (lf 2483200005)) (node (lf 1368227) (lf 5829873772398985314328) (lf 1368227) (lf 1368227)) (node (lf 4094074909) (lf 13288824902) (lf 4094074909) (lf 4094074909)) (lf 1876163)) (node (node (lf 7379454317793767399558) (lf 1008889885857701912) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 92919941079177) (lf 6420241642551826022428) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430036103) (lf 114358336749576) (lf 14430036103) (lf 14430036103)) (lf 1941613)) (node (node (lf 1140957193) (lf 783720904101576748) (lf 1140957193) (lf 1140957193)) (node (lf 3154485289) (lf 6715398561528040243240) (lf 3154485289) (lf 3154485289)) (node (lf 122059750949006) (lf 134151425392676) (lf 122059750949006) (lf 122059750949006)) (lf 17181868220)) (node (node (lf 118208171532435) (lf 1008923977362178134) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091751) (lf 8265105220901695832128) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 9076626837863919976486) (lf 1777753) (lf 1777753)) (lf 3309863))) (node (node (node (lf 1543577607) (lf 734173610343907344) (lf 1543577607) (lf 1543577607)) (node (lf 6641602578041397330052) (lf 7895918115857467949080) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 532543) (lf 140748495478820) (lf 532543) (lf 532543)) (lf 7852564549)) (node (node (lf 86321394720907) (lf 900827138327379996) (lf 86321394720907) (lf 86321394720907)) (node (lf 3020251147) (lf 7896017197248293535772) (lf 3020251147) (lf 3020251147)) (node (lf 44535120437257) (lf 7969732107153134878732) (lf 44535120437257) (lf 44535120437257)) (lf 909393)) (node (node (lf 12013707411) (lf 1008913530458210348) (lf 12013707411) (lf 12013707411)) (node (lf 532521) (lf 7379481350381815316524) (lf 532521) (lf 532521)) (node (lf 15101206673) (lf 108864805060676) (lf 15101206673) (lf 15101206673)) (lf 3293443)) (node (node (lf 31337759285257) (lf 6641530507245635469328) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655861) (lf 698140415009931276) (lf 3825655861) (lf 3825655861)) (lf 119311441666201) (lf 3350935))) (node (node (node (lf 11208417415) (lf 878307490117713936) (lf 11208417415) (lf 11208417415)) (node (lf 100616656707719) (lf 7895990173451506008088) (lf 100616656707719) (lf 100616656707719)) (node (lf 141300197744825) (lf 972885282054144068) (lf 141300197744825) (lf 141300197744825)) (lf 7449927751)) (node (node (lf 1171471) (lf 819741998096760862) (lf 1171471) (lf 1171471)) (node (lf 59926403915789) (lf 8264898036627138740254) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906183) (lf 9002749776382260445198) (lf 128107668906183) (lf 128107668906183)) (lf 16443662517)) (node (node (lf 12147925139) (lf 878307492533633076) (lf 12147925139) (lf 12147925139)) (node (lf 31339638464533) (lf 8265105209906579554348) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443449493) (lf 17181573200) (lf 16443449493) (lf 16443449493)) (lf 3162383)) (node (node (lf 7969822186296669536392) (lf 6420223621556246741008) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107974297) (lf 698140415144149006) (lf 101717107974297) (lf 101717107974297)) (lf 6510338135) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p28975 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a347974f1d846e0a7c78e4f4b8dd21c4a7a4c7750fbe2004258c48f09613d1e1d58f1e8e331c641d48f1980de3c6478f4f45847e38f27a1c1eb01793d061c189ca9e333c643e04e578d16395a788c68700de123c1f385cb1e3e3c4425a4f3f89663cf608587830ff51fbe34586ac812f1fbc421806f012d16ee343806f0b753cee34782c70133142c04c4f398082056c25181a90fda1e36420878c87230eac13a438d87220e3421a4f1b9e360252780c68d092e13fc7804f378c8a191c0164f119e221ffa797c6691e5d3cd633f84b29e2f018c78b4f338c663ab2798c23f0521026633486b0812f1fe47644001812e000404c4f2f89ea1aaa796c3c305213cae3438eac9e5312347904f27823e055a792c53b02ad3ac675887ee9e4700dc7864f21806e128a78fc2370d0e09d2734c68f1cd13afe11b81d907563afc04b4f1d863609ca78dc7751e331f7c4008ec89e2f123c341858f09693c562b385bc9e2738fc3fc45bb8b761f02788c81b0f7d19263488e250b53192436b45a38b52168c2fc4f0f863a09ca786c48d0cbe128a2ddc7df100212ca2dcc5b90be616ea732c5d91cc93c2e37486710ca51ff6246806d0996165478487fd03513bf61d98efc99bb00d40188cdc8ffb1e443fe4f098d06165425a4f07812a1dce40d87729e0b07bc03980bc87a71a5c03b84c287a30f4421483d29e07199c3584e83846a3a0a77ec2371df920d63dd8783906a1e0a780c5ad09853bfe00a8011038d3bf633d806b04e920b60d487bd0f2320b43c84efb859e144c05f43a78ab63a121d1c3a708460e8a77cc2070c0211ac3a48df304493bde30884b70b653bd6305862c9c7b020c71e4ef38c1a18c20e7c5050cd21aaa0e5c1cf003a072a778c23d009e097a777c15d03253bb633a82668af315e42fc4eeb8d6e1b5a774c0c901f908c621384210c1e08c2091c12300593b9e23983ca9dcb19440164ee382ba0722770c63b0dad094611a803b05fe094276fc18f07413b76064812e8e3718442fc47178e2e190c38d4e0d841638342fc4edb82fa379276cc46f1c913b5e42987dd883e1fac3ee4ed5876e3b4e42687d190761f42723c4771c8d0f2638a8713079216d210fc209043d3b4623786d690671fe4421883285d30904174802c9d5b018c7564ecf9bde10340c947f788de12023aac76f0eaa1fdc2594ecd8ad21bc2765c01f0ca53b2634384b3891e12ca763c48f00de12d2762c36908693b0e213843306153b0611f86950ca53afe13a8ebd8f6e1dba75dc50b0d553ae6306853e9d6f0b0c34a8075051d3ad60388e809d67024c3d6c7ad1d63210c3b84eaf8ae217e2756c48f09663aae0498ea98fee21043b74ea785ce0cca752c5690bf13a8e28386aa9d431a243564e9f87ce0fdc5d74839887611f23b2c7651071128624684a09d3b1eac74dc8410fed3a6674c8d4d052e34e274cc2ad054234b274bc23504a13a5603980b88ae715cc2fc4e9380e23a4603b853e9d1f153c3734e8d8d121aaa745cc4b18861c8c6224e89891a195c26e84a09d0f1dec3d74e858c1a18b2375c6eb0bf13a0e1bf8659007e094a740c2e7019a04ba73fce7f028604d46754e7f99a604f466b4e7d8e0a1cfa6ffc4751bfd39ee25385289cf3081c231819b044939de38086fb0ca539d638587449ce7209441387e6845f082c1174e718b36122e71c87a4891308f40248673072a0b2413240c18916108424440bf8182004405f47598ee21d5e00787590ead39be30f8e6d8e9639ae423881c8f2b20ec3ca4e69847e0f0416282909ccf19641284e55892e3952732c5670b6d398e2bb85f89cc30da41e64e5f892a08f402b802c9cbb159c2fc478990861e2272dcc130bf11fce40d87f29cb3210c3d64e578dd21c6272ac5ad09f2130a3dac15f08691d8e3b187b4819f083c0674e538aa614a2726c5350a660ce23b5c7a90c3e1dac41447a19c9a1e82728c6cd06710a4e11f82929c9f114410e4e4d90922072725c18d02fa00b20c4c17b031200b2724c2e70671391e30a820b025a08c2722c23f0d360a4a721c447090d39063f8877b906a1dea71bc2091c6d1e2e416878a9c7f210c3f74e3d8d360a42403c849100d38ee3cc881e901b209c4064e398eca202a3e9c80d104e1f4a717c2091c5d38de223821e9c6b1fcc40d87b29c67111470a4e3186c60d3450d4e2f88aa087a716c2e7066938ae34586aa9c530b9c364825b0619389e3868d8c8d6b18e438a46b38d6618e435a4e258d221c52417c191095a162a3b3c767105d388e1ef8e009c4311142404e1f881a120270ec4091bd9386e1ea842f0679386607b821e9c2f090412184349c2b0b9c1884e1388a61b2c3a14e118fc61e6642287989c1f095c225830a9c1b059411747c7908a1f1a705c4990bf1382644188810059381e1b482e7089610d2702c35906c6283a701c44d030637923b6c76d100e166a700c367076d37fe10581b3045d1ede42087b68fd31dac3f44dfd82ba00b26fdc20b046137e62b385869bef1f846fac8490f4137ce42887a7904e1e9a423c849108d37c62408423079937be2038ded888612026f5c84710921f826f4c20901f61e76228821e8ed31da43ce4de788aa0876104818504393796104821c9bc708142fd843b04293786103860308ba0892311c0b50405188631185eb0c41377e35e84330bf1) (ReplayFast.packedGroup 6 0x365204cc0990a513e5e69984c71a613de603b88431f2d1d6e3c1875a875b3c4c25a409981320eb40f981f70af634d47bc81551f490eb61d680991a6a3de466f8f9a875b0eb47d3c1f70af634e4697872b1a7d3e961d18a251a5e34141c18d3e9f4316445a9835f17750eb669a8f79075a02647cdc1550b623e5651c8f919a6634dc2c88d16909334e43978d2e875b02642d88d3500ee0f4c4228fa30a8618547c681f71ef20eb44244f8d87a63e42424c3d1109228e451681a70e2234921d6c0af0759337e03b884281333e3403b80a119be150434480989f1b337c42186691f173a342a04cdf9a6a337c03b8f7c99bf34d466f8f7c9f13314c2fc4cdf99be16c469a83d3108a0eb40fb8f8e9c3711cc70d43ad87a234bc69683ad1f122d343858d409f130a9469c4e678c2a08b266fcd351ef23df414a84c3108a19dc16981f719bd21261e889f913e61c446d38d9d075b0eac1d68d248b63212403985b110863e2267bccf9098e33da2d8c5b1109301cc42480151ccd16c62d88f899092012c02381ef1d7d3de6673813719a93afe7c085848b63212400a80731cce16c40f681ef1ef23e226ccce3f0941212675f80731f2a01cc42488431d7e34d414a82c7059e365467a8d9f00ce3d842678da103de14fc30685e899c3170c2e88a9899bf3e347c58067063609cc3dd87830216031467084e719bd212675f80731a6a21240f78f05017204c47d08f9b1b320b0c3728da29b330a5469a8d990dca33f2751c067063619ec1394d999e121b946cc8687106a3a8c78c4fa38d26130a7d0c073109207bc7cd8f9f9efa34d27ceccfd09a233e27cdc4c30d263e662f4860d0a853e5e69c84dd1a613e4e67e84dd19ed212675f80731f263e5469a8849052a34bc1618f869f2b02f40f68d2e9f2716c47c8cd391a6e1c8c6a04f8f9a72139c69b4f8d99f6139c67e4f8b9b2e139c6cc483580ce0c6c139883502193e266d08da70e46368a75fc0731d7e02f478281eb1ef2210c2a08f810d121abc33485849d7f01cc14a8ebf1f060b1c4218f8687330e642c14f759eea33ec7b08d969f0f339c6998d2d1f0b01a47b04f1d9e3a3a0a7c1cd350dca34e27bfcd390e4a35027bccd370e5e34e275fc0731ef207bc75f815d1ccd3afe0398f7f1ef207bc75f4f818be614fa75fc8430a821a2473381651d7d3dfe69a807307ae0b4c4228f7d9a7213446994f7987ae01cc69a8f7910863dee69b84cf1a653de6169884510913dde06f802c9ec33a0c343831b1e393d663078dfa9e8f042c41a8272909321246d684d11b693ce624a80e300593cd6741868706360a7478ec8010f8209ca788c2b7053a3662785c695051d3c263728dae9d7f1aac3f586670b113a8e1118e758752072a733c1c9039a11d430a8dfa9093139c2678dae908b1a6c26148438d1a130a420c1d71e710f2634c83c890770a8c75f48318d223d82416c06f105920ae2e98f10904f01747ac482580c23c7240dc4951e1520662478f08902f01bc7a34813846a399a408c6051ce91fae3348ea2842b081410a4227840e089a127c235049d095611a8254849b08d41264253846a094a10bc205042d084e1028212893b123424e449f891a127a252c48d094908a61038228844b081c1124277846e09da138c23704e112d624784b484e708dc13947d58fd61f523d4c7eb0f511e7e3f5879e8fb3209c3ec47df904e20923b0c7df0ec11dd63ef87748ebf206c3af47ff90361ffa3c2c81b0f091df640d877c900b20c440248039076200a3e4c83b0f911f0e42287c28ebb21143ae47db90921f6a3e6c8490f991de642187788ea721043a94637905618da2f8c8190be11f6e40885f08fb3205c2f847c3902617c220fc7db083d1d763ec841e85cb1f0c172400f8eba003a3adc75b001d1d4e3a9800e8ebf1d7c00747618ec2003a78fc0691e693bd62ea8ef49df707dc77d4f1780de3c7a1e9c49707a53bb626b8f169d9308f477642518cba0942741c06f1d910ac61588e829c4311bc7104e55810239523cec2090f39059e106816685e30904178428f847e0a3a146c23f0519086e104821a844308241104267847a099a132c23d04c9098611e826084c708f4131428b847e0a2a261c49709850dd6121837484bf08f412f422d841608b2119c20b046508ae105822a8b631a5c2d84e6980fe39a2722c0831c893dd6034806f19e53dce217842b07993dc60168645051d3dbe0d5802c8627043c016430f861e10941894eb789c2128a703c0c5021516ae02084a2865f140424b85ab07a50cae2398e0685230b0c03a823f1d6e1a54195832f05213db603a82c31e591f063ef87c087230a941c8429185223dae1de84349ed31a4438947fd82b61ff2737c6011cdd3d9e11f83c30d320a327b2c6150a793cb611f8f2c9ec70ddc0ba4f0f891e3c3a7b0c5a90e253c8624686571e4109d611b8274872308dc33d8390826704cc0494f5f8cf212ca71ec23f1c793d7601981e101293d6e092802c9e1f164425a4815846e3c3a251c48d0cae128a405c5970be2202c41d88149c7b0f0471e4f598cf63c727abc13f01253cb634c8f2c9eab3ac404a4f4f83e23d3a7a9cebd011d3c060408f008aeb15d42fc45b1892e02042d884c28eff21043bf482d876616544168f1e9ea307cc7a7c04701793d36061810a8faf21243eb841e9e5f)) (q (ReplayFast.packedGroup 6 0x3ab27c9c6611e25366e1608d9a902b1a0440a4f91859619ac1c982649f1f1a044124f8787023e1a7c6c6670d553e1e33082529f07198c2504f7f86d20f3a7bec68104e51ef63c587bc9ef719a428386b09ef3024c75e82729eeb366404a4f6d8a1a1aca7b0c68d09fe1ac26cccd990ee13d0634786b09e7301fc6cd438f8d360a3a182c38f06093cd63bb80dc9d2b07bc74a4f1380760be474b4f1180823c3e1bf82529e0b144c02482cd1e093c2e33982649d7f0da423983ce9ceb19ac2818e578d1a1ac26fcc18b1bf1059e0d781669c830a8418d8b409b7701cc0f680bc9b730b3402480751b3536de2378dee9b6b159c38d4db38086198c250837f1b631fd43b182529b5f010c6d6c6631b3136ae59187aa9b430ab42708da0860b0c1412f4da98ad6059a3d8c7b10f1605d26d0c6631b3f3a5c6cece350941366e347866b1b2f3cc414782650656098a6cac67504c934fe0cb87529a7728e44e8819d13ed34c633a82629a4336643fc4d1d8092097a68bc6110a85343603b85030175342e30a822e9a0b012c28580ba9a030f5c1e883ab169933fe02184a099fb19ec153827299f7185c3a84ce78d0e01bc18e8f1c99c7010424f47258d36047c147472186621a54149431382ba0c4c771471f86623c2a38cc06d1e1d0c0e20184808133026467340cb86061ae406546838c3a1f0c40f439180d23c7c18f8f3c84ef0bbc329410d8be6150a04cc10d01321c641c882c31eda350413b85130d1e34dc3908d3f0b63199c356427780d213147b68d410d0612cc3fc8e3f1a7209dc38f8d371a7e142469886570afe12840208d0487231c64257810d013234bc1c885131a6e1cb439385b0872334bc69c87250e5635041c88d3e909317d429f47c19e263c7a1d9c4af0a810e4634c8f4a8197032c17842779a7221243918f6d1a8107ce2388486821b339c6968d35027a1c640f98099098a0e442858d3100d23a0c40087c10d0e0c6c13b83a90ff61e0c086810b00061fe471f8f0d1a2e0ecc68543918132131438c8f85054234e2086c3910219206e32d80c5007a0bf406e8e4109411c6604c8d011f050e461118e7504ed07ce696809903e607dc0f883910a06142c75f46978d1216ae33286ac872307cc0f680990b5633f41c845ab83e607dc34b8d3683e7026438c84c503e6144c2818d0d19c507ce03384c51e223d8478880671a6a04f405884c519fe33ec40d849b0a0207cc7a08daf0b560f4a67fca030b8633fa685cd411cae34fa680c5031a650e4603484c51d0620043e08d3703ee0e4469c4cfb99f614046854cfb9b5a13dc6d5481b9b6a206c6d0469799f602642df849b0a2a34e439487231a821a5c69f4cff8b7e3a145024cfd895e34e439187290b6316c42a04cfb9a62026427b8daf0e461ca467e8db299f31e646f14cf7884a087a2d8cd410b6234fa1cbc3970b0533d62378484872334bc1c88d168e33026426282951f06144c28186a9059e1c646ca8d970e5a1c9c6cd8cf71b391c666718cf519f633e4396872719fe3404374871899c7019c6718f611b59338e7c28d9f0e5a1c9c6d88cf719c5342e2848da899fb36c467bc5b10a811a5e34b8f4a99e71b9469a4ce58ba2170c4e94ce380ce3d846d94b239d363a0a2d5c7b90f7e38fc3ff8e831b5216ac685481b8e4a36ec3958db90dd23da436d8db6877b1adc40d4099877a01d404c8d1d1f0520b60bf81668dc700f474445b18dd23da21decce71a5a1b8c04c85b1077a345c74188010f821a1c0348ce31cce20b41d48b2299c72a6467181a716470c6c13b46e38dc6337c699482d905a2cbc0cd8bb4905b067c0ce8b228dc7339c2d883bd0dc6348404c8ce51d3220b2672c6e3077a0a547c34ce39cce2972416c82d1f16298e5318b53033a2bf2416ca6316a6067c5a546e380ee3e8c69c86dd1a790f4e18d8272877b026469a86e3077a33cc03a884519ee3e7402582c701790ef637183bd1a6a0f4c35985b10dc6339469a83bd07a6337c67b857d19c6056c67c8295059e33d40ea882d1a021a2c3f543d39f3a33f47c983d30af6340438f8cfe9a3b0b1c05e804502aa02fa3adc75b02151b8e37186b31e691b8e69a85b11a3a3cd404c83bd027a3ce40aa8f970a4a1b8c69d4f399a2e0b3c7cb857b0afa0e8c6978d051e7234fa7a0c67b0d0e36ba79cc1d51e813cd669a8f7d1a3b01dc7d183bd01323e623fec68b0d610ef669a8f7b00ee210c7c7409999ce0ef47bf8f79013201142d88f831a3a07dc7cf8d330ffa34bc696829d1e311ff60fb87fd1a653c262238de49a4711c41154d1f80823c321dec3bd1efe3de42d88f8d1a3b02bc3594d0d853a34ba3fec0691a3e3cd468e43bd9a4616c47bc8f7f00ea3e3405780991e123db40f8823f008a07442a08f810d2a3cc41d483bd0806345c0b38f391a663e846868db51b761ff46d54f099a5e345c6998d370b222d4c15b8d389a47339c7bf8f790b6234d47c680af1a463c22690cd211a39348e6968d211a4636d41508f749a47164474c8b529a43019c6908d2305423d827c6cd351d0a3e547c8854f17813e2e23a822a9e330eac78c4f7f80ee0f4c4218f8b03ee3dfc6974f8b80ee210c7c64f799a6a3e2c7bc8f971a693e7e163807501753e6e3458f4a9f173e7c3348f9b1f153e7e7cf8f9b9a6a01dc4218fa71f1d3c467888da30542) (ReplayFast.packedGroup 6 0x193c77250eb80c60abc87550ed854643ae0f280949e6f08341078f36a1d317d4344868d0a79439e332850d0d55439633286aaa1c719a42838f408f5b1eb404750e1a1ae094286fc2b92169036e06d8c46a1bb017c0e9808ea163012c02385849823031409a80dc81b7304406d90b1178d436e61f84cb188943562fb858481b7036c5f050bf828a14e45f640dba17e304486a852b21b6036c3708539181d036e031848f027e0bf401780c50dc24374640805700aa31546108235055609443d587af0f661d4c3bd877301b605ac04750dd827e133440d50db8a661b8464750d989d614ec64750d78f661dcc7e141cf8d12073a86ad0bf0d1214ac0e7852ca1a7012461b4eff87823bfa867c535193543363019090a17f1b6462450b9841e082c85f50b1809614b262bc68f051d304685c8c1097e7315c8588bf298233044213843306220834216820f0a5614b424a802d047e0cd485d90cb2166315c8678bf298af0be417e8c56a197432c18f831b18d9432e2fa85f7180a0c7472d50bb841e082c2aa812ea173083410790b8982308341078c112173397c2964c11885a109c21983112176432c1998c11041a083c86790cd21714346631831b180d433e5f28bdb17c60c6c17d90b2a19b10b42138433062242ec865833318220bf4859852b0aaa0d3c43450c7841a083c86350cb8a7214aa864cebd0125431e131823d0c7e00b2862c45d08f9430e85b850b2183430414b82ab17954306627829f179142de85b82ad0542313a85bcc55052e31aa608c42708660c44106820f216e00b45f9823d18ae0be429585550a7221a409a8c10a17f052c09750bd9c7e3c3285dc20d041e08fc85cc02d216f125429650b58cf23ab2859c20d041e250449f802ca1630bec5f14e7d889e39f27d6c69b01063eb2857c241047e0cca856c5fb1ff9070e717804d20e506fe0df81c3005942ae2538526a153180410285fb0f85429e2b385d70b091c0e24a85268dfb1bf43818652a14b18048198e6b0c39428e23a8613038a08ba850c475036608aa84fc613036a08b284ec613036a08ba84dc475038208aa84cc5fb210d425e7318526a12b17ec8438e3b0c39424e2fd90871c76187a3d0c7a10c414246113908f8f421872846c5d920f1422e4238df508d6418411386cd01fe1512844c6110a893be62b38611096e175c77b85b50e0e065477c50878882035c10b508584fe0f42841c09d02ad16862d0853ea103115439f507f81e241f219dc5550a510cde19d842b066d41f60c2821aa0f709e41e84b9f87da0f8c5cf5079830a161283bc2791ee73dcc19a507581e238ba839c4551bc941c6078821aa0570d9c815506f88de387a658c4490e9e32c2836c5530c5941ae2248740a0d3111c10e448588861024242506780f60a2a832c55b1de9418e368906188d618243a5505f88da10d282ec46f1c39190e3a787408b53190c2d4505b8e1a0d9c76b8748a0b309ec1428410a0af15fc80650558e9e402a114c74d1be608a2728c0ff1ca1414e3378260a0a315540aa504f8da21d1a826c2790669412e366811f0671412613086730cde1d0a823c0f11c6d411622a8740a08713042a050418ebe18da810c605204140fe385903d88be1d22181c46d060540ee08f8332a0733f7c2cd50378802120281ac847206718047f540ed8abe18b2070c0ed01c140c634786aaa05f1b443a540e181c200b23e9c6091fd51e763e983b681cb1e746f2804d01ca05dc016502d84d20ed2815c4630c0e069c3878229076e40a63e887a4851b1a54146502780f60ce2812c70d0e923fdc39950238fd220fa810c70b0e91407e3378264a03b095c80d873b0619406e12b839ea03311147f950178ace16d280aced30769404e1b3870d04d60ed43e8884d1fd52ed63868bb4a023178c316500f80f600b2806c60d0c5d402e306855b0c6140260798310a00f1c341db50058c1e37fa801c4491fe53f9623b8fe4a003170c3104fff88d61d246f982269ffb05c410a4ffb831e37926eec70d1bb93fe639a8ff78eca21327fac7d910a13fce23784869fe311bc19c4fef8e221d227f6c19f076d3fae2328fe98e1a1d227f3c5f30b053f8e3058fe29fcb046c7ac4fe38baa18ba7f0c11b06713f7e40688509fbb19cc1304ded88da0fec6f64fdb80a6097a046c08d199d3f660ca8707079d349e13c8332999310043594cb38cd60982658c46d08061212035cd2700d601bc0368cb080d7349c664806b1965349e02f806100c6349a754c06109ae1a1c04a8ea909693f5e3318f129dc707ac7714fd58092098a7e9ccdf0a0606ec05e4cdf8a06337a7e8c05d0272023a7e7c1df1e221eb40004dfd80f237f27e6c14500013f2e34382729f933c4c09f8eb29f8f18cc1394fc5806a04fc7598fa69f8704fc0004fc18d123efe33586ae9eab00dc0f28f551e193ef633586ac9f7704c47564fb9806e3dd238fc07b0e3d3ebe0198fae849b0dfc1264fb7855619841c2808f1f6b1eb41294f9180a63e427d9c66319fd3ec63098dfa9f5f138c25046ed8dda0dd27d6c67500ae365a1cdc0530ce60e6c1324fab8cae36627d4c1391d593e9e32c8f129f4b36640494fa180623ab27cec2f108691aee35d82f09c7b00dc04a41338062017409945a5857a38f22d0c5a50b4217e23d8c7b104a53e660f280009f2f015c6cd4f95806e))) (q (q (ReplayFast.packedGroup 6 0xb424b853e814f0f24053823f217d3aee24b853c98bb01248634be997e20be462a46e39f4e2fa2069cc37055230ea053c3c901b610cc213842d041e082c62e830b01a63f0c371833517f204bc0538295216e199487485030d61029e09880a712a742ec5f040a7814e42ca371c0d31882254c75d86e2a1a317d42fb8beb05f23e227e1c0d312a6310475d86e318720c7462446e38a761b9464740d38866317462083c901b610b41998fc301a6432c86b90df21de1a7c3d987f321ea1b8c86850f580963cdc77550ef981e0c6c63550df989e0c6c60150d78bea14a4797853e81a731047e18143085a10cc1998953084e3174185820921ae24fc46882f901a6314c6278c0300ce14a408587850f7e3cbc62790b71d46315286bc3c9217f3ffc29440a7940e029c59a4fff841a083c24a804b00593f0e4a983c9041a083c5f584971f8600b402585289f873104216843306662f945ed813d0636055443749539f56109c2198c5d061631041e480db1f863aec29490b702860834107804b005a3ffc4a98c3705f22f64059886892a7254c85dc2f9186d3ffe213843109a2133c62a8c9d0af615f417c8ca318420e941c289449d77036c1e4866521d23aec2944fc3895e17d429486e517e2142c799853c9f5712542944fa785f231427a9c23d009200b279fc433085a083c105812f0a760cd2497ce1d125d2f66106820f123624740164bc9895e2fe23d6c7ad04992f1614f8f2a87932f145e485f50a7a036c1e48bc9178a2f6433286891cf61aaa799c6651d19316e2fa86970a79305e34786ac97b32fc45e98c99191e305c106820f17b2316c62a4bd980c6134c01882ab1e663f225e2c3c9178a31125ebc4df17b22f5a5e2cbc9178a14a2790c6091ffd3bb608f8a008ffb1ff42db4bc581b62f1427a86650d361aaa72fc0931d7a205271ac0611ea620525e2cbc9178a14a25ecce351f052f165e2868d01b613d48724bc597920f24219820d084e083c5f88bd3193231ac09f829f0dbe32845e28c811cbe0c2c62a82d505f22f644fe4bc58dbe3284030829f027e00c426f80930ee21dbc71f87b7094218cc4128bc48727053c4ff41f5841a0824029839303ea064a639c2b518e52f261e48bc918893aae5f28c6d18ca0e446024e879e6e1aaa66ec031006e2fa2642c68f19092f265e480db0aa21994219842d19ba40c419a4d3f987a133461f4cdd9792036c2a886652176337434686aa99bb17d42a24ca999520d341a28a0c9953281c1ac8a18994f2d7c1ac8b90993f19fc7564c85858a1ab261ace8701b92f2606d8c35179131e663c84d7099a31fa63ccc7b09c63232637c03500622f8a61ac6650d1215443554bd785563f5a5e4c3c918892f1629d8c0e9787018c7558eec90d710cc216853906661b5a1e4c0db07922fec435851f0a662f0c27284d917ad2f0e5e784cb179921ae5fd83c9041a083c60a8e5f10d62f0c5e48bd105f200ec1568fa709a21ebc5e7877b0a7630445e2486b884e10cc107820d0792305472f830b17f6131410584ed057213ac26c8c17192e2fb466e8d35191608d417c8fa70a763e8c3d587b302a6302c2d6877310d627b4062805d185e34fc7e84c15982a13942758c7c982b2f4426e8bcc97f71b7462447218a3e31ea1e4cbc705721c846378bfb006204fc60a83c9216a31e21e4cc15178e0f243908c6f17f6083c106823d092e00b4029813f057210cc21685351c9a32143b787b70f1a327c27c86dd182601744138c6d0d36211472a858d1826308c61a882702b6074c63681a907520a4a64fc6dd193d322602e805f181a39545ff4c8580623f0c099809303a2303402f90ef17fd31e636e8c90982b2f1c3908c6f17f600c4107820d1cbe0ae460a8bd70cae14e42998c091b3204ca60acbc70e4231bc5fd813f18292fee107820d1cbe2fa436e8bf5006e2fea637c721178e1b746378be317ea00d45fdc53317d62fec86f4c758a3e2fa25fdd0bf17f531be36e8721178e0ae4018813f18de14cc62447218e42317e3728bec8e43083c1068c5b0e4130662ec84c28e432f1c60b83c9182a1c8461b8c1918bd31be85a872185721a742fa85f71f123f1436e806100ba017c6488c65181230b438f872107820b6262fc2b91f8a1b7402e8c9f0a76303262ec20d041e316e72f852898330ae47d38fc50dba1ecc02e805f0ee63f0c0e890ef186a14ec5ff4c17828a04fc5f64c158062437a5fdc139027e2f6a5fcc5f50a790e46062813507212f6629d81528e4701a479f469f855a3e9a1e4c0db07921c8c394869e97af14cc63d47238572036c106820f0e5e1ca43918bd71cbe2fe45ec8bf718ea316c7e286dd00c201746538c6f182a0f0c3904bf985722fe462e8fc50dba018c02e8ca9192a14ec60b4bd9841e083472f82b90b021cec63c8bfb18be2f6486b8fa697b3083410581d103b6078460c83c5038d2f5e642873b19110f2606d87290d3e0ae41e4469f97ae1cec5ec43c98e461ca42df80371f563c843f687b71d361b7434f86e521f243d41e4806321ee172c04a43c98792324a87cc06104e60d3c04943c98bea17dc64a8c650dd20f227d5c0371f5543de03184b4a1eb43d45f68c9b026614ec60550f58a6614d45fa8133182543ce35b8ec0a1e317dc1cbc585041a08242fb8397032543be106820b0b5a0722772c20d041e) (ReplayFast.packedGroup 6 0xace04380db010607d416a842d00fa10cc199805b014e311c299851f056631ac6278be509da318a159c0db00b60acc6508c5917ea320c276c4e51f890ace6378ec301b6016c12d88150f7e1dcc04988cb064e2cd437184e517d107d606d807d0106020402d825b010e0acc16b84ed0a66029c0fa8c1518261b746074c158f021dbc3db8953104e3e3c650495398d61b7463641f5814e311c28f8cdd11963054272895318c630ac0fa8827183a1efc3b990dc982b232c66e8bf1186631ac8778c81018a138c62e48cb981e139460344ed810e036c04182b305ae01f4040805b04b6232c2768c0f09d6302a276c087014e31cc2758c1509da30bc5f68c67192e00c4062831b0afa08dc60f876f21b931ce5f88c3318d643bc64c8031018a13a462ec237193a1dbc0fa90dd1841232e03e80810106016c05388cb17e230cc6078c6b21de431a465c0a700b6020c040807d0dca1ff66058c2f17da319c3c08031018a0c6c85f478182662f82159c0db00fa020c12d8087014e0acc87790cb0f0201f425d853302a628023c0d0cb09d614cc378cc670636302a159c42d01b601f421980830666096c0438392814f311c14a80a71196219415980d301b6020c2d5c295014e232c15980d301b6219403d88cb0bea151435b80a7052a10c42fb88650b560ae41558c8f181e315403181390cde034c06d8bf10042004401880c51d820994131839505e61bc47b3831502161e043bc8c108b570ae463943c98aa214fa053c2950bea16ac3468689014e3db429e40a78b561a3c3fe82950cca034c06d801104ca029c5e383c9072a3e442fb858687930a7c1e445ab852a16aa069c04f01a51ff605390c1052a1ff262dc433085a3d9c8138f2c9877014c2c54935809a0542465c0a7178d0ace61b82b3188907c60f580b681a719bc1848262814f07c461c8075014e0a5406d8c5d01a507c6053829d1875029e14a80a703ee430c0f88f2d1d161ff63328c1683e3029c0f681f7052a17d42fb81f1126a199428187fd19bd07c649a90c303e2435414a8c5b119543560a380da9197232c05d4c5b852a144462d41f1814e07dc0f888490a3e4352861c29500e201d403b89350bea430a62ec30918b9430e34b8544814f029c749c0111197011406d4397841a083c46540a7872e3a4c05350b780e22122053d0c321ae0e5c14a80bd016e029c0a390db216e144c87850db841a17d4107823f1f4d430e86b8397052a3a4c05e8fff047e430a749c5f51d25435e1cb82950bea19bc131830921ad43662fa90d79d26036a1cbc397029a036c04f8075052a1acc49a43978a3e0a542fb80bf0a1e0e5a869ceb11eb91ec633083850f61431e0188133018a42fe11b876ea1770b2c7b04271853e0c6c0ec83ab1fa23af413850b98412083c2aa80fc9ea7053402280ba9e8f0834107823f010600b275bc66300863ace7598e969d53082410780fd00a2149a704c66b1ec1367614d80928d0308341078f528c6b0c9c3408f46846f08dc3bf87b704e609c4084863503421d4a653c609044d326e26990d898c3326c40a8c66986337dc23e495389ca13b463f438f81060e3a2e4c5c9033a30c249acc45054230e2432c29f057231aa415c6090fa637cc73c43c9856a3182164c1db0b223aa212dc0db17c204d409f8c0100e22f1a06dc3c9014e096c28880db17c2311409a86dd180214e462440db81b60f24053851f10ca096c05980ad08660834213820f059200b411e830b12a621a2164c0a70792096c27e850f01b6147c43280b50166131414a885717c230fc6218d9d052a0afc1648c39105630ea12dc0db0792029c28f88650866109c21689350616096c12c82570d8608f416682c91e6e3b943298497194e12045ec820d041e38244c089a5187602bc1f588b8994f036c1e480a70a3e21942138433126a0c2c12c8f3704b608f477286c30ca6125c16482cd085a12045ec8363134924d606d83c9014e147c432820d085a083c49a823d0cde012415f82cd04ce00b424b8ca71bde2f644d2835712a9329e24b851f041a083c6538bd91c11329e219842d029630041998def17b230e418d8ca6926b036c053851f187a0f2405380db0a3e219414a8be11b3a10cc216803d186e0be47eb87af0ef6304449a4d9d986e30f45fdc0430cc636747eb4935980242e429c8535066a0b1c86d492f890232a2466c92f119a132c2708c8c925f31ec64084d518fd23368638c8e919718fc320802c90cb42ec05383c90866109c21688cd047a08fc18590b71236219417c88cb217214e419a48cb847e2f9421690af17b60c6c48f48658412232c11e8be301ae155443248cd925e109c21983c9119a0124185802f217e42ec05390d317c230f417c869f0f661fcc75b8c430a1e2ce486d853317f524be1e488cd009242fc1568c36919b42fc1e4820d041e00b446682b7055a0a8449a80b70c7e24ba49ad0bf041e083401688cd0c7e029c1e4855d05420ab415b80bd125f3cdc61b8c39187609941ff8f30919b18fc24b90bb014e2334132892f10ce157449a8bd9a1b630f2497c3c9085a04c405b8363125d233610488cd092e42fc0538433084e0c2c5ec86e321a2132c49a8be101ae157443350c78992327285fcc452177029c1e480db086617d421686650a221abc344868f0d1a0cd485c85449f87134426e8c7a9f4f)) (q (ReplayFast.packedGroup 6 0xe4e62383930a461d5c5e448138582034a3b1c20f04160cc403d812e8b5305142d44757805e0e4c62380010d121c8403180a70262024c3b88e59188e1adc25785f50dae047c756853f0c6642e417983091d2e30da390c209041e1b2c07e44ed80423b2a1c9c4af188e000406d876307261adc344872100f621ac27647218bea0f221c9c063014e096c049876f1d361edc62380010cca1c843ab868f1d5a18cc33f8bf51f920e4c16086ac8ec7311c0008f3300c6029c12d80930ede1edc332872120621d5e2578eab21963f2a390c06304b6024c3b787b701b601ec6248815187113b62fa84ed0dad1c662fa8eeb09db04ac29f41f5862a1e020a4c67b03be3c1c3d9402f8022036c0fa8235188e0004017868f0bea004406d8eeb066207d4291853e805f13b40fa801101b6013c028802f188e00040538c63189e319403184cd02921d8c38c8c668293004406d805118c63194266802f18da052433f8fa9180913b60fa801101b6014400080a7188e09a4030872118f21d5c3b18149219613b43b787b7102a09cc3438c9089db004406d804d005e024c04a813909da078460647638d6e1a2443547578022036c02881f50e4231e462380010cca021c05387570a2e3a32390c06104d207d40178c470002029c39087550eae1a2477583150ec61e0464a8c8b0d0a05147bc47818d0e3c723b1cc47014e07d400082690e421d543ab8689002e199400c86b70ca6004406d8051005e1ba43b1814518811d8e0308093178a1dc463d90bd19251d5e134802f002205243ab8c0919ce304a3abc0610272024c3b787b71d3620547418c908eab00442fa87548e43004406d80510bea1c843aad0e70d1205242a247218e42133426f8c8a8e4331ec2698c7c829310cc216833501b6083c1058bf9029204ba38cc1450947024c6d6877083eb311c00081f509451a463318fce8cf7198c78844a38bee004406d8051009a16120fac68d09fe4392084c4fb0d55021600084c50d1a43946234001988e02140008c4509d613940844133847a013c0164001988a021462386e5000200dc0844001810a1b940fa80010dca04cc251853318ce018405385330a76302c09c90c9104d128e00086e50266029c33d90cb0946017434886e38272024a348c76f0f6e33f44a9467b81fe128a000c6e50266000433d8139094519ee29d85330b5304e460544ed82722ff2000c0850266125c7a3804d0dca000460f86dd0a66308a000c0a70266195c3728d990d36024c000805d03c213b429d84a38dba128a276c05d1912302a251c5f50bee433c72d428380c230e2099c085188e0a0c09982b3806e149461e41f58212311a099c0a7188e082410784ed0b5204cc098852301fa128c17983090fea0acc69a41338b5204cc0fa44a3894604222d4c0a7028a16a43b8809300c630fa2d4ce3f0b523a2461e45a98a4a311a276cc47002203bc2768e3f09461b9408444ed89da1fe47af8c3e89db083c105806300c201746328c09066204ba1dece3f09450ace3b188128507021411acc470bea148c29e41f5988e148c6454133814e42d2084c5230a4a31f2042c0db010a01ec0848953014e036c042807b0212311c0fa8721026608d401886dd17e908d606d805b04b6029c049876f0f6e33f418e80a70cf6096c7568c908267036c02d825b17e231ac65080311cbd0426042853901b6021403d81f504b604cc0848c8f17e231ac0188bc4821307d4042813301b601e402d825b014e04243df87730ffe024c66e803100662fac5ef8bdd0afa19e438c8bee8213029c0fa80850266096c08486791d5a00c462f4109814e07d404281330212311c06d807900f631946168efd192a068e3488eea8213036c03d805b062a068c6478c65021233f20d1c0db00b6096c0d18bf118d600c43438f788347036c02d825b0dca068a084c0db00b6096c3df87730212024a0d1cbed18ce00c48648cfc8267326c64c84d9191504260188be0810b07d406d805b04b6029c6238109010a323c6048beb018a1b8c099876f0f6e1dfc7518c6502160c5418f8c91188e19bc06d80210d6e16a4760408581b6016c12d80a7010a136433c8fa10cf213640538bdb0eaa1e02042c0db00b6096c0538c4717e2303c01884ed01261dbc3db8085186601fc6358687104902166238c0f17e2036c27683911942096c0fa8087032a021434a81a3062a3baa0d1cc4709da016c053803101261dbc3bf8e06821307d406d805b04b6029c6238433085a082c7618c6f0e42024c3b8876f1cb23a6c159848f05060c54199828500fe09ec0848c5517e2303c61982351f920be406287570c662bd40d184b48213123c12d80db00b6029c63780930ede1dfc74d8679096a0ef46018be3184e031408481a3034e249c3a943bd84b6036c02d80a70cf2311c7e286e51f2a31d45f642b3991e43444098c5285070acc12d80a718de311c0fa8721216a036c04382d5050601fc12d805b014e31bc62381f50e42024c3b78e9b0ee2396400f8c5517e2303c6198fd71f920e4440c8c810cc2328465283bd19451c8639084d909db13b42698c988e43323c371c4eb09ca1c8464544ed89b2133428f8c808727300c78f8c588567021c12d80a707263b0c12d8087029e13b20fac25b01b6021c0538433085a020c03e833303ea3b0c16a82b302a627fc276c34513f9) (ReplayFast.packedGroup 6 0x19c6303819d044918d6301861f1cde20743668df51db203fc11345c99c261b2c296830f0ce2015c38282648b5b18542d4c11d1bf5140630e8e6b0e9113f62398d26893717b42f5845f0e1640e43a44419836611d41e543d5866a0ce4064900e8777154c29543b98d961d021d6c76b044d0e5e01b86571eea19e401b86570b960eb42504393877610641dc432f89fa3d4a184c66f060e098a159cdb519bd094e27a8083026736d442140a580e605740f581cc813b08341078132805f0e141294001800200bc5e3409b881a0b42017c0a5005e021603890d4805f00bc623809b098a0c2403b809d09360214466409d988e00bc04d830900ee17d404e8c7f0a3e14fa04ecc47005e029404d830900ea0274039807702620acc28f8108856717d42fb802f0b6a10b42198333014e311c1598525065e322c3788c2f0b222d0a197c05b098a029c62384cf09ce30245f58c65191e0314799863519210c26749820d0bea083c06d85230a4a18b415984971e8e00b46208c3d085a10cc19984db181a31a418d854912ed0ace1598c8d1916136c63d42b3856631fc2678c7c856713242638c96821330f462184c9187d026e0528e93005e029c623820d0bea083c04d80db0a4604247d38c01085a08fc857896d063630e2084ce93041a17d410780b31f4e10b411f90af123e30e418d8c00813710cc2fa842d0bee082c03b809f00ea01cc04e809b066616d45a08a630d01029674980a7188e0834104820f072e131405280db0a4603f4184852505e60acc11f802d092e0cbc3b182c70212219a159ce93041e082405280db01fa0bcc623852506120e5c26280a704160e4c76e8f3f062a1e0415987fc8727029406d8e93188e0c241cb84c50a4a083c10480fd05e6148c0538433041a10b419981090726437c437887100590e4e0538397098a311c74980a501b6148c292820f041203f417983d50566140c40c8c80821316a41598392814b0e5c2628e93005e029c62385f50bee01dc03a80a5014601c403985b50a02096c08483090a4a0f5404c4501885a10cc199820b13fe27144f58a03033a1a021cbc0a7005e0e5c06d825b085a01d42198071066616b428080770bea17dc03985b5188e082c87785c90d0228040508d3a8d0330a418d8bfe8b93233428f86f109a2139c64645ad80ee17d42fb80730b6a082c50d89ff143a27bc05085c9139114061cb80db188e0216799807701090f56107820901fa0bcc05382b310d50e5e6238e930e410cbe623820f041203f41798309005e029c466882718aa3204159c6630ea908d633180430e3100be017849705663a4c03b85011e8e0e5c79b8681046a1aac0fa4235814e0acc01780770a02125c7498f47041e0834016868101b6311c29285231e6e130c2d6832f086210b41ea82350bea051c2a18f33188908d606d8e930d3a07d40a38c3d1882082c11a80af09ba24244c988b50a13066c6124235885a10cc1998933123e137437841f5817202ec0fb82d2805f00045e38235188e3a4c01781f501b61494465850901b6029c62385f50a7e047c18488269197082c2fa820f0a7e435409745099f86322c2658c7c83eb42dc017c23503ea00bc6238433085a147c291810901b601d403883330a1201c4600450980ea2f6461c8e410636027450d4235805e31120fac02f014e17d426282b30a12143c7498235191e232c0fa8c6b0a7e1d8e2fa90d50ec614f20fac8cb041e082c0378f85181e43540fa812e919701d40388c6b1f0a303a11ac8cb046a249a184c209041e0c2211ac09f046a036a493cc470412083c86c8309861203f2465d0d9098a029c11a882690d731ec6318f85180d209e104820f01fa0bcc40c86570eaa33ca40cc6e518f91ff663d875718c51e062fa85f71f12313c3abc06f0f011d560218d9e846b17d411a47199e1a0e146d84235828e14fa017c001005e144c5e3402f988e19948188c471e66029c219842d066a00bc1598071219608d438c8755013a1aca3aac25b0866109c50389ff059a0c2a38cc25b084e10b417986b3013a0b3c49745a998fa04f460343939a6a04f460142b380022f1a141c0430cc63a5a017c0a70002311c06d8525050601143aa802e8507311c3328e86810b17d40388544805f2f3c5e88bd5179a2f2c2638ce68003311c000802f098a3ccc0428bf9188e00bc042851f1a7d0426291825a810b0214017cc470002199401782830d1a0422017c02f05070acc61f402f872600bc0538c47092e3d1c29288190b523cfc0988283187a125c7a3820f041a00b411e8757006e024c3b787b7102a14ec38c45a9892e00bc7a385a900c2017460245a9885a125c0178f4708660ccc2d4820f041a2064016823d1dca0e4c6238525014e1ff44138c0718c6314418d803512da024c25b876f0f6e3da41e98685190d209e11e8c470a4a125c0178f47014e00dc04987710ede38fc3db87571f06128486f8fc690330004623868d0cca12ec35547fd8b521c6436f8c7d18c200dc864471998b21c646414757989e318c38cc03509450e4e159802f014e036c12d839300b600846458f47010201f43fe43938a52000438c8f2f056600046238f3307251c6629480db0566000462384f507261a2438c43938dbe3242159c00105660e4c018803317ba33742be8bef18de3e445f385810e5a2fda159cc470566)))) (q (q (q (ReplayFast.packedGroup 6 0xc34785c04f1e15410624c84950b053dbe38290409e231c347884e079c0e322a137c26f0fc1381e7038f6f080e3e9a827c5170a3a12e435650438c2a382a820c44f18861d0a6e4c7171b9140c6013801901f940be304846b04493c8e07f8f22875f11ac1d74ca788d6329a339c67300920e727b7cf6f204f110c3fb502585da039c06743c9896e0f22693c6111a4d406e1b1835b16f1403e36680ff066d20fe25385848fab1f5441f4ffd90a61d2a7fdc2ed019d3fbe120823f066919ce1ce867304c53fb64158b729fb3324c3294fcf8e221d327e5c6d30daa194a7e4c5670bae129c2c14fc5908e3f147e3c6cd20c13f1623182071bea211c65383b101fe1f5c16d83389f8707040de802c876311943048827076208927dbc70d15d13e9e1b0835b16793e863878fec9f1f159c29285889f173f7c2cb456f8ade17e266ec6151c163372629c70518a53e263d28f838f2a079a7bcc19f20713dd658b8a811a762e3a63ac60908d637d44238c748ce70e7433983a0839b02040e64c27984e3dd45ca4c43873e19bc6214f7586960d0c5bc4f6f869e381c1ad8b629ed321443d386709eb700046da426f908e209a136c26f04da4102230c079038d0c8e23088470f9a0c8c3eb4f4785a20b6434782929e7f36d45bf42338c2607141194f398c2a37fa713c6d11c4d1d663b4885086a71d6404a42a788e23872152c2a5197235141538d56868f0d4c1a1834716790d4e5a2835316c5381e7038c8a9c23384423e46818c0e1a0279bc36306c22d42799c75121013cb60d88e669e1b18245f54e078896381c2038481080e112c214842b203a0302703ce0708120fec78383611c8e3c32670c44b19c13c1e1b0834f16893aae2308c9c8717112c1c58f069c0f3884755425d889609747034eab8896396c7558ded1a5931ee383819518f53aae1d483611d553c8e25c85409e3b2c5c4158a8098f311ac3048c7920c13c463858bb89be711ac6f94d0386d20f2a668cd0302723342786caff14ce20ac5a74f07860210d277ec22f00f237ea773c045016d3b96091822a9d033a0476e83109dc71c347904ecb896e3b2a76fc04501713b2e308853c9d9301c405d8013025d34b66968b8e9d872e3c5cd8b171d83181c2358781034e31e2696ce71164d32d665a82af054634b265accb7053232d2152cec1054a0a8c6604ec19a9a0aec65b4eab968a2d3c57f84611c693a8e3e687969d1706cc20c83cf0d320a3c03d822a9d131c346c94e878dae363a738c4671c69397e03981cc87271f441c94df385ce0ccc71680ff0d9a37cc6534e5b88e21202728c33906661a54720c0751e6138d63688c1f1be737cc8304e198c0a2f6a703c0f5061536c60cd83b69b5b06541174da18116367e2e981e89a77182473c4d3181f614aa693cf810b692cce6da8b3299fb067c3888392994705a46514c7d98fa2d3a679c43b08722b2a670c30d072a384a66ec1231bf532963a883b8994703441094ca18ea2357264ec70d209d0c8e19187469807300c10b48198852206264dc6111089326638386cd0e99325636a802d18ca410a649c2ef0d79324625b8516991f0ffc1b4881899171d4473e4c81889e3202644c705181d321e1b2881899071c147094c818e0a1d0a63ec7d315fd300e2f5874890a7300c4294c7b904e31e66f9822498eb209c7ec822498e741847288ca6983f182460f4c6f83623dba636c0710175048e094812298d7095c1694c6986ca1f5a191c41d06460ed2633c467044d31960958f5a989f049c6274c6383160e72630ca8117363fb45c74c5f894e429a62ec07f051d3166217833498ab06cc3aa4c53889a3b7a628c1bf045d109635b830c84ef10bc212843304ed313e090802c988f08bc70681cc98870e7c1d0805304c530ce4ad895f0ca530be06983a4985b062c6074c2b866a308c19c4c299d5214aa13bce1704ee10d2613c34b06ae2d8a611c07b1e61307e0828226983b02dc28c4c1580460732609cd7f0a46087a178c0750515033606682f0981f129c2f2858a981b1544068852a9817063c1104c098ca6129c603c5690b05301605a851c98071fa423e4c018bca41e25ffc45d044d2ff62a88e7a97f3114407d831097ef11347fd4bf5834e2fc6303822497df0b9c1864bed85563f225f5c46520492fa601f8fb6872f132c1cb4be7853e38d2138c06104e12f9610485f897c701848764be189ae43aa5e1c4d717852f7e0218da097bb0b0479c483b80c220ea5edc469205d2f664978252805f19840174bd7806a2f5a5eac56721192f4601990dc903704d440d4bcf887e3ff25e6c44b2035093601f824c8e4b020c3924bc980763e0a1e9c5cd19c1019e03383d285cb08e417248278c12209a3c0c4650f011d8e3068762865f01dc1974b4380de3f2a59ac4e31e45298e0398ee2860b013c182499385423a8a4b6c4711eb1254e1048e188eab18543aa492f892e3d1a493c0571a61190e2248642908b020c422490980ae3b22465c46b1bea211c46548cd88e24272465c609104e089438381950b6d22d62fd843f0ba2187471d90ac90d7379410f80c91c95209e23587489033113c0c5870507411ff613c8ee68f0318147f747638aa6150a1d7c6091bea211c11283af0e911d5623b812d04651c86300861c81cb114407247198bfe17ec30e46f1838a3e2a340ce710449) (ReplayFast.packedGroup 6 0x3dc10d49ad838a1d524acc84721d217bc7f547a582463cb4016433d867a34ea241c7a50fa20b7a19ec7a50fa20cf21a9c2dd087a1d7219ec70d05bf0d9c1ee8db081430284703845521024114379866d12b2120c5d38b2d0c1211ac7388b9516660b7c6388bb303320d9c3868beb1e42209c35080ff109a2ef43e880b5076a334413486e91c4a0cda16fc1d11ce211ac3048207136226b47038ba70de602845bc843d067a2ecc0cc83670e1a2fac760905b1e42209c3508bbf05be040c425884d177a1f1c3e880b5096e0e241c383b7076a00fc0d0875706a6332a19ece71172a26bc4d9840504f211cc1e6842f06e20dbc7e58185067a088407b8c6496672cb47388b951c0e2e9c8168ca1081e31c480d448381420ee422a8ca518c211bc24183d7081a381c5998c9d96422e844158a8a966708245998c9d1a5a29d421e86f69a5b0d9c235819b1a761e943e89006993b2a446ef909c96672984593836721b22cca630cca521021bcc630840d1a5a32741ef8d5c98c334b486a8c9d1e3a42fc7388b0d14c210f43868c609bbf11ac7b4902099bb0f741c44c9d9c0e0d3c5c44959877202844ac901a98f703fc64e43cd88e609e423586090ffa31ec1e64ca5888e0b824acc44703e5254e30a82598412385c4a98e0d19b9035612c80d4883309e420284188f97009400f812e82570f741db40d581f20c2a050c0d501420b9c703812b04d91da61ec845884f70b9c136c4530d9641e4709412b81420354703827b0f9604ac0cc895904da2b845908ba108761f4c22c426d88be10dc23e87e1108e1da41368aae8ed3211c17387691806209c216870d204242723b4c45305ce1b2c7098bef06221bcc12280d10ed125667038ba715de2cb45d9843f1d821bdc5df86eb885a36d2095c45305ce381c27e8c4718e21b345578b211226245c596843f08be256423e87e1108e1d2c2fe812b0dd51f4e6f587d2833332940cc8ba6994b0fb41ef8bb298e309e42398df2988f09e42398e2c92eb117c7fe47cb9c8e02821b9c373086909ee05080d51c0e11bc623827b15c22abc7b9846b1be62ba47db826906ce0f7c80a882684f711142378e0712ea1f2c4c4898516422e846f9870d1d8209ec7908bad01fe184476c86eb9c521b2c7098fcb1c2a1bac5f74c039bea211c63947cb887e0b9c71486cb1c2638545f786f301a203e407482450ed237cc13d827d0f961bdc4d047cb847a0274016843506e63f2c7ec4769887e2c9c232836707be1c341c387c50f96211c3b48c028dd702743754975888a1bba3c8c6cd0e8915367528fca81433bf40508b4508d22bfc71a8b4481433bf40508ad71ce22aba13fc43721a1028606a84531dfa0d3c6528b170c1211ac7038b89087e25ec4bc897512ee114c3658e1321da1e5c37d854d1bbe21443d38ca7044a04040818135042605a40b9816d02e2003c5408791081a02845c78ec307be159c6da85d904b631c42908584814310340ca83a908da06a42c680a107a20f3c13f842f217130162f28c0481433e6c389828107960b5c21780a1217342e41884ddf88d625ec4bb9061104e408436687070e1a2e6c5c786110ace36d423684011bbe10c41e682811ced43b62358847104e40843868b9b171e11b42008c75086236d2875c46d206d3f3e3028fce9dfb3bf487380d4a1d30d9c19150e788a63292872c4750416114c70b8ee4a1bf1c2c39a43b988a60ee286ec3eb1c222f3a86bc23d047e0b4a77ecf07188f035486b8615088a387c238820b0bf23bf42b38c46a1b7082c6da4ee5841618542fc8e0b1c261b2c2b585770a5a03e40748fc31dc9387e2388e1ea1b3067c76a50d781aa11c422290368a9b151c2a68527094e2e62191c70d0645035606a901aa1a3117c86142e38fc2211c81040d586b6381c5b68acb087e2cf406a846f068e2dcc1718b0d0def1c3437b4e658c263992136c60904d9429e2078ca0a05b0fb41f98a96993b065438386cd1c3525661f68b2c8def11941ef8367040e18244138f2120b6213407f82db0fa240b419946f588921202377c46f206d08ce200820b0c2a08cc2fc434788de112481b4233825a11bc13c8df104660cdc37786d50e250b8e72380d581aa0d6c5868e7116c50b862368401090509b67db903c83330f8c5d040d5984e0d1c59e8b6308d22b2c7038b6d087e08144ae895921ae0f5c206840114ea2dcc0b88367193a1c34425884d214e1e643ae87d10dea1bdc10982e105c60ed41db80d5033209b272dc6f30e7d0d1e1a3834315ad31868538c9c868f0d1c06b84410892082c70390d121aa0d0c5c78b8906ce396c1eb840d15021c340b882130f2e1f346da8c60a1af112472d50d588d211945c750d1889211c481b50cf84f2386a864cc4d1b693dce2398279080243243d38851104e418438386cd1ee54326200846b0c12329c11280ff032a431e27e842f0ff942de23990b69f073e0c3cd50c387da11f26f8c27908e237c279fc7811e7d3b5623287111daa1e023b0c16d02e61d8285fc3f307be2a4285ec66b04c942e607c80e9005a06241b781ad1b5142de6fa884718ea10bc63950b5837642be3088e6488b3116423e4c7388d631ca853c367109621343e387d10eca0e241db81d70e692fd62318bf4a13b36d45dc508d8f3208526cac0571b2940a60d38607076e40a411250798622)) (q (ReplayFast.packedGroup 6 0x11247ad85270e8630a4253857b1b6a27944f385cd0e161a846ea8f9b1ba537162fd8dc51bb30d644ed4dc58bf63d6c70986cb0e0a149c4ef84a7086e20f64f285cd221920367ec87e68d5317ec7ad83b91cfa20f442e885908921cfc83586c11cee277c354880d1bb20fcc39789c10bca375a41ec9df13b62764297c52f048e34d2406cf5b1b8a112439f86f30bf617b42f5840d080227044f085d11bae175c4f3870f033e1cd42cd880d107944363108e7321a1442e83091099cd618827adcf5b0a8e17ec886910790b2217425385270d7e1b143608e770ca615a42c48583000215d42eb85e50c2a279c88389c09eb7442c2a385fb221e1afc365854913ca44247ad89e6a2131c2c88486890a823d94888c0ff1e42275a884ce7b094e146428a80450bca3ba44e091090a7d443e2a385fb0a4e129c886510b8bf6442c25c910ca21717ec2a3910b221b15244f2510b90b2217425384b70a4e279c35f86c50d82194c73b85690b0600042f285f91382442630a91079bbe275a35ec6c10d791c0636287010e8544162359020a18710dc86151038d46355a76bc2dd1dae2f6a880c5ff0b861872856c43f04293fee03d8c568b3b1c2c2ce4fef88d214026f8c4011be132260c58c88872f018c1cb4be1806a2f82017c03f005d32163338c84992710fc8564125824a3fea369c6d319250c4621980010d7e109c188463588d618d21eacfef07a908de03282368b4318442d0508b8c12422a82dc46520b54076225901c9a030654680431380f20c4a420c48d1081384621d8e1086e708341b94e6d8c0239b430e46eb8dd612027f9c5d11fe543fe22082168eb31d646f14f71847e3dc2708ce11042d059e0bc8166a06b40d440e4b25a0662c9287ec45d0ce120e622e883898cf041463345b58c2216d287dc0810985334e00d801101f932be30187970f3237d440f8227027a187a656ccad195e04fc6694c0b981627442e28a389d9b3b34657814519d543e6300872108be39b2874c6012079435611e90e897e72fcc4fe4c0b8b9e4352226c44d181543d62e690f4905b15ac41650f58ba2274237fc36d0dfd43c6300861ea1df126432786450e2a16f2876c43b042d43a6120830ca1ab17044e950bf8d7e000285cc5cd11bd427e3868ae6a13b42944f04ff7889e1bf43a145018c02140239ccff70e71424623590cc82cf15ac0b35029847a40a2847c5cd1775414e077802c905b0dac416504b8cde3f520b3c36b02cd3b3609c813d197d1bfe37f8ecc8027004c008812ea05b1e6410b5029847e0b42656c139026a32b280dc603211e089266bd01b19ae04fc65f501b828605146564c6b881631aa80ac31f0636353a809c0f1043d3ff6301845d07593fce2e18a729fd7180c22e90909fb31f7c3104fcf8ba21cda277c5cf0116152c2774fb78b8617345a94f698bfe165a60ac01b182931ce4238df505ce11cc6394ee1823a427a721c0f31b631554295454d8a9a150a668c0af02ad31f623a85ac8647119c338431786460c5c2238c7d16923fcc6684c7d862e411c63e8317014228c40508db120d227526d8c0a1064628141ed820906ce028486c8db5147931f62368e43062f0c8c18b8b4918fa2db480c8cd186922e2263ec31706462af61aa8b48862f3da477085a906460c5c5578ae9157a11ac3048c7d20323e9c56b4c7d862e0c8c565835515790c5e7b48ee10b520c5c63e8445018240641eb8db10692334458b4db186922e3a63ec3171ed23b842d484491fe643541aa8b73161a2d8c3048fa6862f10fc7b48ee10b5236c41918aff169e11ac30483671f6e030480c83d7168a31f438683169f6f3b842d4832315fe18247b4846b169e10fc6d88b3d20b60b742248ff316893e9e1ed90129f130d145a2452f924e414c778852e9eeb100c0604f69889211b42434f379cee1cfa78ec2870daa0cda770c3232006028450f83491409327675086891dc1294616f836706a61f3a1dbc5cb033a3e24338432381820f5c200840d076e16a41918c9c862f416c42687d1062e0ed2191c0c107ae100420683b7208e16a42068db11e6e0c8c7b48f1d08de1d1c6658a509ed318241b38465081a0f5c3a38a51087e1c34755905b1e4221341908e5b8fa20ed23a3c46506790c8e224836708ca16a46d8840d08020f5c5578a61087e396c3868df5108e0c8c3eb8f750e8e0b6c237904a9e6f16a42068401164e2a446ef84491772184479b811f133a26842aa87410d8a345c39f86fb1f953cde3048b8f17b621443d38ca70aaa1d0407f8f2d8a7e150c769c6c10d261b5a2d4c61508e216a21dbc0a1145228c44ea846506ce1c3486c8a3d0c220edc4fd88271da60b7a1dbc70d08ca11c41178e47032a287c1db8ed31d55396e3e2843f02e2396c1c44f0d84f240ea783c36706a5120e2318482829300dc0a443758802101c1ba44ed8f9613b432941819212099c3378526803b007423040f581ea06041104efd83da08ba761c049016d0076011801d025d13b62768027025d0b4e16982d1016a1aaa712c36708c640a26d8c205040e2aba4d7c181135d36b67fb87369a7718546d64d2d834e3b52628c3db08d2404a5f5c61318a102865f580a11e6d2fae5f580a120323c1a668c6a31cb63c32665c43f0ded31862328fce983f11a460f4beb9f4e028614a836301412cce30888ca935f) (ReplayFast.packedGroup 6 0x168e05389b30c96191431f864f06b244bc61945838c96191431f864f069a34bc23e90c512f6268422b891706c60d7c1ac888d127630cc08d82791d4d029e2c180a712f60d3c897888c8b07029c2c1897a814f169c05385a30422262449d83f10c7e0064132864508921ab435188c11c42368c123895e91831a8c4dd802b0032100c1aa819312be343c61082e7052e0efc68845a78c7e006405385a304ca24ec32280210c9e268479887150e1a1ab43518dc3052e36f22d1c347134211bc10889bb0c8a00ac00c864f0e2a1c3437a8ecf1a0d029e22180a71276101c3fb80a7127644ec053893b0886101c240842b085225ec80e8583868a257a053c3771f3644cc24a84990316230464087050b061afc05385a30b52245a2d1c4990bf220ac6ef89a1137e0da41fd846d0b46169c1e749bb937623040b49139226d44ee20380c0844303c4110513982d241ca171c45f05c544de473817122662622892c443224944d622783a0a267125424c87050b1143462668cc085c710dc17190d0a2631d440504d2d86ce0f7c696512b8e1a0f941358dbe9377193c31f8645225617942ec89bb0d5626fc38986a10e16361a897c4950d9603cc296512d8ab2145a895c169222944a60588202a24f0824705512586d20fec1d05113892e35d488984cb1b11448e71d8620a24311a4736511d989a382a65ac1950e0e16e2602ccb5180910c688e86450c7e10c4355511fa0c2218a88ecf57223a447c4d283a706c6220a88fc497092a155c28a511d8e9e403288dc5cd0ba623027d8c4711f6144662378ea69eaf3d5c88d84d522321314322863f092a1aac6b2511b892a446424b8d5ea2333d5c26484e1092e444c6b75115892a12642c24dc18cba3702141c2fb05053d5e7ab91131b01441e443835b12ad3d5e7ab84cb092a358a7abc4971ad93c6678c8d5a9d7711dc6fd4e858bc218a62a98e8489cf183475d4109892e12547ab84e7021230fc263910e89cf441c24c862909ce189c2fc44e7892e444c2734629893218a42fc51079eae125c6ba91150992443c6c24f579eae125c24a8d691abe30f426791071ac5445e24b8495222e357c2688d64a22f131c26e8d6ea22b125c24a8d69098e35d2889c4c52223191431f86aaa21f3d6c62091071afd44362ae8528a0d715648354f57a21a3d5c24a8629187a382a886c4951ac1441e3138e0aa0d7125c30a906aa1b3207c390506b823a14fa7ecc45f08f93e6e4468e0713113de605986ac9ed7174445c4f5b8c5631343128e0a9eaf12546b44f4f9eca13b21dfc3bf1ed53d0e35b86b906713ca603a8f4e9d67017409d84eb012532e602f8cb89a33018c01a8eb2997300d40ec82af012900f60308cb91d6200f22c8c44710d500f632d803c89cf139c6c08d7709a235b22c7c58f1a32164c6b9458f8b22163c68d4f0b81e6249a273c4e71af213546b544e789ce133c6b74097812e3eca772c5470a8120ee34384d3028a20ea763c6a30d422d52497c057125e3eb271ec1f7017907c603981f09be301a47af403d807a12826edc3a90b1a02926ebc0630066077c04a4dd58d121aba6e9cf490129374671f865709ca3ca20a0c70d132900c60188141012537362728e3c971b1c2c5c64dc58e16266a41bc449106d370617d8e969b3b01d402482bf017524d602389349a8b1b447374d2f87c61162666c60f08e208ba12ac03f0cc209521cac3951e15332603980471e851eee0338c110ef61eea05cc071017132e6018829f1ead325e01a8d9c98ab018414f809298131a1c7634c059a5e351414d8cb897d7180c30f8e6b104d232e465881c90b31744310484388e22faa41ec19b08c6406a41bc74f0e7d1aa61b390d8893b11243a784868863155c7424233888a0c0a046c5fb011a278c11986cb1bb108ce2fd808d13c632044ef8437093a3d6c2a8883c811b17ec119870d13c211b4383808d093a3d6c2a88db5216a2794105843121ea1a844eb8621188a20746648c74846702342fd8233104e436c4eb42338bf612747ad88510fbe15444f285cd0c4102362fd89e70e16170c24e85eb0c2e15444f286a1106e1aa45ed9033104e27744f089d7046631544ec80bf138217a404646a98bf61aa44ed849d0aa22794350870b0b86112442687650e6e0f5c1a287f713b920de24e85510e16170c22487011eb61acc355868b221217ec2f58bdb2066209c4ee89e11be2275a354c5fb093a15444f286a10e16170c42c8e130de61cc441b8847204240cc413845713c23b944eb449d9eb617ec24e89db1c261b2c29384a70af627942e686a1192e374c6da8f9b13ce1c2c6ea449d8bf637144f18f5b0bda17ac30b82f31fb21afc0008db5093a279c2e186bf000236d4224834513ba1aa43f5c35513b11aa64f386a9094e301438589c10dde27847bc87808d5327943508dd320de17a224ec5fb05e63f646e289e31eb636d44f385c3181212742b887eb1e5e17e434486150d5112762fd89e705e637144f184490e0214a4669849d0d56210c3448f650d5315043859110893b17ec7ad8dc513c60bcc7ec89e70b8630242248701098a1aa428984ff0e761c2c6eb8dd11b9a33346ed865f093a00dc03187ed0fea3a6c3ba8e830126370414a8c169baf17ec345910698131b04224870110b221746eb873b0e1637543458c090d553f662fd8dc513c6))) (q (q (ReplayFast.packedGroup 6 0x33bc193813d17d623d238ec263088a03ec2408e2d081a0d1e1a7836112410a662e890a484c71d1438e826305322172131c6e7014e098c3a288570bf6233c40f879919260d1c43a886d0882085444ec16922650d1e37380a704c61d1442b85fb119e207c3cc881d1bea421c1a386110c2a255c43388f090f305a410a43478dce029c2fd83470a8e233c40f8799210e20744a080fb092e21e4096854490af215c44e492b8fbe2162467c3470a8e1b9c87880a691070fec7bf48718c2216f2433c46b0ce11c761a38551208e1c747ab888306b6255238ec3471c6e148c2238de50afe1d0a14cc35b119d098e43380190c7e25bc1318347119a11c42a386e7014e191432786151bfe1c74010802b0032009c7238f711b8621c46a08d5105320a6c6ad8efd198921c649b892b206a4002433c745068e151c37380a720d221c423788670de924763868bea90cf191431f896f0d5a006413187450042100c7988e99123a0d6c433496fa0d225ba46ac4691dad21c6688899511aa218c233887092df25bc4d087450dce029c2388457068e151c688c99511aa26ee6a288709343103437a48d591aa2506300861f103a207c423879921322f6c4a049958bf6023446ac8d51ce2231a4b7c44920dd253638a8e888e8b15541a345a383ee07b42dc4347892e12544b783470b4602c4381c5e50a2d168e24a8d1112de1d141a3c96f0dce029c1a3889d0b4621b469791270a9e17f43818859103a211c22386e7014e2f6c81989410dde25322d1c6e7014e0d1c82388cf0bf622744b780fb092e3b2c7b2854112ae23c407f85c521210d1e07d8497068e168c69783451146047c2a045a3868e168c42bc35b10ad0d1e4b786e7014e03ec24b83470a9e26542d18ecb1eca221c6ef8862932b3eac4b78d2f01a203ec24b8495132a37dc28b49958dce029c07d84970b7e3b2c7b2854101fe26542fd88e31bbe231a4cac99521fe424446349958f3243621a3c96f01f6192c322863f092e193c4ca89a10e0635dc1a38f4f0a810d1e322864f068e1c546be85d71b8526860988fab12de131407d863f092e006424a8d611ad635ec33f89a11a6a098c14a80b31f2a32fa4d0c1311f66010c3f687f51d361dd478f8ceb028e32fc03183550125265637385d1014d25be7d589bb12aa3aec06886e7014e125482388df0bf6110410b87970892149c74786bf068a25bc0008e0b134224347b5846f08920c0c7e2899493431b9c053811b0c261fdc0ab8d2303da268275dc35b11053a3e06886e7014e411c46f85fb0882085c3cc881f0dce1c8405349bba22226ea6fbc1470a81371622383028dcf10c47ad86e69b7b183c23a822e917b100c71048ad892e126445688bd0c2607142de4c1da246324a600c11b1d75168e24a85a292f742042bf90728ecf1ab461045378a6e0002381c6450c7e125c0108019092a307229bc6e1188903ee29b80fb0dcf183438186bf0002382a07dc97b0c8a192c36b85370ece1b9c2df86cd014e153c0988dbd221603ec1ad88f092f7191432586d70a6e1b9c36687670b7e37146fb886320c2182442887df12f6178c053497b892a1264310861d12f630040464df78ece125c24a811f0a7e14a4308860d01e2029c2df8e8f08d6418473688510bf61f7c2f286210a92237a6e2c7670b7e125c24a8dc5023e14fc29486110c1a03c46fb80a69d4f40b440f4df79d1e11ac6fb8e6d0bf62242747c8c71222204473587189bef11ac6ef8e6d0bf6238a6e2c49510c6215c29386cb1a5e449c3088ddf110d370e3868dc4986711ac7364c1d8d5a307229bc5530a6d23b624a84990aea15cc2c445379866191432586d70aaa14dc37386cd0a8e391c05385bf0c422074423911f108e391c05384970c021d2c232908b12020d841a388ec986714dc3a8911c90f3125c84588f0909f125c24a8c3281f7125407d85288ecf125c30a812d0a7d1d1624c849518011b9e366864b0c8a1b5c6e18df71c8e10c40538497092a37a42a885170a2a149c294869d0d7e03c4893907308aa17f43088a630dce447c3a290610e0e24442c7854f1aed1b9e42787670dce3a3c43146e790a21e9c653846b109e1d9c373813d220e21b4760867106b221e442b830310fd37de7238431014e3d5c24b8499121a1804235906110a21e9c11281950b6a37a44db89550ce20d6445c90691349370e32586450dae391c21880a71eae1b3424a8dc3121a237c23590610bf639bc425854712f61e64294912f01a243fc4aa4dc38c8a18fc24b84950aa2145c28a8f791b7b12546978da38d96149a697c4951a2340c42944d0f888e1202619cc330a2d2f0e24b84951b26331c6b48d75006e2f0a619c6450c7e125c24a8515016a1ab2610c497092a156428c49bfa1fa37dc86249a1934222e24ddd117092e12546b08d6b099635e24d9c7ef1d3126862e289b6931312548898d6892f7153c2a488828133091c04c495f918224ee84090730afe361248bce7308f9239e46a8c9312c5186e30d8e3b192523062e885c3117906d624b8613036a428c877488d859a1ac22d3c2150f321f8c7ec418b831644ca2d1c0f10a51160e078844c814f160c053907511cd160e446858306b6257a2c1c0a71bd2239a053c9bb0c96191431f864f092a029c4d9843b0b463e6c44683ed0b061f8c3cc821301a2035c29686cb1865) (ReplayFast.packedGroup 6 0x38342108de4868f117421d85fb195e085a131c3eb137d062e2bc8528828312f484441098032038c82940fb803203ac7bb40a7803224d401680df0325027600c866f21e500ae00c809d01b5000e39180031d59009e0138cc1053e3532013c2b9054232da010c45d2035006637380a709da008400c8497092a18040848027005616fc7ab890d0c7e1e5c5ea90b9222a05a46f1402b8056062c79080ff01f500ae013810900321c1c01585d91eae0502015c0270032125c24c802a8317009c08484ed003224342ec8f56805706ec438402789da008400c802712220b8c0c588fa804f009c79080ff005603ec37385c3014d03ee37380a70042180481e88510fbe03ec24b8ee50c4100ae37380a70042180481e88510fbe042422f89b70b9a140431083470a96221a013c6450c9e1c4c08480210dce029c07d84971b861c2c4db85cd0056221c2a58621103a422c6fa85f51bc2329c60f8027032a03fc1318957219e0cac49b83f510ad00ae084870b136e1b9c05385cd004218041a3861d103a211c6e183a906b22f6c0158956868f1b9c05380190bf641fc47141b58b861402084c0190aa21794427402b92e631cc4cd402786ae00860108019004e02c424b84950ab21c0a013c02101f6009c053855b09cd009e0138019134a3d5c2ec89ab0e1600ac46d85fb0b7e0084280846b07f2241a035c11b21410086010802b9bce0062010c02b0042029a015c019004e10c42f381091349008601388db10fe00642fd86010a9e187c40e88470042241c0da89ab0f023ce44c84021804e236c30085fb0a9e187c40e88471bea03ec24b846b194e03fc2a28611204226aa00cc019014e10c48878019014e03ec03540198032008432585d1112100860108347004e00ac45983e713220da41eb801918a6236a010c027004200ac43f854f0c42006446d86170ea220843b28027224e420430886f321be26aa015c3630055215e22f80fb103a20a442387e9206611f41ab834b06ba10dc4a3896312fa311c492464ba24e184430b80270ea2257a015c01900422174893802b0c22221a015c2e30c9621d200cc0270422006442b881f0f3200ac45987211bc622741a3402b8c2e009c6498863191625fa00cc5bf0056006488a90410e0a064a42bc5fb01f6125c42b48978ba2218e1fb87218bf61c8473981c890af187431085fd0a8e14f23d0c54f0c411d9e67c881e8c97063c8994561886e158231fcdf5108e378465a903c87f318541fc456187d611f228cc4771fc10fe607d8497023a151215dc6131801008601086e7014d01ae2a384e68043185c01080270ea22622010c0270042269430088b90ba241d446f85fb116a18740358980839310ec7ec40218392009c3a88021016603ec322863f0d5a363c36e8d8880d7207c3cc889d1bc5008603580270392008426281310c8a193c38985610b1a1d4407d8497092a363c6b48d75198e19fc01b806321ee20043ba809107f2024a035c64b039204c424b849505761464035851a8a33191431f850d0d5a361414a8bc28577131424b849505761462325c1c9004e1d422b0c02719410d1e1a3802707ee0fcc4bf4347804e22cc1f688a68577009c07d86450c7e125c24a87510d5a363c6b48d75198e0a543d0406b804e072401084c501f6125c24a850d0ea236246c78d691aea331c6ae82bb006e01aa0e4c0fb0ac2139a0a4c2af0291008601086450c7e1d9a010d06b004101ae33f8fba80430a5401084c5026203ec24b84951b1e35a46ba87a1198d00861a380270056008403581c90bb61d42035c06b058a3082035c49700d6308414a84c5026203ec24b84950596192c6a38cb71a92353c3d0c037193d192e07d84970c961e8465e8ce719851e8607d8497006a325c3b787b71e5620546b8464b81f6125c69e8ce71a650d1e24b84952259098e3088972804f009c8978262804f13b4013886304c61b9c0538495068e023436585270a8e11ac31a89ba8b6711ac33885c50f410dd640e8620804f009c1a3cde904c5009e276802704c6111437380a7092a26543658e130a5a0b9c7108375072a0c32013c4ed0dce029c1a38027223623042e888b91df2225a013c6e7014e13b43008347004e1404852846b112e231c4808ded0a9e186c47d44ed8416410a013c6450c96215c327863f004e13b4383834701f6125c01580210b66239c2a286111b860724441c46d110516ce44b8e711145009e1a380270e1a22b2013c857004e1c1c238820b092e126447389211b86184c47685b292430fec730402788e2098c22286450056008400c8027052640dc7b848e78dce029c2a78859103a207c423879911ce23d63008bda915b1c1c38588ac90db174460e485781f6098c42b82e708de1114322863f004212041ba86ad1e6214dc1df437588de098c222848101f6215c173802b0c9e0dd4162871d8a6e10d21a3c26301f60d1c4368856868f0d1c38e8263088a03ec32586450c7e125c3278e1f09da0d3c385908912e523c62a788cf88d2351238ec71d10db098c22280fb0c8a21b423782e720de22f4615486d84c61914010823305251c7638e886d0c8a193c466871290db03ec13188570e3a1914325864f0c7e13b407d849721121c4a42bc46f1c591d166a88d8d064e33ba38ec6e7014e03ec32586450c7e193c38e846f08e213b44ca8d511b1a)) (q (ReplayFast.packedGroup 6 0x2654135489982622264120823d114a09ac229830a914b090411e84490616026a44dc20b12f922660988017004a03f43658e130c52154c2bd852690f717ec6a2487392d221ec71a8902864f151c2a1412f803e0094097823f11e6217c489854f19d6352c1938d7a90d31b44468480d8b821c623e7c2410486312421a47cd8bc618a23e3c23f048208a481d826a8e9b05a4846471d8fc237d442383428c5b3f9c31645ef85fa0bec66a44958a9220321f2c2f917bd0e1e3018e7886a7172c38787348687329c8079060866708fc120847706650cfe300874a867b035c10942f588fa408c39b426b84d60d8c1ac886884d721ec1ad89508453071c49f835912d1071e1a2834d12a1026e328871d08da191c38a82f5013611bc2388457047e007c014833d080e10240e384950c1209ac48f88990e1a066c694831b063a08a2135c23f047a1c34135889f0336349414b8d2884d708fc19f826b1136066c694433d8e3a194423686470e2a0bd4237823f067a0d0c1a2912b12350d0e11f823d123e1c341f28dbf052e369a19ed029013626ac38e8421048608f41cf846f08e219343238641003e009436b86ab1342140c288812f0a810bd604d871d08da1084121823d12960bd449484070e0a0e7a17ac46d08de0cfc4b3409b85ea1c74237846d08e2115c04d88ef11ee23f447982dd06ce10f419f88e905a6224c1ee870d067a1f141c4816902e241cc461433d908e1f343eb83b50bde1d32169c40d0c8e190411f823d05a5026e17a871d08de0d4c04d87c7127d026e1a9809b0e3a11b422b87cf070e0d0c19e8944870f081c439886910aa1c34528435381360e1c38e846d06a61f3e4a5834310ed0d4e38e820701360e1c22b87cf10e621a41b3835310963aaa3e7c34f070f1c74237893f12c211b423789670c8e190411f8651047a1c543868d41048e247c20682d28137182417a871d08de11b422b88a5127e25844b3843d06ce1f1c04d891f048e0f6c1c387c5108e3fa44b347c788da11bc4b3896106ce115c44f819b07ba1f1c3e790068f8f11b4237896707ba0d9c21e87c7071205a40b8907311a1229638e846d085a267449188a51152377c6da8996914b00a4236801f08e2071c32886470e2a115c4ad88a50e1a066c68d495b840e0d9c1a9833d867a226a491c09b133a1c7423689231309026e057809a92471c7422b895b128a0cfc491495b8c12081c4ad499d847e1c74304884b08ae1e8c11384570e961b3480a498592960cfc494495b86ce0d4c7d3891a85eb1bcc38e846f08da11c422b84210c8e190411f823d106e0bd44a288ef129624fc4ad86010e1a40cc7d3884d12361f4439f82df08fe0b4c44d42f58ca21c7423686470e2a1bcc210873f08e211b423786f3106e261423f82f5068a259a17ac601047a1c344ce83df18ee0bd24cec34512c10bd6386843d07be416c17a8da6930b244c4ce8977130a10f4103860905ba416a4d5c40721ad268632386410d5a3e3420380b320511c761208243089210d400086bf0e862684323871d1f1a1574855471d8482090c224871c934b191c32086ac8667046c199409b847e08f404d49a1802e007c012820901fa036a4cdc2410486111486a90bf08692656365845321a925f6238897c932310fc86e49898da235623a6c31d0e99260610482410486115421a497f8ea21d024b9c20912e525f62248e1692e711b42238e1682570d9c095496f8e0a37e24b6c70d1461258e20a8ea686730ce437e833292bf381c51d45158c9622743448514879318441e4449d88e212724abc1a707be1c3c2318e0092ab30c4112461b8c0617ec2e7861a92a71b2c5fc46bd881a33d2177c2ef0d79251e1048db4928317042a58620926f0474733493588ee046c11549259a4e15040ca86cd18f124862e2819d08d6406a318c60d0aa618c2483c447043e241c6f249118b8a1c62486cdeb0391241e666801912d915de3018c668ad31c0410586150bf215a42a1853f120e22742bb8742920f150c29f889d0a4d240623889528b6b12dc2da48fb88be158204ec2e71c920ccc70a809d0615169e21d85a691db37d46f048e788be1402471c4df00610c1e18083070869237e05580a30059236e14f8814918f00dc26f80611f49230617e80dc8033032402680189173138c7cc48b39bf6108410f48ad8e0a3e3c64048a78c1e11546f2821f03863d6411780c900311b8e02e86e289cf198c2738eb119fd228e4c98ebd1fa1227635b86930c9522466be8cef02763312443c60908d637d44238ca70e9603fc3668762836f06b40db81088d5f1994357487f89a63f3200cc0191bf9210e00c884290eb00647fb487180323cda2a6c0190a9921ae00c8fc28f4b00643d24863803231ba42ec0191f95215e00c8c6482470064091484f80323252391c019189d09de00c82768e07006443543d580320f5237ec01921e5039600c80e4837f00640df418980320622373c0190df9194e00c8e4a81c30064070431380320c4a174c01905d1193e00c8e768c970064329402d803200b2322c4df1f6513de0a58c6c898701dc27b8db5098518fe09d8eac8b23014c6cd4579a1a63eba276c0190b21139e01a805f012912f609e810a893301d41638f5080632f247588030892f0b0c71e449591d223cc19f88ee8863134c68c43f982720bec75b416182c2) (ReplayFast.packedGroup 6 0x198c01a8061001235cc14b864119b6019c67785351afa051446340678272019a04bc0091ae600ee36e86e500763632037c061001235cc14b806f1b0e025c40a89931b1a14ec6774097806a1ee472c869f1b82336c2928d8a80df00247978d7280cf00246b982970cc6019c6e08d8b0a46231c6be406780c21eac3d987b70ee620543718d8d09be00ee2998d7c805f010c18d82971fae031411b87aa80130a5c03781f5012e002466284d3099a135c6be8d671b06148466d81cf1b1a20543dc8e590af63e4c6c84009812e1a1c03782970012359c0218663098e35f401787b91cb23c4c6e08cdb0a46362a017c81500ce363429c8cee8013025c26281f50d0e01bc14b804b007604c40a58d7d099e360c2bd857d1b22341c01f802f0f561ebc3db877b00ce09d4677814700e2336c17c80dd00121ec40e880bd059e0f9c6ad403b83ea025c262804b052e00ec6be84cf1b063a5477d857b0afa346c6ad8d911a0e00fc0ad81d50f6100ee343806f052e091428f85211b16336c2f7825100761eec3d58cef0f6e20540f6c5391b19025e0fa868700de0a5c1228097198a093c6be814b0a2207b46b3851f0a42362c1878cdb0bde094450787ab0f6e0d3c13941ed83ea025c662824f1afa14440a584af052e213c4248d5b059e07b405f4097806a1fb46be809719b604fc5e247ed806a05145e240978a42025c6b341f59b0e07d437287ed1af907d66c38687052e091413484c509b2134426584d5198a35f46b38d830296217c02581f50d3e01c43d58cef0f6e019a42fcd8719b61fb426585211acd1fb659187ed0dc2362c28f8fb31acd093e12786e51b0d093e14b8f8519de01c442f8cdb1646051c3d587ed1f66359c2928d051b160b3c32e8dc105f6356c01f824f1a0e0e04434c5811b21217e14b8ce71b1a2fec6b3850b1b561a247c9814d9f1a36420a5c687052e05340a58cdb19de0be401d87ba9093217c42447f38f661fcc7d9485f8d0e01bc6d787b90ff209d46ed8c08909f35cc14b884f059e3bec6c188558b72163c5a9484f9a360a5c78c48499b66341a41acebd0d211cbe3978d5a806300c40a48cdb0032341a3e7c1451f491f2e2f98e7b194620fa39ec6670cca1cf2002c037000a36bc3b880948ed7138c7aa4371992638ec48840e190d61d5204ec47308460dbc1b880e10139075e21d87e10fc637d43cc8de103ae085238ec6cd08591676302859c8e2b17644b74263886e098a36bc601207d129602084a48d530f74354469180c2236a0f8c04703e11a164c088a68933144c24c442b85863ca21c2c4d11be109561c2825484ef10ac13b465184d23402326c3e71f41191e323884e8c8300ec5f645a1855e1a4216fc46305bd15de2aa8db51092083c10684bf021200b423cc4ad0a5110b62aa8d168667159c2eb85b4864f42dc3f0431f88aa304c822431d8a9e0b56800826b903a211c88242438fbe4002120c54f10b108a648b861c838f114c365900883371c74862412f832a0d9c76a40fd88e63c32012cca7063e418200fc03b186a3a5a00bc017013600943268647003e0ccc36b811d0ec61d42014c663118d007e04d801f132a071a00fc0170486026c012823f003e240c4b4892d08e6047c4c683370d9a31e40cd88af19a2156c3a8401f802e090c216809b004a08fc00f89950aaa08a4014811f066e055c3a880b30c5218342d08fa30a7d00a61ac891a802f090c210809b004a04bc07e82d504d609042bb8327047e354c3268647002e00a436b84791b1e0ff4434831d0326258444f81711a1115de11f8d530c8e19441118475023a1c546788d930d0a20d2193c0250136090c135824105aa11cc73e840e85ab090c012812f03a2191c320823f047a354c6a1826b015e0b5466386ab00c200d404784c517ce1dbc6c78b231aea14cc792426b8c8e19043568d890dca1a846bf85591265090e11e823f052a269474c409b8892026c36590d48483191c32090d7205202cc35540fda0260096452812f04d619343238017004a226c42f824311120234235857704821b3436b8e6d1cde0c9c2e6854701fa39ec4404241889204bc11f82410f9e1b4419a886e8aef1934323865108de11b4768886f10ee1c5471342438e9e04bc224864704821944121876b10aa32c443b87150e1a32ac21a846f0aee21ba3b5c12f0e9e226c42f84490482090c4158c4d20be21da2bbc3150c9a191c3688e8684d704bc32686470ca22604135897308de21dc43786d70da215dc444874f0e2a37722bbc12f1136217c4c0860908de21bc4b9887711ea21443d38de71cf22152135cde904d50b4e30185770a9e1daa097c131114a226c097898112e6115c237834f11e6259c1b0891f05a620ac449412f825e026c193c46f133504be44d8873025e25dc7388912825f226c43981310c9a191c193845708da1b5c44c87cb025e230c2a3887a8f97226c193846d1132193432386d702621f2c11f810519d20c74676489991e623444b385fb0a9e2472193c89b02621f2c224864d0c8e08fc00b801f1c2e17d436b83271892432c43488f30c06424c4cd90b290e70d8c4394893913e38d444948739132115410e88a90e9e22644c0887308ee0d3c4b44873915e115c0988903105621cc239898c9153226484088a920ae3c22454c8991302191c328834f12d211cc4a6898c914b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x356c34780031ace312c03d871f1ff616446c682b51a8200d46be85350d5e35cc6c584cd00c619fc1418e9d096900d60018d6709be05147764005806633146ad823f0006359c62584c5006a35cc27f84fb01063d146c18d7d0b220ea415a81e51a8200fc5fd814519b622e400c876f1a361e3402f8005035100fe0018d670cc633140f28cef00ba3ee201ac033198a018c26280031ace312c01a807b0e3e16446c68d410cfe12d46d787f8806b356c0198cc5056a131401a8033198a018c2628d5b0006359c2868d8309621fe44008e3f0eea2cd45f08d910736350201accc500c6000c6b3803711223d240494033847e01d40238c57062a00cc664815d03e21314281802d026204446b980c319de01a479e84b0806701d462b83150d1e39042398c4b1b7235040238d5b047e000c6b38d1b1d7e0f3c1b7802d018600cc26285110a0635f46b9806d006a33bc0648cdb05522fea01ac4b10ff61e0c25e4033808e08fc03a868f1c820dbc0168c57189636e46a084991b06000c6b38f9f017a044404e80331ae642d466f4033895e13242dc8b531752091c5bd4003806a33140198d8700063cec6a84003807e000c0198d870afa360c01a8cc50a16052c664858f0b72346c0048d411f22356c14e8650829700cc6c38035198a04f616680978012350201fc035198a312c159803e806b000c0198d870afa00d46a08f911b06356c2c080558e5a364201ac00300aa00cc6c380351ae62f6409940358556000c2be8d8309ae018c2578035012e346c2c781db1ba5025e0048d51000600cc6c3857d1b0639a46ad809710d104ce0048d50812f198401a8be107020abc7da408f8032336a037c7291b05019e14a82b70265016e7418d50805f1cec6c84003800633bc01780579b0e1b946be86dd03d900fe6c38033807e147c0a54003800635040178d870066336c292803f8dc2362a019c2ad0cb2019a001c02f1b0e341c00180390066336c66280571aa2264c3df87ff007e35cc1c285211af9015e33a805718960afc03a80d31b2e362c34a805a800719d402b80ff1896000c662806f057e01d44978d971ae61a546c6808f098a0e4466d80d30499023e15f8d9d1e164142037c003198a00bc6c38d5113261ee43df87790ffe00fc6b983851afa147c2908d8b19b604d406288c0807f00bc6c38c4b09861a4c0374003805e361c6838c4b02720ae401f81df03a607846ad8d1b1b06000c6a889930f7e1dcc7598c551afa136475785311ae5000e1e082bd0b4a01fc1458f311ae60c5433b84d9000500fe15c8c4b1146354401f808f1ae63eb427982bd0e5e360a047c03f098a0ae47e8876f1d3601747af403f85723f443b78e9b11463544625803f1ae61b841c28d8b0a3e35f201fcdb5108900be6838c4b007e33bc0178d73056633140198139011e3544004829f1a82015c04b80811a36074c0ad827117a2356c3b882cb0f123d8c85e408f9896094a017c03f19de341c0178d7d0a42336c01c808f1aa2148466d80c5026a1414334851f1b1623043be87b30db236346ea8295058209446a0408f8a42336c28286690d0e147c6c582fd0f760a546ea805b8db23632017c03f19de01a43348d07027a073c3448245005e016c6a88009111a350202dc669011d00be683803f19de01a409e8245039e1a242a38cc502ae00cc2698bc51aa207ec11b8d5b056a00bc6eb805b13a21dc431981f91cb207d211bc2c51ef507d662581f483f700fc2a38157198a33bc09e8d071896360c0f0823713a235040fd805717b909162578c4b098a142c2838cc51b0600cc5e281e11aa202443b8876f1cb23a6c25984b10c66163c0fac07f1cd23e5c6ad8d4105523c3a0e7c03f0a8e0eca047c2c71e81016e269863e807f341c01f807900e201f403d8d1b198a35cc6a880091a8200cc0ad81d300b6004414f82c91b06023c6ad82cb1ef642f434483771b1a05d43de8814811f00cc41d81cf1af900fe3348d07189600fc6a08f971aa2023c6c1850703ea0b341658cc51ab600cc01781cf1afa05145f38e8d1b19073e017852119b604fc5f381cf1b1907d60478d8303ea36341228d7d0a3e093636c8d8a848b1b7c6c641f58d123dea099ce3d1ab5023e6258097011e35ca04bc4f50265023e01f8d41011e33146258f971aa20a7c68381e10066018426b8f1a811f0b3428586b2807f341c0048d51012e35f429085350a0a336c6b981f51b0600fc66282c7009613da01fc2f9007e0aac09f81e100c62fa40478d910ee239641268c851ab507d617c803f1e763314155813f00c6438c1628d5b005e1eb204bc0091aa2025c0fa8d831e7633140a290e3058a356c017857b1a0e356c1bf8cc5048a36441d18be91396018c0fc8f011ae507d668380091aa2025c0fa8237198a0b1c02580ba846f16fc04382ab028a13a40f08a0113a20b1410141f58b7e341c04b803f098a142c27a8cc51ae60aac0a281e110fe327c3b88d8d1cb21c7c19882c50c46356c4e483450499025e09885471e7633140ac82ab00a214945ec8d8b1ae6197417d8430805f07940ef8d830afa341a004cc4b001235cc0178cc50566025c6c3414b8dca35f206ec53300df1b746c6406785f204d4062801e805f00246b9803500de359c04b8d870d1a037427184df1b0635f472a85351a3633bc0338139005e336a06ec06f1ace) (ReplayFast.packedGroup 6 0x246a0866b2175007e0028d51053e00746ad80031ace00146a8801f007a341c01f8d41059600cc03085790cb600d201fc0610cc60a6c2bc403d803a356c0028d511f22025a01ac6971b1500ce0028d51053e363400f801d1ab600146a88061006235047c88d07106a3d7200fc0051aa2025c00f8d1b003a356c0028d5100c2000c6b380371f220b2c68381d3053e02543b8876f1c7e1edc68f86911b2236341ca869719b600f46c5401f803a356c0028d51003e00c46a0866b05961a447508d8c803f360c7808d73000a16ec6a8401d800a354403080031ace00dc151801f003a1efc3b987ff17c602546c181d91a363c0401a401f8006359c01b80051aa2133427184df1ae6360c6be8f010a6a346c1388cee803b00146a880031ace00dc00f8cef003a09c468d401d800a354403082a30006359c01b801f010e00746b980330a662244049876f0efe35f467780311a823c040408d83007e341c2bc8633104900fe11e80051aa2014c0ae802d01860c6c25e401f803a35cc0028d510a761a446c6401d8062350411e80051aa20a8c03080031ace00dc40b8b431e2e346c18a83a9007e20043ba801f012a024c68381d10262014c0ae804302460072021c13919dd00fe002805a806b3a0c6b940339aa236343a28f7c806304cc002c0031ace1a3c0028295058e0b041628cc51a82356c01b8031098a133427184df1ae6360c6be8f010a6a346c67781d91fa21dc472c8f87029900c60018d67000a0b046a0803f0062341c0018d67000a0b1c6628037058a356c1608d41052a08fc3718cb919de346c00c8bfb19b500c60018d67000a0b1c6628037058a356c1608d41052a077c01a87b30ee63f44677801f1ae614d46be804309be168200fc4cd1bad00160278d41006200cc00f8cc50006359c0028d0702720aac67785351ae613340318149046a356c6428d90809f00c400f8cc5189604fc09c8cdb19de013c03d8d9a806b0abc33d40318062007c66280031ace0014683804100be33bc02e80350fea1dd47e88091055613342718d411ae638246c1403580be00cc018801f198a0014683868f0006359c0368d8b0d5e00d4262850d1ab6080c2d082b5138a3504409814e80db001468380031ace196c252405f806600c400f8cc50006359c0028d07008214d46b984cd00c602443b88e3f1a3e36443338c16806735f400f80430066356c66280051a0e000c6b384df0b4235043358c16808735f40a28cc48067007c6628e691a36017c0018d6709be00c40028d07008202443b88e3f0006127c6b34031803e33140028d0703be074c6ad8e691a35007e0018d67000a341c020868f189636e46a0803119b600cc677804319de336c6be81370006359c062866305f230440aa801f0ef60aa43f88d5b17923bec26d8d82808714443578d8b05fe000c6b3804118221df43d98f0304aa3642019c68f0e3e363436f8d7d0a221abc12640318006359c6258db91a82198c03a8c570d1e390423983a9000a341c022803300621c7c194814707aa34347cf80b71ae6131428981ad1b06346c0368042806714447a9403199de01146be8033006235cc28186b28063346c03280031ace312c6dc8d410cc61a3c72083a900ea001468384af098e010c6c18513092e00c405e40438b1e2102018cc4b1b7235040028d070d1e356c0fe80310a263c0c6c84033808a000c6b38c4b1b7235043478e4100ea00146838e691ab63f4c6b984c7055236ca018c0031ace131c1548234800b1a3c11f8003189600142c680330062331424c80751c82011c66f8d8318ae11cc2c7815d03d607c453183c7005a0c4c6fd82ed0be610d40678399014d00c60198d7d0006359c6258087006e137c0188d1b00be010c6a08f910b220e6c6ad807b1b220764448865f1b320242021c2ab006635f40188d1b0086356c02f80031ace137c01b868f1896238c66d804d010633bc38f8ffb18460ca46c683bf028a327c10c8eb71ae60bcc3928ee88107000c6b384df006e04ec04987711c7e1912021c0031ace137c0ec82af09cd00c60198d7d0d1e08fc0018d6718960574734807f18ba356c2c88315056a35040188d731e02360c0f2804319de00645eb8cda8087000c6b384df006e017409d88e3012a336c3b7804d0efe3d340164031989601fc2c88d411cd2356c15a80031ace00cc6be84df006e021c11f806300622244251403f9b5e1dc2019c0050d1e000c6b38033198a00fc28684fb1b0635cc2c780631cd2356c15a876b0b62364201fc03f1eda360a01fc033198a000c6b380050b1a21146b984cd0d1e1abc6c5823f1896163c734807f1ab6164401f82b503ca350467790e1011d00ce002858d0932144466f8d831992163a002c0051f2235040198043198a144421540438006359c0218e691a36017c01a87f50eea3db46c184e303b60aac04a40358006359c7b68c851b062cd46c840338006359c0028f911a82198c0218e691a3600cc662842b098a140c6b9806d1a4212c2019cd7d0006359c0028f911a82198c0218e691a36017c26f82ab0f9d001601a8cef000a00cc662803f8d1e356c0018d6718960ad401f8d730106326c2c88d41013a138c2ba8d82813b1abc6c5805d00060fe46b3403f8d1e1abc6c580031ace133401b86e30ee21dbc72c8e9b05063c7c6a08fc11b1900d60028033198a)) (q (ReplayFast.packedGroup 6 0xa3c0df86a1091a123c22f820303de0bd43f087e5049e221c402824d09e231f40458884851f1754314428b84121834314857520e508fe087804120e106fe74281bf1216183c83685bf040608fa0dfce850c5206fc2f188b684e709cc6da402f8c1600ba141cdb50ace083c1068283037212fc80b4283809200b413ac4ad0b0909ce106820f091a123c6468c7f097e09c6256802c84cb07ac12ac593104d0396105860d0eaa04b43b180e50daa43ec2d785f884a71b2c69842518b8e07ea01bc3a9006d093e101870d13310936101890e848b080c45d41bf8b7e3a140df823f8baa26d20dfc607037e122c87e406782ee019a11ec493092218147fa8780846f1f8413f42358b96080a10cc60520423f7c0fa420388be07ea01bc717006d07ee249848f03f507f67c5902083f71c2c81086051f1507de0a488090b31025e25390ab007a1b14603809683eb124c247870b0b3d07be1fb81c883db124c24787110b3d07ae1038493092217c43d4822483b7076c07f82270f4e21447e385571d9507a624785cb03b2081c24984910c0e172c3e18809037d07966fa87a70fc221448628727207904de1038493092217c43d4879f044e04dc10b41e1816205420efc4b711c1076e25b892483b304f471c884d2209073e44387e0837f124c247819d0b31022604483ef03d106de2218ec4831332043828c2e82c311cc13c8335033610bc1eb83cc82bb01042c440259bea211c012414d88aa1c040e182090bf23a9403082ef0ad600ec02f90250a8a1304016414b86d244d2095cbcf1d4604aa0a4c49109261f0a0a2c5531d7104fe2399076827b17b42f5870b0b2d04ee360803a82730f8c1f383df150904ce0488cf7019d048e23687fd20f609e421787070f220cd2084c20902c217e207dc447120103962a9853e81c3257c5d540dd8c1a154c29e40d38a9e424a061c1471dcd005e00b80e0817b005c2bb4019802e0062053c0170ad1027600b88de8137005c0db4097802e227204ac0170a29024e00b89068123005c07d408f802e0422041c01709d9020600b884280eb005c43a406f802e21c2036c0170a9901a600b886a80cf005c3d24063802e218a030c01710b9017e00b885680bb005c091405b802e1c8a02bc0170e05015600b8ffe809f005c0df4049802e0622021c0170dcd010600b8652807f005c072403d802e193a01dc0170c9500b601680178136265400b87c6806f1c3c001403581e2185408e88b280671c3400140318e16000a017c5670baa16da00fc9271875007638590210b9636b2004c15b00ca1d4a002c065018a1d6a001c0051b0e000c6b3800909ba35f426580dd1ae500260028d870dba36343728d7d0a7200146c3802f1b0600243728d7d09f235cc33c80031ace007c6628037003a3ea4677402f800a361c36e8d8d000a000c00f80090b7e1474299851a803f00240028d870dc21b946c58d7d1b26143c6c18729005d007600f801d1989007e00282b91b0d00760028d87006a00746c580311aa201d400f8d8d052a00146c38c4b01a619bc024904b19b609946cb830906020adc34d8d5b1ae60e2c1df839105e20cb46774031800a0a846c3401f852a00146c38c4b05720a8415682b7198a35446a08d5b00920c24148401d852a00146c380031ace0ae415082ad056e33146a88d411ab6007466d881b0db233bc38f8d8c803b12246c88c4b060a0a446c680051b0e002400e8d7d0a1e01ba00ec0050db6361a004c009198a000c6b380051b0e37443fc87710006359c0048cc5006e00146c382b90dba1b8c6c68cef0a7635cc1cb80630cf21b946c184b51b9a35f42c681d10bd218ac6c940098006359c0028d870cae123400f8d5100ea00746b98679006600c400489311ea2341c020803b0ff21b9436e8d7d1b1a3d4c34a871f1b26336c798828f19de18ac03480c5096a16342f4907d03ee07bc2508ab91d7e1fd43b08b468077000c6b38031003e354403a80091ea2341c0208005077a361a004c031003e35440028d87057e35041618d5b0e563644004857f1a0d00c60028d87003e35446c1803105861cba018cd83006200cc0028d87003a21546dd872e806700146c38033006b0ab46a04033803e354403a80051b0e000c02482b700ce356c244842b0b1500c60028d870006359c022804919b60f946a0401f800a361c150801d1ae6007c7c28cee803f001402b401d800a00ec6c34009800a361c0018d670fe60ac2002c0051aa2025c00e801f001233140018d670cd6012473a8d730062360c28980351a0e00cc0fb8489017a1ac46c880710d12347c67787c11b1900ce0048cc50062360c7828d1b0a26007400f80050066354201ac009198a00c46c18f051a36144c00e801f000a35447c880339ab60f441d5829d169500c60198d071f2200c2019c009198a007c73a8d73003a00146a880031ace3a0c3fc8e3f19c500c66ad801f0736015200ec01f0006359c262801d1b0613246b9868d00623efc6a0401f80123314002813d1aa1007626280311a8219ac00e8e571ae500760028d51003a356c0188d41098a000c6b384c71afa0a740028009198a012427b866b1baa1d146a88d5b1e0a346c1d583d1066e2cfa00ec0051aa2025c0048cc5059e000c6b3866b1ec235cc2638f6d1af900260028d510006359c00e8d5b003e13342718d731b06) (ReplayFast.packedGroup 6 0x7b44bc81eb03b222fc38a8987119a24543048403081a267c628893883db07ac0fa812a83d7024c4de844903b222fc01b81e98606267a0ecc12b012616a448a81d903d226f20ecc1fd02550526095809308d611a448a82bb12f104ae0498083111604ac0a488bf1c0e261c0b881d90106024c703898702e210fc2478db5137a0a542e58ddf133e04f448a880921ca1e6419e895c83b3020c108848d041a30f460d84ad032505260498149137a07162ec8db50bea0a0a0a4c083012604ac0a4899f191e261c21f870b091e3ce448a81d9220a3c842df85c7109603fc4dc87990aa242ac3e5853f0a861adc25c80968293024c09585eb08ca1e0410c884d034e38e40f6412b812607ac4de84910926020c102812b0fb61e5c0e288bf0292202411181ed922a024c2388615045e37fc0ca81ed133d088e24884930126020c102812b0fb61e5c7038987087e085c068908712ba17c43d48c1f12f208763658e3283d7024c24884930106081409587db0f2e071445f85f10f521f644288567119a176448a846b183e07ac653908712f2065407f895d1db2184464c85b6838b020c0498e07043904ae04980830bfa18243028915137a23342b388bf1c0e261c5e781710f361e541f98da11372175c25b8ef7202e1c1c0ca81c5133e1194095421d979e261a0efc6130bf1020e0ef8093010608744de40838126077c041891511ca07a4127421d8126077c4a388e48107024c0ef88e508aa020c10e88bf0b96088c4de40df88e2184c06f8fb084cb154485541df84ca0a7404185cd11ba170c2538093091a123c3a881df1b950a7613280830b9a23742e188e1053a233477c88c48557159c1e4883f003239ea14ec2650106174444740a3814638bc07bc0e701ee00b214bc4a72219099604189470ba2170c6f388ba82ef124c24882071fea0992031d07101e226bc0bb806284cb11ac1324285909609c63a586cd1d95088e309856717c9057665385470d9a053607f8d16810709c41118083052e0a7445d84550556243c235814d110a411c11080f11352063c4c185610fce1f7c31085471cf615244da414d9176243c300848d091e153c738862112e22074411814d1bea211c40285f3205e329c73c882720c213bc0ca80ff13321c1c36689b51c3640942a884a721560a146e7873b02b90aae041829d04e2088c30082ab103a211c5ed8e4712e10aae3d0803511090a764a38222852f379c11142718446020c138404f8c26013a139c2df0fa20aaa138c093128e26f2127cde7117d09360c788ad043508b63658e1481bf0064117404f823a08b445981c301be013a122c1c503762252120c61304a1088e04188e101262394246848f044609cc2eb85d911ba223c2a584ef0c42200c410422390b6020c47081fd891a07ee6da80bd041e083461e811904e107d608f80bc822b1b3408f842c810707ec0fa88c50106045479c88d683eb07ec0fa822303f907d60fd824103ea2362120c1fb048211ec24781d9049d09060fd809311ca153c249848f0e163da410fce39104218820fac58d049904ce1f68986822b1814249848f03e9018e10f8421022a08ac0d8813300c5045608a810f0059016e23b805b045507ee6f380838106223c0fd858d048a03ec45841fb912a07ec24781d8840707dc23a822b037a0244099825883ef045484d40838482067404188c5033e235c23a8d3a810709040cf819d03ee020c1018195120a263c23a8d0a831b0ab42fc40898fbe1e82041c4471bca06348238169032a0674223847b033e020c691886111fe2fdc76d8e3711f2039c0168089055e1882044c493091e207441088070f2a3da4044870711d610048424083810601f4246848f1abe15f46b6424183ee090414b829d091e124c2ff85991c72208431082af0bfe123c24985991c72213407d82b285631c2c15842b391ea391c4b542af920a411c2a78860855b15ac02e429d83ee17fc24784930b3238e4410849b0c39090614b858d0482093446c4241891e124c2ff85991c72208423d8241049d0a5e24784930bfe166440787a9205d07de04981f711c90966020821a83ef1814049848f04b22454103819d03b207da14ac60508ca1c440cf81ed07ba0d9c3ce425981262fdc4c386a9133e11d412c888b20e206340be823f0456426c0998068847f045411f4259812603ec4d88de906ae2572128c44708e209620fdc295083607ea0fec8c5040e0a520fac4650e2207f20dfc4011a1d024e0df80931c6e12343a786430a4a35a2049c093052e0a3c74288dd11c22314235825081270a5c0df829d051e3334049819511c207d471c884d1c8e386446941bf852e06fc46c82ad120a0abc22b868485630fcc39a42af837e0a3c4d48e8504a2268a156c28f037e26a43028493091e3a144d185c70e16165c71c82ab909a209a14ec28f0c0a18244708093121d0a5e10281bf1d0a124c247829d0c0a1c2c15489a3052e171c2cb8e39109a0aac4828bdb01ca25aa155c48f037e3a144d185c703b10aa63a7863085471a84398429d8c520a3c0df89a9091a1d3c41b857b1ad10a5e14781bf1d0a268c4d485c7052b124c24784910c0a1c2c4054291904e1c1c017428b8e9e18ba127c85b11b216a446241f78926123c0fb41bf851e0a2c31485bf049a06fc2df85e30489093610188e0837f10ec1fb86290b7e))) (q (q (ReplayFast.packedGroup 6 0xcc54740098c1e082c0d281091bca086c07b81290461001e0038008800b001c002400f800e003a108c0070ea507f6003863683df001c3af41ed908a0cda0f5c6a10e6d07a607c805e837f0d6c56441a99e1208240d2c60d0aea18a20cdce71172d0636086856b00bd060e0198bb882ef180430f881f0f32233c56a8c93170d050e2a788cf16c104d61a3813502863ff209bc46d037d04ae2418e788107384c3658e630a5900960c680a6801b003401289f90c02020a049c705089e20bc02e80a6801b00944fc800d010728f424e8a35069a020a006c00d012637a45084093825600944fc861504a2003604986170ea204dc50889e7001a10fc6418a26826f279c220800d02570d6451a400d811a279c01289f9001a18746728f39026d003640e881f108e1e648198215145e3ce44e98c93001a1c1451340938772284401289f9068a020e7238a1c80d711ac1038df5108e0ec43eb402580d628740498083144e01ac50e80250fc204ac13f8a348257020c513806b143a009440e846b040e0d2483186d11406212c426885118f21f443d38195194e0c6418d812b13ce05dc517836707be1c341da4177994a37143a789d3147a21642a38252825710fc3ae836506ce28bc2368401079e0f2c34c87130dd2384a063c02d05d2033a041c06b143a020c049c3451421020e0358a1d06920d343688a03146a31e40ca8137080e0da42368d0311062f341408f4a80d701ac5138083142210f4095408382ba031a035c06b02ee2842035c0c704120cac0418a2f146a01ac1af83e11406024c4e9412b86b20d5451a812b1405007e12f8fdd003d05de1ac8083146904ce1b483fd0799031e304846b026628d40638a2702ee28441a88a03046e37d442383430e9209e43868a2e82ef031c5138133146a01ac1af83d9140631c451740c7826628d406383591421031e0998a35018e0d7c501413393ce020c513843f0256280c801874f147a04cc1aa8a10825711bc7b9812a82bb0b9c4a9414d8e9e406209bca2f00671c5c01941338bf618d42a3854914721b2c855412b8dee28ba085c6171915020e813840907f6020c4e9406b862a0d7c1ac8a03142231c4517806b144e031e12b844b0d962fba049c45104ae2fbc173825d1c1e060c20583a3073a10a41b5836d0cda37cc37e83d480d7182422e8207086e0d9c4ba90c512aa1b3c3f081a51bea1f5c0358ca6810720ac517406b818e042c3c282e4801b05a40b89125144d002e0578152800f020c03585fb040a003400580070926124430090a901261a0c42587a3103e187c095813303a20534830817708d6329c8178827032a1c1c0ae9033133206a42368403191e0f3c3c7898306ca1e0c21f87dd026e0c94085415d8926124403580832152212c0a687a320c218042fd881f02ba187a0a6c1330256020c03585fb0926124410286010d06024c3cf814d119a1c5447c85cd215a242c0b48c5e829b04cc0358601010617ec24984912152207c30f8547040a1a0c2df80930f3e212c88085cd2066243c4da8999191237fc4c1843f0f9504ce0a6808300d617ec24984912152207c4259101206622ec455813308d611a444a82450eaa2282099c14d010601ac2fd84930922081430086830b9a22dc854881f220204cc45d414d80d6180404185fb0926124410285d10d0504ce30f8547050904ae095813300d6180404185fb09261244854881f0c3e151c10286830f46212c482906102ee329c366814d135104ae0958c7d00d6180404185fb09261244854881f0c3e04cc2a7887c826701ac30080830bf6124c24890a9040a1a0c3f1884b033504ae095806b0c02020c2fd8493092242a410286830fc6212c099819b8876117c874872708f904ce0358601010617ec24984912152207c30f8547040a212c4c7887d08ca08f42a589a904e2268a095c06b0c02020c2fd8493092242a440f861f0a8e212c30a811d0b5a115c3a586cd0a85024e041806b0bf6081424984910c0217c2035c093025626c4041806b117e07bc0cd85eb0fc2211c049813317b6391c4bc41d98c2a04742aa85428337024c09589b1010601ac45f845f1322261c64086cb06b22572099c093122a182409589b1010601ac45f843b033626f41fb81ef12ea1f843668df5194e03fc21681328337024c03588bf025608d44d841498ace2cca035c093025601ac3048605122a26f47708133a262222a035c093025626c4041845f00d60f5c0e487e1108e40f481087070e1a26f485a899e80d7024c09589b1010601ac49c83f5026605243f081c88293024c48a812b1362074422f8847207a4084383870d137a267c1228e648267024c09589b100d624e41fa80830876117c4aa81c9032a1f84423903d20421c1c85789bc80d7024c09589b1091a05244cf806b12f204cc4458c8f130e07ec17189bc8267024c095834b136101ae0498149133e04ac4d88083087611cc13c806b1116381c4c3813307da24544ba84190d9a3162035c093026601ac48a413384f2024c09589b1010610ec1e6819b06d204ca0a4c093025626c404183e30e1a243481e412b812604ac0ec88bf03d623342ec8149122a18242248715130e07b44bc8bdb109a1f440fe81e9127202bc1818201133e06543868e2283d3024c0ec88bf03d6233448a860903da25e438a8987089231440f441fd8126) (ReplayFast.packedGroup 6 0x46484142cb94820fa452342c98fa609fa163c85320790b065fa86d105810b162298743190241e2161c51d0d1a145a15cc2b914f60d8c4e442b9869a0d3c4e7405780ae2f3a12cc5ed0ed9080e2e2860108ca1c4404885ed0a0103ae231870f0d0102463c0819f0571015e0b88f82808307dc101810f00ae0964020842301d602440348da885831e9c4288c60808b011465442bf86b22c0215ec8b51559063e1b4818f089a314c1fe818885731c4481c414b842a05a4382814a856f0f1401842b38f020aca15ac71700610ace70c8b1083af1c2c7f741d5887617ec301845d03ae187411481d520350abe0a487e0855b05a438291248247100409141dd86b22b0a0ebc43b055a075c862879703ba23b2156cde30876075c0f190c4854b0d64560429d88d23c1a14dc5d10b9a29f214ac61121150a162348a5483ab07543b34189889e0622014c29b0051075e2fd81d6808b0d8c02241f1887e0a520dbc46d036d00de2c680368287004c0a140958d6e02520d7c45d12a9060e1f3835281d31b4407440f987c625d2064c3e1019103a62e88e6c8087113c021873e81bf17446c2400f8f16003a064c43b08b1031e8198a6c808b0d3c1ad8b5c8027071412980450025030e85289cc8027071400990c8816f06bc308838f1ece0f042de40138192094c009838f0c2206bc23682b50de9004e064801304a6159c06380b708fe030c25b83330bae3bdc1e28411190216ac363838b136502de2b3861101be175c77b80e9055a02da074c2a5180a1a2c7de40df8d6602fc15240c793fe271423486d10ba237a40468e6c81871acc05f8026816f42c405b40ab8da2448203cc407088a0b9c06a8e2908de3b6488c80790d2a0af41b980ab0075004e00990c88177060c14e40ab85d61092009c1c500250206308828480f3446482c80c68027094c00980459c4236d43658e3301f21114173830d0da611bc106802b07aa017c36a911900ea4162009c0450aa2032406f804504a601e40098071096e184422288cd0156177c75a8edd1d0214f4185901f0346102470e85b9085207c439d83a08027037c03c80710192094c22280c3016e3b0c0098047061e0c2c15b842f0e760e9203cc0c901be02ec1298045098a12dc07480270bae335c648808100f219a43f740e98a9e35ac6a5834f0ead02ee30880ba81bf0f24022c2530192011415980df01d2172206fc54f0192094c3598611008a0acc06f80bb004e335c65f8d79055e3b7426c807d1ad5037e12980c9008a0acc2228cd7056e037c45642b788e223348518411090102ee1c7871f0a7901ce31e86b4808b094c22280c9056e01142a380bf0606184405d85450d9a19242d1848108ae17247a980730b7216fc310881d108e0cfa05dc32f0b9101163088e7f008a3a4405d42b781923b340748cac856b0f047b38f1481d3184412984450d6603e40748521049600b425f824f056a009c0d7807f08da3c541e18480856b0d3c5a042b39d92233405f42af968239c457e40c984a6032422286ea855b01cc03b90168193159c12984450c2217e421980010d7e0c34165853681033ec466b80c90102014464842ab88d60922146c20d0f6906be7229067051a422203ccedd00f206ba14ec5df0b690a561b3817119b90a061408d88850b092c02f417f82fe20fa141c2110eed04d62fd81348503132c6ba42718bae159c15585b484bb17640a4425399f64322128c0490b0d093e127825109964342128cd6f09ca32f2127cd5f1aca136465d424b841a15ba063c0c701d200b2124c603075904e6124813907ee0fb4541424982722a341f98b9c84671b24361803a837f42f46ca851a837310dc3b441838372060a0d7c4bf0b71060e0d7802c82c740cc38683df1ff1050e1dc8129801a08643a7814302520d6c5bf41438252086411a800d028606fc22485fb0a9e1804467909316c241bc1b08b3a8287003411a8219025206fc2fd815f14e6050c2a7886d16d60d846db8b3a82bf153c3009092825308643a7815f02520b9c710800d0306381c0b1415f843204a40af8ded02ef0b9c7108163880209b20afc12905ce0864710846f046a1124006815f0d9633820afc2e702be082c0b18434825308643a7800d046a04a41a78b9a825305dc119812882ef04a46f682490a9e05da124cad5149e091647a854f048904a638b81290bf6000c478810882bf180417382490bf6057c2a7861e84932ab4573909f15be118c81983df06ce37cc42682691cb5058e70986ed02c61d52122ce6b10b105de2fd8177119e29fa11acde9001a08d410c8de9001a04dc38b800306b6069211ecc751039088e344833682bf20744238c031649008e011815f1f39086610c83630019086610c800d047a2cac7388b930446154c3068e130d960eec29386d301f203a4731803d041a191a11ec60f0416154c1118e130d96425a10cc00d226200342a783630432003457686012126439c5bb4219801a086411141ef8492092c0f741cd8ea20c7a012c455041200920b2c16503990866006815d043108de3868bb084470d6c111423586c20d6c59d42318e1a2d32111c36316ed08661a78363172503d61c9884c80cf10fc10b403f888a387a00dc0f508a200fc6f2801b00cd07f60198bb081eb114407a41ef83de07f20d2c70d16e104a638b909f000504263868b8c81ef)) (q (ReplayFast.packedGroup 6 0xad2087c05d021d078e02e81e31bd2050c111808d03f5088e6f4854f11ea23c442885fb0fbe216452341e380ba078c23482231396023407442238c02091453580d3148d078e02e80a9069e03ec51141d988d203a2087c34f068a2822049c5511aa90176054805d012616a408741d78b86423a087c10f1dc21c5c001870b046d024e02e80a90126075c2388485119a061c09441d788d2024c86d8219038317ec0dac70b0369024e1538e03069e278a02ec05d0b52185c0e0405d8126017408580fb069e270202ec10b08e2075c1a785d111ea21443ef86210a8e15244f286151bf6383402e83450952368c4ed41d781f6042a049c0930b52042a049d0db012617ec3828e7d1c2604a47f981d6812718042fd8e7d0252075c30a820b0bf215ac2df80930a8e15448498c0a8393154413841878b8617ec0eb40a9839206ac0548187039229dc0ec90751599076622f81c90876078c36681d8815307240d58187039202a423d86170ea241d41dc8a4715820fdc30086d1087225d20fdc5c303ad07e606882968153072430a811d0aaa14fc2a186930876082c05481f883ef184c08e824a82131c5c084800283c317442e18a7e8367170c2e68c8915e106c62e885c3149d043e23a836921420ffc0d98e8b03ee043a0d5cee1023a185449b81ab0362155429f808f0a8607847d141f98c2a047422d847b0aaa150c36682cf03c717ec3008e6d12ea0cfc0f18758839307240f3c187142a0d5c5ac81430b861c2c47385fb1bd22b320e4c34b030e079c0e4801b068228220e4c08d068228240e4814283cf0d2c0c3847b1396079c6f4804483cf225c4ef41c9a202207442386d6837b170c10c418788f6042a0c0c61707a617a46c240479dde0134023814e82f731a463a40a99c863a94119409f8152027c016402981e600a2064c4090191059e0038f3481e703cc3658db082ab07e4057867281f30dbc0bd8da8810f09bc0e4404388ea07dc115804302a9015e0b881e7010e015a064c44910321202030c11f0c220182060c2070c12416a059c0b305e500a618f8028816f1a8c00e408784b21e4a021c1bd011d00a602180c916f200a4043905d16c62c34304846720c621443d3822701fe02dc1a48b3c816f02bc2aa8156810f010c5b680c916f211240148b0d010e11bc1818b731996061a043c04316da00a40648b79161a021c59e83f1016e100c5b98d2d065102de59e86a316c6355c64e8988810f112420680af21d60602021c043010e00a40648b2d20ba02da021c08700520324060905d00860d545a84043881602bc82e80c90ea20c8409986c11766010c386827d1e420b5c07f82228183021c227802901f210240fd8c8f05fa059c24080c108520bc418483251b6107ee014808701f2102440c8dee81fb15540ac82cd011d021e01480c9010e2cb42248345162e41bc1744087805207ec043844908de41bc1818abd087a0d5437b8b4e810f03245d380fd010e2eca07ec0c9174e03f45a8824701922d4435187511a8632cc6c441fb83f60d547c441fb83f600a407c840d015e06062aa82cd02b203bc0c08f4683f700a407c811588920c0a07cc0c9068a2e52043cd2d038a2efa014c029161a021c0648b7914ea37b47f6408781922de453a80f916da377c1f98b7f208e04545659061087e05c4425884d10a21e643ca87a70426329c06880ff02aa053c2ae80871b3e2df207ccb630c1211ac83188510f4e0c2a014c1fb005203e459381f5006503e601480f905d30d5457f40f981f2112487541fb805202de1a28b16805307ec01480b715223b040fa8a9c82a702cc2ae815283f700a4195882b068a2e3a05bcddf105607d45dc402981f237b407c80291ee602dc1aa81f505dd02de1aa8a66805303e419582e908921c04236848121d609842b381310aaa36d405e81fb016e021461b8c39178e00a462042e9868a0ba2195c34515010bbe6ef8b5685d3377c5cd40f9819203e43a890c881f32cb454b8ddf177d032683a835915960cac1778b7301f2082c1748a7501921f844238f3e85d3046c49a81b10356023c17440f986b20bbc5b9832b20ea33cc58686091d822dfc08a80f885df0cac00b832b06b211ec58682ef19162db2177c2ef14ea098c0fa8b7e85df03f4177432b86b20d345b14329838a2dfa185c671044e0c2c5bf4061885a17e42b6806082cb11dc0fa816483830c8408e86150aaa3cb2092c7051f91005e08d86f10c2a1d542aa8543038206f429f808f1f46049429484a9002d0c9e23a811d0c2a08ac2aa8543038206f429f808f1da636c2192c119011d0c86227897e863f16b408e85550842029a0f5c5c703d5059630a820b023a08ac2aa85f902ca3e0218dc0ff0e390c66308824b84960c22189c5550c22092c184830f82260464016808f08f10c263088555085a14fc76984bf06110c2e07f80bc8613023c295418b8c2203c41048555031501d63628074860b1c1c85a42ff885e0db419c42fd8e2e3c4400142fb976e069c5e04179864e11f2087c10f015e05e40fc42f586d2318a179c55902ad0bc639d8c4285df0d7c1ac8b3c85d70c841da40fd880a03f421783cc85d30d7c0a780af1679061e6f38aca82f305e40c3802c83c315640f042e5880a431a11dc23904761f5a142c46b05090b7e882870b0b8e21343b282a2859f0d341a28a6e859b) (ReplayFast.packedGroup 6 0x1e0457140f58b860032067d0a30431020e1a68082819b03d43c040c9804e380c06785fb01920ddc0c4805d019a043e1a28aa0819f0ddc0c4810f0b860ddc0c4805d0192009c647810f0bfe08fc30e40c986ee062408780c90b86033a064c377004e380c0648c8f03120334087858d0bf6072c1a080eb1585033e1bb80271c0603246478189019a119c08785ff0b1a0744866861d2036041c40e881f034e37d43cc821106822b8c06790ff01b20642108c0271c06323c1088ac281930324013418f8f4e063a108c3770312043c06681c188ce07020fccaa120d22c1a0e5cae301d62bb20c8c227044a01940ad81750f0e08444c581a7134d0626013861720ba322a0c0c1c503ad032e0a58b7680d717ec09a845d019608e40354005a05e0014653417f86c627820acc00d1676425455d41578366050a013cc83004d05567368501219a31ec80d41119bbe03de6da81f8819f2b8c0c38b6e80eb06cc07b402786ee042c0138075030207d411e4075847a0ddc085809f00ea033c2df856b02fd033e013823d0aba35fc6c280cf0a261b946c440cf86ee042c11e855d1e4d0186161851d0d5a199485540278c2e009c6f68750804f0ddc085823d013e055430b8061039620b403a83d3004d027e176811101c6033a03ac55d013e055c0ac8117011d009e0e5882d19161c5c221846f1b6e409c64087010dfe000c35f86c1007600040c48191071a0bb4016807505121a2401381b30461062638b80030e0a072c4168189052e17a42c581b319b2249c0d282f91a6d06266408189011e045c17f4075822e0932030c617047a0ddc085875108de36dc6f680750aaa018408f84331ca2055a013ce991faa009a12cc11f079101d631c863b00e908f673e8617191637b411e81b3025109367f88337051209da125d08d103d06ce2c682b4830f11042fd821482cb005c0b2415586ee391c085c10b1bda06cc08780a900ba2fdc125818702a9092e0c38a3e848b153c2e191091c3103ae5fa81a71bea207480091010bda186407541b3821e042c054805d1bbe06ca11fc81d108e0aca0d9cded17ee171410180ab0bf62a9a0c7c8511c3105561608a48821f043c0798142821f0174054810b047a063c08781f902aa2b242fd80ab0b9a32245bd41558812110c0d985fb05a6003422085fb0c06081c36888f511aa31e44258365032a1e6443c8154836707e40d988f510a21f7c3108c890a922bc2087c0a9021608f408741f9a08e08d2087c23f0bf6043c7f980aa821f08fc08785fb11ea02ac42583d30f3207e487f423f821e411c0f0c3451591063e0f0823f208e063c556423f869e003211ecc81217e36d200cc019040108ce2e68aea83ef03445fe41e78ba2292a07ec0af01f902ee2b38611096e15640588517095602ec089853e83c317442e6870514be30b4597418f8bf602aa0b7c34d068a2c1a054c0cd02de2b342fd805d019a2c3c0a580cd170e0714054416f815241fc066805d161e28540c78b590286079c5c1816f159a06862fd814a831f033402e8b0f0152063c56685fb21321e5c3cc8847103e44045c39033104e0c145c0418f819a0d5c5c1816fa0d202a20b5c2831821052e1359100819b0334054412584ae0bd2087c1291cf9033638a8c8f0211032e3018df5075e37841138e110b4e068406540a9815203345c380a914ee01746ef8b0e819b02a453b85d1024a0174587846b019a411c56685fb021d03360548a7700ba2c3c2e88603002628545ac9095019904960548a7700ba2c3c5c18ddf170e02a453b805d161e0754066c9471599032e01c80048153017408580cb14aa02a41428bf7148a17ec0da8a7f019a043e619831b2199033677c829a819702a408780f30c061744823813119021afc360812508da0da41fd8f6f000206dc06680cb02a6052c2fd823d0c39052e5698c750a920dd2092c6030ba204942fd883d0c3a07dc4b2881f088211ac3cc8215042e406c866816b02de0012092c82b159d043e8238aa30bf6174430090a50c3a2c4440f879919061c145809125088221e2054c0a917ee320c087829b024a0782087c603021e052c310861d0a9e02320a5c46b0c06207440f8df5108e1e641c38749205e1c1c0ca8883159e2d6c84c8a16815329544f785d10a9e188440f879901522a8c84c8c83160102a652a85d113de153c310881d108e39f40c7824d056604a2041c359157d017602e80a90106052c5c188cd03c73ce4084414b854e042a041c0a900ba020c0a585a91705052e2d48a7b0b062b442fd8299064e2e2a041c05d010629dc50a854f10b220843b2881f0f32207442385d10c02052c56685fb212a2d640a186cb1c26408438586f3082a0a8c10b8c0d1709052e07d8232810708cc02e820b02962724300854f01f629142fd90930c3e29a440f81430f3206d420a82170c2a0344041414ba1b60784641814b21b6281c00680fb13ba0234488844103c6207c3cc82ad0429052e86d8bf70f42207440f88470f3208dc2fd909903ee2d841fd9021082a052a11bc35b157d08ce02e80a902162e0a0fbc29916b5078e14c8a16821f2724522909514d1017608785a900b905462e88a6a80bb043c0d5805d01522a1447a88510fbe043c83a8adb122207dc5d24041a02641c40788421008208fc0be822b1cbe0542087c10f0286078c00982239e72)))) (q (q (q (ReplayFast.packedGroup 6 0x1c0e5906901fa038c065854908921734310881d108e18045ed906f023327bc0698aa281c7038c4fb40fd81fa01fe003840d01921bd4224846d08de005600a807e81fb032c00384490225032e0e5800720d21124181835515f22a7c57e870d08ca17ec2e68500815f27cc0698aa680ff02bc16c82d10d1e0a4c03f80cb0e021aaa00ac4490e02099c00a80fc822702c42f280f98e02129c2ae904e80df001c0e580c91606058c582840321d61fdc57a806f1601038e0af8aaa814723c458a409b95ba289458e860301a5006605880192251025e301824b0c3901be1f886a30e7223d2024c601012d002e1438154800f001c1048db50092038c0058a0d03962c1c2a782d5043101261ad81cb01c6002c003861713ea1d4482290810de6061403780490436086429185251d820b7c5158a330136028c2f282c281c70d8c1ac800b01922824071800680df115482286c100dd038e1048db501c5025e22f8228809306145ea85250435002e83f8007812e17ec005800701fe072c07c8b07009228342a782aa820f155418740f9812e001c1ad81c50bf6002c0e580f90092052c10c4049838a03fc024846b03ae433207cc9f5023e05bc58940498aaa044c08c830f0092129c2f2856b0b09025e0058ac5012e0d6c4f140cb8bca080204bc00b158a001c08f80ca80170d6400580f90c06001c07f845d044e37d43f08135012e03248618a0881f3072c04b80f906c627b207cc097001617ec0e580f90fc61f9c3cc87df21da421c06886010c3e151c73d89f7038a203410c40f98396025c064827f06ae27c204bc00b000e025c30180ff08ba089c2fd8feb0876180c0f2409b835a03e204bc0070396047c127400b800e03fc064800b012e180c22e82271bea1f8404d843906ae43141f689de812f072c0648aa5020e002e003800b0c0603fc22e82271bea1f84064811f012e026e8618ac0812f0d0413f80a880d7418436681608017001c08f800a800f025c03581cb000e026c583414990961e8c40f82550c39001e0e5800700d6025c0ad81a10291056e30089f5212a424c2a58b29079206f20a9c1b50019025e0e5806b1552001c04b89e31ce22b440e282191d82056c5714097958a0d5455b406b86c6054c04b800701920d64504834d00d6281c505835f13fa056e202826a82a7001c0e580c9020e27c204bc363012d05260e28218820f0714071c2e30431025e0038dd8801f119c0da400b83962a841a08aa2800f002c04b80070b7e06042aa800e8017025c00580070262038c0a486030bf6187440f87990192253c5b38b5d00ce42b42338039219a406c0838166829304c400580e3021b180c2fd861d01560362071c097000e2b14065c34515a1026e2fd81c50195025e04b80070b7e185c3a881c503ae038c05884a70aba1474161873d0d5a0b9404d815281c7170c0fe40d9903a37d4817881f0f3217ec220818721fe03640864097800e002c04b85fb0c06187440f8799103a0c5409880c90292038c5b34149903e1e6440e8df50bf60c540988441030e43fc01c902f021b056c05d406d8be617dc03640e3887e019c856817302da02ee6fa8207000b11ac11d8004812f001c04b85bf0466170c05d8aec812f027c00380e30a8e152457580b1094e179404b40e38016001c23586030192188440e8df5108e08940ca855503ea093457682e5031101964ab87d5034d002e00381cb15522c1c0058065162617ec47a88cf109615243cc8b29018b07dc87f4065813e16fc300855500ca152459480b1094e025e5fe82650586145c07786c10472025c0c640658bf6187c40f879921fe07d40688b2b17fa1704594400b8396001c55481cb160e032458d85fb0c02187440f879921fe03442aa8bfd0a522ca448485491a6a091c0058afa801f02c42538bfd04ca145c0718ed3021a08e2003c00f000e0d64032834d017a2d82032c5bf0b82019405884a70aba145c5fe84bb01c6023c2b5823880cb0d345af402182922b52007c00f000e00841ac85fb08ba03240fa85c316d60fb42e68e1103ee2dea010c00706b207d42e18ac8801f072c127800706b2072c2e181f51615001e0038175001e17ec041400f8c0607447f580210c3a019440f879906b2003c11e8de321da0d340b9816d018a24f40b541758396093c003c231000e17ec0ba835903ba18842a48ac70bca02ec1718ac883bb20744148df50fd237840dc835f03b908e641f84bb009105d606482a4800f180c30e88290fd2207c3cc845d203606547f581d106b2003c11e81b906be378c8768173018a30443bb800712920b9448c400f80ca032415289431bc643b401c815b02ea031400742318396032411c82310bf62a9455585e501760b8c556423184621b7c87c42398a9208c611885fb047d08c631088290fd2207c3cc81cb019215541188239086e378c87680d10a52242469a837f1fb1095612a902e849b2b141268ada80d710ec0dc806b0fc109ae1e6842f09f907760ca81dc849f05bc15f424d8a5e2ada11fc1cb047108f622e8603086e406c114819507b20fa40ee423986b22a82118c0c904470d6458141dd8106088c17281dc84470d64558405980b232cc127421f843e166a0f9c74d1095072e0e581ab041636d410c8129089207ca108c9df05c6278a0e5c58d0445069e1ef870f03d50646202907a8313) (ReplayFast.packedGroup 6 0x293a010c00f0042001c79c80c50262050c46682b4818b008400a8469001e082c2d4808d1b6a054a010c02106960054010804f149602ae2fd88f0809f01bc0034021802a0084007834d00ba273c03c811d06322a52010c469001602ac0034015801e03ec00780c50262082c066800f018a0174171801b002a154447a8a9300422142020c04f0081031600780fb001e00d407e834d139d02a62fd899081470dc40aa40218fbe2502007c00f0016028c01080a914aa180408c88b5154500860ad80c50146003c0058021021e2a942fd81d8821f003c051815b017a03cc0b185fb021d058e0ad80c50c02028c0fd82bc82b7028c007904701e605ba062c0a3001e002c0628a3f0bf607ec0a4c0bd14bd03160059047069a296a051c0c50152180c05188b5001e031405180bd0292377c56a4149801e02f405180c50152411c0788bfd02922e4c5cb88fb0b9e12520a4c0a904c616cc2a48b9081470314007800b029229142fd80a90262155407980bd14d229fc0518799021a019c2e080d11cf629f20a4c00b208e29ec00580f306b229a2074c0bd149d03160078149018a17ec23380e8818b07042fd800b062603cc53988f5119e152442580c51531052608c800f0292003c083c15b017b02f40838db482b703cc0f041498292063c1914149801603cc1a28a42820f08340834119801e03c4823833b0c2e086c2c08f32815702ac0a140a38c060522049c2e31431003e30080930286056c00780a302c604645804163800e153c47888f50bf621444958a3e81470584049c15b001e028c1a78a550152153c2e2862110521fa447d8b1310421d943548b110e160fcc1b081eb15ee024c58a40a382b6003c07e80070d96384c3798245154617ec880870b0b8620843b282650546028a0adc00f02b603244f8415b8c02003c4f78bdb10961e640ad800d0286001c4e18c93128e275a0adc00f13de11a40ad89c306e2275c6f4834513d9032664180c8801f05940a1800f02c6059c2fd816b046d059e0b28143001e153c0b186030c3e207c3cc816b046e001c0b380a882d705940b041679926034c5344165863a003a049c4010125058e738800e82c30824066400f801e05840a18007139200340548db51df2082450d89dd0a92186a0b0c14b011a03f46ef89c882b7001c72780ab811a06d2007c00f001a02ac4a3808c81571b4463c81950286003446780ab0a8e16fc0aa85f51852405c7698c4882ab36d4006400f8da231e40ce800f011a03f46f48345138d048e53581d51581042e131810a8227062c838401b8036001a085c36313ad03f66f4800681ef001c52940f5800e29bc84a8a4a819b36d411a40cb8286001a059c5c501ed009e01389ca81631e6403340af8d522b3a03cc3770b5201e2021c11b008501e62c6800b00f1026e6ef8aa4812b0fac02440919bbe0b8c554407f98fa06ca03cc61718fa1d4420781390e163722037c61721cd019617381c680c31c4406640598356059201dc6050121005630a8014804b02a45c4402383a2009a010c3770215007e206807880330834011401583860092005c0f3000f002c00c801f0bf6072c003801508921c040e2802102522c2c0068b7b0e7e1d042a784a70bca154423586fb0d8202541248f23007500860e5800b003e17ec00a80c92202207440f88470f3244145818b0903ee019a005c0210032007c2fd81cb000e00542248701038a04a4585800d0b9a1cfc3a0854b05a611ac5f586fb0d822d840d2800b0075008600f880d10421d9440f8799103a211c2e085fb039600540649105160642b438586a100420a8a00cc01f0bf6001c00a805900320714030814b16f5018606481c500b2180c098801f0bf600542a4861f103a207c3cc806516d610fc856806702e605b4030406580b2152416a4061919e02ea02cc01f0bf6072c003801501922c0c00c843f161217340e28b0b0e32207c41087990eca112410a86a10e1601bc010c3830e6d007e00a800708f6072c0fc90690042276c2a7801e80430054003906908f6072c0fc8019158e152400fc2d5038a2b2200ac015015e00842fd801f0c0607245fe80d121fe1e6440f861d01ea11ac6574019816217942ae80591cf6103400c80b280b31574253806080430054003844920d20d6c1a289dd20de1faa00ac007003e03242248113081a005200fc065003e02bc30180d30bf611ac0da81c50019007e003801f00ca02bc83481cb0192008404d89e5087a39c4569846f1ee61bdc5724021800e007c03280af0b9a1524310881d108e1124301906905aa2f6c01086bd04ba04a2010cad50bb2008200fc00720d2007c1aa8ab8803f01940578603000e41a4064801f00fe1acc2e6805913b2153c35080e305aa056203fc00720d2032455985490d4a1acc6c480e305aa04a202cc2470d4e34e200fcef11fb6242412f82611a3a007c02c80110c723062032c07f00c9005687587f7002901960038131015e03240328355021a07147db4065a0d2032c1aa8ab900ca071455d4065889201941818ab481970d5455940af8246001c06580fd0396055430084410bf641a4069815b001a02bc0f98c5e82b717ec880881f018b1e640624155839603f4091860101a604d61aa89ea8247072c003906901fa04d2057c60117b640cc08c80af0376048a09ac35b13ad038e6228db48197)) (q (ReplayFast.packedGroup 6 0x6c09880450c06081c00783150bf610fc04b861d02e605b440e881f000a02c2022c01b002e011430180211bbe02f4573909f0255011600580211492002c0108ec101d1005e00d800f062a04c43008017040a17ec21f861d103a207c3cc8067215a05cc0b6800501a2324c423809f0016185c01a804302360aec600855d126a053c2f985e9216201a201ac0d1001605242c688110d9a155408f854117fa07b2002cdf50009008e0058021001e28fc03c82bb149d005e00d8017004600d42d48039804201fa01ac0230036005c0078065001e3dcc01080bd15920d5455d4023801e006c04f800b0042185c2c680230086046c600855d126a17cc2f4804704ea01a2011c01b001e00e400b8ddf001600841f980450a922aac0328aa108921c042398555023e3c740368bfd004603bc777803506aa2a7a022c70b0c42207441088470eca204436e8fce802f006c0078017008a00e400d800b0042003c02d843711f60fac3f0884700d601fe05e8aac80d7117c035841302f1016e01080bd15d9011600d80390042003c00b80908073006c005802101d200c6010800b001e0194521807f147e0b8c0578a4a8047129c85585891e8600f200dc6010046006c01880390bf6187440e881f108e1e64649806701a2030c84a80c7043a003a01cc03902ae0114010835b15850116819808910a100e6010808d213900c600380130e2e00c400a401b80461804010804f003617ec30e881f10521e643f48c930072425403780f5037229b201cc9cf0372273200dc023009e006c0ab8601007201141ee80498c2e429a022c021015603d201cc02102fe2b8a00dc021011a270400d89e28047180402d8023009217ec21f861d103e1e646498067215a00e40b4816d008a180484a84490146153c04a8a7318be29c4350800f0dde1acc07140958c021c2c0538094808b180430e881d001e0c5405d8045138502a630080c4809301240118449014602a405980cb06c2180400789ad004204a417081588197008c02480a3015202cc224800f0dde41242a78621103a211c6fa860100420d840ac8a9f156223242b3846b044e40bc4139061020604040cb867d0e121b3c38d81ef186d02ce02280b2818b1c2c053c20b001e1d540968615032a029c2fc85470ac6087a059c0210a9e16cc1ad8aa08153016c011804901460084007854f0c42207442380a9149e26b40108a43001e28fc057cf7306aa2902054c54f0042003c16a881106c228fc3668a4104f204b419b40a382ee003a024c021001e012400680a3135a275a051c021001e008c0bb89db1ee61faa024c6010042023430e881d100e211c007881100921b343aa812d0c2a06542a284af0b39008e02d8601004201bc01185fb0c3a207c41487990fd2324c051805d01e9028e2fd86010c3a207c3cc90ad00ce324c3ef843f040a271c4e7845f0e420de417b841e8047016c011806f014608642b38363015102ae0108359148502a6851800f08e60084554854f0c42207438d82950866393462040a3801e028c723802102160d5c52140a38c02008400780f50a9e16cc7238aa880470084046802313c5016e0078007117a013a024c021011a052c4eb402388be10dc010800f11ce0124736870707ae0fac16586cd027d008683a80450042185c011847b02c2171405140238156082406680210046003c0ae805b01520d6c58140ab80b600840118209144604444f840938daa050202dc0930042082405982091b6a016c01080930a9e188440e884710421d94823823507e61c2c40886dd0e6d016e0499047001e02ac120805b056a08d2055cde90126411c01082091b6a08d435480a913da27cc8238137026902a66ef802081471d4449d40938c2e1d44010897b01bd01761ab827f14d5008601082091b6a0172010c00f0126008402dcf091c6e070c073806902fa016a010c02102620584010854f001e05741ad809585aa03da049c0210a9e185c0e6405d81fa01d2022ce47001d00d620090c6804341d401080fd004d008622a86170042411c07882210ea20cec2c09080804308246da8235001e00847239069138603ac4e68de91ee6271c1aa89c4804308246da823501fa0b8c4e7401b886e025200ac0070016050a007c00f002a082c3008021006a16a40228db50036050c56a80d316c1006e00d8045002a0084007805d06e202bc8728236808b003c01a85a90042006c00a805d0416028c4ee40358042006c00a800f00ba082c6da804506e200d41b18ad0808b2e4c56a845f015100d602e837100fe2772010c00f01f6008200dc601001e005400d80450b5200d40498143015629142a785fb0c3e2074423878121ca29e2055c00f008a16a400a8601003600d4049801303c5024e0e58a6901a6291201ac00f0b5211c430a801500ba272401a8007007e3ce44ff822f142e0f6c0974045808a003c00a806f039629a41ab8a7a808b0054007805d008a01fc0494045802a003c01a800b023a0c6453f4035802a032c4e4401b801e03ec007801b006a0ae200ac34f002a1804007805d116a0054007804501f616a404681d8808b003c1058db5004201140838218808b00840078615002a11a402e83770b8a386410881b5109a04742aa8e390a7e12bc09e4021801e00d40378044802b0314055800f002a0314010820b11ea153c6da88510486) (ReplayFast.packedGroup 6 0x98c2b081af15921f840ca8847052100ae723809a803f11243a140118b960ac2000c46f041a007c000806700be10cc106820b00223a4c06380db005614e402680510a6a41342a98461005a2f1c69f808880cf08340334001841a0004033c117011e036a016cc1b178e074c6124001884e11bc240820d000207a4188400180021afc1048067005a004403d807119a6097c860806e805b007c219820d0bea17dc107820b08de00b401585350a72037419a8c5b00163bfc2de8003187e30942ca812880cf083410783fb00ce00b401580c70a6a14e406e807c80cf082c106801f08c2000435f807b00e22f1c3218067053e30e2033c20b00e601a4284806680fb1acc0738c44803f01f4206801f0d6614da03ec46f084e1202015c0db005610cc21380010d7e0c34754401f884e11bc240811f081a102400086bf041a083c04e8433084e082407f80c7005a01ec03e80d5003e0c34774806f84b62fca00fc40d080610241eb820d041e0274213820b08de097c0df85df0bce007c243806f0251035686090bd10ca2f4c1508bca818f000435f8433084e0044015830d0aa230a2048c09701f6026c22380c701960244024835500fe393c2088e20812303348378090818f025c063807f05ba10f407d809b01820332063c097019a03ec04d8e4f0123011407482728103011406686a9012d004e00f80c7087e384c37981f100261f1200fc0290136005417384451c4205dc136802301aa020400f401781d6005c07183e3002a033200bc0eb0122005c02283ed002a025200bc0ef001e005a077c0eb002a0fd402483d71e72026c09980cb01de0d0403f40ef88960492075c00f018502461fb83f3012200a400a80c280df01bc8158066800b001417d4029800a00a2070c00501c103a6002896c81cf001476340a1800a0282071c0050331037e0028bb881b3001453040d3800a29d2066c0051461032e0028a1e819300145b140c7800a2c5a062c0051501030e0028a36817700145c740b3800a2ba2058c005174102be0028bb6815700145e040a9800a2cc2053c005155d028e0028b26813f0014590409b800a27ea04cc0051779025e0028a28812b00145454091800a2e9a046c005152102260028a9a80ff00145094079800a2dca03ac005161901ce0028a6680df00145a4406d800a2d12035c005167901a60028afe80cf00145a7405d800a2b2a02dc00515dd01660028af280af0014570404f800a27a2024c0051409011e0028b54808b00144ea4043800a2b5a01ec005147500e60028b98806b110419e403380e638aa018c60903b5009e1f980568047001417e4021800a2eb45908ec11741006e00d8005184d006e0028a3714260d0450f4017800a28a41f68a36802b0014703401387be2562007c0052261002e0028316800f1bcc23b822b045e048409385f304a100160648005000e016400740058046008400a801700260014007800700ca2c0c22084490bf6002c30b8b1f0406244458c881f0f32061c10b816901a21c0408f801a8047005c00985fb004224840038131000a003c0328b6b0ba20432010c0070016001452b80070016001400985fb0c0204c4007831500ca29ac06c810d0c3e152454382590b862a2200dc5551e3a36c45fe806d0d8217a401e8586802b0014003800f002a006c58d80650445006e00985fb000e00140ea8921017a2e9200ac005000e002c010800f150a295c03283590245004e0028021000e002c523800f00262b6c2378449002a0aec56f89350902080c15b8ad8802b0084002801515be005e05e8006802b001c00280210016026c5234013800a0084007800700ca0a92003c601000e005c0028013002a006c06981508037005c00380310892004c00a86010bf60014007909514d60a645b283610dde2cda00ac0310892180400b85fb001e050c36585c30e16385430e850101a2258a009c0310892180400380170bf60014007802705321744510861d02ee006c4f880a9135a008a003c031002a001c009844506060ad2018c017000a013c018815f00de0d8c5b34031800a009c44b8a22802f001401080310ba2170c00b403180420014018844913be153c0078621103a211c8198ad906c21bbc5594031800a00844ef836315b5008e006909516d5006e002800f062a03645044017802a291a002c0050ba2005c05e8017001601d400b800b000a0f4c2ae800f0046170c0328ff3089216fc0218a5f1ee603e48248a65023e026200bc017000a180400d8143006200d42b380330ba2159c2df80390bf618042a780d31b6a187c07b85f5119500e60e490f4806b00340698ff28067082c0ef40318042001400b81b10ba200842e681c91499008e018800b004604e402440238066008c018800f00ca00142e180bd0bf6117c4c8800b06b229ca019c031000a174400585c3017a2a52018c0050b86094c10c4017802e0012011c005004600c42e88021001603a2018c0050b8a00c2011c01b002a050c10c90a3000a008401185d10b7e270451f82af00b9008e01081e68037170c00240178b860052002c0230bf6180430e881f0f32019c649881d108e10fc1028005002e006c005800f006611941b38e6d0fae1b3416d8519006900ce52c82bb00e9008e00d8017000a00840078023008a080c01982bb007100ce0198045954e0aec15a8ae6800b))) (q (q (ReplayFast.packedGroup 6 0x2aa011c009208e00f407d80a91ce200e47b9803d00430d840234009801e0084594800900462eec6ef907f1525008e08980088043003c00480990abe018c0204009801e02640048b291bce0184549400f86be008400783631401003e0118003004a008400783631c6203944fb4025801e073c012802106c60d6441c8a0f08a61b2c63882e7061a095c5cf4025804238c2011c0211bd23812010c359006200840798b088043003c1ac80210876117c443834d0fc211f41eb835f004a047c3b186cd18f206540fa8022804b03cc5af402380ca2ce45bd90c70049008683a8002801f00a401e847b001d00766ef800d003a05340cd401d9bbe2dea001c059005a2aac00e874f15d61824010800315ba10dc17183ed05920d340d7803b15e2006456981950e0e1774011819113ca0d7455c4003804200b45558059003a11ac304874f15d600fc00c83e30e1a000c81e803b0066213420b84390fa20ed4563835f04d231ac55c403f804200b45558059003a1d3c57583ff007e04cc1a68ad2807f016400e874f15d62ae435983f5220500860168aab00b20074304874f15d62934415834d00322b4c01087e11bea211c5ff902f20c240f407f81950d9a1c1c867835f157100860168aab00b200743a78aeb069a2b4c415801908d615841af8020803b00b45558059007e2bac00e8cb1149a010c6ef8af080873f8c02c401d803a016201fce7d00b22b741718fe315e100b602c8031093a2bac1b189e4804b3b0400c4023874e0162010cadd02662ae200ecfe3002d006605780190abe3bd400b401980322ebc15480ae80330d8c51640178e2e000c009c70b1769002e0488006800b01a40038015000a029c059805700e611ac164836707be209c790805b109a04143e88043076a11bc37b8269087a37cc01640058046001c00780050146005404f81c501b2004c1ad8074800b001c235800b1ce2003c05d8449000a037c00b80011b69005e0038e7101760f2404980af0d4236d438086ab1889001600a80b11ce202ec050843f220a377c4258851011a1e643d38bf1000a084c06880d7045a01e2002d105109a1d942c6816900ba0014132873b181d002e7718007002a0414050800b004a34b43a38129038a0312005c007002a002c4158095038a0082005c007001e11bc6654007803239f400380190015001e003809b009e0074006801701861c2c043401da19200663a880070032033400e80cb01363dcc01f82e70d960b1201fc04906aa01fa00ec04f000e026c00e809708ce0064066860917b61b44224884d10a231e43b287a7032a00fc33880450806014c0b4805d007a17940ff80b50692012202ec70b05be0e0c0f540538e1618245ed884b0f3221343b2843f040a084c0688bfd007a0b7c0f586f306f6384c46a807e807f065400686110ace0ccc01e86a10e0217e46248e8d18890076003809b003203341b483fb062a11b43688c79032a0f2c1e78699190200fc7758c488033001c04d804f07520074074882b0c123b045ed8f21008a003442687d10032118c21f836707be0bac060401d809e001c04d80cb08de20ac7608ccb008a003400cc715012d001e00c804f000e030c21d801700de00ec38580ce8033013c00380c30876005c0384007800e033403d805d009e001c0668ded012e0fcc0b8843f03a201bc238820b040a0c5423486d117b6212c42687650892428c006870b002207ac05b801d0de600f4024869d0e86100402f801900a602b416c401983263bbc1b7828d079e0b6c35c81a30eba00641be83071b49017e68988311a2900fe1fd844306d2320438281b7073e0c041a2807e800f013c033806f08ca1c343a4884d0eca1f441d484710b1a1c5c01f80cb00fa0a9c37a809707ae10340d383671daa012401e819500be1794003407d8b1a119438683a9008a02041f3864d19fa060c0cf8443016e00741b282690de6012434e840705ae34ac05283a0807f163403784650e1a1d2442687650fa20ea4238820b062a1b441a48049007e011404083e70c9a060c0cf8443080e371c1b286f31a5610d45e68c150d7500fe1a4804900de119438687491096081401f840d00fe110414e88d5190e025a03dcf39008901ce38680b280e3030c074803b00df18140334069a1b6008a033d0db001901866ef816080bf1a8c1f8873280bb391c06540518d8a04ea026c3f3076d00ee22f82c6806f1d3c73e4031805200c41a68c7d005216a42ad8937032a00c423486d103562a4c77a8baf17760e9c63085bf109a38e43b286a9007616742b28e9f0306007403086551d0620cc37c4031a0ca3f9463e8108805b0174018802d1542183c01b828b158900de01b836313b500de0168aa100ba3f94041403180ba00c43158037005a2a843078ef5202217845648a43158e01343a78ac508be1a8400e4037805a2a847238abf006e0d345624037958200dc6f68ac2806f014401b8ac880a300b4550805d0c1e082c72e404d805a2a8402e83f307be290c8028ac2805b00b452187cd00b900c6318805c805b00b4235805d1bbe2b242ed8030805b00b46ef8ac8805b00b42ea805c805b01746ef8ac90c1603b40168ac510562b0c56385d30d4207444ed8e7101162afc7b980bf0d66333a018c557006100b60168ac110562b0c1a68abf02660d7c558402d8c120fac21b845d00ba) (ReplayFast.packedGroup 5 0xd3c875806d04f601aa002c131001a1d4400290691bd21d3c07d835b0046001c03a8f730059007e74680038052007c2a98002805300a400f8ef28053007c014800c803f19a433286670066149c315801e806700cc2a980330cd2199c31640338cca199c00fc01f0ea1006e6b08cbf003635aa018ccbb0042357a013ccbb004e3302017c02b1ac900960128cbe8003000465f4019803200bc6b280131add00be013801d1abd00b603c882b01a500666b58d61003235e2000cd7900023582011c34f06b60322001c0a10aaa000a00bc0231ade360400b8d64804700bc011802d1abd00be6b680191ac500062728000805b1384000402b89be0002013c4dd0001009626c800080471354000402189a6000200ec4d10001006e26680008033132c000401789920002009c4c7000100462758000801f1a84000400d8142000a005c001050235a2004c0290005001e1ad836100d5000e0018bf7000d000e0018de9000d000e00180c3012e001c6f3804507d610dc004800b001a26fc015400b928e001a004c01b0007025c0039069008a0fcc0058161000e03ec04d846b016e04dc02440018002003c0048b750006320c5d140098002003c008835b1465000e00780010132002400180130b7e178c2ea8a93177618143858027032a067c0ce80191b7a2ca2009c00f000218a404c40118026004400b4013801e0004832809880230004007809900222a4c2f1800f00020e9c04c40118002003c63e8b29017a377c5dd4001804212740088021000200b40098ddf051e0032008c0210e9e000400e802d0022002400183b9004a11ac0178171004500be0048003006a2da40268b7a8047377c5d44001805a008c00989d1004600843a78643106e1bec0288e7114fa183480686d50ae600043b1402d80421d3c0168e7d163900b6010874f004629740088009000610fc0b8821307722c2406b801313ed00460108011005a127400e8b1c805b00840088797108e37d4011801d150e40bc4138867032a1c1c0178ba8803b00dc0104013a0aa0082008c0250f361d943e480210046002400188370de6007424e8019002600441ef81f11c4a2a6200ec0210f36009441b86f30eca1e5c4238023093a004400e91051531007601280210f36008c3b288370de61274008846b08da0024001843f0f921e5c6fa820502e20fcc4338389083a05ec200905516a60d5400e401194ba0044597402580421d3c7f18021804200a401e4021801204c4224800521d60082011c02500463f8c0118f75002d00960118029014200f2011c009022a1d3c0148004801300240d4800901f6411c10480a901c2008c00c8d2d1b6a)) (q (ReplayFast.packedGroup 3 0x460188021002235ba000c001005e009a012cd6b004a35e2006c077001a3b7c01c403b817200f2017c001002200ba018ccc1003a32f2007c00f188900ae6268eae802700c4009802b1979003603b800c806f00dc01d40038d1a000a002c0dd000900f60a280048077402c00240399ca6001201bc627000900d631280048067178c002402d8c1a0012014c5530009008e3158004802b18a4002400d800a18a40068e53002a051c7d18762802b001419d814702890036002860d001a05140428eae801b0014306807700aa3aba004c5e10009001e2ea80048007000c355400580120014098800d0ea2112400a836106b6) (ReplayFast.packedGroup 2 0x54004802d005200140018001001e3aba000c007001a0002002c00500150036019800c8017004c008800b006e15c42fc8c3f188a007462040118066004c0058011009600ea009c00b006a008c015400b802e0064011800a8003004c00180008023004401240138026006a002c01f0009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28975 : (runProg 6 (evenMask 217) (s28975,get4 s28975 0) p28975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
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
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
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
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h63 h64 h80 h88 h102 h103 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s28975 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z616 u80 80),Z4789,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1444,(R (R Z6110 u16 16) u80 80),Z1444,Z1444⟩,(R u63 (R u45 Z2385 45) 63)⟩,⟨⟨(R u65 Z129 65),Z4010,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z971,Z4974,Z971,Z971⟩,⟨(R (R Z1653 u80 80) u88 88),Z6546,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2588 49)⟩,⟨⟨Z302,Z4208,Z302,Z302⟩,⟨Z1128,Z5208,Z1128,Z1128⟩,⟨Z1853,Z7093,Z1853,Z1853⟩,(R u126 (R u106 Z2989 106) 126)⟩,⟨⟨Z496,Z4432,Z496,Z496⟩,⟨Z1322,Z5509,Z1322,Z1322⟩,⟨(R u106 Z2182 106),(R (R Z7468 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3760,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z722 u110 110),Z4826,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1484 93),Z6210,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2460 u16 16) u64 64)⟩,⟨⟨Z175,Z4067,Z175,Z175⟩,⟨(R u24 Z996 24),Z5058,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1735 u38 38),Z6658,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z340,Z4260,Z340,Z340⟩,⟨Z1160,Z5242,Z1160,Z1160⟩,⟨(R u102 Z1963 102),Z7311,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u60 Z3055 60)⟩,⟨⟨Z524,Z4496,Z524,Z524⟩,⟨Z1356,Z5593,Z1356,Z1356⟩,⟨Z2217,Z7515,Z2217,Z2217⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4905,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1508 29),(R (R Z6318 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2510 113)⟩,⟨⟨Z193,Z4104,Z193,Z193⟩,⟨Z1019,Z5089,Z1019,Z1019⟩,⟨(R u103 Z1810 103),(R (R Z6787 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u126 (R u102 Z2768 102) 126)⟩,⟨⟨Z366,Z4316,Z366,Z366⟩,⟨(R u24 Z1203 24),Z5330,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 (R Z2026 u101 101) 103),(R (R Z7409 u16 16) u80 80),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩,⟨⟨Z555,Z4733,Z555,Z555⟩,⟨Z1394,Z5774,Z1394,Z1394⟩,⟨Z2247,Z7610,Z2247,Z2247⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3983,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z931,Z4932,Z931,Z931⟩,⟨(R u29 Z1564 29),Z6406,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2531 49)⟩,⟨⟨Z276,Z4167,Z276,Z276⟩,⟨(R u29 Z1056 29),Z5122,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1832,Z6953,Z1832,Z1832⟩,(R u56 (R u24 Z2853 24) 56)⟩,⟨⟨(R u65 Z441 65),Z4370,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5425,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2074,(R (R Z7445 u16 16) u80 80),Z2074,Z2074⟩,Z3327⟩,⟨⟨Z580,Z4756,Z580,Z580⟩,⟨Z1419,(R (R Z6042 u16 16) u80 80),Z1419,Z1419⟩,(R u106 Z2279 106),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3718,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4800,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1451,Z6134,Z1451,Z1451⟩,(R u63 (R u45 Z2398 45) 63)⟩,⟨⟨Z158,Z4030,Z158,Z158⟩,⟨Z981,Z4985,Z981,Z981⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6566 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2602 113)⟩,⟨⟨Z321,Z4214,Z321,Z321⟩,⟨Z1140,Z5212,Z1140,Z1140⟩,⟨Z1859,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1859,Z1859⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R u106 Z500 106),Z4452,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1330,Z5516,Z1330,Z1330⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z750,Z4833,Z750,Z750⟩,⟨(R u93 Z1489 93),Z6242,(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2469⟩,⟨⟨Z180,Z4074,Z180,Z180⟩,⟨(R u24 Z1000 24),Z5062,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u102 Z1751 102),Z6694,(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2664⟩,⟨⟨(R u103 Z344 103),Z4266,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1186,Z5258,Z1186,Z1186⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),Z7330,(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,(R u60 Z3066 60)⟩,⟨⟨Z536,Z4531,Z536,Z536⟩,⟨Z1360,Z5611,Z1360,Z1360⟩,⟨Z2222,Z7522,Z2222,Z2222⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z900,Z4909,Z900,Z900⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z6334 u16 16) u80 80),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u113 Z2515 113)⟩,⟨⟨(R u65 Z221 65),Z4125,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1029,Z5096,Z1029,Z1029⟩,⟨Z1820,Z6809,Z1820,Z1820⟩,(R u102 Z2779 102)⟩,⟨⟨Z383,Z4321,Z383,Z383⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5347,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u56 Z2047 56),(R (R Z7414 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z560,Z4737,Z560,Z560⟩,⟨Z1406,Z5974,Z1406,Z1406⟩,⟨Z2251,(R Z7732 u64 64),Z2251,Z2251⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3990,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z936,Z4952,Z936,Z936⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6422,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2551 113)⟩,⟨⟨(R u102 Z283 102),Z4190,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u93 Z1076 93),Z5133,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1836,(R (R Z7069 u16 16) u80 80),Z1836,Z1836⟩,(R u113 Z2921 113)⟩,⟨⟨Z459,Z4378,Z459,Z459⟩,⟨(R u93 Z1281 93),Z5433,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z3337⟩,⟨⟨(R Z591 u16 16),Z4763,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1424,Z6062,Z1424,Z1424⟩,(R Z2293 u124 124),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z671,Z4807,Z671,Z671⟩,⟨(R Z1463 u124 124),Z6150,(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u109 (R u103 Z2419 103) 109)⟩,⟨⟨Z163,Z4052,Z163,Z163⟩,⟨Z986,Z4997,Z986,Z986⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6586,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2612 113)⟩,⟨⟨Z329,Z4232,Z329,Z329⟩,⟨(R Z1145 u88 88),Z5223,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1863,Z7221,Z1863,Z1863⟩,(R u63 Z3018 63)⟩,⟨⟨(R u106 Z505 106),Z4472,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1345,Z5532,Z1345,Z1345⟩,⟨Z2198,(R (R Z7486 u16 16) u80 80),Z2198,Z2198⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z774 u80 80),Z4844,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1494 93),Z6266,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R Z2485 u80 80) u110 110)⟩,⟨⟨Z185,Z4079,Z185,Z185⟩,⟨Z1004,Z5073,Z1004,Z1004⟩,⟨(R Z1787 u39 39),Z6766,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R Z2678 u124 124)⟩,⟨⟨Z353,Z4273,Z353,Z353⟩,⟨Z1193,Z5272,Z1193,Z1193⟩,⟨(R u103 Z2008 103),(R (R Z7401 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z543,Z4535,Z543,Z543⟩,⟨Z1376,Z5657,Z1376,Z1376⟩,⟨Z2235,Z7536,Z2235,Z2235⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z906,Z4916,Z906,Z906⟩,⟨(R u93 Z1534 93),Z6362,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2519 113)⟩,⟨⟨Z247,Z4134,Z247,Z247⟩,⟨(R Z1036 u88 88),Z5104,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1824,(R Z6883 u64 64),Z1824,Z1824⟩,(R u63 (R u56 Z2796 56) 63)⟩,⟨⟨(R Z401 u80 80),Z4326,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u24 Z1212 24),Z5368,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u103 (R u102 Z2057 102) 103),(R (R Z7421 u16 16) u80 80),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z565,Z4741,Z565,Z565⟩,⟨Z1410,Z5998,Z1410,Z1410⟩,⟨(R u60 Z2261 60),Z7774,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3996,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z957,Z4956,Z957,Z957⟩,⟨(R u93 Z1582 93),Z6502,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2556 113)⟩,⟨⟨(R u102 Z288 102),Z4196,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1091,Z5151,Z1091,Z1091⟩,⟨Z1842,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1842,Z1842⟩,(R Z2942 u125 125)⟩,⟨⟨Z471,Z4399,Z471,Z471⟩,⟨(R u93 Z1293 93),Z5448,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2164 106),(R (R Z7457 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3352⟩,⟨⟨Z605,Z4771,Z605,Z605⟩,⟨(R u60 Z1428 60),Z6078,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R (R u45 Z2312 45) u61 61),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z714,Z4815,Z714,Z714⟩,⟨(R u29 Z1473 29),Z6170,(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2446⟩,⟨⟨Z167,Z4058,Z167,Z167⟩,⟨Z991,Z5015,Z991,Z991⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6606,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u103 Z333 103),Z4253,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1151 24),Z5235,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1867,(R (R Z7298 u16 16) u80 80),Z1867,Z1867⟩,(R Z3049 u124 124)⟩,⟨⟨Z515,Z4491,Z515,Z515⟩,⟨Z1352,Z5546,Z1352,Z1352⟩,⟨Z2211,Z7495,Z2211,Z2211⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4862,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1502 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2506 113)⟩,⟨⟨Z189,Z4084,Z189,Z189⟩,⟨(R u24 Z1008 24),Z5078,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u103 Z1797 103),(R (R Z6782 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u24 Z359 24),Z4295,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1198 u88 88),Z5317,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2013 103),(R (R Z7405 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z547,Z4571,Z547,Z547⟩,⟨Z1384,Z5693,Z1384,Z1384⟩,⟨Z2239,Z7549,Z2239,Z2239⟩,Z3500⟩⟩,⟨⟨⟨Z87,Z3978,Z87,Z87⟩,⟨Z921,Z4925,Z921,Z921⟩,⟨(R u29 Z1554 29),Z6386,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2526 49)⟩,⟨⟨Z264,Z4147,Z264,Z264⟩,⟨(R Z1041 u88 88),Z5115,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1828,(R (R Z6939 u16 16) u80 80),Z1828,Z1828⟩,(R u56 (R u24 Z2844 24) 56)⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4349,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5418,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u103 Z2063 103),(R (R Z7440 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3320⟩,⟨⟨Z573,Z4752,Z573,Z573⟩,⟨Z1414,(R Z6026 u64 64),Z1414,Z1414⟩,⟨(R u106 Z2272 106),(R Z7807 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4004,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z967,Z4967,Z967,Z967⟩,⟨(R Z1604 u127 127),(R Z6530 u64 64),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u49 Z2578 49)⟩,⟨⟨(R u102 Z292 102),Z4203,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1107 24),Z5196,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1849,Z7086,Z1849,Z1849⟩,(R (R Z2971 u42 42) u62 62)⟩,⟨⟨Z488,Z4403,Z488,Z488⟩,⟨Z1310,Z5459,Z1310,Z1310⟩,⟨(R u106 Z2171 106),(R (R Z7462 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3373⟩,⟨⟨(R Z612 u80 80),Z4778,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1433 60),Z6094,(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z617 u80 80),Z4793,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1445,Z6114,Z1445,Z1445⟩,(R u45 Z2386 45)⟩,⟨⟨(R u65 Z130 65),Z4012,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z972,Z4979,Z972,Z972⟩,⟨(R Z1654 u88 88),Z6554,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u49 Z2589 49)⟩,⟨⟨Z305,Z4210,Z305,Z305⟩,⟨Z1131,Z5209,Z1131,Z1131⟩,⟨Z1854,(R Z7172 u64 64),Z1854,Z1854⟩,(R u126 Z2990 126)⟩,⟨⟨Z497,Z4447,Z497,Z497⟩,⟨Z1323,Z5510,Z1323,Z1323⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z7472 u16 16) u80 80),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3761,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z724,Z4827,Z724,Z724⟩,⟨(R u93 Z1485 93),Z6218,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2461 u16 16) u64 64)⟩,⟨⟨Z176,Z4068,Z176,Z176⟩,⟨Z997,Z5059,Z997,Z997⟩,⟨(R Z1736 u42 42),Z6662,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨(R u103 Z341 103),Z4262,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1161,Z5248,Z1161,Z1161⟩,⟨(R u102 Z1966 102),Z7314,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u60 Z3060 60)⟩,⟨⟨Z525,Z4515,Z525,Z525⟩,⟨Z1357,Z5598,Z1357,Z1357⟩,⟨Z2219,Z7516,Z2219,Z2219⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4906,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1527 93),(R (R Z6322 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2512 113)⟩,⟨⟨Z194,Z4122,Z194,Z194⟩,⟨Z1023,Z5090,Z1023,Z1023⟩,⟨Z1815,(R (R Z6789 u16 16) u80 80),Z1815,Z1815⟩,(R u102 Z2770 102)⟩,⟨⟨(R u24 Z369 24),Z4317,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1204 24),Z5334,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩,⟨⟨Z556,Z4734,Z556,Z556⟩,⟨Z1395,Z5954,Z1395,Z1395⟩,⟨(R u60 Z2248 60),Z7621,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3984,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z932,Z4942,Z932,Z932⟩,⟨(R u29 Z1565 29),Z6410,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2532 49)⟩,⟨⟨(R u102 Z277 102),Z4168,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u29 Z1057 29),Z5127,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1833,Z7039,Z1833,Z1833⟩,(R u56 (R u24 Z2856 24) 56)⟩,⟨⟨(R u65 Z446 65),Z4372,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5426,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2083,(R (R Z7446 u16 16) u80 80),Z2083,Z2083⟩,Z3328⟩,⟨⟨Z581,Z4757,Z581,Z581⟩,⟨(R u60 Z1420 60),Z6046,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u106 Z2281 106),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3719,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4801,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1453,Z6138,Z1453,Z1453⟩,(R u109 Z2409 109)⟩,⟨⟨Z159,Z4031,Z159,Z159⟩,⟨Z983,Z4986,Z983,Z983⟩,⟨(R (R Z1658 u80 80) u88 88),Z6570,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2603 113)⟩,⟨⟨(R Z323 u39 39),Z4215,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1142 u88 88),Z5216,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1860,Z7206,Z1860,Z1860⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R u106 Z501 106),Z4469,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1335,Z5521,Z1335,Z1335⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R Z7481 u16 16) u80 80),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z771 u80 80),Z4838,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1490 93),Z6254,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2478⟩,⟨⟨Z182,Z4075,Z182,Z182⟩,⟨(R u24 Z1001 24),Z5063,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u106 Z1753 106),(R Z6710 u64 64),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u103 Z345 103),Z4268,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1187,Z5262,Z1187,Z1187⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),Z7351,(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,(R u60 Z3067 60)⟩,⟨⟨Z539,Z4532,Z539,Z539⟩,⟨Z1368,Z5612,Z1368,Z1368⟩,⟨Z2223,Z7524,Z2223,Z2223⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z901,Z4910,Z901,Z901⟩,⟨(R u93 Z1531 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2516 113)⟩,⟨⟨(R u65 Z226 65),Z4126,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1030,Z5097,Z1030,Z1030⟩,⟨Z1821,(R Z6855 u64 64),Z1821,Z1821⟩,(R u126 (R u102 Z2780 102) 126)⟩,⟨⟨Z386,Z4322,Z386,Z386⟩,⟨(R u24 Z1209 24),Z5353,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2048,(R (R Z7415 u16 16) u80 80),Z2048,Z2048⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z561,Z4738,Z561,Z561⟩,⟨Z1407,Z5978,Z1407,Z1407⟩,⟨(R u60 Z2252 60),(R Z7740 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3991,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z941,Z4953,Z941,Z941⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6426,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2552 113)⟩,⟨⟨Z284,Z4191,Z284,Z284⟩,⟨(R u93 Z1077 93),Z5138,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,(R (R Z7074 u16 16) u80 80),Z1837,Z1837⟩,(R u113 Z2927 113)⟩,⟨⟨Z460,Z4379,Z460,Z460⟩,⟨(R u93 Z1286 93),Z5437,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z7453 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z3339⟩,⟨⟨Z593,Z4768,Z593,Z593⟩,⟨Z1425,Z6066,Z1425,Z1425⟩,(R u45 Z2297 45),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z692 u16 16),Z4808,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1465 u124 124),Z6154,(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u109 Z2421 109)⟩,⟨⟨Z164,Z4054,Z164,Z164⟩,⟨Z988,Z5002,Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6590,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u103 Z330 103),Z4234,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1147 u88 88),Z5224,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1864,Z7244,Z1864,Z1864⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z506,Z4474,Z506,Z506⟩,⟨Z1347,Z5536,Z1347,Z1347⟩,⟨Z2199,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2199,Z2199⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3843,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z776,Z4849,Z776,Z776⟩,⟨(R u93 Z1496 93),Z6270,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2490 49)⟩,⟨⟨Z186,Z4080,Z186,Z186⟩,⟨Z1005,Z5075,Z1005,Z1005⟩,⟨(R Z1788 u39 39),Z6770,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z354,Z4274,Z354,Z354⟩,⟨(R Z1195 u88 88),Z5298,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2009 103),(R (R Z7402 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z544,Z4536,Z544,Z544⟩,⟨Z1380,Z5658,Z1380,Z1380⟩,⟨Z2236,Z7537,Z2236,Z2236⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z907,Z4922,Z907,Z907⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6366,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u113 Z2521 113)⟩,⟨⟨Z255,Z4135,Z255,Z255⟩,⟨(R Z1037 u88 88),Z5105,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1825,(R (R Z6886 u16 16) u80 80),Z1825,Z1825⟩,(R u103 Z2829 103)⟩,⟨⟨(R Z402 u88 88),Z4330,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u24 Z1213 24),Z5376,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u103 (R u102 Z2058 102) 103),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,Z3317⟩,⟨⟨Z567,Z4745,Z567,Z567⟩,⟨Z1411,Z6006,Z1411,Z1411⟩,⟨(R u60 Z2262 60),Z7797,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3998,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z959,Z4960,Z959,Z959⟩,⟨(R u93 Z1590 93),Z6510,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2557 113)⟩,⟨⟨(R u102 Z289 102),Z4198,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1095,Z5152,Z1095,Z1095⟩,⟨Z1846,Z7082,Z1846,Z1846⟩,Z2946⟩,⟨⟨Z476,Z4400,Z476,Z476⟩,⟨(R u93 Z1299 93),Z5449,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2165 106),(R (R Z7459 u16 16) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z3357⟩,⟨⟨Z606,Z4772,Z606,Z606⟩,⟨(R u60 Z1429 60),Z6082,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 Z2318 109),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z719 u80 80) u110 110),Z4816,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u29 Z1475 29),(R (R Z6174 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R Z2457 u16 16)⟩,⟨⟨Z172,Z4062,Z172,Z172⟩,⟨Z992,Z5016,Z992,Z992⟩,⟨Z1712,Z6614,Z1712,Z1712⟩,(R u113 Z2617 113)⟩,⟨⟨Z334,Z4254,Z334,Z334⟩,⟨(R u24 Z1154 24),Z5236,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1868,(R (R Z7305 u16 16) u80 80),Z1868,Z1868⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z518,Z4492,Z518,Z518⟩,⟨Z1353,Z5572,Z1353,Z1353⟩,⟨Z2212,Z7498,Z2212,Z2212⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4863,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1503 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2507 113)⟩,⟨⟨Z190,Z4099,Z190,Z190⟩,⟨Z1009,Z5082,Z1009,Z1009⟩,⟨(R u103 Z1798 103),(R (R Z6783 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2720 113)⟩,⟨⟨Z360,Z4296,Z360,Z360⟩,⟨(R Z1199 u88 88),Z5321,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2022 103),(R (R Z7406 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u126 Z3195 126)⟩,⟨⟨Z548,Z4572,Z548,Z548⟩,⟨Z1385,Z5711,Z1385,Z1385⟩,⟨Z2240,Z7550,Z2240,Z2240⟩,Z3501⟩⟩,⟨⟨⟨Z88,Z3979,Z88,Z88⟩,⟨Z922,Z4926,Z922,Z922⟩,⟨(R u29 Z1555 29),Z6390,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2528 49)⟩,⟨⟨Z268,Z4148,Z268,Z268⟩,⟨Z1042,Z5116,Z1042,Z1042⟩,⟨Z1829,(R (R Z6944 u16 16) u80 80),Z1829,Z1829⟩,(R u56 Z2846 56)⟩,⟨⟨(R u1 Z408 1),Z4350,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5419,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u103 Z2065 103),(R (R Z7442 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3321⟩,⟨⟨Z574,Z4753,Z574,Z574⟩,⟨Z1415,Z6030,Z1415,Z1415⟩,⟨Z2273,Z7815,Z2273,Z2273⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z968,Z4968,Z968,Z968⟩,⟨Z1606,Z6534,Z1606,Z1606⟩,(R u49 Z2579 49)⟩,⟨⟨(R u102 Z293 102),Z4204,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1108 24),Z5197,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1850,Z7088,Z1850,Z1850⟩,(R u126 (R u106 Z2978 106) 126)⟩,⟨⟨(R u106 Z489 106),Z4404,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1311,Z5467,Z1311,Z1311⟩,⟨(R u106 Z2176 106),(R (R Z7464 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3375⟩,⟨⟨(R Z613 u80 80),Z4779,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1440,(R Z6098 u64 64),Z1440,Z1440⟩,(R u45 Z2333 45),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3656,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4794,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1447,Z6118,Z1447,Z1447⟩,(R u63 (R u45 Z2394 45) 63)⟩,⟨⟨Z139,Z4027,Z139,Z139⟩,⟨Z979,Z4980,Z979,Z979⟩,⟨(R Z1655 u80 80),Z6558,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2590 49)⟩,⟨⟨Z308,Z4211,Z308,Z308⟩,⟨Z1138,Z5210,Z1138,Z1138⟩,⟨Z1856,(R (R Z7188 u16 16) u80 80),Z1856,Z1856⟩,(R u126 (R u106 Z2991 106) 126)⟩,⟨⟨(R u106 Z498 106),Z4450,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1327,Z5511,Z1327,Z1327⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z747 u16 16),Z4828,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2466⟩,⟨⟨Z177,Z4070,Z177,Z177⟩,⟨Z998,Z5060,Z998,Z998⟩,⟨(R (R Z1737 u38 38) u42 42),Z6666,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u56 Z2647 56)⟩,⟨⟨(R u103 Z342 103),Z4264,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1164,Z5252,Z1164,Z1164⟩,⟨(R u102 Z1969 102),Z7318,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u60 Z3061 60)⟩,⟨⟨Z529,Z4516,Z529,Z529⟩,⟨Z1358,Z5602,Z1358,Z1358⟩,⟨Z2220,Z7518,Z2220,Z2220⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z883,Z4907,Z883,Z883⟩,⟨(R u93 Z1528 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2513 113)⟩,⟨⟨(R u1 Z195 1),Z4123,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1024,Z5091,Z1024,Z1024⟩,⟨Z1818,(R (R Z6791 u16 16) u80 80),Z1818,Z1818⟩,(R u126 (R u102 Z2777 102) 126)⟩,⟨⟨(R u24 Z372 24),Z4318,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5335,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z7412 u16 16) u80 80),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z557,Z4735,Z557,Z557⟩,⟨Z1396,Z5958,Z1396,Z1396⟩,⟨Z2249,(R Z7711 u64 64),Z2249,Z2249⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3986,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z933,Z4946,Z933,Z933⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6414,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2549 113)⟩,⟨⟨Z281,Z4171,Z281,Z281⟩,⟨Z1065,Z5128,Z1065,Z1065⟩,⟨Z1834,Z7054,Z1834,Z1834⟩,(R u56 (R u24 Z2859 24) 56)⟩,⟨⟨(R u65 Z447 65),Z4373,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1254,Z5431,Z1254,Z1254⟩,⟨(R u45 Z2095 45),(R (R Z7447 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3333⟩,⟨⟨Z585,Z4758,Z585,Z585⟩,⟨(R u60 Z1422 60),Z6050,(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u106 Z2283 106),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4802,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1456,Z6142,Z1456,Z1456⟩,(R u109 (R u103 Z2410 103) 109)⟩,⟨⟨Z161,Z4032,Z161,Z161⟩,⟨Z984,Z4991,Z984,Z984⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6574,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2604 113)⟩,⟨⟨(R Z325 u39 39),Z4216,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1143 u88 88),Z5217,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1861,Z7208,Z1861,Z1861⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R u106 Z503 106),Z4470,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1336,Z5526,Z1336,Z1336⟩,⟨Z2189,(R (R Z7484 u16 16) u80 80),Z2189,Z2189⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z772 u80 80),Z4839,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1491 93),Z6258,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R Z2483 u80 80) u110 110)⟩,⟨⟨Z183,Z4076,Z183,Z183⟩,⟨(R u24 Z1002 24),Z5067,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z6716 u16 16) u80 80),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨(R u103 Z346 103),Z4270,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1191,Z5263,Z1191,Z1191⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R Z7398 u16 16) u80 80),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,(R u60 Z3068 60)⟩,⟨⟨Z541,Z4533,Z541,Z541⟩,⟨Z1369,Z5638,Z1369,Z1369⟩,⟨Z2224,Z7532,Z2224,Z2224⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z904,Z4911,Z904,Z904⟩,⟨(R u93 Z1532 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2517 113)⟩,⟨⟨(R u65 Z232 65),Z4128,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1031,Z5102,Z1031,Z1031⟩,⟨Z1822,Z6861,Z1822,Z1822⟩,Z2787⟩,⟨⟨Z392,Z4324,Z392,Z392⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5357,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u56 Z2049 56),(R (R Z7417 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z562,Z4739,Z562,Z562⟩,⟨Z1408,Z5990,Z1408,Z1408⟩,⟨(R u60 Z2259 60),Z7746,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3992,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z953,Z4954,Z953,Z953⟩,⟨(R u93 Z1580 93),Z6434,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2553 113)⟩,⟨⟨Z285,Z4192,Z285,Z285⟩,⟨(R u93 Z1082 93),Z5142,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,(R (R Z7078 u16 16) u80 80),Z1838,Z1838⟩,(R u113 Z2928 113)⟩,⟨⟨Z465,Z4382,Z465,Z465⟩,⟨(R u93 Z1287 93),Z5438,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),(R (R Z7454 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3341⟩,⟨⟨Z599,Z4769,Z599,Z599⟩,⟨(R u60 Z1426 60),Z6070,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2298 45),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z694 u16 16),Z4813,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1468 29),Z6158,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 (R u103 Z2423 103) 109)⟩,⟨⟨Z165,Z4055,Z165,Z165⟩,⟨Z989,Z5006,Z989,Z989⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6594,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2614 113)⟩,⟨⟨Z331,Z4235,Z331,Z331⟩,⟨Z1148,Z5225,Z1148,Z1148⟩,⟨Z1865,Z7246,Z1865,Z1865⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z512,Z4476,Z512,Z512⟩,⟨Z1348,Z5537,Z1348,Z1348⟩,⟨Z2209,Z7490,Z2209,Z2209⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4853,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6278,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u49 Z2497 49)⟩,⟨⟨Z187,Z4082,Z187,Z187⟩,⟨(R u24 Z1006 24),Z5076,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1789,(R (R Z6779 u16 16) u80 80),Z1789,Z1789⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R u24 Z356 24),Z4276,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1196 u88 88),Z5313,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2010 103),(R (R Z7403 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z545,Z4567,Z545,Z545⟩,⟨Z1382,Z5666,Z1382,Z1382⟩,⟨Z2237,Z7546,Z2237,Z2237⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3974,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z908,Z4923,Z908,Z908⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6378,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u49 Z2524 49)⟩,⟨⟨Z258,Z4136,Z258,Z258⟩,⟨(R Z1038 u88 88),Z5109,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1826,(R (R Z6932 u16 16) u80 80),Z1826,Z1826⟩,(R u103 Z2832 103)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4332,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5377,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u103 (R u102 Z2060 102) 103),(R (R Z7436 u16 16) u80 80),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,Z3318⟩,⟨⟨Z568,Z4746,Z568,Z568⟩,⟨Z1412,Z6014,Z1412,Z1412⟩,⟨(R u106 Z2269 106),Z7801,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4000,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z960,Z4961,Z960,Z960⟩,⟨(R u93 Z1591 93),Z6522,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2558 113)⟩,⟨⟨Z290,Z4200,Z290,Z290⟩,⟨(R u24 Z1096 24),Z5193,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1847,Z7084,Z1847,Z1847⟩,(R u60 Z2950 60)⟩,⟨⟨(R Z483 u42 42),Z4401,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1304,Z5454,Z1304,Z1304⟩,⟨(R u106 Z2166 106),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3359⟩,⟨⟨Z607,Z4773,Z607,Z607⟩,⟨(R u60 Z1431 60),Z6086,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u109 Z2321 109),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z4820,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u29 Z1477 29),Z6194,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2458 u16 16) u64 64)⟩,⟨⟨Z173,Z4064,Z173,Z173⟩,⟨(R u24 Z994 24),Z5042,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1733 u38 38) u42 42),Z6630,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,Z2628⟩,⟨⟨(R u103 Z335 103),Z4256,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1155 24),Z5237,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1870,Z7307,Z1870,Z1870⟩,(R Z3051 u127 127)⟩,⟨⟨Z519,Z4494,Z519,Z519⟩,⟨Z1354,Z5587,Z1354,Z1354⟩,⟨Z2214,Z7499,Z2214,Z2214⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4889,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2508 113)⟩,⟨⟨Z191,Z4100,Z191,Z191⟩,⟨Z1017,Z5083,Z1017,Z1017⟩,⟨(R u103 Z1808 103),(R (R Z6784 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R (R Z2731 u101 101) u125 125)⟩,⟨⟨(R u24 Z363 24),Z4313,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1200,Z5322,Z1200,Z1200⟩,⟨(R u103 (R Z2024 u101 101) 103),(R (R Z7407 u16 16) u80 80),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩,⟨⟨Z550,Z4675,Z550,Z550⟩,⟨Z1388,Z5712,Z1388,Z1388⟩,⟨Z2241,Z7555,Z2241,Z2241⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3980,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z926,Z4927,Z926,Z926⟩,⟨(R u29 Z1556 29),Z6394,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2529 49)⟩,⟨⟨(R Z270 u38 38),Z4151,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u29 Z1044 29),Z5117,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,Z6951,Z1830,Z1830⟩,(R u56 (R u24 Z2847 24) 56)⟩,⟨⟨(R u65 Z434 65),Z4351,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1218 24),Z5420,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u102 Z2069 102),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3323⟩,⟨⟨Z575,Z4754,Z575,Z575⟩,⟨Z1416,Z6034,Z1416,Z1416⟩,⟨Z2275,(R Z7851 u64 64),Z2275,Z2275⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4007,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z969,Z4969,Z969,Z969⟩,⟨(R (R Z1629 u16 16) u64 64),Z6538,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2586 49)⟩,⟨⟨Z294,Z4206,Z294,Z294⟩,⟨(R u24 Z1111 24),Z5198,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1851,Z7089,Z1851,Z1851⟩,(R u126 Z2979 126)⟩,⟨⟨(R u106 Z492 106),Z4424,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1316,Z5468,Z1316,Z1316⟩,⟨(R u106 Z2177 106),(R (R Z7466 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3378⟩,⟨⟨(R Z614 u80 80),Z4784,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1441,Z6102,Z1441,Z1441⟩,Z2382,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3716,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4799,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1450,Z6130,Z1450,Z1450⟩,(R u45 Z2395 45)⟩,⟨⟨Z141,Z4028,Z141,Z141⟩,⟨Z980,Z4981,Z980,Z980⟩,⟨(R (R Z1656 u80 80) u88 88),Z6562,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u49 Z2591 49)⟩,⟨⟨Z314,Z4212,Z314,Z314⟩,⟨Z1139,Z5211,Z1139,Z1139⟩,⟨Z1858,(R (R Z7200 u16 16) u80 80),Z1858,Z1858⟩,Z2999⟩,⟨⟨Z499,Z4451,Z499,Z499⟩,⟨Z1329,Z5515,Z1329,Z1329⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z7477 u16 16) u80 80),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z748 u16 16),Z4832,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1487 93),Z6238,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2467⟩,⟨⟨Z179,Z4072,Z179,Z179⟩,⟨Z999,Z5061,Z999,Z999⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6690,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R u60 Z2648 60)⟩,⟨⟨Z343,Z4265,Z343,Z343⟩,⟨Z1167,Z5253,Z1167,Z1167⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),Z7323,(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,(R u60 Z3062 60)⟩,⟨⟨Z531,Z4529,Z531,Z531⟩,⟨Z1359,Z5603,Z1359,Z1359⟩,⟨Z2221,Z7520,Z2221,Z2221⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z894,Z4908,Z894,Z894⟩,⟨(R u93 Z1529 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2514 113)⟩,⟨⟨(R u1 Z206 1),Z4124,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1025,Z5092,Z1025,Z1025⟩,⟨Z1819,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1819,Z1819⟩,(R u126 Z2778 126)⟩,⟨⟨Z380,Z4320,Z380,Z380⟩,⟨(R u24 Z1207 24),Z5342,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2030,(R (R Z7413 u16 16) u80 80),Z2030,Z2030⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z559,Z4736,Z559,Z559⟩,⟨Z1400,(R (R Z5970 u16 16) u80 80),Z1400,Z1400⟩,⟨(R u60 Z2250 60),Z7728,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3988,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z934,Z4947,Z934,Z934⟩,⟨(R u29 Z1567 29),Z6418,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2550 113)⟩,⟨⟨(R u102 Z282 102),Z4172,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u93 Z1070 93),Z5132,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1835,(R (R Z7068 u16 16) u80 80),Z1835,Z1835⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z455,Z4374,Z455,Z455⟩,⟨(R u29 Z1255 29),Z5432,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z7451 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z3335⟩,⟨⟨(R Z588 u16 16),Z4762,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1423 60),Z6058,(R u60 Z1423 60),(R u60 Z1423 60)⟩,Z2286,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3724,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4803,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1462 u124 124),Z6146,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u109 Z2412 109)⟩,⟨⟨Z162,Z4051,Z162,Z162⟩,⟨Z985,Z4996,Z985,Z985⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6578,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2605 113)⟩,⟨⟨Z328,Z4231,Z328,Z328⟩,⟨(R Z1144 u88 88),Z5222,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1862,Z7209,Z1862,Z1862⟩,(R u60 Z3009 60)⟩,⟨⟨(R u106 Z504 106),Z4471,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1344,Z5527,Z1344,Z1344⟩,⟨Z2197,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2197,Z2197⟩,Z3425⟩⟩,⟨⟨⟨Z35,Z3829,Z35,Z35⟩,⟨(R Z773 u80 80),Z4843,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1493 93),Z6262,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2484 u80 80) u110 110)⟩,⟨⟨Z184,Z4078,Z184,Z184⟩,⟨Z1003,Z5068,Z1003,Z1003⟩,⟨Z1765,(R (R Z6733 u16 16) u80 80),Z1765,Z1765⟩,(R Z2677 u120 120)⟩,⟨⟨Z347,Z4272,Z347,Z347⟩,⟨Z1192,Z5271,Z1192,Z1192⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z7400 u16 16) u80 80),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u60 Z3072 60)⟩,⟨⟨Z542,Z4534,Z542,Z542⟩,⟨Z1370,Z5653,Z1370,Z1370⟩,⟨Z2230,Z7533,Z2230,Z2230⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z905,Z4915,Z905,Z905⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6350,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u113 Z2518 113)⟩,⟨⟨(R Z244 u101 101),Z4132,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1035,Z5103,Z1035,Z1035⟩,⟨Z1823,Z6863,Z1823,Z1823⟩,(R u63 (R u56 Z2789 56) 63)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4325,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5358,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u56 Z2050 56),(R (R Z7419 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u126 Z3306 126)⟩,⟨⟨Z563,Z4740,Z563,Z563⟩,⟨Z1409,Z5994,Z1409,Z1409⟩,⟨Z2260,(R Z7747 u64 64),Z2260,Z2260⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3994,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z954,Z4955,Z954,Z954⟩,⟨(R u93 Z1581 93),Z6438,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2555 113)⟩,⟨⟨(R u102 Z286 102),Z4194,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u93 Z1083 93),Z5143,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1840,(R (R Z7080 u16 16) u80 80),Z1840,Z1840⟩,(R u113 Z2933 113)⟩,⟨⟨Z470,Z4384,Z470,Z470⟩,⟨(R u93 Z1292 93),Z5443,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),(R (R Z7455 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3351⟩,⟨⟨Z600,Z4770,Z600,Z600⟩,⟨Z1427,Z6074,Z1427,Z1427⟩,(R u45 Z2305 45),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z695 u16 16),Z4814,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1469 29),Z6162,(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2435⟩,⟨⟨Z166,Z4056,Z166,Z166⟩,⟨(R u24 Z990 24),Z5007,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6602,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2615 113)⟩,⟨⟨Z332,Z4236,Z332,Z332⟩,⟨(R u24 Z1149 24),Z5230,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1866,(R (R Z7293 u16 16) u80 80),Z1866,Z1866⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z513,Z4490,Z513,Z513⟩,⟨Z1349,Z5545,Z1349,Z1349⟩,⟨Z2210,Z7494,Z2210,Z2210⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4854,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2505 49)⟩,⟨⟨Z188,Z4083,Z188,Z188⟩,⟨(R u24 Z1007 24),Z5077,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u103 Z1796 103),(R (R Z6780 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2708 113)⟩,⟨⟨Z357,Z4292,Z357,Z357⟩,⟨(R Z1197 u88 88),Z5314,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2011 103),(R (R Z7404 u16 16) u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z546,Z4568,Z546,Z546⟩,⟨Z1383,Z5667,Z1383,Z1383⟩,⟨Z2238,Z7548,Z2238,Z2238⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3976,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z920,Z4924,Z920,Z920⟩,⟨Z1553,Z6382,Z1553,Z1553⟩,(R u49 Z2525 49)⟩,⟨⟨Z261,Z4143,Z261,Z261⟩,⟨(R Z1040 u88 88),Z5110,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1827,(R (R Z6938 u16 16) u80 80),Z1827,Z1827⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4348,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u24 Z1215 24),Z5403,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u103 Z2061 103),(R (R Z7438 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3319⟩,⟨⟨Z569,Z4751,Z569,Z569⟩,⟨Z1413,Z6018,Z1413,Z1413⟩,⟨(R u106 Z2270 106),(R Z7802 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4002,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z962,Z4966,Z962,Z962⟩,⟨(R u93 Z1593 93),Z6525,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2575⟩,⟨⟨(R u102 Z291 102),Z4202,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1098 24),Z5194,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1848,Z7085,Z1848,Z1848⟩,(R u60 Z2961 60)⟩,⟨⟨Z486,Z4402,Z486,Z486⟩,⟨Z1307,Z5458,Z1307,Z1307⟩,⟨(R u106 Z2170 106),(R (R Z7461 u16 16) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3372⟩,⟨⟨Z611,Z4774,Z611,Z611⟩,⟨(R u60 Z1432 60),Z6090,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 Z2324 109),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z721 u80 80) u110 110),Z4821,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6202,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R (R Z2459 u16 16) u64 64)⟩,⟨⟨Z174,Z4066,Z174,Z174⟩,⟨(R u24 Z995 24),Z5057,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6638,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨(R u103 Z336 103),Z4258,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 Z1158 24),Z5241,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u102 Z1962 102),Z7309,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u60 Z3054 60)⟩,⟨⟨Z522,Z4495,Z522,Z522⟩,⟨Z1355,Z5588,Z1355,Z1355⟩,⟨Z2215,Z7513,Z2215,Z2215⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4904,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1506 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2509 113)⟩,⟨⟨Z192,Z4103,Z192,Z192⟩,⟨Z1018,Z5088,Z1018,Z1018⟩,⟨(R u103 Z1809 103),(R (R Z6785 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2734⟩,⟨⟨(R u24 Z365 24),Z4314,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1202 24),Z5328,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u103 (R Z2025 u101 101) 103),(R (R Z7408 u16 16) u80 80),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩,⟨⟨Z551,Z4676,Z551,Z551⟩,⟨Z1391,Z5738,Z1391,Z1391⟩,⟨Z2242,Z7586,Z2242,Z2242⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3982,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z930,Z4931,Z930,Z930⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6398 u64 64),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u49 Z2530 49)⟩,⟨⟨Z275,Z4152,Z275,Z275⟩,⟨(R u29 Z1050 29),Z5121,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1831,Z6952,Z1831,Z1831⟩,(R u56 (R u24 Z2850 24) 56)⟩,⟨⟨(R u65 Z440 65),Z4352,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5421,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u102 Z2071 102),(R (R Z7444 u16 16) u80 80),(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3325⟩,⟨⟨Z579,Z4755,Z579,Z579⟩,⟨(R u60 Z1417 60),Z6038,(R u60 Z1417 60),(R u60 Z1417 60)⟩,Z2277,Z3613⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z970,Z4973,Z970,Z970⟩,⟨Z1639,Z6542,Z1639,Z1639⟩,(R u49 Z2587 49)⟩,⟨⟨Z300,Z4207,Z300,Z300⟩,⟨Z1114,Z5203,Z1114,Z1114⟩,⟨Z1852,Z7092,Z1852,Z1852⟩,(R u106 Z2982 106)⟩,⟨⟨(R u106 Z495 106),Z4428,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1321,Z5494,Z1321,Z1321⟩,⟨(R u106 Z2178 106),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3382⟩,⟨⟨Z615,Z4785,Z615,Z615⟩,⟨Z1442,Z6106,Z1442,Z1442⟩,(R u45 Z2383 45),Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28975 ok28975)
