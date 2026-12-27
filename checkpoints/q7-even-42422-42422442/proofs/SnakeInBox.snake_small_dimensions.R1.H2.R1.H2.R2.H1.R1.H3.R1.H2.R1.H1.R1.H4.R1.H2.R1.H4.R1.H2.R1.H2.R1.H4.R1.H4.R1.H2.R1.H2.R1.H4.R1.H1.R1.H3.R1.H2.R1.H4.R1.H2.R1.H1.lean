import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s35754 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 9076842994153359736840) (lf 57349)) (node (lf 1062952877763674252) (lf 963869282075697204) (lf 134155988795496) (lf 1062952877763674252)) (node (lf 8560262142083443769480) (lf 1080981565829988382) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449944167) (lf 138004279394331) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 3391835) (lf 7969876223440722624526) (lf 11476787339)) (node (lf 9002839869819446395028) (lf 1008916274136809539) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62128917192781) (lf 9372026947921477763116) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873069) (lf 882786895388696596) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5838921751) (lf 810737553593761820) (lf 7969822184643240591382) (lf 5838921751)) (node (lf 1548349) (lf 1144052856904466556) (lf 1548349) (lf 1548349)) (node (lf 9076798001593970114710) (lf 7896107282434980642868) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896691) (lf 972885277557686299) (lf 16577896691) (lf 16577896691))) (node (node (lf 10773348927598900822020) (lf 783720896249823267) (lf 127555697705016) (lf 10773348927598900822020)) (node (lf 918844288368394372) (lf 864785690750451742) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1843423) (lf 9298077853035035983936) (lf 1843423) (lf 1843423)) (node (lf 1007723) (lf 7231754255613330292744) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1597587) (lf 3506487) (lf 8559955859918876213260) (lf 1597587)) (node (lf 131403384938639) (lf 918834390481076278) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162573) (lf 8855220876281263800364) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911015) (lf 972862740790706184) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828892453707914) (lf 3342691) (lf 7305586274501646270484) (lf 918828892453707914)) (node (lf 135801968418967) (lf 1008918479804039244) (lf 135801968418967) (lf 135801968418967)) (node (lf 132506252353741) (lf 8855256906177794457646) (lf 132506252353741) (lf 132506252353741)) (node (lf 8855504637150434525356) (lf 1130512368188047382) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5972860937) (lf 107212853379100) (lf 8560226081394077073430) (lf 5972860937)) (node (lf 12685058221) (lf 7895981168451274506268) (lf 12685058221) (lf 12685058221)) (node (lf 123159866687688) (lf 9298122882434240004148) (lf 123159866687688) (lf 123159866687688)) (node (lf 16980549875) (lf 1130533262130511942) (lf 16980549875) (lf 16980549875))) (node (node (lf 10847144912192639614982) (lf 1008900885470511148) (lf 8560262135479863541828) (lf 10847144912192639614982)) (node (lf 8486466154191170060422) (lf 1008901980485435422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101305049) (lf 9371864833728054919240) (lf 15101305049) (lf 15101305049)) (node (lf 9335178535360133824700) (lf 7305577260705321746440) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 9076680866765797359628) (lf 11074117765)) (node (lf 925741) (lf 1144014369366499382) (lf 925741) (lf 925741)) (node (lf 130306960629957) (lf 9371765739143089799212) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145189) (lf 1130512367516958732) (lf 16175145189) (lf 16175145189))) (node (node (lf 106505) (lf 3482023) (lf 8560172037099036901396) (lf 106505)) (node (lf 12416639157) (lf 131948912214083) (lf 12416639157) (lf 12416639157)) (node (lf 102762974726248130400632900) (lf 9371846805035894243374) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203907735727) (lf 1130511269615927332) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10478020865789331144716) (lf 107214061027358) (lf 114360215797796) (lf 10478020865789331144716)) (node (lf 8523341855) (lf 7896017197248293535772) (lf 8523341855) (lf 8523341855)) (node (lf 2056415) (lf 8855337975369133785142) (lf 2056415) (lf 2056415)) (node (lf 17114783975) (lf 13959299099) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416491657) (lf 900827139535339566) (lf 8560262136579375169606) (lf 12416491657)) (node (lf 48933166948361) (lf 918834384642424862) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925351) (lf 1144026463994544204) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 91268592222216) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3539277) (lf 9076464695083194810382) (lf 11208302727)) (node (lf 64324987297813) (lf 1080969474624847936) (lf 64324987297813) (lf 64324987297813)) (node (lf 14966988943) (lf 7896125292435443646508) (lf 14966988943) (lf 14966988943)) (node (lf 9224444023324234301610) (lf 1130517865209397262) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5704491029) (lf 3506557) (lf 9076843000750429503508) (lf 5704491029)) (node (lf 417835) (lf 1144031966183538774) (lf 417835) (lf 417835)) (node (lf 122610110881991) (lf 9298167915131978907694) (lf 122610110881991) (lf 122610110881991)) (node (lf 7584194665) (lf 1130511270958104632) (lf 7584194665) (lf 7584194665))) (node (node (lf 1573020) (lf 5637693470) (lf 7305793459875714990136) (lf 1573020)) (node (lf 614467) (lf 9371846795140289593372) (lf 614467) (lf 614467)) (node (lf 6241755165) (lf 8855446061760190873654) (lf 6241755165) (lf 6241755165)) (node (lf 16577798361) (lf 15570526312) (lf 16577798361) (lf 16577798361))) (node (node (lf 15772016811) (lf 1135002771931029550) (lf 9076843033735778336848) (lf 15772016811)) (node (lf 119310502125705) (lf 1008916274136809502) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315693637) (lf 1135030259721961556) (lf 7315693637) (lf 7315693637)) (node (lf 3522841) (lf 7969885227341442498568) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 134149546344456) (lf 1138821)) (node (lf 3154468903) (lf 1080962877555081268) (lf 135255768875116) (lf 3154468903)) (node (lf 5167996939) (lf 1135030259721961502) (lf 5167996939) (lf 5167996939)) (node (lf 7986864231) (lf 1130485978969063432) (lf 7986864231) (lf 7986864231))) (node (node (lf 5167620109) (lf 3539291) (lf 8560181040999756775438) (lf 5167620109)) (node (lf 65424767508531) (lf 1080973874818842696) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510223433) (lf 7379508373079091216430) (lf 6510223433) (lf 6510223433)) (node (lf 139104396091621) (lf 1130517865612050452) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 100065692762246) (lf 819740898585133084) (lf 7305793441184017317910) (lf 100065692762246)) (node (lf 8389140541) (lf 900805692213149724) (lf 8389140541) (lf 8389140541)) (node (lf 5973401685) (lf 9371846808334429126708) (lf 5973401685) (lf 5973401685)) (node (lf 16577880243) (lf 1130533261996294212) (lf 16577880243) (lf 16577880243))) (node (node (lf 12148056197) (lf 878301994438541356) (lf 7674737355146901635140) (lf 12148056197)) (node (lf 1630279) (lf 963864884028997662) (lf 1630279) (lf 1630279)) (node (lf 2089183) (lf 1144019866924777536) (lf 2089183) (lf 2089183)) (node (lf 2056427) (lf 5460875831733246869512) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 7305586270103599759372) (lf 4630585349)) (node (lf 1071952929991475342) (lf 963870381587324982) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827885064449117683724) (lf 7379508371979579588652) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9076870068535266164902) (lf 1130537656016338952) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080497675) (lf 3260777) (lf 82473304375316) (lf 2080497675)) (node (lf 9076653869361651925158) (lf 1135019264605519939) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839167571) (lf 7527136368864564609070) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 972859991139221526) (lf 1957999) (lf 1957999))) (node (node (lf 1261056275651919880) (lf 1080953531236483100) (lf 114359276273686) (lf 1261056275651919880)) (node (lf 16980091053) (lf 9371720694350722990108) (lf 16980091053) (lf 16980091053)) (node (lf 778323) (lf 9371954894725486215220) (lf 778323) (lf 778323)) (node (lf 16980549813) (lf 13288824902) (lf 16980549813) (lf 16980549813))) (node (node (lf 12282290311) (lf 1080971124496269356) (lf 9076843027138708570180) (lf 12282290311)) (node (lf 57729259987013) (lf 819754091852234782) (lf 57729259987013) (lf 57729259987013)) (node (lf 843877) (lf 1144024264971288648) (lf 843877) (lf 843877)) (node (lf 14093884496544902398014) (lf 9076464691784659927048) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 8707800028486463782924) (lf 13221798021)) (node (lf 7717969971) (lf 900827140743299136) (lf 7717969971) (lf 7717969971)) (node (lf 8117504253868195217548) (lf 7896071249239915102252) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175145161) (lf 1130522263121756172) (lf 16175145161) (lf 16175145161))) (node (node (lf 1225023080049508360) (lf 3211639) (lf 7674737328758622568468) (lf 1225023080049508360)) (node (lf 12953526453) (lf 139648916504660) (lf 12953526453) (lf 12953526453)) (node (lf 102762974726246480931749908) (lf 8855355985369596788782) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16040943791) (lf 16845668388) (lf 16040943791) (lf 16040943791))) (node (node (lf 85837127663780156267462668) (lf 100060054863902) (lf 127554355527716) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 7527091322972686172188) (lf 12819292335) (lf 12819292335)) (node (lf 1728667) (lf 7896125297933001785398) (lf 1728667) (lf 1728667)) (node (lf 16577781943) (lf 1130531064315183192) (lf 16577781943) (lf 16577781943))) (node (node (lf 101166211170440) (lf 95668451049518) (lf 127556637229126) (lf 101166211170440)) (node (lf 57729796874249) (lf 1135007169977434142) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 9371909871923351961676) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 7969822176946659196936) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3375445) (lf 7674521152677973508110) (lf 13355835527)) (node (lf 93091568007182266614972436) (lf 1135012667535679552) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14966907023) (lf 1008900880974118956) (lf 14966907023) (lf 14966907023)) (node (lf 68726792478765) (lf 1071941932995690510) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 99516339626117) (lf 3408255) (lf 134150351650836) (lf 99516339626117)) (node (lf 1548459) (lf 1135030259721961539) (lf 1548459) (lf 1548459)) (node (lf 135804250415255) (lf 9372080992216517935150) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192107217) (lf 1130531062167699512) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15033958556) (lf 117660831105054) (lf 107764488110136) (lf 15033958556)) (node (lf 1663171) (lf 9371864809538799108124) (lf 1663171) (lf 1663171)) (node (lf 15101304989) (lf 9372026953419035902006) (lf 15101304989) (lf 15101304989)) (node (lf 16443580601) (lf 16846258284) (lf 16443580601) (lf 16443580601))) (node (node (lf 7315234853) (lf 1144021519413788718) (lf 130855843250256) (lf 7315234853)) (node (lf 114912455598217) (lf 112155823800350) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 1144052852273938516) (lf 6778560549) (lf 6778560549)) (node (lf 3473693) (lf 108860778528776) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 78074720927756) (lf 1138823)) (node (lf 3154436111) (lf 1135014320561684532) (lf 3154436111) (lf 3154436111)) (node (lf 13758980235) (lf 1144052852273938462) (lf 13758980235) (lf 13758980235)) (node (lf 7986798631) (lf 882790748243132424) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093899) (lf 3440993) (lf 8560262105793049591822) (lf 112710479093899)) (node (lf 65424633258007) (lf 1144024269602144328) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027432137) (lf 8855247898978539700270) (lf 14027432137) (lf 14027432137)) (node (lf 139104396091565) (lf 1130531059751780372) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117659959222406) (lf 878307490923020316) (lf 9076680872263355498518) (lf 117659959222406)) (node (lf 4094009373) (lf 1080949679992324124) (lf 4094009373) (lf 4094009373)) (node (lf 53332287332425) (lf 8855355988668131672116) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329415253) (lf 13154607172) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 125906229502117) (lf 900827139401121836) (lf 9076689904751377694788) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 1144008871808172062) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 12986944728738600517712) (lf 8855446067257749012544) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675216444) (lf 7674485120582419595272) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 90169349013516) (lf 2483200005)) (node (lf 4362461229) (lf 1080963973643681827) (lf 4362461229) (lf 4362461229)) (node (lf 114912724082885) (lf 8855247897879028072492) (lf 114912724082885) (lf 114912724082885)) (node (lf 13282160193960349040712) (lf 16845438984) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11745222791) (lf 3195245) (lf 8560036929110215540756) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 1144026468625399884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1089988771729391762) (lf 8855301942174068244526) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13503521126143666995246) (lf 1130533258909286422) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 237595) (lf 1135014318951071772) (lf 127553416003606) (lf 237595)) (node (lf 4362592303) (lf 7895990175650529263644) (lf 4362592303) (lf 4362592303)) (node (lf 104576584825608356753915930) (lf 7379562420672666271798) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023543) (lf 1130522267685158992) (lf 2023543) (lf 2023543))) (node (node (lf 127005875364007) (lf 1144021519279570988) (lf 130855037943876) (lf 127005875364007)) (node (lf 44535120453641) (lf 98961684070430) (lf 44535120453641) (lf 44535120453641)) (node (lf 876611) (lf 9298167929425630068808) (lf 876611) (lf 876611)) (node (lf 1148555360443678910) (lf 7305586267904576503816) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1543626759) (lf 3408201) (lf 118756651761676) (lf 1543626759)) (node (lf 12282388627) (lf 105564055699520) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 9371810775139363586092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976939) (lf 1130537656284774412) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013707411) (lf 3449251) (lf 108861583835156) (lf 12013707411)) (node (lf 516157) (lf 1008923977362178134) (lf 516157) (lf 516157)) (node (lf 48934106488855) (lf 1080959575597416494) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114718383) (lf 1130517866820010022) (lf 17114718383) (lf 17114718383))) (node (node (lf 121506572181645) (lf 107215269134366) (lf 108862791794726) (lf 121506572181645)) (node (lf 1581121) (lf 7527136358968959959068) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 9371864823832450269238) (lf 6510321749) (lf 6510321749)) (node (lf 135805995245751) (lf 14496784472) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 127555698213000) (lf 963877534318641198) (lf 134153707094086) (lf 127555698213000)) (node (lf 99135754527527676485861384) (lf 105558753935390) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990819) (lf 9298239989218691383372) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 7674728314962298044424) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1122313) (lf 3539285) (lf 9076473702282449567758) (lf 1122313)) (node (lf 101716973625493) (lf 918844280247222339) (lf 101716973625493) (lf 101716973625493)) (node (lf 999913480043151502) (lf 8265105209906579554348) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 68727060930605) (lf 10403037198) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 98966046916740) (lf 112163272884259) (lf 6789149499130388987926) (lf 98966046916740)) (node (lf 1564843) (lf 1144037463741677664) (lf 1564843) (lf 1564843)) (node (lf 135804653068487) (lf 8855256909476329340980) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507124990184) (lf 1130538758749208632) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 417827) (lf 131948912074782) (lf 9076689898154307928120) (lf 417827)) (node (lf 42336097181701) (lf 8855401011470265925660) (lf 42336097181701) (lf 42336097181701)) (node (lf 1826911) (lf 7896107289032050409536) (lf 1826911) (lf 1826911)) (node (lf 135256306679992) (lf 1130538762775740532) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 130303739125925) (lf 878307492533633076) (lf 127557845188696) (lf 130303739125925)) (node (lf 128107668971721) (lf 1135019264605519902) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241445) (lf 9298239994716249522262) (lf 15638241445) (lf 15638241445)) (node (lf 3408159) (lf 8781587002582412951560) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204363) (lf 3424565) (lf 7231790286609372577804) (lf 1204363)) (node (lf 61026049777679) (lf 864791194952532022) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710789) (lf 7379481350381815316524) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257863) (lf 1130512367248523272) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552966797) (lf 3539297) (lf 129751902421006) (lf 112711552966797)) (node (lf 93696104730988573316399126) (lf 963882476215304259) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16174948553) (lf 7527091332868290822190) (lf 16174948553) (lf 16174948553)) (node (lf 130307497500845) (lf 1130494776001740822) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3825393673) (lf 918820090991370268) (lf 8560181045397803286550) (lf 3825393673)) (node (lf 12953559221) (lf 6715389547731715719196) (lf 12953559221) (lf 12953559221)) (node (lf 123709622509769) (lf 1080962874132299828) (lf 123709622509769) (lf 123709622509769)) (node (lf 64328208916533) (lf 972886377069330459) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 30239724199943) (lf 94563637682220) (lf 8707800059272789360708) (lf 30239724199943)) (node (lf 127008023060679) (lf 900815587817930782) (lf 127008023060679) (lf 127008023060679)) (node (lf 1585320401323098192) (lf 7896125307828606435400) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1139548161054703836) (lf 6051198663690790535176) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 101164465455116) (lf 10000343173)) (node (lf 7583834159) (lf 1135007172595253302) (lf 7583834159) (lf 7583834159)) (node (lf 130305886871693) (lf 7527091331768779194412) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175145191) (lf 1130504670935449612) (lf 16175145191) (lf 16175145191))) (node (node (lf 5435940877) (lf 3244399) (lf 7969822183543728963604) (lf 5435940877)) (node (lf 4362543159) (lf 123156241842260) (lf 4362543159) (lf 4362543159)) (node (lf 48933972254741) (lf 7896107279136445759534) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735783) (lf 10066550806) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1286299) (lf 94562496643102) (lf 8560172045895129923620) (lf 1286299)) (node (lf 4228309023) (lf 9371729701549977747484) (lf 4228309023) (lf 4228309023)) (node (lf 2056413) (lf 7527172402059630149686) (lf 2056413) (lf 2056413)) (node (lf 13798700558169410289718) (lf 1130534362313244752) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 15637733541) (lf 819750800632234030) (lf 8707800060372300988486) (lf 15637733541)) (node (lf 48933703852101) (lf 1135006070465789982) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925349) (lf 9372081006510169096264) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 9076473698983914684424) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764917767) (lf 3375437) (lf 134149814779916) (lf 4764917767)) (node (lf 31339638464533) (lf 963875879145463872) (lf 31339638464533) (lf 31339638464533)) (node (lf 14966988999) (lf 8855337969871575646252) (lf 14966988999) (lf 14966988999)) (node (lf 15906726091) (lf 1130494775464869902) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161436819) (lf 3391869) (lf 114359142055956) (lf 14161436819)) (node (lf 1007677) (lf 1135024762163740739) (lf 1007677) (lf 1007677)) (node (lf 103367511432038939215151126) (lf 8855401021365870575662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584211053) (lf 1130534359494672422) (lf 7584211053) (lf 7584211053))) (node (node (lf 10551960982613777399830) (lf 112161125400606) (lf 9076770953051996094502) (lf 10551960982613777399830)) (node (lf 106115624304824) (lf 7896107269240841109532) (lf 106115624304824) (lf 106115624304824)) (node (lf 6241820749) (lf 8265105215404137693238) (lf 6241820749) (lf 6241820749)) (node (lf 9372058511608756486326) (lf 1130534363923857512) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 11745468587) (lf 1080959579020197934) (lf 8781623070961850581072) (lf 11745468587)) (node (lf 110514274869385) (lf 1135012667535654942) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852597349) (lf 1080981565829988436) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 9002893888271801679880) (lf 3375385) (lf 3375385)))) (node (node (node (lf 109960357789828) (lf 3473751) (lf 7231952417295469838350) (lf 109960357789828)) (node (lf 134702322458773) (lf 109964249694280) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978770662473870) (lf 8855446056262632734764) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 110016824881924623630630956) (lf 1130493676355878932) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 2080563219) (lf 878296495806578716) (lf 91269531746326) (lf 2080563219)) (node (lf 2056371) (lf 1144046255204073539) (lf 2056371) (lf 2056371)) (node (lf 8191327264458147414166) (lf 7896071253637961613364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132506990739664) (lf 891820488761327684) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1466531) (lf 138551552344094) (lf 9076734934150581715000) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 9298239962830412316700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8523604055) (lf 9371846814931498893376) (lf 8523604055) (lf 8523604055)) (node (lf 134155989614776) (lf 5239505895649074839560) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 130304812884109) (lf 918841538447507508) (lf 134154915053656) (lf 130304812884109)) (node (lf 8560262142083443769540) (lf 131948912214046) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547845) (lf 9372026976508780085344) (lf 16443547845) (lf 16443547845)) (node (lf 3522847) (lf 8560262102494514708488) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 548871) (lf 3309861) (lf 127552476479496) (lf 548871)) (node (lf 8707709974640019669132) (lf 1008905283517022260) (lf 135255500439656) (lf 8707709974640019669132)) (node (lf 8560262142083443753096) (lf 1135024762163740702) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986815079) (lf 698134917183275016) (lf 7986815079) (lf 7986815079))) (node (node (lf 7453250302387237781643) (lf 3440987) (lf 8560172033800502018062) (lf 7453250302387237781643)) (node (lf 9002857885867424645268) (lf 1008916280780783688) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510223437) (lf 9372080991117006307372) (lf 6510223437) (lf 6510223437)) (node (lf 139104127639757) (lf 1130511268542185492) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 47832447049751) (lf 810733699330375708) (lf 8560117995003019984918) (lf 47832447049751)) (node (lf 4362575925) (lf 774704900767727644) (lf 4362575925) (lf 4362575925)) (node (lf 1777753) (lf 8265042163909842763828) (lf 1777753) (lf 1777753)) (node (lf 16443662547) (lf 1130522266879852612) (lf 16443662547) (lf 16443662547))) (node (node (lf 12148121765) (lf 878297596391964716) (lf 129754720993336) (lf 12148121765)) (node (lf 8412634141899923931268) (lf 900814488306286622) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114603743) (lf 9371864829330008408128) (lf 17114603743) (lf 17114603743)) (node (lf 2072827) (lf 7674476113383164837896) (lf 2072827) (lf 2072827)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 9076464693983683182604) (lf 7158066364012550996100)) (node (lf 131404458745999) (lf 100066497560630) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928551661581) (lf 9297942734051098345516) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781959) (lf 1130522262853320712) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046286980775231620) (lf 3178857) (lf 7674521155976508391444) (lf 7527046286980775231620)) (node (lf 105015642742935) (lf 1080976068271767619) (lf 105015642742935) (lf 105015642742935)) (node (lf 132506252353737) (lf 9297978763947629002798) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007368015970476) (lf 936833944711200790) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5973155861) (lf 963856087936163868) (lf 8781587010278994346006) (lf 5973155861)) (node (lf 12685058205) (lf 8264916049926136627228) (lf 12685058205) (lf 12685058205)) (node (lf 778333) (lf 9371909858729212428340) (lf 778333) (lf 778333)) (node (lf 16443662517) (lf 1130534361642156102) (lf 16443662517) (lf 16443662517))) (node (node (lf 12282355879) (lf 1008900880973979692) (lf 8707836088069808390212) (lf 12282355879)) (node (lf 1646665) (lf 1080959575597105182) (lf 1646665) (lf 1646665)) (node (lf 15101305041) (lf 963880277192114248) (lf 15101305041) (lf 15101305041)) (node (lf 2089087) (lf 7674512142180183867400) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 107761535320076) (lf 13221601413)) (node (lf 925761) (lf 1144021519950659638) (lf 925761) (lf 925761)) (node (lf 121509793800333) (lf 7379562415175108132908) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145189) (lf 936833944040112140) (lf 16175145189) (lf 16175145189))) (node (node (lf 5435924489) (lf 3195253) (lf 9002893894868871446548) (lf 5435924489)) (node (lf 12953526455) (lf 131954482479188) (lf 12953526455) (lf 12953526455)) (node (lf 102762089264516544363790356) (lf 918829987132964910) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194287) (lf 1130512369127571492) (lf 16175194287) (lf 16175194287))) (node (node (lf 10478164980977407000588) (lf 98966985670686) (lf 8560262117887677497380) (lf 10478164980977407000588)) (node (lf 12953575607) (lf 8855247889082935050268) (lf 12953575607) (lf 12953575607)) (node (lf 1826971) (lf 9298059833138968330294) (lf 1826971) (lf 1826971)) (node (lf 17114783959) (lf 13959913552) (lf 17114783959) (lf 17114783959))) (node (node (lf 15637880997) (lf 918829992434565166) (lf 9076770970644182138950) (lf 15637880997)) (node (lf 57729259970569) (lf 100061195714590) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990887) (lf 8265105227498765598796) (lf 1990887) (lf 1990887)) (node (lf 3416479) (lf 7231952413996934955016) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355786375) (lf 3178833) (lf 6124994650483552600078) (lf 13355786375)) (node (lf 93089501971846011145191444) (lf 1080969471201927232) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040730767) (lf 8265060173910305767468) (lf 16040730767) (lf 16040730767)) (node (lf 1941613) (lf 1130522263255973902) (lf 1941613) (lf 1941613))) (node (node (lf 5704687637) (lf 3539325) (lf 127553281785876) (lf 5704687637)) (node (lf 94905178124558540946620442) (lf 1080987066810892384) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 122610110881943) (lf 9371954891426951331886) (lf 122610110881943) (lf 122610110881943)) (node (lf 7584194641) (lf 1130512370469748792) (lf 7584194641) (lf 7584194641))) (node (node (lf 1835164) (lf 13086916638) (lf 7674728341350577111096) (lf 1835164)) (node (lf 680003) (lf 918820091528314908) (lf 680003) (lf 680003)) (node (lf 8389369885) (lf 9298167919530025418806) (lf 8389369885) (lf 8389369885)) (node (lf 16577798329) (lf 16846225512) (lf 16577798329) (lf 16577798329))) (node (node (lf 8633859947400709554314) (lf 1135014320159031342) (lf 127557308317776) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 1080973869248479262) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693605) (lf 1144037459110920276) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 8560181037701221892104) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 135249057988616) (lf 1204357)) (node (lf 3154468879) (lf 1080971125033140276) (lf 3154468879) (lf 3154468879)) (node (lf 12175328511995280900106) (lf 1144037459110920222) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449927751) (lf 1130493675550572552) (lf 7449927751) (lf 7449927751))) (node (node (lf 5167751181) (lf 3318163) (lf 108861181181966) (lf 5167751181)) (node (lf 31339772698647) (lf 1135017065582231619) (lf 31339772698647) (lf 31339772698647)) (node (lf 7583965257) (lf 810743596075876398) (lf 7583965257) (lf 7583965257)) (node (lf 132507057823949) (lf 972862741596012564) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117657878806662) (lf 878301993364799516) (lf 7674728322658879438870) (lf 117657878806662)) (node (lf 4094074925) (lf 918820090991067164) (lf 4094074925) (lf 4094074925)) (node (lf 53332287348809) (lf 918833285667848244) (lf 53332287348809) (lf 53332287348809)) (node (lf 16309182643) (lf 1130534361507938372) (lf 16309182643) (lf 16309182643))) (node (node (lf 15369412773) (lf 864785697394393132) (lf 7969885260326791331908) (lf 15369412773)) (node (lf 12027736550504451858498) (lf 1008900880973791262) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1843297) (lf 8855401031261475225664) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 5534662808028219293704) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409392645) (lf 3277117) (lf 7674521151578461880332) (lf 1409392645)) (node (lf 1071961176664260750) (lf 1008906383028650038) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827939109294114947084) (lf 7527082324569524437036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 1107970729612066824) (lf 1908841) (lf 1908841))) (node (node (lf 2080497671) (lf 3309929) (lf 7231862348601457147924) (lf 2080497671)) (node (lf 9076653869361651925142) (lf 1135019269370642508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16309215443) (lf 864786791604420654) (lf 16309215443) (lf 16309215443)) (node (lf 69826572574827) (lf 1130522263792844822) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1261056277933637652) (lf 1080949679992627228) (lf 9002983967960930648086) (lf 1261056277933637652)) (node (lf 16980091037) (lf 6641611578635998052380) (lf 16980091037) (lf 16980091037)) (node (lf 778315) (lf 9298239976024551850036) (lf 778315) (lf 778315)) (node (lf 16443547829) (lf 13288562758) (lf 16443547829) (lf 16443547829))) (node (node (lf 15503646887) (lf 1135001672419401772) (lf 127556503011396) (lf 15503646887)) (node (lf 40136939708425) (lf 864790088797028382) (lf 40136939708425) (lf 40136939708425)) (node (lf 942183) (lf 8855401035659521736776) (lf 942183) (lf 942183)) (node (lf 14093884496544365527102) (lf 81372987424776) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1105927) (lf 3293511) (lf 114358605185036) (lf 1105927)) (node (lf 12282405043) (lf 918839888039215168) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 8265006130714777223212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974505) (lf 1044920335097200652) (lf 1974505) (lf 1974505))) (node (node (lf 1543675923) (lf 3228023) (lf 8560181044298291658772) (lf 1543675923)) (node (lf 12953526453) (lf 139646433132611) (lf 12953526453) (lf 12953526453)) (node (lf 102762974726248130400518164) (lf 9371864819434403758126) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114718439) (lf 1130504672680280102) (lf 17114718439) (lf 17114718439))) (node (node (lf 10537312397) (lf 107214597963806) (lf 7231952430489609371686) (lf 10537312397)) (node (lf 17114325175) (lf 8264961085922410414108) (lf 17114325175) (lf 17114325175)) (node (lf 2056395) (lf 8265060179407863906358) (lf 2056395) (lf 2056395)) (node (lf 16577650871) (lf 1130533263338471512) (lf 16577650871) (lf 16577650871))) (node (node (lf 127555698213028) (lf 107214061338670) (lf 129755660517446) (lf 127555698213028)) (node (lf 57730333745161) (lf 1144014369366392862) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925315) (lf 8855446073854818779212) (lf 1925315) (lf 1925315)) (node (lf 3383707) (lf 8560117987306438590472) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208417415) (lf 3391829) (lf 7969669057857863204878) (lf 11208417415)) (node (lf 93091568025196665124454420) (lf 1135014321366990912) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16040648847) (lf 1080958476085788716) (lf 16040648847) (lf 16040648847)) (node (lf 59930564993069) (lf 1130534357884059662) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 810733704834072708) (lf 3441023) (lf 6789140491931134230550) (lf 810733704834072708)) (node (lf 1548443) (lf 1135030264486920288) (lf 1548443) (lf 1548443)) (node (lf 135804116164807) (lf 7379517383576880857140) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507192074449) (lf 1130533261190987832) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 303139) (lf 123156241842206) (lf 7674737348549831868472) (lf 303139)) (node (lf 1728707) (lf 963856087936303132) (lf 1728707) (lf 1728707)) (node (lf 16980353229) (lf 9372080996614564446262) (lf 16980353229) (lf 16980353229)) (node (lf 16443449529) (lf 1130537662861443182) (lf 16443449529) (lf 16443449529))) (node (node (lf 59926403915789) (lf 819754099167117364) (lf 134154378182736) (lf 59926403915789)) (node (lf 128107668906181) (lf 963882476215304222) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709733) (lf 8855446079352376918102) (lf 15906709733) (lf 15906709733)) (node (lf 3490077) (lf 7969930263337716285448) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 6051198665889813790732) (lf 1204359)) (node (lf 7449468967) (lf 1144013272338382900) (lf 7449468967) (lf 7449468967)) (node (lf 1925323) (lf 6641611587432091074604) (lf 1925323) (lf 1925323)) (node (lf 6912794663) (lf 1130511267736879112) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049477) (lf 3473761) (lf 9076770939857856561166) (lf 95118293049477)) (node (lf 65424633159703) (lf 112161125466188) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206733) (lf 9297969756748374245422) (lf 15101206733) (lf 15101206733)) (node (lf 132507057627309) (lf 10403086356) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1543675913) (lf 900809546141335580) (lf 107762206408726) (lf 1543675913)) (node (lf 8389107757) (lf 1144000075715035164) (lf 8389107757) (lf 8389107757)) (node (lf 6510288981) (lf 9298077846437966217268) (lf 6510288981) (lf 6510288981)) (node (lf 64329148440629) (lf 13154345028) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 125906229436549) (lf 918828892922937388) (lf 108864805060676) (lf 125906229436549)) (node (lf 14430052551) (lf 810743593928343582) (lf 14430052551) (lf 14430052551)) (node (lf 1585320401457348696) (lf 9298239982621621616704) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050138345532) (lf 7969633025762309292040) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 91268860657676) (lf 4630683653)) (node (lf 385069) (lf 1080963977066709046) (lf 385069) (lf 385069)) (node (lf 130306155323595) (lf 9371756731943835041836) (lf 130306155323595) (lf 130306155323595)) (node (lf 1621353597059760200) (lf 698139315498287116) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95667109314694) (lf 3244397) (lf 9002758786880050085908) (lf 95667109314694)) (node (lf 1515577) (lf 117658683621460) (lf 1515577) (lf 1515577)) (node (lf 64327135158341) (lf 9298023799943902789678) (lf 64327135158341) (lf 64327135158341)) (node (lf 13503584176538450182190) (lf 1130534358420930582) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 253979) (lf 1144003926019784732) (lf 129752439291926) (lf 253979)) (node (lf 4362592287) (lf 8264925057125391384604) (lf 4362592287) (lf 4362592287)) (node (lf 1827037) (lf 7527136373262611120182) (lf 1827037) (lf 1827037)) (node (lf 69826975260759) (lf 1044949473161969744) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8486322024707295297670) (lf 810743593928343587) (lf 134153572876356) (lf 8486322024707295297670)) (node (lf 57730333745223) (lf 963869282075574302) (lf 57730333745223) (lf 57730333745223)) (node (lf 942147) (lf 9371954905720602493000) (lf 942147) (lf 942147)) (node (lf 1148555360443547838) (lf 7674521149379438624776) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2617368583) (lf 3457353) (lf 9076842996352382992396) (lf 2617368583)) (node (lf 16308953267) (lf 105558753960000) (lf 16308953267) (lf 16308953267)) (node (lf 14027415751) (lf 7527172396562072010796) (lf 14027415751) (lf 14027415751)) (node (lf 7449960523) (lf 10403020812) (lf 7449960523) (lf 7449960523))) (node (node (lf 14161191059) (lf 3187075) (lf 7969930269934786052116) (lf 14161191059)) (node (lf 499763) (lf 1080981565829988419) (lf 499763) (lf 499763)) (node (lf 65426915254295) (lf 1135002771931168814) (lf 65426915254295) (lf 65426915254295)) (node (lf 9372026984762366017710) (lf 1130522264866586662) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8117414155484147122316) (lf 109962102112286) (lf 8707800042780114944038) (lf 8117414155484147122316)) (node (lf 4362575929) (lf 864776895999770652) (lf 4362575929) (lf 4362575929)) (node (lf 6510321741) (lf 1008906378532257846) (lf 6510321741) (lf 6510321741)) (node (lf 140204310323383) (lf 14496522328) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 127555698196616) (lf 1008901984982138926) (lf 135253218738246) (lf 127555698196616)) (node (lf 114912455614661) (lf 963875879145439262) (lf 114912455614661) (lf 114912455614661)) (node (lf 8929278100447367282850) (lf 9372026965513663807564) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 7969876220142187741192) (lf 3457297) (lf 3457297)))) (node (node (node (lf 73733) (lf 3359063) (lf 82472901722126) (lf 73733)) (node (lf 134702591025317) (lf 918844288233209928) (lf 134702591025317) (lf 134702591025317)) (node (lf 1071971074081079438) (lf 8855401020266358947884) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 62129722466349) (lf 16845488142) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 810733704834072708) (lf 89620666892316) (lf 7674593214670058078230) (lf 810733704834072708)) (node (lf 1564827) (lf 1135039058432458864) (lf 1564827) (lf 1564827)) (node (lf 135804653068439) (lf 7379562419573154644020) (lf 135804653068439) (lf 135804653068439)) (node (lf 1085498367919587536) (lf 12349300792) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1351843) (lf 131954482479134) (lf 108863999754296) (lf 1351843)) (node (lf 55531042086981) (lf 9298122869240100470812) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338135) (lf 8265042170506912530496) (lf 6510338135) (lf 6510338135)) (node (lf 135256306548920) (lf 16375832692) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 130303739125901) (lf 900818892459933748) (lf 129756868477016) (lf 130303739125901)) (node (lf 119311039013001) (lf 1144026463994478622) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443613413) (lf 9372026971011221946454) (lf 16443613413) (lf 16443613413)) (node (lf 3440927) (lf 9002947931467330224136) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335435) (lf 3359031) (lf 7305577262904345001996) (lf 1335435)) (node (lf 91277957943849737030778894) (lf 878307492667850806) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 42336231399437) (lf 783720898799976492) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 936833943771676680) (lf 15638257831) (lf 15638257831))) (node (node (lf 774704907278172292) (lf 3195235) (lf 6124994653782087483412) (lf 774704907278172292)) (node (lf 101717107957927) (lf 963882483530252364) (lf 101717107957927) (lf 101717107957927)) (node (lf 16175079633) (lf 819750795330633774) (lf 16175079633) (lf 16175079633)) (node (lf 139104127393965) (lf 1130504671606538262) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5972877321) (lf 918841536836894748) (lf 9076689879462610255894) (lf 5972877321)) (node (lf 12953559213) (lf 7084324429206577840156) (lf 12953559213) (lf 12953559213)) (node (lf 15101272279) (lf 1135006070466052148) (lf 15101272279) (lf 15101272279)) (node (lf 13724936101522781798484) (lf 1130522267014070342) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10846928735012479320070) (lf 107213927120940) (lf 8781587035567761784900) (lf 10846928735012479320070)) (node (lf 15503909063) (lf 918829986595848222) (lf 15503909063) (lf 15503909063)) (node (lf 15101321433) (lf 8265060189303468556360) (lf 15101321433) (lf 15101321433)) (node (lf 1139548161054703804) (lf 6124985639985762959368) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 7305793435686459179020) (lf 11074084997)) (node (lf 925743) (lf 1135007169977540662) (lf 925743) (lf 925743)) (node (lf 130306155323589) (lf 7896026213243641315372) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789404873) (lf 882790748511567884) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 122889) (lf 3285391) (lf 101165002326036) (lf 122889)) (node (lf 4362543157) (lf 123151745450051) (lf 4362543157) (lf 4362543157)) (node (lf 64327403610133) (lf 8265042160611307880494) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175194343) (lf 10403102742) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269907) (lf 107213926793246) (lf 107763145932836) (lf 1269907)) (node (lf 8523341879) (lf 7084360458003596869660) (lf 8523341879) (lf 8523341879)) (node (lf 1810587) (lf 900819986669961270) (lf 1810587) (lf 1810587)) (node (lf 17114783987) (lf 1130537660848177232) (lf 17114783987) (lf 17114783987))) (node (node (lf 12416508041) (lf 864786796906020910) (lf 8781587036667273412678) (lf 12416508041)) (node (lf 57729796874309) (lf 1144013269854748702) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 963882476215369804) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 82472499068936) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3391821) (lf 6789068429939049660430) (lf 4765048839)) (node (lf 64325255864357) (lf 963877535526600768) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040730823) (lf 9298059827641410191404) (lf 16040730823) (lf 16040730823)) (node (lf 15906726059) (lf 1130504671069667342) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 9002983966861419020308) (lf 7748434236364146507923)) (node (lf 516147) (lf 1135024766928781398) (lf 516147) (lf 516147)) (node (lf 103367511432038389123694614) (lf 9298122879135705120814) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129856913489) (lf 1130537658029604902) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10551960982613777399822) (lf 112155286855710) (lf 118758396592166) (lf 10551960982613777399822)) (node (lf 1597507) (lf 8265042150715703230492) (lf 1597507) (lf 1597507)) (node (lf 8389369941) (lf 8855401025763917086774) (lf 8389369941) (lf 8389369941)) (node (lf 16577896681) (lf 1130537662458789992) (lf 16577896681) (lf 16577896681))) (node (node (lf 11611234443) (lf 1080959575597277230) (lf 9076770976141740277840) (lf 11611234443)) (node (lf 119311039013063) (lf 918844280247222302) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047258181) (lf 1135024762163740756) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 9076680864566774104072) (lf 3408153) (lf 3408153)))) (node (node (node (lf 80396297311661228071944203) (lf 3490135) (lf 7674674275065304383502) (lf 80396297311661228071944203)) (node (lf 6936804533563976614036) (lf 963880282359513160) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 9298167914032467279916) (lf 1712209) (lf 1712209)) (node (lf 110016382146554406048989228) (lf 747682760227078164) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3691175955) (lf 783715955829489692) (lf 7231952421693516349462) (lf 3691175955)) (node (lf 2056363) (lf 1144046259834699888) (lf 2056363) (lf 2056363)) (node (lf 9076798002144061571222) (lf 8855301945472603127860) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1990771) (lf 1130512371275055172) (lf 1990771) (lf 1990771))) (node (node (lf 1351717) (lf 139648916504606) (lf 114361557975096) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 783720896249823262) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6376054815) (lf 918839882737614912) (lf 6376054815) (lf 6376054815)) (node (lf 2056315) (lf 5460866824533992112136) (lf 2056315) (lf 2056315))) (node (node (lf 846771849111306380) (lf 98966985932852) (lf 135254426697816) (lf 846771849111306380)) (node (lf 7969930299079227113608) (lf 138546787287070) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547813) (lf 9372081019704308629600) (lf 16443547813) (lf 16443547813)) (node (lf 3178789) (lf 9076770936559321677832) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 129751499767816) (lf 77978150488493595035746308)) (node (lf 1062952877763625100) (lf 1008905279020490804) (lf 130857722298476) (lf 1062952877763625100)) (node (lf 1663051) (lf 1144031961552699422) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 1130480481410842632) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3473755) (lf 107761669537806) (lf 1155085)) (node (lf 1499191) (lf 1080973872671359048) (lf 1499191) (lf 1499191)) (node (lf 7583965261) (lf 6715425586424339398702) (lf 7583965261) (lf 7583965261)) (node (lf 139104127639725) (lf 1130512368053829652) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118209782145171) (lf 878300893853155356) (lf 9076626829067826954262) (lf 118209782145171)) (node (lf 4362575917) (lf 783712100156686364) (lf 4362575917) (lf 4362575917)) (node (lf 53332287348821) (lf 8855337974269622157364) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443662515) (lf 1044942876092203076) (lf 16443662515) (lf 16443662515))) (node (node (lf 11611185285) (lf 810742501865848876) (lf 130854232637496) (lf 11611185285)) (node (lf 1026930679425286276) (lf 918828887084204062) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1827031) (lf 963875879145603136) (lf 1827031) (lf 1827031)) (node (lf 2089211) (lf 7969624018563054534664) (lf 2089211) (lf 2089211)))) (node (node (node (lf 872488965) (lf 3391803) (lf 81373255860236) (lf 872488965)) (node (lf 855780147877691534) (lf 100061195821110) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939109294114947140) (lf 9371729710346070769708) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781927) (lf 1044920334828765192) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828892453707908) (lf 3211625) (lf 7969669061156398088212) (lf 918828892453707908)) (node (lf 135801968320663) (lf 1080976073842098252) (lf 135801968320663) (lf 135801968320663)) (node (lf 1080987069898653896) (lf 9371765740242601426990) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9298226494919463764140) (lf 1130517865746268182) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5973155849) (lf 1008892084880957468) (lf 9002947939163911618582) (lf 5973155849)) (node (lf 16980091061) (lf 8855211860285916020764) (lf 16980091061) (lf 16980091061)) (node (lf 761939) (lf 8855446060660679245876) (lf 761939) (lf 761939)) (node (lf 139104664576181) (lf 1130537660177088582) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745419399) (lf 1008913530458210348) (lf 9076770969544670511172) (lf 11745419399)) (node (lf 44535120453701) (lf 1135002771930857502) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101272273) (lf 1080973869248577608) (lf 15101272273) (lf 15101272273)) (node (lf 14093884496544902529118) (lf 7969660047360073564168) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 108861046964236) (lf 11074183301)) (node (lf 1369155863667130412) (lf 900825489529700416) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 130305886822541) (lf 7527136367765052981292) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241481) (lf 1130517865075179532) (lf 15638241481) (lf 15638241481))) (node (node (lf 663565) (lf 3277173) (lf 9076680871163843870740) (lf 663565)) (node (lf 12953526455) (lf 138546787287107) (lf 12953526455) (lf 12953526455)) (node (lf 102762974726248130400632852) (lf 7896125293534955274286) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718443) (lf 1130531060825522212) (lf 17114718443) (lf 17114718443))) (node (node (lf 10478164998020038606868) (lf 98960543219742) (lf 9076770951952484466724) (lf 10478164998020038606868)) (node (lf 12953575599) (lf 9297969746852769595420) (lf 12953575599) (lf 12953575599)) (node (lf 1728715) (lf 9371846809433940754486) (lf 1728715) (lf 1728715)) (node (lf 17114783927) (lf 16846028880) (lf 17114783927) (lf 17114783927))) (node (node (lf 15637717129) (lf 918841538044854318) (lf 118760544075846) (lf 15637717129)) (node (lf 57730333810761) (lf 1008906378532012062) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892547) (lf 8855401037858544992332) (lf 1892547) (lf 1892547)) (node (lf 3449251) (lf 7305739390291907379208) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134610055) (lf 3211601) (lf 6789077437138304417806) (lf 10134610055)) (node (lf 93091568025198314593337380) (lf 1080971125838446656) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040681671) (lf 8855355984270085161004) (lf 16040681671) (lf 16040681671)) (node (lf 68727060930667) (lf 1130531059349127182) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 46732801187861) (lf 3359103) (lf 129752305074196) (lf 46732801187861)) (node (lf 1564861) (lf 1080987068958376032) (lf 1564861) (lf 1564861)) (node (lf 135804250415303) (lf 9298239972726016966702) (lf 135804250415303) (lf 135804250415303)) (node (lf 7584161873) (lf 1130517868027969592) (lf 7584161873) (lf 7584161873))) (node (node (lf 15033958556) (lf 117658683621406) (lf 8560172056890246201400) (lf 15033958556)) (node (lf 1614019) (lf 7896125283639350624284) (lf 1614019) (lf 1614019)) (node (lf 15101305037) (lf 9371954895824997842998) (lf 15101305037) (lf 15101305037)) (node (lf 16577667257) (lf 1130534364192292972) (lf 16577667257) (lf 16577667257))) (node (node (lf 1417261) (lf 1144009973803499566) (lf 8781713142954398154832) (lf 1417261)) (node (lf 119311039013061) (lf 1135017065582231582) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852564549) (lf 1135039055815114836) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 8707754990291166740488) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 7674485122781442850828) (lf 1335429)) (node (lf 7449468971) (lf 1135006073083625524) (lf 7449468971) (lf 7449468971)) (node (lf 1679563) (lf 1135039055815114782) (lf 1679563) (lf 1679563)) (node (lf 7449927719) (lf 1130494775062216712) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217805837) (lf 3375457) (lf 7969930266636251168782) (lf 42334217805837)) (node (lf 65424767508519) (lf 1135017070347386952) (lf 65424767508519) (lf 65424767508519)) (node (lf 7584096337) (lf 7896017207143898185774) (lf 7584096337) (lf 7584096337)) (node (lf 132507057823917) (lf 1130522263658627092) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117659959222418) (lf 864780749122306076) (lf 7969876227838769135638) (lf 117659959222418)) (node (lf 4094074909) (lf 85767544356892) (lf 4094074909) (lf 4094074909)) (node (lf 6510288983) (lf 7896125296833490157620) (lf 6510288983) (lf 6510288983)) (node (lf 9224480056519836713138) (lf 1130537660042870852) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15369281669) (lf 864785690951942188) (lf 8560181070686570725444) (lf 15369281669)) (node (lf 12027736542807803314182) (lf 1080958476085461022) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 53332555800657) (lf 9298122889031309770816) (lf 53332555800657) (lf 53332555800657)) (node (lf 14020088513050675347548) (lf 6789041405042750504968) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 8707538819708075819020) (lf 2483134469)) (node (lf 1071961176664227982) (lf 1008906378532118582) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939107644646129676) (lf 810742496564248620) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282160193960349040712) (lf 1130538755527983112) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3154370575) (lf 3342697) (lf 7305649324896429572116) (lf 3154370575)) (node (lf 9076626847213796245654) (lf 1144026466477916236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430134419) (lf 7896071250339426730030) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574823) (lf 1044920335768289302) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1261056277933637640) (lf 1080971123422527516) (lf 118757322850326) (lf 1261056277933637640)) (node (lf 1564735) (lf 7379481341585722294300) (lf 1564735) (lf 1564735)) (node (lf 1007711) (lf 9372026952319524274228) (lf 1007711) (lf 1007711)) (node (lf 139104664461493) (lf 16845946950) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15503515783) (lf 1135014320024813612) (lf 129755526299716) (lf 15503515783)) (node (lf 48933703852103) (lf 900818886352863262) (lf 48933703852103) (lf 48933703852103)) (node (lf 843843) (lf 9298122893429356281928) (lf 843843) (lf 843843)) (node (lf 115457101795695841518534718) (lf 6789077433839769534472) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2617319431) (lf 3342663) (lf 8707836057283482812428) (lf 2617319431)) (node (lf 12148170899) (lf 918839882200670272) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 8855301941074556616748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145161) (lf 1130531059214909452) (lf 16175145161) (lf 16175145161))) (node (node (lf 82814444134824463330082835) (lf 3252619) (lf 9002902902068126203924) (lf 82814444134824463330082835)) (node (lf 1515701) (lf 139651063988308) (lf 1515701) (lf 1515701)) (node (lf 1761367) (lf 963865983540953134) (lf 1761367) (lf 1761367)) (node (lf 140203773452463) (lf 1130511269750145062) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14832345229) (lf 105564055535646) (lf 101166210285606) (lf 14832345229)) (node (lf 17114325167) (lf 8855256896282189807644) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956932425629850) (lf 8855355989767643299894) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310421719) (lf 1130534362850115672) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 127554490237064) (lf 963865988708352046) (lf 9076870049835984470086) (lf 127554490237064)) (node (lf 99135164195684672269221896) (lf 900825483422728222) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925283) (lf 9298167931624653324364) (lf 1925283) (lf 1925283)) (node (lf 3358987) (lf 101164197019656) (lf 3358987) (lf 3358987)))) (node (node (node (lf 13355901063) (lf 3424597) (lf 8559964868217642598414) (lf 13355901063)) (node (lf 134702591025331) (lf 1144019866924638272) (lf 134702591025331) (lf 134702591025331)) (node (lf 16040845455) (lf 1135001672419541036) (lf 16040845455) (lf 16040845455)) (node (lf 68727060930661) (lf 1130537656418992142) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 85771907383428) (lf 3506559) (lf 8560027923010472411158) (lf 85771907383428)) (node (lf 2056381) (lf 1144037461594194016) (lf 2056381) (lf 2056381)) (node (lf 118211661586583) (lf 7527091336166825705524) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507057856721) (lf 1130534360702631992) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 319523) (lf 123151745310750) (lf 7969885253729721565240) (lf 319523)) (node (lf 46734412161093) (lf 1080949679992766492) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 7527172407557188288576) (lf 14832738461) (lf 14832738461)) (node (lf 15638143161) (lf 1130538762373087342) (lf 15638143161) (lf 15638143161))) (node (node (lf 90673421238057828838834188) (lf 878301994975412276) (lf 135253889826896) (lf 90673421238057828838834188)) (node (lf 119310502109321) (lf 1008918473160097822) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443580645) (lf 9298167937122211463254) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 8560226073697495678984) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335431) (lf 3244337) (lf 6124985642184786214924) (lf 1335431)) (node (lf 7449468943) (lf 1144013269854871604) (lf 7449468943) (lf 7449468943)) (node (lf 1663115) (lf 6715398563727063498796) (lf 1663115) (lf 1663115)) (node (lf 16040927463) (lf 891787497707888648) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093893) (lf 3490145) (lf 118756785979406) (lf 112710479093893)) (node (lf 93694038668630720082395158) (lf 112155823800387) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16174948557) (lf 9371756733043346669614) (lf 16174948557) (lf 16174948557)) (node (lf 139104127590605) (lf 16845537300) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3825393685) (lf 900805692213452828) (lf 7674737329858134196246) (lf 3825393685)) (node (lf 8389107741) (lf 6420241642551826022428) (lf 8389107741) (lf 8389107741)) (node (lf 5973385289) (lf 963869282075836468) (lf 5973385289) (lf 5973385289)) (node (lf 68727329300565) (lf 16845930564) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 8412526040113556504708) (lf 918841537910636588) (lf 7969930296323065118788) (lf 8412526040113556504708)) (node (lf 15503794375) (lf 819750793317302302) (lf 15503794375) (lf 15503794375)) (node (lf 1585320401457348688) (lf 9372026958916594040896) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 114852565098911132447113276) (lf 78074452492296) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 7674674273965792755724) (lf 4630814725)) (node (lf 7583686701) (lf 1080963973643788342) (lf 7583686701) (lf 7583686701)) (node (lf 130305886871749) (lf 7084369473998944649260) (lf 130305886871749) (lf 130305886871749)) (node (lf 1621357445551800392) (lf 1130485979237498892) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1006739465) (lf 3162479) (lf 7231952420594004721684) (lf 1006739465)) (node (lf 35737953558581) (lf 117653516222531) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133264076869) (lf 9371810776238875213870) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175194347) (lf 1130537656955863062) (lf 16175194347) (lf 16175194347))) (node (node (lf 221203) (lf 1144000075715338268) (lf 134150485868566) (lf 221203)) (node (lf 8523358271) (lf 8855220867485170778140) (lf 8523358271) (lf 8523358271)) (node (lf 1810643) (lf 7896071254737473241142) (lf 1810643) (lf 1810643)) (node (lf 69826975162455) (lf 1130531063778312272) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12416508069) (lf 810743601377476654) (lf 7969930297422576746566) (lf 12416508069)) (node (lf 48933166964745) (lf 1008905279020367902) (lf 48933166964745) (lf 48933166964745)) (node (lf 106994141370981130044981282) (lf 9298239987019668127816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1148555359906676926) (lf 7969669054559328321544) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4764852231) (lf 3244363) (lf 127552744914956) (lf 4764852231)) (node (lf 8929043885775664726162) (lf 107215269298240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040730827) (lf 900814489111822380) (lf 16040730827) (lf 16040730827)) (node (lf 109412288176133265261412394) (lf 16845471756) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 12013723795) (lf 3219847) (lf 8560226080294565445652) (lf 12013723795)) (node (lf 499755) (lf 1080981571400237142) (lf 499755) (lf 499755)) (node (lf 65426780905495) (lf 1144009971320127534) (lf 65426780905495) (lf 65426780905495)) (node (lf 1974385) (lf 1130531060959739942) (lf 1974385) (lf 1974385))) (node (node (lf 10551816850382935736334) (lf 109955995164702) (lf 114360350015526) (lf 10551816850382935736334)) (node (lf 1441187619047702584) (lf 7527172387765978988572) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389402717) (lf 1080963973643927606) (lf 8389402717) (lf 8389402717)) (node (lf 140204310192311) (lf 16846094424) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1400875) (lf 1008901980485607470) (lf 8560262142076933308496) (lf 1400875)) (node (lf 119310502125765) (lf 1008911876090232862) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876069) (lf 9372081008709192351820) (lf 1876069) (lf 1876069)) (node (lf 3358995) (lf 8560172030501967134728) (lf 3358995) (lf 3358995)))) (node (node (node (lf 598025) (lf 3408215) (lf 90169483231246) (lf 598025)) (node (lf 134702591025301) (lf 109962102210632) (lf 134702591025301) (lf 134702591025301)) (node (lf 1071978771065159822) (lf 9298122878036193493036) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 68726792429645) (lf 698140415546802196) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 98966516703364) (lf 85766403506204) (lf 8560036930209727168534) (lf 98966516703364)) (node (lf 2056383) (lf 1135039055815114819) (lf 2056383) (lf 2056383)) (node (lf 135804116066455) (lf 7527136372163099492404) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507124990160) (lf 16845832248) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1368227) (lf 138549404860446) (lf 7969930289725995352120) (lf 1368227)) (node (lf 97926681115943860034904130) (lf 9371909845535072895004) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8523620447) (lf 8855337980866691924032) (lf 8523620447) (lf 8523620447)) (node (lf 1108019664322756792) (lf 16846323828) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 130304812884133) (lf 900827139937992756) (lf 9076870059731589120088) (lf 130304812884133)) (node (lf 128107132035209) (lf 117653516222494) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676933) (lf 9372081014206750490710) (lf 15906676933) (lf 15906676933)) (node (lf 3473695) (lf 9076734907762302648328) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597579) (lf 3408183) (lf 7674512144379207122956) (lf 1597579)) (node (lf 96218744414351) (lf 900819991971561526) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162629) (lf 7895990184446622285868) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577847527) (lf 1130517864806744072) (lf 16577847527) (lf 16577847527))) (node (node (lf 918820095354028164) (lf 3228003) (lf 6789077440436839301140) (lf 918820095354028164)) (node (lf 135802102669479) (lf 1008918477656555596) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085556937) (lf 7896026214343152943150) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298240007368016167116) (lf 882787994900324374) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5973155863) (lf 89620667334684) (lf 108861718052886) (lf 5973155863)) (node (lf 12953559197) (lf 7379472334386467536924) (lf 12953559197) (lf 12953559197)) (node (lf 14564384969) (lf 8265105214304626065460) (lf 14564384969) (lf 14564384969)) (node (lf 13724936101522781798452) (lf 1044943975603830854) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10847144912193109418018) (lf 963864884029186092) (lf 9076734940747651481668) (lf 10847144912193109418018)) (node (lf 14430036103) (lf 95663149137950) (lf 14430036103) (lf 14430036103)) (node (lf 15101321425) (lf 8855355999663247949896) (lf 15101321425) (lf 15101321425)) (node (lf 1139548161054572732) (lf 6789068426640514777096) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 7969876222341210996748) (lf 13221568645)) (node (lf 532525) (lf 1135014320695902262) (lf 532525) (lf 532525)) (node (lf 114912724033677) (lf 8264961094718503436332) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257865) (lf 1130511268005314572) (lf 15638257865) (lf 15638257865))) (node (node (lf 5435940873) (lf 3309935) (lf 7305793440084505690132) (lf 5435940873)) (node (lf 106115288719541) (lf 123158389325908) (lf 106115288719541) (lf 106115288719541)) (node (lf 64327672045637) (lf 8855337970971087274030) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192058031) (lf 16845553686) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269899) (lf 95668450738206) (lf 8560181053094384680996) (lf 1269899)) (node (lf 4228243487) (lf 7379508363183486566428) (lf 4228243487) (lf 4228243487)) (node (lf 1827027) (lf 7896107283534492270646) (lf 1827027) (lf 1827027)) (node (lf 16577880279) (lf 1107999867945271376) (lf 16577880279) (lf 16577880279))) (node (node (lf 15637880999) (lf 864786790463569966) (lf 9076734941847163109446) (lf 15637880999)) (node (lf 44535120437257) (lf 864791188308672542) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876163) (lf 1080976068271833164) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 90169080578056) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3457357) (lf 7674512145478718750734) (lf 9597689991)) (node (lf 64325255864341) (lf 1008911876090257472) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027382927) (lf 9371846803936382615596) (lf 14027382927) (lf 14027382927)) (node (lf 16040943819) (lf 1130511268139532302) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 3441021) (lf 118757188632596) (lf 1220629)) (node (lf 516123) (lf 1144031964036055126) (lf 516123) (lf 516123)) (node (lf 119311441748167) (lf 9371909855430677545006) (lf 119311441748167) (lf 119311441748167)) (node (lf 7584211049) (lf 1130538757541249062) (lf 7584211049) (lf 7584211049))) (node (node (lf 86441664369572064459407374) (lf 112163272884254) (lf 127554489745446) (lf 86441664369572064459407374)) (node (lf 565315) (lf 8855337961075482624028) (lf 565315) (lf 565315)) (node (lf 6241820701) (lf 9298122883533751631926) (lf 6241820701) (lf 6241820701)) (node (lf 16577896665) (lf 1108013062084804712) (lf 16577896665) (lf 16577896665))) (node (node (lf 15772000427) (lf 1080971124630487086) (lf 118761215164496) (lf 15772000427)) (node (lf 114912455614601) (lf 109956800512030) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258149) (lf 1144031961552699476) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 107761266884616) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597722763) (lf 3539287) (lf 101164599672846) (lf 9597722763)) (node (lf 9002857885867424759972) (lf 963880277192015939) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395977) (lf 9371954890327439704108) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091627) (lf 1130494775867523092) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3691241495) (lf 783712101566103580) (lf 7305739397988488773654) (lf 3691241495)) (node (lf 2056347) (lf 1144052854756982908) (lf 2056347) (lf 2056347)) (node (lf 9076770979996205891734) (lf 7527172400960118521908) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913395) (lf 936856485035114564) (lf 7986913395) (lf 7986913395))) (node (node (lf 10773348927599370608674) (lf 139646432993310) (lf 9076770962947600744504) (lf 10773348927599370608674)) (node (lf 125907840344261) (lf 810742494416699422) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523603999) (lf 7896125303430559924288) (lf 8523603999) (lf 8523603999)) (node (lf 1024123) (lf 5534653800828964536328) (lf 1024123) (lf 1024123))) (node (node (lf 1062952877763674276) (lf 107214463991860) (lf 129757942218856) (lf 1062952877763674276)) (node (lf 8560226109437932765320) (lf 139646433132574) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15369543845) (lf 9372081028500401651824) (lf 15369543845) (lf 15369543845)) (node (lf 3195173) (lf 118756383326216) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 1106053) (lf 3162407) (lf 130851011411976) (lf 1106053)) (node (lf 1433647) (lf 1008913530995081268) (lf 134156257230956) (lf 1433647)) (node (lf 7181279307) (lf 1080987063388209182) (lf 7181279307) (lf 7181279307)) (node (lf 7047274535) (lf 1130484879457419272) (lf 7047274535) (lf 7047274535))) (node (node (lf 3020136461) (lf 3490139) (lf 7969885230639977381902) (lf 3020136461)) (node (lf 31339772796967) (lf 1080973869248479299) (lf 31339772796967) (lf 31339772796967)) (node (lf 62128917192777) (lf 7084360467899201519662) (lf 62128917192777) (lf 62128917192777)) (node (lf 130307900154029) (lf 936833944576983060) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782145159) (lf 819744752848519196) (lf 101165136543766) (lf 118209782145159)) (node (lf 4362575901) (lf 864776894657314844) (lf 4362575901) (lf 4362575901)) (node (lf 48934106603593) (lf 9298059832039456702516) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577880275) (lf 1130531062973005892) (lf 16577880275) (lf 16577880275))) (node (node (lf 15369347237) (lf 878300894926897196) (lf 134152767569976) (lf 15369347237)) (node (lf 1026932878448541828) (lf 94563637493790) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 17114587351) (lf 1080969471202066496) (lf 17114587351) (lf 17114587351)) (node (lf 2056435) (lf 76974940848136) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 7231799293808627335180) (lf 2483101701)) (node (lf 1071961176664260774) (lf 963870386754863158) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344237589254090412032012) (lf 7084360466799689891884) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15503777959) (lf 1130531058946473992) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 3228009) (lf 9002686729286012026900) (lf 1171471)) (node (lf 7010591510958326464662) (lf 1135019267223158860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728595) (lf 7379562416274619760686) (lf 1728595) (lf 1728595)) (node (lf 9298240007367613317292) (lf 972862741730230294) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1261038683465875464) (lf 1008913529384468508) (lf 9076734915458884042774) (lf 1261038683465875464)) (node (lf 12684992669) (lf 9297933718055750565916) (lf 12684992669) (lf 12684992669)) (node (lf 761931) (lf 9298167918430513791028) (lf 761931) (lf 761931)) (node (lf 16980549861) (lf 1130538759688732742) (lf 16980549861) (lf 16980549861))) (node (node (lf 15503581351) (lf 1080958479508570156) (lf 118760409858116) (lf 15503581351)) (node (lf 48933166964805) (lf 1144009971319816222) (lf 48933166964805) (lf 48933166964805)) (node (lf 1013431976714764496) (lf 1135017065582329928) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 14093884496544902529086) (lf 8559955857719852957704) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 7969930265536739541004) (lf 13221666949)) (node (lf 3691421747) (lf 900825483422752832) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 864785692092792876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908965) (lf 972862741059141644) (lf 1908965) (lf 1908965))) (node (node (lf 663561) (lf 3309941) (lf 107762072190996) (lf 663561)) (node (lf 1515703) (lf 138551552344148) (lf 1515703) (lf 1515703)) (node (lf 102762974708232082422267924) (lf 8265060175009817395246) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140203773485231) (lf 1130533259848810532) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10478164998020038606860) (lf 100066497314846) (lf 118758262374436) (lf 10478164998020038606860)) (node (lf 17114341567) (lf 7379517370382741323804) (lf 17114341567) (lf 17114341567)) (node (lf 2056403) (lf 918834385179476022) (lf 2056403) (lf 2056403)) (node (lf 16577781975) (lf 1044953871208480856) (lf 16577781975) (lf 16577781975))) (node (node (lf 15637880969) (lf 95663149137955) (lf 9076843028238220197958) (lf 15637880969)) (node (lf 48933703852041) (lf 1080963973643681822) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892515) (lf 9298122895628379537484) (lf 1892515) (lf 1892515)) (node (lf 3514795) (lf 7674674271766769500168) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3244369) (lf 7231799294908138962958) (lf 11208351879)) (node (lf 93091568025198314593337364) (lf 1135012670153392192) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 13624729743) (lf 9371864818334892130348) (lf 13624729743) (lf 13624729743)) (node (lf 68726792478797) (lf 1130533258372415502) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 99516339626131) (lf 3383707) (lf 9076897043945958047764) (lf 99516339626131)) (node (lf 1548467) (lf 1135030262339436640) (lf 1548467) (lf 1548467)) (node (lf 119311441649815) (lf 9372026949020989390894) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192107241) (lf 1130522266074546232) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1835200) (lf 117653516083230) (lf 9076680890955053170744) (lf 1835200)) (node (lf 1630403) (lf 8855355975473992138780) (lf 1630403) (lf 1630403)) (node (lf 16980386013) (lf 9298239977124063477814) (lf 16980386013) (lf 16980386013)) (node (lf 16443580633) (lf 1130537662727225452) (lf 16443580633) (lf 16443580633))) (node (node (lf 3020201997) (lf 1144009971319988270) (lf 129756331606096) (lf 3020201997)) (node (lf 128107132035269) (lf 1144024264971190302) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 1144046255204073556) (lf 7852564517) (lf 7852564517)) (node (lf 3440925) (lf 9076689871766028861448) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 7969633027961332547596) (lf 1597573)) (node (lf 4228243495) (lf 1135006070465912884) (lf 4228243495) (lf 4228243495)) (node (lf 15772262603) (lf 1144046255204073502) (lf 15772262603) (lf 15772262603)) (node (lf 7986798663) (lf 882780298318929928) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049483) (lf 3408225) (lf 114358739402766) (lf 95118293049483)) (node (lf 65424767508503) (lf 1144024264971190339) (lf 65424767508503) (lf 65424767508503)) (node (lf 12396716473473078755400) (lf 8264952088618760306734) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091597) (lf 1044920335634071572) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 963870385950048390) (lf 864776894858919964) (lf 8560172038198548529174) (lf 963870385950048390)) (node (lf 8389107765) (lf 963856087935860764) (lf 8389107765) (lf 8389107765)) (node (lf 5973401673) (lf 8265060178308352278580) (lf 5973401673) (lf 5973401673)) (node (lf 2007157) (lf 13153894427) (lf 2007157) (lf 2007157))) (node (node (lf 99517413499013) (lf 900814494413422636) (lf 8707755023276515573828) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 1135001672419213342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12986944728738600517712) (lf 9371909865326282195008) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347516) (lf 7231763262812585050120) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 82472767504396) (lf 4630618117)) (node (lf 8781505959233624260750) (lf 1008913531129298998) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 8264952087519248678956) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1621357445551800420) (lf 10402988040) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11745222795) (lf 3506539) (lf 90169885884436) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 1144026463994478659) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16309182611) (lf 8265006131814288850990) (lf 16309182611) (lf 16309182611)) (node (lf 69826572574767) (lf 1130531059885998102) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1261056277933621256) (lf 1134992876326379548) (lf 9076843001849941131286) (lf 1261056277933621256)) (node (lf 4362592311) (lf 783712102706954268) (lf 4362592311) (lf 4362592311)) (node (lf 680011) (lf 9372080995515052818484) (lf 680011) (lf 680011)) (node (lf 1135041812513980596) (lf 972891879123910736) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 100617059360903) (lf 1144008871808360492) (lf 9076870048736472842308) (lf 100617059360903)) (node (lf 57729796874311) (lf 918833285130780702) (lf 57729796874311) (lf 57729796874311)) (node (lf 942187) (lf 9371909869724328706120) (lf 942187) (lf 942187)) (node (lf 1148555360443678942) (lf 7231799291609604079624) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4764803079) (lf 3375433) (lf 9076770938758344933388) (lf 4764803079)) (node (lf 16308936883) (lf 918841539252813888) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 9298023798844391161900) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1908937) (lf 1130533258238197772) (lf 1908937) (lf 1908937))) (node (node (lf 10134659219) (lf 3277175) (lf 9076689878363098628116) (lf 10134659219)) (node (lf 1581241) (lf 1008923970718318659) (lf 1581241) (lf 1581241)) (node (lf 65426915254343) (lf 1008901980485746734) (lf 65426915254343) (lf 65426915254343)) (node (lf 16040911023) (lf 1130512369261789222) (lf 16040911023) (lf 16040911023))) (node (node (lf 14832607389) (lf 105557613084702) (lf 107763280150566) (lf 14832607389)) (node (lf 1144019871287656622) (lf 7379562406379015110684) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1810525) (lf 9298077847537477845046) (lf 1810525) (lf 1810525)) (node (lf 140204310421687) (lf 1130538760896692312) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1044936279761125512) (lf 963865983540813870) (lf 130855172161606) (lf 1044936279761125512)) (node (lf 99135754527523827993837576) (lf 918839882200645662) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1990851) (lf 9371954907919625748556) (lf 1990851) (lf 1990851)) (node (lf 3490059) (lf 7305793433487435923464) (lf 3490059) (lf 3490059)))) (node (node (node (lf 13356032135) (lf 3473749) (lf 8781325797102559870990) (lf 13356032135)) (node (lf 99517816152213) (lf 1144021520621748288) (lf 99517816152213) (lf 99517816152213)) (node (lf 1071978771065159878) (lf 1144008871808499756) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 68727060930637) (lf 1130538755930636302) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 98966516703378) (lf 3539327) (lf 90170020102166) (lf 98966516703378)) (node (lf 1564851) (lf 1144037459110920259) (lf 1564851) (lf 1564851)) (node (lf 135804116164759) (lf 8264961099116549947444) (lf 135804116164759) (lf 135804116164759)) (node (lf 1085498367919587536) (lf 1130537659237564472) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 352291) (lf 123158389325854) (lf 8560181064089500958776) (lf 352291)) (node (lf 55530505183301) (lf 1134992876326518812) (lf 55530505183301) (lf 55530505183301)) (node (lf 16980353181) (lf 900825484228100160) (lf 16980353181) (lf 16980353181)) (node (lf 135256306680024) (lf 16846274670) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 95119232770189) (lf 864790095440904244) (lf 9076843038133824847960) (lf 95119232770189)) (node (lf 128106595131529) (lf 1080976068271767582) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 9371954913417183887446) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 8707800026287440527368) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 6789068428839538032652) (lf 1597575)) (node (lf 25841409253391) (lf 1144021519816441908) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 7084333445201925619756) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 891797947497889800) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835717) (lf 3514795) (lf 127552879132686) (lf 112711552835717)) (node (lf 93696104730989123407855638) (lf 112163272949836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206729) (lf 7379517380278345973806) (lf 15101206729) (lf 15101206729)) (node (lf 139104127590573) (lf 738675561106538518) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5972877333) (lf 900827138327379996) (lf 7969885235038023893014) (lf 5972877333)) (node (lf 95509714830349899516968988) (lf 6641602571436743295004) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6510288969) (lf 1008905279020630068) (lf 6510288969) (lf 6510288969)) (node (lf 68727329169461) (lf 1130517868967493702) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1368103) (lf 94568939421740) (lf 8560226106682844512324) (lf 1368103)) (node (lf 13490512007) (lf 864786790262095902) (lf 13490512007) (lf 13490512007)) (node (lf 1585320401457315920) (lf 918844280784126024) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 139104664527069) (lf 5534689829625983565832) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 8707691942095406694412) (lf 9463472261)) (node (lf 532527) (lf 1080971125167358006) (lf 532527) (lf 532527)) (node (lf 112713566560397) (lf 7379517379178834346028) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621357445551784008) (lf 1130494775330652172) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 122893) (lf 3211631) (lf 7674674278363839266836) (lf 122893)) (node (lf 3825655861) (lf 117660831105108) (lf 3825655861) (lf 3825655861)) (node (lf 64327403610181) (lf 900815588623450158) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192090799) (lf 1130538756467507222) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 221195) (lf 1144021518205829148) (lf 101166076067876) (lf 221195)) (node (lf 4228309039) (lf 9297942725255005323292) (lf 4228309039) (lf 4228309039)) (node (lf 1810635) (lf 8855301946572114755638) (lf 1810635) (lf 1810635)) (node (lf 69826975031351) (lf 1130533262801600592) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11208532105) (lf 878300895061114926) (lf 8560226107782356140102) (lf 11208532105)) (node (lf 57729259986953) (lf 1080962874132037662) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892581) (lf 9372026963314640552008) (lf 1892581) (lf 1892581)) (node (lf 9408965512754617893054) (lf 8559964864919107715080) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617434119) (lf 3293515) (lf 129751768203276) (lf 2617434119)) (node (lf 1482805) (lf 963875884313002048) (lf 1482805) (lf 1482805)) (node (lf 14027415695) (lf 8265042159511796252716) (lf 14027415695) (lf 14027415695)) (node (lf 16040960235) (lf 1130485979371716622) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 3375485) (lf 9076734914359372414996) (lf 14161207443)) (node (lf 499739) (lf 1135024764781297750) (lf 499739) (lf 499739)) (node (lf 103366625961301253300994070) (lf 8265105211006091182126) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129856946281) (lf 1130533259983028262) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10551960965571011592206) (lf 109964249595934) (lf 8560262118987189125158) (lf 10551960965571011592206)) (node (lf 12953575609) (lf 900805693018800156) (lf 12953575609) (lf 12953575609)) (node (lf 6510321693) (lf 1135007169977679926) (lf 6510321693) (lf 6510321693)) (node (lf 135805189939383) (lf 1130533264412213352) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 3154485291) (lf 1008913530592428078) (lf 8707836094666878156880) (lf 3154485291)) (node (lf 128106595147973) (lf 1080969471201902622) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726437) (lf 1008923970718318676) (lf 7315726437) (lf 7315726437)) (node (lf 3391763) (lf 8707745983091911983112) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13490004103) (lf 3424599) (lf 91268994875406) (lf 13490004103)) (node (lf 103915996881045) (lf 109956800512067) (lf 103915996881045) (lf 103915996881045)) (node (lf 1071978771065127054) (lf 9371909854331165917228) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 68726792233005) (lf 1130485979774369812) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237015) (lf 107212852936732) (lf 8781397859094644441110) (lf 1237015)) (node (lf 1466539) (lf 1135039060579942512) (lf 1466539) (lf 1466539)) (node (lf 9076798002144061571270) (lf 864790090139303988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507124957392) (lf 891820483057057819) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1400995) (lf 138546787147806) (lf 8560226100085774745656) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 9371954881531346681884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338079) (lf 9298059838636526469184) (lf 6510338079) (lf 6510338079)) (node (lf 135255501242552) (lf 16846340214) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 130303739076749) (lf 918833290969448500) (lf 130856380121176) (lf 130303739076749)) (node (lf 128107668906121) (lf 123151745450014) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676901) (lf 9298240000213807661152) (lf 15906676901) (lf 15906676901)) (node (lf 3490079) (lf 114358336749576) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335443) (lf 3424567) (lf 7969660049559096819724) (lf 1335443)) (node (lf 105015105872015) (lf 900827140072210486) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388872717) (lf 8264925065921484406828) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911047) (lf 972852292208517128) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891447050372) (lf 3309923) (lf 7231799298206673846292) (lf 918828891447050372)) (node (lf 135802102669463) (lf 1008918473160097859) (lf 135802102669463) (lf 135802102669463)) (node (lf 132505178579145) (lf 8264961095818015064110) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007368016167084) (lf 1130511268676403222) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3825377289) (lf 85767544659996) (lf 7969930271034297679894) (lf 3825377289)) (node (lf 16980123837) (lf 774704903452196892) (lf 16980123837) (lf 16980123837)) (node (lf 15101272265) (lf 8855401024664405458996) (lf 15101272265) (lf 15101272265)) (node (lf 13724904574675183108148) (lf 1130531063107223622) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10847144907794593103878) (lf 963877534184423468) (lf 114362363281476) (lf 10847144907794593103878)) (node (lf 127008023044231) (lf 963865983540641822) (lf 127008023044231) (lf 127008023044231)) (node (lf 123709890961617) (lf 9298077857433082495048) (lf 123709890961617) (lf 123709890961617)) (node (lf 1139548160517701820) (lf 7231790284410349322248) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 8560172032700990390284) (lf 10000375941)) (node (lf 7583834157) (lf 1144014371850010678) (lf 7583834157) (lf 7583834157)) (node (lf 130306155323533) (lf 8855256905078282829868) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908967) (lf 891797947766325260) (lf 1908967) (lf 1908967))) (node (node (lf 663567) (lf 3342703) (lf 7674728321559367811092) (lf 663567)) (node (lf 12416639157) (lf 131952334995540) (lf 12416639157) (lf 12416639157)) (node (lf 64327135043605) (lf 9298059828740921819182) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114734831) (lf 747687708499165220) (lf 17114734831) (lf 17114734831))) (node (node (lf 1286173) (lf 95662008287262) (lf 108862657576996) (lf 1286173)) (node (lf 8523341871) (lf 7527082315773431414812) (lf 8523341871) (lf 8523341871)) (node (lf 1827019) (lf 8265042165009354391606) (lf 1827019) (lf 1827019)) (node (lf 16577880247) (lf 1130538760359821392) (lf 16577880247) (lf 16577880247))) (node (node (lf 15637733513) (lf 878307492130979886) (lf 114362497499206) (lf 15637733513)) (node (lf 57730333745221) (lf 900819985864507422) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876131) (lf 1135019264605585484) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 7674593206973476683784) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3490125) (lf 9002677718788222386190) (lf 10134560903)) (node (lf 33538661720085) (lf 1008913531800387648) (lf 33538661720085) (lf 33538661720085)) (node (lf 16040845521) (lf 918828887621337132) (lf 16040845521) (lf 16040845521)) (node (lf 16040943787) (lf 1130512367651176462) (lf 16040943787) (lf 16040943787))) (node (node (lf 3557007381) (lf 3473789) (lf 9003056024455457079316) (lf 3557007381)) (node (lf 1007679) (lf 1144031961552699459) (lf 1007679) (lf 1007679)) (node (lf 119311441748119) (lf 8855446057362144362542) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129722695761) (lf 16845684774) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15101075613) (lf 10939432990) (lf 135251071254566) (lf 15101075613)) (node (lf 581699) (lf 9298059818845317169180) (lf 581699) (lf 581699)) (node (lf 8389369933) (lf 9371909859828724056118) (lf 8389369933) (lf 8389369933)) (node (lf 16577896633) (lf 1130538761970434152) (lf 16577896633) (lf 16577896633))) (node (node (lf 11745452171) (lf 1135002774548742190) (lf 8707908152260916215888) (lf 11745452171)) (node (lf 128107668906183) (lf 963880277192015902) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852630117) (lf 1080987063388209236) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 7674737322161552801800) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11476770955) (lf 3359067) (lf 7305793436785970806798) (lf 11476770955)) (node (lf 9002857885867424759956) (lf 963880284506996808) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436448841) (lf 9298239971626505338924) (lf 5436448841) (lf 5436448841)) (node (lf 132507057873101) (lf 828747553519894548) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5838725143) (lf 878297595318222876) (lf 7674674279463350894614) (lf 5838725143)) (node (lf 9224227824150015983770) (lf 1144052852273938499) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9076798002144061472918) (lf 900818887158333492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986896979) (lf 1130517868833275972) (lf 7986896979) (lf 7986896979))) (node (node (lf 10773348923200854310916) (lf 139651063988254) (lf 118759604551736) (lf 10773348923200854310916)) (node (lf 1026932878649893058) (lf 819749693805658142) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15101321431) (lf 8855355995265201438784) (lf 15101321431) (lf 15101321431)) (node (lf 1040507) (lf 6789032397843495747592) (lf 1040507) (lf 1040507))) (node (node (lf 1062944631225090188) (lf 963869287243235380) (lf 130857453863016) (lf 1062944631225090188)) (node (lf 8560262138234951729288) (lf 1008923970718318622) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892455) (lf 137999849668635) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 9003056017858387312648) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p35754 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dc614581a0a6df151427b536586ca010c9b2536da6864cec975536b881a11d2975c16d25d54da60a58160a62b18641b383df26294d9e1af8293263a4d2c99dd33b10954d962228382886f110c21b854ca6c713ac2a65347a68e203a9b0c60b07194d7e0a5803f01394ca6994880ea6bb1cec2e947058e0a0bfa421c8d5113616d23dfc7bf1085212642492e687d717bc1f5535b82da0134975c61125d54d6632b86a0a6af0d740148378a6ab1334142810e87d70d941f553538fca1fc29a8c1e105fd4d3e014932aa69b05b4308829303410fae02383eaa69705b430981a0a693236c447859087d70fac1c25347905a21349735345829600fc052534386be183c267838ea6834ccc31648ad915a203a90ec007002e487299fc007002603b299ec14b02d14cbe0038013265d4cee445880ca673172436944e38bae18ca26fc4e309be153299bd3310c654cd63199333871a4cc646988a2a65f052c076532d8426067a995c35d0bca12dc1bc5329905a21341c644ff86ce0f6496544fd89fa14f427f53278e0217e42e9532589720de2991c5f925994c861b2921ca63f00fc0a592eea61f0a4c98748ad905a22b4317531d8c1e13541c742af8c46018c1d042ad855a0bbc157531b806e4bda95dc16b25754c3e0b6930ea63305b414681a125ae18d298bc5cf0b864c5627383a0a627002c0038108a623001c085530f8c0e015c0d042838e861d14086428185060b9c140530d82661dfc2ba83410f5248440ac526b8b0a0e4c27b46a78b121afc3d74111869a49aa086c11100260432351c40d08e116e635385b90d454c2e3028632a61317f40ca530780fa026a982c08b20914c0e1a482a6a603033c08552ff8b6e16e436951d9a3b2475436b91d6a5fb17d4925417f82d600b40f5817ea5f7033c07852f980fa02ca97bc07d013d06ce0ba862503654bd61a2926ea5e70d942b28386905323bc1718839105123ae14b88eb103f234440f52f186ca17f41c352ef80fa0272976c13d02720272461c8d51185076e0bb81db00454bae14681a0a5d300542e952e78c260e361af838ca5cb0d7c02d838ea5c72004462c8bb11894b8612582fea5bf05d431085d2a5bb035c26f84b0a5b716042384815919a205296cc631033e4b5e41b88a290c7234c43152d583b20892969c4c125a32374436c8d110d94b3e36880b308e14b361b283ed259700f41c252c98ba61e1c46cc7070a991f0e46c87c3111e164a963c5550f190dde1ae8376a58b0d7c1c548d391a6211a961c16b02fd1e3e3be878ea583017c03c478d8efa1e3295ec78725794afe1ae85db07760dda95ec7030a994aee12c85dd0062060295cc5db077e18ca052c0cf01d90286050800901494ade3c285870eaa1eca95ac133067203f40ac52b38c92127c37c52b1862619dc3c9479f912a225c41a45278f0a0d1c2c187b30c3a0c7c2b3879f0cae03d2217c583255d10a62148527085d4abe3c283470f694ab62bd813301fe055c955c4d925531f143f944bb8262164c25d8144a54f15ac3cf52a588261e242c486c50f6a0bc433040f58f061e743cf87010be6174a077c0ef001603d23ddc04707011ee600287bb0f714a8e2ca87ab2543239444647dd91a21f723dbc34d0f6d4a7e2f7837e87b71b743008634843b0d9c1ed408181020874059529d863a058a94dc1670ad2058294cc25305fd4a5e12582a8a5274a4c0595295808e03c2949c01902154a4646988a2a51f033c08747b78f0a1eda946c5c50b6e0e1c2488384a51717d4220837e918f07640fd48b591a622d23dfc7bf118d1166229845909da1532734ce6b1cd21532944c7fd11494a1e2fe804907054a164458842a507042400c80b28ffb23543fe43db89ce0f6c1d040d181a20bfa940c0cf100b011413c80f08f831f044024083827a020a43dc08901162c923f7c87b0fdd49fe30f8627044d49f62b2840d0926112293dc185004549de22e9276a4e349c43f752798d5208aa3e5c7ef0f9622342ca527788b608aa93ac175036549ce0678108a4e3239c446526f83b208aa936d25d0b2949ae3c285890da21ed2934c1750c4e06ca933c31b06b122ce46688b2a4cb1e0c3cf526391aa20f2930c8b3119a20fa439c8e710e5497e3f2888e9023236c408525da42e223a43dc8e711ad21de44b887a8f8b1f1443b525b9086222c40152598ad6113a92bc64f0805495640c88d10fcd494e167864f0eed1ec63c287b08007000c00085db06ee18cc928c83d11aa2292927c23b194d493619a833f194d492e32b869ea493206446888dca48f076411352458f8e2382921c0850cc648f2915c3112455490615882f7045d48fe0bb817905fd48f60ec8200a4771e0c194869b0f41487e3be921ea447488c1aa523990621f9646d87e4a46f060c91ac32103f548ce184830518b5205e46d8816a4630da41b5854ca45f091c133522d89521362915c5630ce21e4a913c24b244d48a6184830716bd489e0ec832105fd489609885630289488e90b8830a443129c2a6521f8ac61e4290ec5f90709486e3fd883791a6201a3e4c7c9106d204e4608812a433033c011521791b6236290ac82f2427239c3f7521191da1fde44b87f691cb239c472520f85ce0aa2906c32103f91f1e3e387ea8b3304c42ab83070289165e099857706660562291c5990a46165a905c41308dd) (ReplayFast.packedGroup 6 0x4a24985541f84960d24155541d8a6613ea96bd3c925ae4ae2a0dc7fd114a18c2a0cc05b0c264cb2a0bd3db0ff550560a58162a82700ec03c5411807607faa07c5e92586496c1bc482985e208023d3c8290f4d50362c284f6905b00d4416818088a3207414b444b889614dc228540b8c26016c1099282a8131a4c37954078c4249d2a02c1a302191c263ac84af0e12036a9c8c059272107ce39085d280ff07cc32d807ea8070d0c1ac54018b261f5c44753ff888a0e1a9fec24b04f54fee0f085d2a7f314f42a28474a7ef0d440b353f5a4a216a29f9c2150d614cd630285db26694fc62e0869c80ff01fc0f1462da4a218b29f7c58b02cd4fb620e92bea7d7103422353e98b16058a9f3c5670f314f962fa869ca7c7233c9c153e18fca16629efc13f02d14dc602b9370a7bb0b1c0865075a28202fc83a53a5829603ba36dc38d0db64e929edc8d325cd4f660a6854ca7af176c0d053d58bb218ca993c02f264d4f4e37285a8a7a30d6417382a6a79f17941bc53cda79a2f7c07e8d3ca79b040407f8bbea79704041c753c98422067a9e3c2e505614f1601e93c38bde0e0a9e0c0ff07214efe01e93bd80c601e2433d3310b5120fe14593608c6f1034224463590ce20fa2d4c6370b5218d29ddc5f527594ee603188d0a4830d2492053a9a42605629c6c05304224dfe303819ea6cf176c31853658c3e0e829b0d2e726764c22993c41f257d4c963bc87010eed4a4e02a9292a5074a0c973531d8bb218da98cc5f507054bc632387610ece1c342e952d98a7a151423852b18bde4dda949d2e70c260844941c84d101e067a467c533119d48ae2c086a291cf19449c348db8c4e0e82468c6190741233e29b84708977155c25d48cd8c0e4c62460c03f26c922ee30392d8915f0124978489f80ca4a0a44ec0652525225e1b293a8912b0ecc9c6488b86ca4c9a444c05b26cd221e1af931c910b016c9bf47958efa4ac2293c527085d0516098814482ab04cc0aa415b8266056a0bec77d0f2905ae0b5817c830305ac0c041478262051a0a4c131029105060988140828704c40a1437586ba0dd21bdc35d06f50576099815c82b304cc0ac41578266055a0cdc16d03350e3e1af838e833f05b40cf419d82da06723d3c77f0f4d1eb63bf87ac8f531dfc3d447a58efe1e92441c77d24551e463be879087230d7c1c847938efa1e4a3d5c77f0f5520e61df93248ff320e43fc47ed90721fb23f0c8390fc1209644b88248f7b225c3de4881912e225242fc89710bd1f7e44b87de8fab222c3ea400591160012425c88b10952176460885c90a7230442947d391821f4a40cc8d110311f5e46d87d68f9f236c3e747cd91b61f3242dc8db10b5209e4738826819b239c066407b91ce01ea40dc8e710350c5e45d831690ff22ec467440b919a102a433c8cd10cd195645786548b6b227c2da4857913a16d2298c8890a612156441853090572214298482790fe14c2412c8870a611f5e44085308817215420547d590ae102a18bc82b062d0b8e41382e28f9f209417140cd8faa03323e6c7d7019901ee3e6807a8f7b1f3c03d40058f7a00129a5c05526c14c5e0369316a613016c9a542af86ce0aba2f1c173261105fe2f1817ea5bb0dac96e46a78f0a1a9a973c05b25cd4a9e3c192a68f770d943dd528b86ca4a2a94fc365253d0876036821c8103019c04040db8276036a386c7870e19078e0bb81e28f5f1e143d747b38f0a1eca3dac7850f69054e09c8152832b05cc0ca438186ca0e021c3c365070d19863c486608f3b1e0c3ce479b8f061e6a3ccc7830f310e861b383a084ab05e412a44b186d612c23d0c7830f41487e18a921e87070d941c1437f86ca0dfa3dbc5890f6d235631188d4a56f0d2c95b526980de49a2943c365250d48ee2b5923aa75310f41c1533785ee0bc4154438b8c0a0d7c99b838aa5970d9496553a7877e4ea2102c7010eb10686303816d274e06820ffc1ff05d208129dbc53708e94ed636e862ea7671b0c37b532580664c929b2c14b01d6006404d535587c20d9c27282aea523195c34e48078c0a201c948930aa44f17d49b248478692489a3f5c7eb05c6225c413482d84ae03c2407c82d101d201e0b6835f100e211c0d09355071d4ec6266810ea75f00e4960429b85360bfa9d6c40d08994eae02e8078a5b305b410986dd25b1482e32b920aa653181499453a980664ae49289324a74f4b5c31953a5a66218c29d1c5450a014e86206846ea73f223c435c8db10d54c961ae85db26490e161b28384a7230d7c9c8539d88261a729cdc0d30a994e660b68219033d0de61ae8378a72f05b40d0537182da181c9b853958c0a0e329c9c0af00454e46268838ea65b05b4996538f8bb6180436e8630a6934d24435538d8bb24c2a9c5c60526654e260f982fe8f6f1b443db536389e24d8a450c80f0b6a20b4450531580da4c52234c4690a9923561b3806d09ea0e8244dc6b10b6a22dc46a889a870b011c1c252a38aea4a8a458c35102c111de46a88b088e711cc29f84769173233445c53878d6222fe407882d117d4e1601e80789047239c41182e2a70716042d353818bd6195c37386a0a6ff0a2c9a5537d807201e29bdc74b05594db602d936ca68f016c9a392eaa6f31d2c27e537786ca0e12424c5450a7e13da41ec83d11aa016c424537585d208929b9c03700f1)) (q (ReplayFast.packedGroup 6 0x1cc428184d9095235ba834c3472b0e48845e6834d194e02b46b8834b1a62040c0869069224655bc10990f30d4e4ab603381b2a4430d1c5e6834d194e02b46b8834b1a62040cabf8d730b060bcc3c285a5021a1ebc398958920d64ab422b9220ab1314246b75587868e0d34ac35585868e55fc6b98583069a10342b284932b0a523431b95752b0f1afcab75575aaea11d2ac2c4930aca10342c1834d05e61e140048007016611d4351936529c2169aac1c0472919560634d92a6aaff0d1c9f7557d8d8a174aabdc7cb02b555e624a93acaaef02240a35575a5f201a42375573869a1b043d8535d8e824d72ab8c18303a555beab78237047635d2ab7ccbd0486329aab6c04103ee0652220c435088215321bcc6050bb64c2c01488a51146498c46983790a1254ba415c2d905ae20aa9bfc04d26fd20b63fe882caad7011c1c355698bde13fa947c05f251d4cee9c8933b2849559e13081808db7016c36d5565a4c6554aa93c06d2a4d558e24886a2aac30a2c0d0555f88761a72aaec2ab24d14a0e02d9282aab700d42f492c2aab31a4c04e52e9802e4ba2aabc46b04494a0e3099282aaab1a7404b869ea7ff17d402193fea6674ccc9ea55538bb60ddaa95c3d32a5555461e98f1ca4db49b43c94f1d88764a1a782cf1d07563c12aa7c03901d9553607d87b8827b04ec09e817500de008aaa5d505258555262be815aaa8f175c31855458ac60c543c95543a42a0d52aa0c13902c154fe16583589c233844712553d8272058aa9dc74309ed496e01a85e924b64ee2a9cc2eb02720bcc0b09523859e0d621f4c5f5007a0fa4a91525ba4b60ddaa9bc36708dd538e07194e2aa6b1b0c113553388d6089aa98c1fb0d413ab60898eaca8e715f4a394ea382263a8aa82d21b033d14ee175853b2a413be602295049c2f116c70883c3076e3be2708ce170752384277ed53107860f2477e55319c360eec7084ef988b63be2a97c04f071d54b632b92deaa5717d4a9155298c0618caa93c13b09ce042aa92c5f507ca548e21d8382aa431d9c3ce551f851a27aaa8ec3ef26ed546e406884b0721546658e808918a5545e2d28162aa2b108c1e18376aa2715dca785387a70e067aa88c6c30165543e1998354aa1b02340a3467f8cfe1a2c2e9550b865615bca6f92650e421cb232ec7890cba1532a84c55728d9541e2ba877f0262155c3eb550584f25362a81c36506d2111a396c6890cfa174a392c7250e5a174aa80c68f089d53fe2ab94eaa9fb155ca75925f0b2553ee2ab94eb24be1652a7cd2710a4518ee31d839907f153de2fc943926ee53d604a8152a9e7151429f84faa9e3056ca77d2710b2553b64729213068252dc0ad86a9014e11e29d1c585274611e29b5c49526d553ae1888087028d53a6206844ea9cf465c7f683ab236d53961d283bd1f89538e2ad871702fa4b44a6e54e189ba11c2a6fc32b0f39537625485090989529e2b794a6a9b7172439754d98bf60652a6bc585073a11e2116c7430b0e1eca114c22d05e208a2a6ac7430d4d534e3a187b6a9a301a41d054cf8d1e111aa66c1a30559532e36094c0a9931564a1b54c78346531699b8226a987160ca60c34d0f6952fe2b39264a97b12b406d54bb863e49920aec57d06821cdc0ae54b991aa236c154549da93a2372a5bc3410afa1eaa20ac415010551de06e947682930c440a487170fda238ca5553398b864ce2a5ac55f0f25057608187ad2422057293cc0a724f152ce2c492aea9631d143d952498efe1df46dc481d8f9e207414a4265a4920992a57c197039552b62fd85f70f4152ae33b94a98abe05f2a53c32b24c91e562af8794a94b1c5ca4154a38c96074aa50c7290f394d662f99358a93f1aa43d5549d90da1312a4dc731055916d600285b48d031a3434085d2a9330cd43d454978cae17cc34e5495861e1c5c3c8487790ee1362a3ac32928e9524e0c1827aa9231abc3d5548f849609faa46c5f526ed522e39880f70559522619494878ace1e72a42d45f0849520e187946b0f21520640f87f2a8eb159ca3a547f91ca1eaaa3ec7ed10e151ee0c1827ca8f30e6c2e954778e1e09faa3ac69124c951ce1a087a928e348440ad546f810a198c100546d81be0512a35d24904cd51a617b81fca8cf1aa465080a725e9519639b87a8a8c7091c4115461a8c2109a0a4c30b0ab202340728148a8c321743f4487790ee23b2a2fc85f11c1517646f885d0855516e07b8731055551660d18224a8af1f4c3fa429b86920a6c11753b98bd200b21f1c3e3277148660329218a8ab184c0cf544ba896065232fc65f05fd514e3728630907b121441e54518b061eca9e7c4bf279d513e2fe83e5112d513612b8180a8970264077483d907a0dda416c5e9105951260218380a88f0f549bb54458bf20e1aa21c5dd0059197e32f81e2a837177430086dd283600b2a20c0cf04e203c2a1fc5fd287d50f62fe943ca87f0f94a1ec04926ed1386928837689bb138426e854c8db7180436d543b8b4a14821f3c5ef07ce225aa1cc0472641225e0218896a86f10ac42e882a88d3119c234532d8c1a4cb2a1ac14b260d50c612d9430a86717a41bb54318bce0602a17c24b055550b61d1940ea8571b941d78630a853014c90d93c88c5b18b41bb542780c24dca016c02d03ce4b0aa12c05705164e5aa11c86d10a9508601a83a90302) (q (ReplayFast.packedGroup 6 0x1b4a207c5890f6a1ecc362840e8e4b1b2c39256098e6203dcb04567b8d221bc2b3cc089028559de2ad878caceb0c54abb55b98c9256e2b39c6a9296d104620887f2a44b0c549125415859a5052b1ed63d06ae5056b1e82f105de0c84a0a567189561cf439195e08cc31a0433085d2a82b060ca0a563dac7a059ab37c4a92555581e1a0857d2c0e52dab36d21302a958f6165963cacd70ea47ef56438682590ab34c4850855599e0898e94a1e70c542b190f2accb045c7d5566391c605f2aacd55903f559864729464acbf14cc29b8478acbb017c084565b872659662c2846eac5f0c8401c80372c5d595e076827aacab00240595651aca2327aabec5892ade55f43da56538af60d04a3281032c0d59466b08bc51aca593e19e963884df09bc17f564d90d65372b25c8e10f8e56aab24c321031e03a413d5647a2fe44b408c8ffcac8b017c087546f862a51bab21c1d9044a491c05386a924234844aa44df7ac7237dab20c86b0fb5505613d9415246d58fe1d18632ac7b0c841ac563b83a6072c03081b2a80f0184a0356398d5e5754908d211296d58de25b9168ac6b14540975633812607ea916c509245958c607e8296ac5f48dc17b827aac5b15f495a562b8abe10843c95629813215b49d652d9a5b213e2b0fc24b0322211c3c3961e865f0cbc15c8354a5c74b8c38f5627849a033c13d562586121e42b11c72929bd58865c595d5183d583e354960eac3f092c42383490f1256f2b0ec61d0eb1586e39886a90f5958663248400ac2f1cac0c582809b8712146e141e183c21982b0ac39307f557f635f95fcac271a3c9535611860e55dab07c0a726d5541602b9504ab9f193c3bc48efab9e23bab06c0f7054d582e24a86f6ac1356b4b03d21102b1516ead6945b02b1581632586f0abbf05e4aef559d866a567293cd4b724f25522b01c2ef04f551be90b87e50642158ca3b957f0f260bdca3756018f12077417f419186420644395827cabab15f4aea55ff8d521bcaacec8d711c65674ae755e78e8a579aaf6d5ed19bd1d3e04c874eabfb16243da54698306198c3879468abf7192c0c181caabf307540fe55f7867a056aafac7f10ab657c690b8792a72702c49c942e18ac60c54af8814485330b8414c54f581d253d2af9c1cb00c2074aae6c0ad067a5732af8d245243d502624f9408a4c3498433d55ef81ce03a401155ed815a301aaf5c4b10a9957a6121823719bd579e2c487b2abcb0bdc174827cabc7356407f8bc4abc3093c3864ae5934226942e94ae395c62b942e9466188261982aefc24d0045312e6258233195d1d4e2ad921702f91d3e2b6815288231f74096440f8ea61d3a0f1c40f0822078a9fdd23f27f60bfaaeec237047a307aaedc4990d7e576632486f6a4df0d3493755d786ca0d9c1fc55d5815a056aa9bc3692a6d574eaa192b48e0f1c1c2e946cd8d9a174a3a7c74f0ba55746248844aa4470cbc91155cf8f920d52ae6c57b02b5572e3f29576ab9312449d655c7864e02641005123815a448aae2c327013248f2ae1c6c10de15706081857b02b152d633794b4ab7f158ca7548839106158c92294eaab7b174cadd81b1055156ee39f87490ba51ad635a86bb0ba556e624c86f6ab6f161423a46bd83b207f235bc6b70d7a174a41ec48b1079512e01f944aab2f0e949c552d78c0e4b5a951c77f2545551e2c0959686f30ea41bc533b8c264cea36dc3af0db53bf630395469c2f385c77e54218bd25082a15c60528554f5e1df93d6a66b0ea499a54f78bf253daa48c33f29214eee20693baab6b1764a9455678bce559aa71c30f29c554062b59500a8db0c34a36547b864251eaa07c06502154f2601a940e8f03014c9e440cd826a033232ac7810ca91f3609a87cc8f7b04dc3de407b826e01ea205c36108151f561b087d4aa1b0c44a8655ad8afa56b2a32c33b28c9568e2c095a2ab331604acc558b864a562aabfc3152afd55be2c4956ea44315949105433806a50caa2ac05b28a952562ad9494a69f0f049a753cf80664f3aa55c3132955511e0239446910f0164443556d8bee55b2ab5c5f92ad504f61b3813ca97f0c7ca5f54df8ade537a9e2c3ef2789236e03788da8bc701242f155b38682484c472857d2b5a056439880f709f556c61a686cd034e491aa86c5612a1956be943922703f556b61a087a8a8ef0c542b187e5242e0514a3b921eab57156c0708315028956a60d19302a8cb15e4a3255a78e7e1d2433f55a58b060d2c3d955a3881a124c23a55a18aca12842d354f786fe15b4a7b559f8aba53aaacec57d242623940ac828f0f5155de2b09576ab3715d42c953bba7761122724c5730aae164a723ce491c8e1532accc5650926169a955d2ab02b1565e24d959588ea14dc2d355938af603fc0ac55918a1a148aac7c5932b1b4a843d4545986925162ac5c7290f35562617b82e7030607f2a34c32128d1561e19082cd030651a6a34947aaaff158c0a3556f8d961d043d744d9868e0d3426c957f1ae655bc35f958589361bd2910c40d09261132891c0fd02a913661a3957f1ae6198cac28d6d09b2153c2b48567169e35dc044831521e7051c3f688e30f2541a624d85a689b30d341a384d929aa55ba26cd587068e56146b6957f1ae6160c1a68ca7179a02b41a58d31065a35c42bd810302b61fcc3e2922120d212146ba86a70b4e) (ReplayFast.packedGroup 6 0x91c07e82b72eaf1fc43f987cf103e082414a5755a57a1cbaac0c3292b015d4e19487210f395d4619482feae9f0b1c154574d830e31eaba5c18703955d260fd86570bee1a72b72c30d2dca5bb2ba3c01b002a02ca14bc2b7052d518e19b9462a4ab4954a3647eb848e1faaba2c31b2e855bae18a96eaae870d1ca9156fb868a0c6cb7d567b8c9659eab63c3412d8d5d0612982a8ae7f068c1a49642a76f14cc9db573d83460d2492356c1866a5b02b9dc3dd00f123ae19d96b90e6e040447542058eee08143bc5737ae6e03140638f86ae73423c05d8ff6ad2f5a5c0e45737a09603047fb57358032002c04e5279a426239493c57338e2e156c0719482ae630c6cb884263856e098ab5cc5792d715cbe1c98400ae5b1be423186f0ae570c3ca5a5729adda4914a4a5727857648e4a36572582e605d40e556e581ca5b92b91c23b191d5c8601b809cae3f16dc369571d856e358ab8dc1012e015c6618d9522ae2f0c7cb87422fa4262394aa494b7014e08bab8ac69526b954061b283692d9a540234ac56b0d295c0e0e5970303a108be354822eae270c7cb88c3452a451a5634a87270f3107ce2b592a70f3a1a0c34a81f2ae1f0d0cb86c2c306b15c2e30c85d2ad335a6464f833b19c55c260d19240ae0f1b4411357058c9e0742a62c34903460b0cb8287f711da56b4a5b87310d525312b82c2c3068215f4aa48159014e03dca2c82f72b51579e1a595e6ac4358843f3570380765362a57c17b295d5c0619d873711d65192b7fc70f0ee149be368926eadfb484c472945b05ee49e2b7dc1d9248623a43f89278adf3198c37c56f78af21eb2b7ac5030e621ddab79c66308955bc62f6872eaddf158ca3656ed861a15740728144a94b158c07294a4a4870c542b187e5242e490a93cc34124f15baeb3a92452969570619c95c0a48755fc9218792add31c5c6a95481820615ec14b948102b15b9e40c87f2adcb495413356e391c21f1ca3656e183da34a4b278d24acc7158c18a96632afd5b7e2be8158adbb006c006809cadb758b46fc56d98c7e1d1c1cd86288d9b1b1c36656d78bba0602b6ac47907261292b69c65908f15b4613f804504f95b3e0088007013d5b3600e800f01355b2e2be834102b155261a09548ad934c4c03c56c786aa4854b1656c58b0a48c29b5c6c326d54b662c292d883db0b340f656c3820203f45ff41938d52029c11440e981d2064c140568d8c725a32b60c8ef0f5507b60f68166ad7f077c20a56bda9020a52a38d4b7068215f4a3856bb834e08a2b5cc7370f595ade125872b0e4656f29a8c78926a15ad636486cf0ba55ace2e0869e85232394b39877f067204cc90988e52a920a44053882303aa08aab58c34506320d62148c33b0afa56b4148815883db0c64b4081ecad3b0c94a5054f58ada0c8ca7a41ed83da0b240b3569b895a1532b4bc64f00f159be3f996218fba04aab0dc70f01ba5372a3cc47508e6104ca3c4a9d953a2a84011560b8af21cdca3285090952040443b4df7ad1e37daafacba119c658b464f545b8afa0d0490988e528b552c61a594b0a82b09ec2fd827e93431c3c3bc41eda82a07b44d055dd8e621402625c7310ee12686aee8c4a83db07b4b11816283db058c191969303d920462bd85092cdd07b60f69415102226841198ce0934350540f68811046650540b1832303da20441898ba119c6337c2be867106b20d0c64f8ccf2bea4ad2408d697183d07b6b0c81ec8ea71fdc17141ed934207b414cc233174107b6b0586631342058c3a9832304660d646708ce305de0cb41a183130afa09f413f8c9f0c961de43b8817b01ba03f495a85030e621fc43f988110fba207c0948071018207440f681970531582e4d081630ea60c8cb0548d98d6a117c22a88d8824f1fcc3ee8126ac1708cc1ac8ba119c60cb41a1857d193e192c3b892b50de21cc43fb86a911da1eb24d0d6191342505460f816306462e2c19e8c7d2c421fdc47687f30fba1fd43e9857d0ea602b41ac82ef068609f413f8c3d0316037407e864b0ef21dc4281873102521eb406086a92c165a6a4d0d4150ea6307c5c5833d18fa58843fb88ed0afa192c378961b0ee11d4eb0c875304662682b3bc51506da1304297842498f7072c0e9806124e926863a9968f282a31f4b1087f1242e31ec4d086630e1e59dc634569b8d4a195c37b847b09325a7406441e383c60bfa4d0c753282a08cc32589a513425a6a3a9c163064650546708c1f06265ac43318ba10e1e5a4c1ac8ce30686327cb168ccf0ea61fc2b58c9d713a6192cb4dd69b0de15abe06980ec90bf217c21556ad803203b2b55c8ed0fee564ab54c06502115a9e0219306ad4b1d1415556a38c921de2b50d2f9000e4c1ab4fc7e70fba04a2b4ec07518ad5a6e39587230d695a6619b833f1ac937de6fd8df718115a5e63e8b8b2c9e31e2b4ac23b046631e2b49c34706b15a4632586f8acc71fb4b31568f867a0cfc6055619868e57f2af9c4992c3157a63f1833f24265752657d5e9195d364604795f3004532be657823b1b215a363128770a47348e41aa568b89524aae2bd92aa8e4b1b1439256878aba5a1ab44c55d060e5a1e0708144ad0b01740308224a71308ec671426d8f060c842b794df294e09d4136938902a55a0e07094dcad030d141ac418f8642063cb19567f801e0084076567d8c42)))) (q (q (ReplayFast.packedGroup 6 0x5e6611b823d13055e460b99790af2f022458157958a2e2e0aa77c57729de055a004c009000e02cabc9c5550aae15445b7579182ea0722bc7d1b523aa0edc7f5578d8bea0dfabc5c2b306a9314e2118c52af1349c40ac57878aee53bc0ac57778116021c5855771aee25ddabc2c3a10b8612c2bc1c5550aa62fc2bc0c5552c495dfe2448d9eaefb484c95a577b91021652bbcc0bb017e3faabbbcb8104662e5abbac693092a58a2bb9c53708dd5dc611e823716f55dbe1d0846eaedb0cf4a89576b92ba24ec3ca89789b7f15542a985511b7d5da624c8078a9e315dc19994f0aecf220429157658a2e01d424483ccae2b5bb49a995c0842f0cf40998216ae1b55bc2c4970d0d064a92b86c1f32e2a0b943d95359a9be4d64a5356bd8be61a82093c0f7024d536e1a080fd2d7a58b210bd2131036208c0aa8217052932be2f994db0d3909ae123826a8333058c0cc81112e3a32bab61c31d2e19578eb6195e28ea70ce43a957638bd6492abb0c2c305920952b72d7472dca174ab2ac05d2caa01e2baec5fb0e5d5d662fb8194ae4718fc3bb571d863a5d0a32fc01904a2197ab0bc2cd2c2d58ce0c29632ae033e0c823812120395bf601b92eeadd3006400980b28e0f48c4383854cadcb4ba400e80b2adb711ac23183f8adab162422d92aead731a5c393879aa903091c19c9480ad3317cc397569582065c023a7c3270e9d59de19d96b8abab0cfcaea564d86925bf2093c12702b158c63a5810aabeb091cb7255ed8606099aa6cc04503f522860b688a1033952a61848792a8d751ac6ef4cc78e7a331a964c4ab0a9941c639e84ab09ed41b6387876e9bf31cf43a386809bc35b3c9b94cc78e8e19fa603c4e90eb1083631192c8833308340cc81669027038ca6e41998332058a3a9c7f3103e236214cc2090f9d09ae0eb830b0f9d09a634995c683330c74b8781ed2e220b3c32581992c2615bca6f94a70d2209ac0a98ef903a6072cb1d8039280e0184134426b8c9655b4b6781d3039658ec01b940704d31ddc03c83f30ded066618e970f2e225a640f681991a5237ec6718c0b1aca1df4187821ba24604ccbac419985320b3c3259725063a548c17a82f12e1e5c44b4c81ed03321dc43bc87312c7605ec0c3821b0cc61a4cab6875302a6153c135857d1bf21fc43f987f7102e485c40f88ed0f5a1aa437b8269140e126429087470e7a1982134c2691026236612382b72c61204eb748d628ea70a6418e970f2e22192c167952305e20bd4b9281990ee21de4b1d818704361a4c33181850e625a640f6826b0afa37e43fb88ed0f5a1aa437b8753002603c23a9c1b303a20b561f9937c84d72ed46048cc70e2e2fda10dc13904021bc437c814d08be48c446c419985320b3c3259725063a548c17a82f12e1e5c44b4c86d503da1c3c60387530cc61a4c663857d1bf21fc43fa87f30fee205c42d886b242e204c3ee88ed04d6170c380932518f6140c0bd956d0332054c2a78269191e349c6778d0f1a2e02b40be80fd05aa378437b86a904361eb40cb828d03a201c40964de188f61264b3b8d0284d309a46ef80e31bc1377e187817c833305ec38780dd100a09a400c8013019e323c6938cef1a1e345c0599275015a03f42af84cb20e2418c832906d06da0664466426b83da0c74b879711059e192c603872e84d3377c1358269061e5c726efc2d3048e358ca548d4a998f2ed46048bc517da0c3c15b82470abe05f446e881904ce038c5fb47538272080437886f9029a1154663845f25790a6618e970f2e225a640f6829918fa34a46fd8ce31816359418981d70efa448c09982470ea50a66167831d2e1e5c44b4c864b03da0a642be8df90fee23b46ef87710e621eb435486f1271258ec0ca8007007606cc0e853898b6e17dc63d4ddf863a5c3cb8882cf0c9607b46038ddf271252bea6d86a4a7130c74b879711059e192c603856d0e5e170c63d956d1df2054a6fcd6992baa57d26efc64b0df21bc418e970f2e220b3c0f68c071bbe14d4299872f0b861c049928c7b29b2126422d93130a0214826efc31d2e1e5c44167864b180e1be437897252a460bd409c81ed198e170c63d8ef929b201040a94cc78d6a117c9184c078b6e17ec63d429985322e2a106c20d180e059a60fc2c72b51301e0b1832b183e5c3ca5386852b02198ca6f85f30e1e15bc0f69711059e5d4cb4c8c07271207b4b91823b13a6275c6638ccf2bea57b42e984850ab21fc43a3885b10d6494cb3b8cba980f34946038d612db62b8c6ef8247056e03f43f887f30c7e038c40b881f04d252bc14a4c1fa9be0cacb8896e1183d337e2c296d52b6d307e60f8c7d048237e260fc70f19be5934bae9695193e307c66795f50616038c15b87f1102e099abafc2b704cd5d76123823b193d337e0f68d251ac2091c66f56e186565c3ab26c1ed2e45494e28e9252abdb2e846678cd7198e0d04ac9855901c659343f84cdf8efe07b463c8cdf2bda3494603830b03ae5a3caa481330ea559460498152841b08340b35609837e1dda6fbc34903460d042be95a92c120aa2106c163063a08346fb971119c1083618e9711063a5c3cb709651041a091c15b97330476333a106d6e1063a5c3cb288247061e5a643be8df919be57b4603954902661fc43fb87cf11da0834a5b56e183da2ed4b708c8eaeb7492c32b971eaeb3) (ReplayFast.packedGroup 6 0x3fa479491d1038a179425b8151006a096ca1887fb1002200c41b88b5118a4a1438f837b0b5e16ac37d84170f02422c252846308c2115c8e782130d6606743d182850eb213bc2d1854ca1df1d843ad805120621d8c8199059074644d487781c5303d44d63b0875b00a240c43b1903320b2047489a50ef8ec21d6c02890310ec640cc82c83a721de047488e50ef8ec21d6c02890310ec640cc82c84b70bca43bc01a825b286204743fd8801225220dc462845d0e3e41cc2d58780a1df1d843ad805120621d8c81990ef20b30e8c8d391f923ba58dc0e29147006a50c43fd883720b223548e2861300b61e0499693c8a0b350c43fd8837225a22141458057238a066c22e821127e540ce1d1847b226e13c40e281bf11aa40cc82c91a723f2451c89680350516015ca1887fb106e4cb40cd91f7042211ac84a5059877260b2819d14f0772456a818d0310746191c3b0903325964612819c0510746191c3b09569230d40c61d192b1206255a40288761008e460a818c3e707460144323875b0ec2492c972803d038a0fa4a059059208a40c482b903304b6179c0f4816b0ff620dc44292c1205d502e972803d074601443b092c100f2017405b93f2a1df047487753f3a12a047483953c9a12a118c8fb52e58ec2191c02883a3230d492e1d181bf230f0e148c15185a30a461c8e283b123b9461e1da83c7237d46167fe8ff7075a3fa28c1d1831ffa048c7d55183824a047c86e44f189e246fc8c983b9238945368c983c1238922fe10a860d033e22fc9f95137a26e3f747fe83b91fed44de89b83c70782467a89bd1a7077a477283ec11d1f7540e681c8ffd0756469a81cc3a7076a3f72278c4f1234e0e948ee44f187120eb4c174151b02a451a028c0510ec6191c0a88fcd007a54720a8c0510ec6030481c83e7018e45ea028c7630eb6461c3b0917f22d201440a88fcd269e20ec46980bb018e41f48bd845d22e6046c88384f100ce0a949398841824242ea38dc61325c913c6973914c82a31d8c028875b230e45a42f2876122fe526432381512306071489b8035265620ec4208845106e23143e0864f0c9606fc9e4914d03ca13c48c2940b265a45cc02b88d5305513c641b924b27b61e2c8b9871b08d616ac3c0907c82a31d8c0a8875b0ec61d848bf949922d201449e481e902a3071489b40518ec61d6c8c391690bca1d848bf94991de63bd41d183c107720e9c7e6917b22e6117446a83e320fa441c22d84eb09e2014422991850a9a07140df9137229a00d4996880924c61ff41bd802d2ab6559c20b903903ca42ec0a880a0b05f467c1d391beb05b45a408e9112b05744d488390ef006a50c2c14c4bf21b9609ec13874b0e8a36bac13cd3d0e863512c0dc5051c9158dec0d8ffca93358dc8c348ef91de5262c12d151074e453ac11c5770b2a4a84ad6582198d619dc6de58198912120c6ce5207b032481abe7c3192f9e0d62ac6c5752b19607ec0f8125078245a2c0fcfdd1f9a0e9c08e8fe911aa3eeac0ec2f106b1606e1d58119238a23548965819a3e612dc8d658178286497c2c85815a27e0e9c89d5813863e1e6a9a4c5510ae64d24a6e581181fa0ce4bc3580f8ad2054ac06c5630b1e497490f56f3911e1f9490b957f2a8a0214b795353a44a4d4c0ac580ba8da4d4cac9571b848e5c6ac04c57506120cd42ca888d111e226447292170f9252643c883550e621c3c1598774b00f0c7cb094835aece20d2c02c34d0f61600ea5b92a10a45600628d8162a93b525438b949cafff0c340a257fd867e563ab3cc5612cf157ee16695faad730ca4b5c55678062559aa84c30d2a115afe05796be83c31b240f0480780b6201aa70c58529c153b62be94eca5e318fc978526d8aaa49b2a5cc06d29715f9e18397e6aff71d2c27b576daff627a4bb6897eaff751fc1a097f9867e2502a3fc57528fe164abfbc4e72fa15df6bbe888cafeb3f4c1dd8ff8afe709f4a1c827aafe30c4c3c857ef8aaa155c49857ed85ca0aaabf4d7e92fd729fc2828a78abe30c24af857e98a16144455b57e7a472051abf2c5750aee15cc60257e3afa64ddabf0c0ad2ed95f7e9228794afbb0cccac957db80d64c02becc7e52afe0214190820105ee51daafbc0ad2bed3e0e05d80b7017e3e0abebc58509f15f569af827a9ef3031c0628f78afa301b41d057898022001c04d5779af121652846c6270ba5403e1a092a29f275f447c980c1201d1986bbc908d018e3e4a1c8d331072107762e981dd0cc14236bbc908caf7f5ef47e997bf1ff15f4e2db83a0afa302dc05d8f84aef75dec476558dab1a1652a3fd47f11195f3e17782e504f94dbe9b78478af8305ccbe057cd8ade1e82be5c33525455f261b397c78a82152c237412d80ea04b2be2c3c323295ef6bde91a107564702be1cfeb223e044c86957c182ee07f2bdfc3a91fc15ef61db83c323155eee2a985511af55ee62a9855119855ede2aa8551158d5ed60279334af6707a40f39048af63019c0e857af9fd6030482357ad8232447abd5c5ed0be209f2bd4c0c51f09376e289850d1bb55e9e1a1834524d15e962ab85530aa22d8abd1cf7f018a3f1abd0c5530aa22a5abcfcf831fde108c7e857738a665dcaac7c5752b1d57ae2b58446849b0934af5579d8d121a3c1c355eb85f2093caf555df8646577c13f827d02e657babcdc56d088d)) (q (ReplayFast.packedGroup 6 0xe3474d8e5707323adc146930910730674750821308d63aca1ccd35525ce3a821c6c607284a4c3c778935525ce3b8a143c1b70006083c4698e99050e3d3c767805907190a1e00181b71d320704765803b050e018c41f4287823a3b4a001c1b7038223344529263000617fc30388391e9d000e10788370f0e1e140018287271a067c9cb8207050a0e6445086231c0313d43ac48a191a620dc9969397050a067c103938d0a961e1c2a085390f0a151c45087590c3a227c73448a1899a0e3c44f8e5e87330a140e08399113e396a1ccc20f106e4bac44f8e6e850f000c0db820f11a60a1c1c68ece850f06dc0e088cd114a498c01d82f505f20a1c1548839073239f44508ecd07b24b02450c05f274e3b4c41fc3e100f10e6602f928f073201e241cc1b706ce00ec3c4878702e64a142e98ecd0bf6062c76d93cf25f639f2143c3670f12152c17e85410a7205cc311935511aa08349428ed307ba17dc2fd8ecd1da23b5c1ba8eda800706dc0e0820f119a229493188370f12152c3c382fd0a8214e43c281730002000c14383670c464d5427a820d250a1d642fd828510723b4c766932b1db520e69c6819d040e22747318e5d265639b2143c003000206dc0e0820f119a22949318837050e016c41f88391142084c791861d250a3bec23195530f4e105c9f693271e4239040fb931a91430674142889e90730bec3c382f50f0a081c113819d0c3a0a1494287591df613a478d883926563a149408f24850f06dc0e08003038a083c46688a524c6234c17d82f5050e089c02f803b00f218749428ecd1d9e015472c80010f121e1c3c2817308c65b6c3d384e927da1d64a078ed7004217dcadd42879d9e015472c88a11139000e0db81c1041e234c41b8003050e20fc76780551cb120fe9c6805b1cbd0a1e41f8287040e380402d819d051a3c9a700c2f905ea0aa4767810d11431334962428785f20bd4143483f9dc6016c76547a79da2016c78b400385f20bd40db81c105520bec3d38003036e07041078837007620fc9c68e6f051a396a41fce59017e3b4441dc3dd2581000e1b382f905ea06dc0e082a9041e20dc3c482fb0f0e05cc41d8225107e22849c682131cd6187c94285d31cba17dc22d80031cce107473048a186ce1e243c381731cb2085476c861f250a174c76685f708b6000c76b841d1da120fe0ce8c971cb20f7405f8ed090770be417a81b703820aa417d87a7aa66227a143c2a9113d083e451883b038206dc0e288cd1dd23b544508f1f268e07140db81c11146233476a883b11423c7c94181c51ebe228478f81b71daa38040e08ee90f121e1c17682f50f0a05cc1098211041e08247ac8e650c3a118c41f93611e6a3abc14282870eb2548c2748f49250a3c1c1fc87a70ba617dc2fd8f5706ea3d6a3d3c77b0f0a292454883530f4d4a163c4878702e60d942fe85d286eb177c25b841d06e922860e281b71daa07043c482fb0a960bf42a082f50a7205cc1b38eeb1e0e22847af820d26aa17542fb85fb030e3d247ab8f5b096e4cac1ba802f082e10747268f3526360f741128e65042232da450c1c5036e07047758f0706ba0d9c76a8ee90f121e1c17a82f902e61cc4308828d0552492c2e985d50bee17ec7ab8f5b279e1bf474888a11eb24a14949c21108d63992942ced5051a1844031819d101621fc39c84cd26ca4a3c1f08eaf023a3d22450c2130ca22282925ced5051a0bec17a861f044e3d641098c9707320f8464e8f4909a6048c757928f1d213bae1b38ed51dd21e2417d854b0f0e0bf42a082f50a720be40b985fd07b208342e98f5f0552187c14682271eb2084c64b48cd80761e243c38173119a0d9c77585fd0ba617fc30f84e30b520f6c3728f652a563ce2775c3670f121e1c0b98eeb0ba617fc30f924b07b63c2a925c5db0c653bae2fb85fb1dd6181c76b8edb0dc24c72775c4e327aa3d9a466c2fb05ea492c4668eeb040e08947b88ecf1d9a176ca1584631da13dc69418f2c9dd73d3c7758ee31d963b842ed942b1dca118c9498e5a9e9f18143038ece9dd71e243c28eeb0c3a1b4c36a93671e293bae7758f77051a40cc2ed93611df53bae76790591d99233601d87890f0e05cc1b285fd0ba617fc30e88cd09c63b5c2d483e90dca3b42466c8cd1dd6138c2d486e51e9e4db479083e91e2d3d3e90483e91e7d3bae77895290bae16a43728eea919b4a1402d88cd1dce3bc499195b51ddd233627193d51ee247e47a786e511993dc61f6932307063d9c7b8843b119a1b9479d52859e364f549918f24a4970f6c7b74eeb9dd60fa477251f99e960fa479851cf9e3e3c1c1d58e26a30f176c2ec8f0ca30b184c3c0914fa436556a8a6c31f0f3944de43087ed2a1944d61659680a1df1204337926ca0b3176c1d4930aa073185431081cca067181c319503181c25884b4348c58d5e4a8a45ac48d015a2002401c3130ce249b2400c5770aaa55ea192c3250ace528238fc0e1244a497cc0d46fb868e1eca359c0fd256a0adcb37415180a21d841d1903102a21acc0df915b304a235408e90f88d6740c41d180510ec61d84c0f9637234d16ae81c914d1fd105463b0875b0ec60144818903320b205441d185ab20723f748c988d50232444a2d5c11d0246444c9d790c682a31d843ad80510c9640c43b1903320b20e8c30b83c1074e43bc46a84f11e5a) (q (ReplayFast.packedGroup 6 0x4cacbae8eda809b4f3c73e827101de052c026407b80060014706807b018e3b4203dc0050006383403d8ed3018202ec71b8e59087a4c7c473407b8bfa031c76883e5112e01360608e36800b04dc50f800500f60edc026932880f7001441b88a31012498c50f8607107e1e1c3c1807b01f605b42fe8e69250a082406683c927a505b607d8273230e05b207dc0fb04e6461c30390330c5e0f2c1e186dd0bfd09262ed83c326ad03ee23d80fb1cd6033207dc60701f658fc78e40fba87a0e8c1e98e671e4101ee00288371146287c303883f0ed601ec942824904120b3407d42498bae17647928f6701820f549138e50841308241e4945284133c5c30f93b51e7101ee41f876b000a20dc451880924c6287c8c3807b02db05b41e483c31dfd05b6303863102da1b9477f416d8c0e18c402680292aa6121478b88bb017605b479c407b907e1dac00288371146287c303918700f60f0c319407ba30e3bec22d93b51e1500160268a1f107e00141e483cb07860edc03d82cd271a4cb410480fb1df6116c78540fb81f6178a104cf391e2e05b62358e6081f7012417d82ed1cad03362eb85d91ece3cecaa88f2480f74cb42ff4005907e09cc0268a1f1cca4cb49c68607272e0a149bf82071cde01ec0028f6b1cda11ac792889f10723ad203dc04d143e3994451932d271a3c2c72e846b27b63bea002c04d107e287c7328e6f11560304452926308ee22a48c3937f04124e343039397066e05b4159877b06ba00a4aa99357279e12f4259932b000a031c11d8237046601ec42182490dfa1c443898679019a10243dc80fb0f9a1142066c7bd08560b8c43083170fda050a03dc83f143e39947378029018e2294931932b009a461c9ab84b3097a4f3caa9835d0182230c9bf8209265a4e34303939702da0acc2d784070caa1ef433388210e3a091c3ef930f02561f6403d80cd0f711f7e50f937f107e181c0269397066e08dc3c188d9059e2f623dec7df0f7a55340954655880e217c32a4e6fa30e40ca139c7870f0609ccbae4e6b8bfa1e1c3c18e6984e61cba732c04d265a399473480c71e7139a67328a1f250a20fc30e80c11cd639a473395b51cde3a34ab693d31c893a369e98f369cdf17f43c4878304e6060c7b38e51088a1a92734ca1f009a39949c58e689cd7031c79f4e69a50a187c0638f169ccf1b8477e4e65a50a01249464e638296545a6ffc1131d21287e41f81c3143e37fc7574e57a89e54941004dff859e070c0018e27018e030479a8e4d0236044c7a48e910b4a4cf250fc83f058e070c0018e2705f60bd405d8a1f1cca37fc1134a1f8176287a6ffc0c708c63cd250fc89f1cc920fe00181d10c7e05cc2f88135026e3bd43c48787250a174c79682f505f23c541d58dff055220fc3278a1f051a3b7a41fcedd05f60bd4325864f107e089c7b68213138137fe78a83ab0eb61d843278a791eaa12dc7ba4137800638c209ac7890f0e0d9cb854005826a04dc6ff816d000938061db804f2715239e0908e7c919b049408f8e8c917f049478d48a1823e3a1241fc7890f0a1b4c41dc207250520e6303804d114620dc46993cb2611009601285d72a291bce08c8eb08bff3c6c7818f4d0c3e4a121ccc1191d5d0e36272875886eb0edc1e18efa850f234c9ca420f8bae1b5c317419b9e2a0eac71840038f12152c17e85410a7205cc0db81c10006083c143819b071a0dd41b38623041a4a142fb839908b611742ff8e5b1d963b9c770805325ad0e661cc8f0307763cc22ffc5ff1da63aac7a68f4b0c0e4dc436e821311cd17fe1df83c51d3e3b347848f0b1dfe015c370865108ba22fc72e4375871a0be417a82a7074600ec17d87870a821e142a38f4f09f20dd43ac85fd0706187411386f30bfe3b3c7508f231e360a2c36e8213078a328464e8f170942142c64f45ff87660ebc7698f4d23f217fc36e85d711591bce77383b31dc50e361d19355287a0e322ffc05b110a4cb4759438d9e5a0ea478a419b850e083c00183a30a82151c0cd85010bfe50f41c683a3287517fe1d1943d06e90e661df83c51dfd0a1e1438002871b0e341d783bb1df50e3678b83a91dfd0dd61ba83a907663c0a1bacf1b077e3bea107c003041e0a1e1d1803b2581083e0e281b71daa07047748eaf05160bd417d803b00060e8c0cd8f1f05f20a9c44293ab044a39941088b95101a212c309805b2781066e03180030746504a001c1c1036e071417a82f9041e20dc0018ee91daa0a1c75783751e3e066c9aa83e11ebe0aa492597f686eb000c0e2820f036e4f6c76a419b80060714107883703823ba40db8ed5050e3abc3c3878506ea399410880530f02066c97585ff050a38047af4375838a06dc0e080031dd60d9c10788371dd23b541438eaf00761e2417d854b05fa150417a853902e611ac1138f5910761834109819d06ea0a341068f5e86eb3d647838f490bee17ec7ab8f5b096e1b643798cd0850f015c442828b265a3c7c0cd92931eb1000e10788d3106e07040db82f505f22334452926300060a9c1438607271a0e341ba8057284a4cb472d8eed1dce4e442358ee286eb1e1c2a087850a8e3a6c72b8eab07323adc1ba8ea109f2016c3ac932d0c3a3aca1bac7890a960bf42a0853902e60d9c311820d250a17dc2fd8e9f1d623ad41ba845d1d490e66755828d26da20e21c6d38d0c0e) (ReplayFast.packedGroup 6 0x1c44204849908ee124433c883f0ac6217c44787e50ca9217e1b3836b0a46165428185730aea2a6ca9d8ab0907f158cb3a80890fd21f9442e888f084e20e629585948cf3008400b800f003a19e454e4821811251823efc7e50ac604fca36816913fa0b2cbec47cd86d20d942b885fb0ac614cc3e68595111e485caa286630fca55fc042844f01122a5a3e6c5fb08ee1c4a388c5fb0e211ef6abb8a9688ef1c442d184768e230d948cf465b90ba109225ec49d097917ee20483150ac61c442fd84e30a06147428f8ad1157a12a4b4380e10bff1f9c43684c289c71c4428185630cb6138c2ff465b8e22140c2b1865b0bff223c28e85fe8cb711ec1b287e5242e196a2fdc4090e2211ec2b183650bf61ef43e68abd0fbe223c3f292172afe5514042866308962a5a3efc5030b2615dc4b147cd88f612f454b47bd88121c4428185632e52167c44787bd0a3a199c2ffc5ff0b251ef628f87108ef70cd41aa47138cce5ca455e471188f61bce1b283670cf7193c1fc44bd8aca12f233cc5cb0b8a16f42e796eb15c5199e0f68a068cb755fcaa280850cc6112c32ad5ab152d17fe2ba85730ae211ec1b3836915c211bc35f848d15a916be2898acc89c70c543f292172c5655fa228c48312b910261b384511506138c23d8483091a17fc5398a8911d212f4bb986a90d7e1b0c54889c108120cfc3d544e388a22a0c271856306ce0dac2d785950ae215cc2ba8a7f2a762a422ffc47b062a0d943f292172afe5514042962b0cc6112c53945fb883e107487945e3a48a55122cfc7e5242e489425f921e88a3138c2cf8a7308a229e22ecc70f01ba0b82228c565097a11dc2598f511eaa11422cfc4e3027e003c1b2801d082e022404e8a79208612cc82844e3862a04fc007801d0a06167c53984e3013a0224abb87e50fda223c4718e492a8a2a0c1b29043083a169482545d78f0a160c91844e38a06167c53984e3062a158c53f851b1506164c2d4d5cb111d138e2cf8a7306ce0da42b884e30bae29fc28d8a830aea16a22ebc57106ce0da42bc85a9952211bc35f96eb1511167e2cf85a909c711ec2d284e3150516be44787e5244a038453c45a9897a15942048a828b3f16a423d859f0b4a2a0c2b18593301a223c3f29225097e29e22cfc59f0b53158c1b284bd0aca2a0cb7985928b3f16a4541859f08ed16a623d84e3862a148c44787e509c35a1c53c44bd86d20d94a8184490cc6021487944b3896e12e4170447786ca3c4478a84518b3a48c2204c57712ad0dee25f837a880f195c32d822a87b716dc2e086a087335ab49af419d851a084c0ce438d8bba18c21bad3ff2ad6054a18bc3130ce215543c94273883e496a138c6572e3e1a72124d265294e159c0b2421d8ace4532104c6231115063622d8f6e83174cac92892b8826f1924aeb40fb81f60ec41d58efe81f738741d28e12819b0dd470c83a91c25013632886d70cf50096273943a800b1e1c3c286230719000e17d82f505f2000c00281b9036a00941d1804d0c4e236c94280fb026e389c1de83c11e6a03347a441378746236c31382fb05ea0be41e183bf0776388c0668e1c81f70e8c46d862705f60bd417c8e131e0e0f241e58eff1e06033693b97f709ca5572026c025009a00140dc80031c323c7c1e483cb07863c5c78d943f1df5009607d804d004a3c5c00281b91e3e04dc3c487830182390406686d50dc23c842fb843f0d390336012804d000a04dc0608e4103723c7c0da8ee30412000c3c38783019a062cab885a9114a498c12481191d421cbc9a28f25097e3a120c5c025009a04dc00280c11c82010405d8e5f036a3b8c983814b11410336012804d026e00140608e41008202ec72f820903723c7c2ed8029030e4bdc20b84e10b5100960b9800502da062c0c681870bf617dc313820901f604dc0da81b9043a09c406683170049033600281b9036a04dc07d817302da17dc2fd82090c4e06340c5821d07323ba2012c0cd004a1bca066c0cd271e116c7764025804a046475a40258b52229493193cf004a046473b93a51c6909c677281191d49087610e8f351e763cdc97d86e11d1216a492893ce843b08741388273062f1b8436e845b1ec909c61388ee884e700a41388eef1dce4fd49954271a5f62332104c20901f604dc0268005036a3bec77f8ee10c4e04640928e9f043a3c0a104c0fb026e013400281b502e617f40b68ee31e2e50fc45f416d8f121e1c1b3908c81f7031c09b404d80060134718404f8a3a2922026c04d000a06e40da8ee9018e0304092811f1e6a39347a48e631d21013600287890f0e18141db804d06ca17f496f8e010f121e0c27185a90daa1b941ed8f392abe3d92026c3b7000a06d4026804f1dc23bbc07d818903064164066c029114a498caa98417018202ec71c92f71cb5013e0279335019903ee2fd87870f061cba066c04d1e1a047c08c8e8325023a7a03dc7870f0a18941528758809b0edc302804f26650016001883f143e0014706807b1d9a013476783791da603343b28edc819b0de4769876b1db60f0cada88a51146498c46993cf110e39f474c8045288101361e180cd1da61dac76d87651dba56d44529263009903361b383c30f12152c17e85410a7205cc0668edd041a17dc2fd8ed71db61b849fa934e819b0f0c2ed80290f0e1e0c3019529274e229473e926304e2))))) (q (q (q (ReplayFast.packedGroup 6 0x3b474984bf158e0d6c4904e5786ca3c5400182ed05f200840078e57097e3a5472c80f09cbf0cd4ac74e5d8746396e1b38f2d06ca005c00780790335395e00182ed05f2395c4fe8e59859a09f272bc0031d920084007825704c203c474a4e5386d20dac7b98f750a9939362b68099089d391e4478a55a42e52522cfc5710aea15dc2b9859e9437120c2ca485f8a262b1a41fc0e1302d19b63368a5b0a9e03cc52f8e4d107e29947238a6b0ad6293c24085730b1e223452a84a90ade2444098800f06ca00747a991a7104e106c04e90508cdb39340798a5f107e29947238a6b0ad6293c240854f0a660d9c1b5866d09ee217c5378731143615d419d87a92542163a726c0f314be392e2898a549c8f03cc52f8e471c9639342868a5a9c9b03cc2998a5f107e29947238e4b149e19bc2e585bd0f161a741b3836506d619b427b885f14de1cc450d91ad0aea0cec3d488e9242e4b1c25b8a549c9720fc532878b0b9616f4527869d0cde47ca723c56d06b62442702c6c325460cfc4df483f8b5629241b383650c9212641fc40f3907e03ca1bcc36906ca533a079ce0501e60de42d5800f06d20dac00e8e470b3a1bb4250953914e615343c182ed05f6000c54681fd1322027c33b808b1c9d391e9c18e058b5639424fac35b126d03ce079883f8c9e0de2079c5ab0b020084007959914e638142d18e410f060c9441f8a7913ea04e4976891701e602240728e329c8329cc54485cb0b7a0da41b58a8d0d3a19bca9c8f690a9938162d58a892b3229cc24285810b9616f4007801d0b4e159c2b48a8d0d3a245c04e8e049c7f60740fd4e3b8b06169a702c66f011241222ebc1390ad2175a701cab10f2a26c21bcc36706ca0de4270c49707f111de0018ec71eae3d94a0d8e4e86f313842c085a70b5611dc524815f122e003c00b807906ce0d9400e856514f259fc539809d01c2022480d901f203240841bc8f7a89c3380c2d584771492057c48b89570b46381441f85d70f062a445469549062a1fc43f284e09c0b16ac23b8a4905d60bcca914e038b5611dc524815f122e003c00b807906ce0da41b2836b003a029c2c084710b46124c539809d0112391c702883f1c0638fc71d83791c9538161b383651c0a390471e83791c9911de2d58367002e003c72b847b1ca620fc23b8f2d1eaa3d8c03c83791c61394e007801d0272245c2498a73013a02247294e578b560d9c1b4858106f611c435480a7116204e42b485d712ae2a44199921089c316ac2704e518ace15a4724ca8d06b6245a71cc72f0ef138de18c872e9c6b25cc05689dc9c4725fc05689e8932b26545528677135126563378671132938661a292d495a30d9456883a7076646aa568c36706ca464c1df91c8956f07a48c24a9b949e0db452a4a1f83d2453a2d5c00f0746005c03c85aa93375d9c47048f1a73e130a473ca17126e0394bff48cdaf7a0ed41e583c12319230e1d383b31fa922fe2c486fa91770d6c48d45ab86ca0d9c2d548b586ce0daca0648ab95362b543378ada8cdb162433648a9877e3f8a41fc36906d620fa450c34306b25c5c18c8931292a2412445c57706725de2443c5131241217e1b3836b2ff5215e2b295028ccb1944930437b8b0254da1adc35b06f613c6332836706d20dac27884090b3616841d28f291e5a1532278c66506ce215c2788f51074e3ca242bc66506ce3d541d38f2c89e30d9c1b4836506d613c441fc5a30fbf16742a6466586ce0d9423b847b09e2142e1b2859b0b423c5478892308967486ca18437b86b60d9c1b284b306f6140c278437b86b60d9c3ef837b077a0e942858fe886f71f7c259837b09660d6c1d180170cca4dcc41f884587563fda41fc4b306ce46fa3e0c3c32cd51996259835b0042005c0078365003a2af41b68a9d0896198cb25954486f70d94291888f0fca485c33292252afe487caa2802b010a1794331844b06f621143e0817f22825bbc4fc81832b7e26523efc4b306ca467c1b3836523260d6c1d18365076214447ee450b87461442259c4b30a162af22f1c5e324491f36125832129251956bef950c8a1711ec259850b111e1f94adf899b242e551433187de8a170d6c2b185230b2a140c28585710aea1952388c8212ce9144600b800f00f112ce23d835b096614442918679911e1f94ad545fb867a22d225ec3192269102e2b194852a890d6e205835b0e2512ceb94866686b717ec1ad84098b4a166c2d08f431e8a48c21adc409097a0d6c2fd813f001e007404e87110f9a12cc33c47cd8b464772388c35b0e2212cc7aa8f510b0248c2388c00f027e007420484bd013a17ec33cca970cf20224251904a8cf35bac561466d86ce0daca9d4297848e0a5a205c35b0bf6158c20585230b2a12cc2b885730aea140c32ac36706d62adca9d8acc88171954205840906ca223c3f292172afe551404286632ba119561ad8655111e19963f292172afe108caa246558bf610242b185230b2a140c2ba85730ae20d9c1b586f30932195427b87432dd62bea32ad6eb15a9167e1b3836b12d254ec4bf440b8bf6158c20585950ae2217a205c35b111e167c54b435b8bf6102418a856302621df41ad84770e2212642488679107e23c455286550ae216242c287cd0b2a49b45588a9b12ba2234336866530460d0428284a90e661cd4a89882710ae02a420546558bf6) (ReplayFast.packedGroup 6 0xd942b592310a76385c7828e10829f08d422f847b0de6140c0a78523138222320a7ce490b96171422f86d30de61aa4248814f092208d423d85030b9616f4291888d111e239490b87bd0d3a16a409c831d24623bb40a6923c8b5327d42d485750f5624b448d893105a252d23dece6d02c5053e724823508be11ec2e285cb0da61bcc28186a90a46223444788e5242e053c7368168829f08d43de847b0b9616f434e81691df604e4918814d029e48f470189950aea1eac16887929c93117c37986a91c9208d272dc3a30a220332724c7830a06172c2de8e5b1cba3924248869d0b523bac7334e5b88f639c42488e5b1dcd39c63c185cb0b7a1a7477840cd819a473a4e0c36706d22a44a76895691cf0cd44a847bd9d6a1e0c52f46f39dfa1bcc2d587bd11ce124448b48e78f7a1bcc2d5835b11ce124454648e781e608d42ab87bd0de616ac3c1856b11ce117c23186d1092248c44e08957015a39c2473c6f308f603cc11a85ab0d52124454892a30682255a3decefd0de611ec07982350d5209b44738ee51dd23c342ca888d111e23943f287bd05a21eac5664f0d81e608d42ba8acc8b530d6c136847b13ea2aac2ba92a30b2a0b442d44ee99dca3bf437986a91e1a24da473c0f3046a3ac477e80f3046a09b4379847b0d52172c2e2800f003a1b4c22f8f0d12fe24dc04e85770b2a223444787e511ce53fc7748f1183b248da786c0f3046a11ec4ae49f593ea2c0277ec6f308f603cc11a85ab0d52172c2e285bd02723b94369845f1cda3b9c34e8a5f1dfa48c40a6814f1e06144c291923d1dd93c0e566900f12c52b0e561866f152d3bf607982350de63b9422f8e6d0d5216ac2e58ee70b7a1a7423d8ef09df729acbe58b009de3297c7758eed0b2a3bbe2ba857712fd3bb6446888f11ca485cbb594b71c062c02775c00305f60bb40fe4ee986ce0da44d894ed12753b9e736847b0922275c5448a8d15220bb417d80030aea200c4c8809903f52b1e56d95cd13c5272e5618ac713953b960798ee2958f17ec5634ee39d6208d2770c36906ca15b404c84488de703cc11a85ab0d520d9c1b28eb10de619ec54846f39dc203cc11a859f0b560d9c1b594b7068223b43fb815901ee5f5c379959314fd3b862d5836706ca19ec4ab4edd8d3657aa76dc5cb0b7a0da41b296cd0892112c76cc56b0d3d25761368575254616541688341111e23dcae5895c9d37123474d4ed7823e429276ac9c50cde278a769c30929693b3ebee92152a1d3b3616394cc9d971554c084eb7863254fa75ac54f04da04e49184eb38a262b0a758c58b02ce162cb8e81629d37120c5524e9991fe0d6c4f14e918b120d9c00b8369003a4b3c2374e4d891a12245444e3f891a6062575c36706ca2baca7383a915e30edc7e84aeb86ce0d948c487c1236d2b961b483650dd61b9cbcd40b38b1202ca571c59110ba224a55ec50d01fe5e1a059d4cb06ce005c1b4801d01651e7e3cf835495435604a8040b38d7e02cc23c4a9d8fca5a1a493c92711ed2a0e326807894bf15542a98aaa945f038c3594a07a4e216424ebc1390ada48c2493c35b12f104ae06f812a84db155c2a9891a80ff01fcac096e10b7a003cb118195059e275a03fc667294e15bc19581390f06172c2de80210b9e1a84493815300fe07dc136970f04aa0bfc1ab89d7802e171493a800f2d2e31ea136d4a7065615bc0a981f7027226941ab826c934b580c1ac49278cce529c2e585bd0d42537c195814b0042003c078880504ea38fa333c32b0ade3a640a98021001e588c07842458d1e529a11ac66704ae09140cc8021001e007411a856f0656529cb098691114f027c3f5483386521a443cd43798ad60de2262d6ed28fa131211ac927046a297c12281990b9617142de800f0b9e007411b823d13ae2b940ec958106521a4404e8200848b09143334373825e1f744198354848b091452f88a715d60c2415d837306a925bebee80ff2cdd229e199896e902b0aec1aa47eb81e2054a318c36906ca1a4c72643739062485ca4a8abc848b09141678235124e0c744d282332d02275a122c199046a249c333835103ca095c4b78aeb0daa3a442de83670042005c00785cf06ca007455e872f01e21c5c3a790cd21862a741b683731506193486f86050c62229c40a8245040e02b4059905e8e271a44a5d4235859e1c4c575831f1d36281c1868e91046a066434894bb0a9e05143f192131d6508d675889d70b9617142de85cf134a1fac11a8ae28fd73ac44eb81d70e262bac18f8e9b140e0c3409898072d260d645508af1065a0d0ca86877f0fd628ba759d6932e1e2bc4517962d12dd3ac61a28e9b140e0c3409f8e910b7a008400782cf06b20c7c18d8aeb134a0654b668563244a021c3f688e301d6405c809825b03d205f2755c6910d793a7e010800f01d53a6e12b86669d33003c00e9807013e3a4e34894a69d232af407186669d1b0cac0a94e85857a500a734c3191cd13a0e125834b2d4939be3b381ce9cdb1e0c09c856f246139aeac4947a9cd3092c15e827e9ccf246c49885cb0b7a003c1b2801d01461a9447c87950cee23848d690571102107c291432f86120cba732c343054d398e32486f885030b340c182809cc3497c291408d922e29cc04689909cb30d6c0708ac69caf0cfca3f40ed8042003c1b28e57246204e41758f110f3a)) (q (ReplayFast.packedGroup 6 0xa1e4f18233135909b62a1826d0aea04dc02a86a9050e20fc3338a5f0f4d20fe2a1826d026e1aa44ae483b8a2629e2271c54304da15d427185948f7b150c13681370d525e84be547a7aef652dcbfc87aa8de72a6c5244543890604dc13680550d8627143548575067e1eac47687f72baa114229dc483091229ca136c055016604dc558848300aa02cc29d8a6f026e2ac42a9826d001e00743d3904b013a199c4bf85770de6165444792170a851e9e02a826d002e007405b9511211d1e968cf8845237d14ee02a86c300aa02cc3d2426d80aa02cc29d826d14de1b0c3d2c23713d11e665588e0313622c04a8694a7126d138e02a86a9111a2394271426d8a7604dc02a86e904da11ec35497cb1c0914ee29d813700aa1ba4136847b01661aa42ed879925460d0419d894a8f3325fc379c5770bb6290cbbe85948bb70c64742426d94be529c13645439602176c50b453b80aa1ba423d813701661aa429d86f3294e09b4be58937142e2b3428985428de70d4402a847b026e02cc3548a5f1df60c24be58a1705761bcc1aa83310d8627a2379c831242e176ea4a8acc8a7714ec02a86eb0bb6140c56886f3026e297c02a86eb08f602cc354879909322a423ccc57525461654168888d111e239490b87a50f221cc483646f3826e297c02a847b01661aa4580900f12f1176e29d847b0bb6150c1ad8a108bb704dc29d8a5f0bb624144f8805508f602cc354831d2e1e148c44688e50de660444bf833b25451bce52194b71295176e09b853b14be0154375847b01661aa42de8021001e173c39780f11e060d9c1b280e3218e434487190e907521c5c24c8a8c8a77015437494a71d3e14ec49089051222144c071971730264374485876b056e42ea29dc13700aa1ba4a53826d1d3e11ec05983650a76285c4fc89fd0aea0384289883f218e108c872453b826e015437494a708f6003c00e849908c6027429d85030a873984a84453b801e005c03c85ab14f2144c7c942878d86015209bc137082e015436a836706ca1bcc572853b233e46fc8f185430c0a176c9b3862d1146000414346f380aa2a8409b805501661aa44fa85750de6155c951859505a2223c3f28e5902891bce02a80b313ea15d409b86a9126215549518595066a0cec44789111216485c49082c5114114ee24a805488e301d47ee84711fd10de62ed80350c5904de02a836906ca11ec1bc853b088e5e6c09b460f814e51c209bc055016627d42a7847b00aa1aa4307848906b6245c09b86c30a06395c47f460f88f6015435486c30912278c546833f28fe140c09b453b80aa1b9c349866308f60de405986a906ce0d9429d8b010aaa122454883f90d86140c711976c8a77015429d88ed0fee183c4bc95d50d86278a307c53b11da1fdc474921700aa15543c983131276575436189828a7715d402a86a9296e1eac19f86c31281138e3d58335067e1b0c4df44718752400a236c5cb0b7a3b64350445f932a2bdc4d686731555088e4e5896284432b1c4bc414f8aee164202ac14f1dc601520a7c0550de6169474840558d52172c2e2836706d21b4c103814f00aa117c111846d03ca3b8427182350b02159423882210a7616a6a9c923089c724b44b98afb0682155c951446d8446053c22f897315f61bcc28186a906ce0da423684710b02600c11a4223829e0da41b3822308da11c422f858515aa25cc57d83410d525aaca5b446d80aa053c2e585bd06d20d942368edb2f3639b434f42238b8a172c369814f08be25cc57d805509c6088c110964289c73b84496836706d20d944678471088e160434d823515ee138c726445f80aa17142e586d3029e16f41b3836908be16042b2885708e2088c110953924621e0c34f8ee1124e590c4fa453b80060d9c1b28ed10f4e3bfc78b91410c2600d42f4954a88bf01540a786f30a061aa411a853b08be3b8412089b08a7712342d498030a7516a61b483651db6148c44688e5296e3b74493453b9dc2090449d445f86d20d9476d8edd13e903ee07d8ea080ab17142e586d3029e1bcc1b3836908be01542c08471044214ec00b800f0a3e01e42d48a8914e6121420445a995d611fc2458aa48a7754e400b800f0b520e8c3b680790392000c29d45a98a3e3944720453b8b4248c202ac45f0b8a172c36986f30d52015411a85cb0b7a1a742818e9b0a463bb40b381d9068a0c6c1ac81c303f9015611a8e9b00a9121e1a0947e80ab121c22f85cb0b7a1a742e286d3029e0d9c1b2919f237e478c8f385db00aa14ec8aa40558c0a088484780550dc24d0229dc367107646fa243c45f046a172c2de869d029e121c29d854386ce0d948cf91bf0752478a29dc14f0b8a172c36982070de60d9c1b28761233e46fc8f691e70756183c7fb81bf038a45548a0805b143e067a243c48708fa2a9222fc5cb0b8a117c2c082350b0a15c42a185330da6053c37986a90a06172c2de85a90f7a0ca419586a104da1e643ae853a8f7b140c3ce875d2f4214ea2d4c7830b9616f401085cf068a0c7ca5d86a103b20bfcbb083588a770d9c2c9888d242623942d48afb156214ec24091be8b5351fca5b88e68a772bec5378ab112fe2b842cb848109aa47b222fc7832a7248c42b387bc829f1bcc2d2845f0de639240a783a30a22129429d89d7046a11ec281836706d2148c44689f529da249a29dc6f306ce) (q (ReplayFast.packedGroup 6 0x239490b82210a161024165822301da1e4c3c682d10e1e46b484c9207096e388c1f88c4b2b1d03b6066823501f63a6c2798eef14be165444688e5093e138c455850501d9142e187949515861e4a204c0fb019a08d42048a0a89e7033477144f1819a08d4777848d09e223dc4bf855706d513c60668235067a02b40ad9213111a12342ca96390aae24da271ced513b9127e57d8ab10cde2c0223bc47b1dc100b61a1802c88bf0af494b4409936e285c1bdc57529210de6246836b867e2312143c345248d03ee00b85c5003a0c6cb8780b324ea015400782cf0c961bdcbb481d081675cc400e40a38aea286a00ec01d06f100ce28185ab107500b615e942e803b00b42b786670b9616f400e86a1297500760168e6d0ae2033400e847b046a0dec2c485850a425fa42d585231522255c53f888d068203fc9d4402d806600b44708881019a08d4bdb801d08f6165429185030b3d00ce1b58032805b172c2de86a50066033411a80b32f6e007423d976b0aee165444787e50f3208d4bdb847b0aee1654446836706d2126401694ec8067033411a801d00663ac405189d7046a124407d85850a4216aa051c0cd046a3ac4bdb801d08f601542e585c50b7a0da42e7845f08da5b941118cdf0a26028c29182870812223444788e5242e03b43c98313130511b61678451868a0c741ac402d846a5edc2b885850b2a148444785ab242e00b2225c3412b2510264d8823313d10dee248801c86d7125400e435b859e528a16ac5552fe109b6324877681db0cfca4889731c6a544a051c5750ae62b82046c31f2a4500b64c88a730f2a2a3200ec01d0b9616f41b48365005a023476d402d85aa00b2046d79b0d3e0c7cb88807e805b00b4046899104822a22046c08d0b5600b400e80cd046a172c2de836906ca3b6c726856d063a5e6c57595210d3d023600e802d011a005c9b9408d86d20d94224846d089500b601680cd046a1224288836706ca1e92016c0cd046a02cc00e980700660da41b2899115222a342ba855506260d6c48b979b13ae198c3c988e1110215541b3836b0b26140cbf588b509e65f5a00ec0cd046a03b429d836506f600748cc8367237209b4076802d037e0232016c37b003a0d948cc80a3228217a402a91e506ce46e48a9805b08a24cb440487fd005a1024824445186ca0dec00e919906ce46e4076808c81470dec00e836723720d948cc826d01da0714046cfef0756114200ec0ed04da172c2de86a10d4a199c00e85ab063e01541b387672ee61e7200ec00f003a028c046904a84db172c2de847704da1a8223bc37b01da0d9c1b291b92332477c1d4845194e62644007801d013e4c121bdc66300aa1bd4331805506ce0dec22f4409a63611ca076c5cb0b7a0b5435080ed00aa0d9c1bd85cb0b7a1a8422f91e686f75dcca5d42d58c9a09b2076c36700aa11cc053836908de16242b880ed0a06033411a8e9b08a20de43338a5f05a90de6066816285ab544c2c98341111e2c0490b8e0284db015437b40ed86ca0d9c1fc80cd046a193474d403380aa0d9cbe387830f0a033413680330b5608d407680fb88f612444c88a8d01f62a42076c78304da172c2de869f01da00cc2d5805506f6117c23b426d8932125401985ab0f062a344c880ed0b9616f4352837b14e619dc20440ed85da150417a853901da1da41ac40fb8aea200c54440338a8214e4019876701d900ce13680fb0f06172c2de8033092a1a7a019c26d082e03ec1b3836509c6396c20b800300aa0d940198f0b1d823c1c36b81e91352127c4c84033800601541b382d500663c8c76186d70c020de216ac5e100063d6476286d9286607a43324033802e18142f086e106f218b400180290066382c16a8e7889c7000c02a836706ca3c847b28ec71e123d5c36e860b006a17a41d4862c84db09b402a85cb0f0616f435286f105da0bd43b6835888130d9478483671e4201547ab83a908ed0dee007801d013d09b62e587830b7a1a9422f8f68826f1f0c3c940fb80aa5f22079c3af07923f3a066c0550f7a0dea02ac137046a09b40af805501f604dc11a826d0ad204e441f923101e60d9c1b28f151e5a3d141d2851f1491015607d8137046a09b42b48139107e48c402a84a3019a292207dc0fb026e08d413685d701e613c428f8a9081f70cd407d883f026e08d4136856901e61aa42d284f10812142c076870f0f1e235c47284e3296e14644ab478f86121e3cb128663083a156c42b8a96907f04dc11a859b01e516a62ad84a901c6527207dc26d026e08d407985a9026e08d4079851b0a3e166c56d8a8d026e08d4136856902720d9c0108017001e0d9491880cd12f2042c03c80ff01f5033602a8367002e003c1b286eb00f203322d4c59b1cd903b60768e5284db04dc11a826d0aca015425088570d260d941b496cd089109b62d4826d11762aaa3dec5a501e509b63de85a9026e08d407985cb0b7a003c00e85a10b3602743d386a52a7248c4044836504da393c20e8e3c8f7b16a409b823501e6003c00e85a10b3602743d389310b9616f435288f92a7219dc0458e4f24611e9ea9c923105da0bec00181fa8b5304dc11a80f30b3616843c185a889c752dc3d5857912d109b607985a501e6390c72285a10b3648c209bc26d026e138c2a987bd149d138e13684e28a870084007801d065615bcb118e93114d) (ReplayFast.packedGroup 6 0x12c77a80031d9201ec7188027051a4bac40487fd28623dd4147806d1e5a06749b0428f9dea01ec718820982323af20ced21d033501ee77a82fb0a820bd417c854700f60174030806300be39cc1128edf1e5a3af4153821105160da47bb850109aa327203dcef505ea0be403d819d051e08243b081bf05510a3e0018ec904b61d9c7ba4209833a01ec0018ef505da0be43b3827d001e1d847bb878905f2151c0df92f12a3e3b7a0cec00f00f6000c7648ef50f0e0bb43c282f91ec608249aa8f2d0c0a0e3c147875d033a508413e8f451e2a1b941d78365007a34144f98edf2d1a1be43ac8cc726310e3e0018ec904b61d747ba428f801e3d8c03d820926aa3cb430280031d923bd417682f90eba0674a10827d1e8a3c5437283af007a34144f986f92b4e4c62104cf6300f6000c7648ef505da0bd41ac82f91eee1dc49918f15083e0824155828f28423cb431397f6851f000c764825704b23a5401c92fa84134c8c78a860300063b2417d878705da1e0c1c78e950072082412b872f01e217cc0678f6903fa3af40f4828f057630d2104c0031d9200d42ee82fb05ea08240c0438f80063b242ee82fb05ea096495d8209a8421ff479688a524d218bc93b86e51e8906760018ec90bba06743fe88a50c5e41643708f1507d23da20cec0031d924aec0a8d37d1d2901ee0ce8edf02a21ddc03d8175084605b20a8c19d1dbe0e3c0a8819d1dbe0e3c03d81751eaa1e247b183bf1e2a08243bc438f9eaa3bd420e817500f605b42ea88d5071e108e2f68772871f3bd47bb80031d923d8ca9488a50ffa510c95d8e55268a3a5203dc00f02ea3d540018ec91dea0bb417a83590f120bec3c385410a8e3cb41c7842300f613dc31282a50ba606fc3bc85f30bf23d8c7b481fd1e2a07a4a108c37056a310a03dc42300f65822211cf551dea107608e8ebc871f003c0ba87890f0e0ecc1d38f631e2a186c2f785d2833b3d5477a819d1d7a10747968885267620243fe838e883b003c75e8ef505160bd417c8197054e1e243c3841d0c46108c0a88647143a174a211c197083f000c0e5441d832e000c2a0854709f623440e5419d832e3bd417682f506b20be40ce880b10fe107446a8f77055218441468777001e1e243c388d10c32133439c86fd1eea17b42e98a190c96090c519441d9dea3d540ce880d109620243fe8f2d25ce0e3e0018ec9075a0ecc1d38f451ec63c541f383e91caa05fc7b443698006325c0a8963a86cf18743c387850eb213341c783b302a23d8a0cec19d1e5a184c98494550f020a14103889f1ce5067646a8f770c2206743c08f6f08d639ca1b2c0031d9217743c3878526aa3cb402d86db1ede18740d09561050a301c75e42e99e2a3da40018ec905f6152c17685391caa080c22781eb18a508d615d8ece81db03840a140cd801e08040fe807d24f5032ea9c884680ff0e6c9d1405585ee0ba413d404f801e17dca96403380164c42015c02b0066411c20e903c8067108421191948057475c826841f234500862898c6e803b182429786530986130435880cb0dfa22dc42187b90bbe00ac21440178496516a007c00f019a08d2007c4f3001e221c0078017003a11dc1218eb2803b005c0078eb10b5e00cc281885f2f6e193c1b3836507f211ecc044017801e0074725400f89e6007400b800f06ca00844888eb100aa29ac2aa8369111a484c027866d0ada118428e807914921bcc03a8fdc809f00740108eb100aa29ac2aa8369111a484c230801d09e6244409c96c5003a3d5472e804e80ab007475884f3122239b423b8a65091a148c44692130b0a1182010c4f300420154758893708ee090c57d405580423ac44fa8b0100aa090c11b823d15f627a44d8973d0c62290c558832f090620d2010c021047a03b44d6807f2f3103b627988f91cda11dc4d4848d01da0cd49098585133e564c49d44778656584c2a1407f866a1554184959b2b1e226439887c9065e0d544c482b30576068c1a49297130d008619a8243046e008423b807f111e226490b87c90a16278c2aa83092c4a1e4c1aa870f0cc60aecac389b68a170154b9e8575111a22643e4888f242e484c19a850b147a155418496250f260d5438786630576561c4f6450b865e4ad44bc447789e6015474c97ef1262566cb9e889912161f2419740218aea13cc02a802108ee2234909850b2cf624b2285c0551d265cf451b92b512e511deacd85230aa2248423d8e931dc23a6a03fd59b0a4611dc52f402189e623fc2ba87a31d2627742468523111a2394010807e86d301541b383690b26148c2b8847b08dd13ce2c5801d27bd13c6246852289c74f84447449f86062052230c01d14de25442258a5a88131d2c7664223a9e20854a3f40fb8b061eba059c3070ef501fe4bf949112810086909836706d227a41a094ed2b2616144e8401d819a08d475880b3019a007402a802125ea058c2b680991dc211843d34021816603ec02a85cb0b8a16f41b38021002e003c1b485cf2dca11e4239858508f61244085807900fe25cc71a8ad5151203fc03a8f8a80ff033411a822312fe27a42fd84f100fe2c02111c0cd046a08ec4a089d104430d04ac9850d29f103b64468522816703340b180cd046a03ec74d84f31dde01542e585c50b7a0d9c1b485cf06ca02ccb72807f08e6337c52f869d094a1654446888f2426)))) (q (q (ReplayFast.packedGroup 6 0x140268f6f00f6213440781bd28323b7a03dc71b037a3b7a026c0271ec6009479680050c2a1e243c281bd038e3b7c718861300b61c6c426880f033e081c06386d30dd63d12013c0251e5a000c76485dd004e3d541d9804d1eee133c1c5404d809a3dbc0128f2d004e3d5400283b30c0a000c76485dd0ebe18cc7ba88a511461ff4469956727224d2c74a8ebd1ce6033c14f8065100e043c76f84cd037654bc718404d804a3cb40138f550766181400287870f0a013476f862100f60a740dd875f0eb238c47ba84cd2a5e4cc444a407b801e1e1c3c480251e5a009c7aa804d1dbe4b7c1d9862b000a0acc2a087830a8e3ddc27b84cf1b5a1dbc395870f0bf234046d18f15096a12e4a418247058e34f2026c3b300063b242ee805b009a3ddca9493312685013602d80031d920ecc30285dd20660684451828511a60d9a013c0050eca009479680271c620edc0018ec90bba380498540279eee001401381bb004a3cb476f805f000a000c764804d00f63c549b98e55282e4ee203dc05f00063b242ee93231eea56d440388a5019e1ff41068e94809b009479683a904123c52013cf77004a3cb40018ec905f60bb42a082f505f2151c75e850109aa009c76f82b111120a4c1d483af1e2a3d141f481fd1ed207a461d402783760012012c00502a23d54012876d1ec500960a88f5500f63ddc00280031d92177430180271d2a08343fe88a5004a3d14372862e804b00140a88f55004a009c74a820d0ffa22943ff88b300f63ddc22d8f6f02da10f40268e5482db180c0018ec90bba1e243c1862f041e1b549f28f68809b000c76485dd082e10ec7b481eb0099009e0018ec90bba00940a88f550a9614e4a2385f50f763da420b80271caa11340f5817f0ffe22cc026818c804f00943dd8027087a3d141e48e31016b018c9b9402780063b242ee802502a23d5403d8f77000a152c29c80b503363af40b6820d1d2a511c2fa87bb089a4cbc9b9814b1c6203bc013944c82db1fec3fe8837114a4c3cada8edf1eea05d42fc816c841b000c76495670ed63dd20cdc1511eaa009403d8f77000a000c76497f70b6e1daca238f751d2a56d49449566816b09d4718819b1d7a599c01287bb08ba10f405a419b804a05447aa97f70b6e117444b80b59ce602d472a402582a23d5403d8f77000a3c54106819b1c6209cc3b68f63051e009475e428f8c06000c76485e9006a044c74a8633114a498c3fe83772ab6060404581e504ae230472a4273833638c40638f448337083478a806303363d8c13a8f4500063b2413993731ca909d603180031d92116c9b98f6f28363952106cf15041a3d8c1e183bb1c623d1403193731caa02dc22e8e72841b05447aa876d0009066e0e3800482a301ec7bb854105ea0be42a3850303363c540a88ebd09f6134c46d8edf05620a4c69e83bf07823d8c1f18e308317071c7184151801e01b403d8f770336062c7b186190f121e1c32381510ba5062e0018ec91e2a00d400287870f06180c1df818b274e4ae47ba8e95114a09d4067882d007e5a641744209807a4b020cdc07b0336186410685031d7a045c147419b8a0601ec7bb80031d9215042a3819b1ec617741049529114620dc1b28ebd09f64c3c46d8ede86cb01ec0cd820d841a38c42818121051f3a5410cd4390edd08360369384841301ec7bb819b1ec6180c00283cb078a38c47a2845b07d211747b78f691ce6083c0dd88a31dbe20dc10c8053033d066e007850300f61e243c385410a8e17bc97485d3074213ec0a8c01f000a0b1c084407b800a0acc03d80511ec501ee46a8ebd000a1d947aa807b1c6206ec76f860700ae05441e283bf1e8a3c5422d83e908ba3dbc7b48e730ca21b5c10c938682a3001403d8e3103763b7c0018ec900c6177481988a50ffa1d7c7ba956702a101ee46a8ebd000a1d9408d8f54800b3bd403d8e31041a3d8c002819b1e5a2354104419b80063b242ee8027076e4c2c09288a51eaa1ff41b2400580063b241068f630bba066c0028ef500f638c47bb860306d20a3c79683b72616046408f88a31d7a3a5446980cf276254ba1b4c20d000601ec0e7428f841a1ddc0cd82ed11b649a428d968102cd083677a807b1c6208340928f54841b08343b08f76841b003c77a80031d9201ec71880270f120be42a387671eea50c43fd883726b63b7c0ba92f0833708340cd8f2d0c4e01ec7188ef50232049475e97f71ea9066e007820d02ea01ec77a80031d921e2417d878705da0be41478f630c36174c2f685ef0bd65eac7ba819b1ed207f412d81e918510a3e77a807b1c620a3c1044365871e0602147c60500063b242ee807b1c620edc0028ef52616047c4518e9511a6033ca9784cd021508361428ef500063b2403d8e31004e0bd417c8edf05520a9c46a8364800b3bd40018ec900f638c401382f505f20014142820d051e3b7c153806d06cb3cb498488090ffa50c40928f751eaa1d6c1c796d71ec50a3e0d48004841b0bd417c82a9033b01ac15540059dea01ec718800500d60822002c00f0096005477a87890a960bf42a085391dbe06747bb828f1e5a01b4002820d1d7a3d5432387790bf20a2c7b193d71e290a3e76f8613033a3ddc77a80031d9201ec71880270f0e1e140928f550eba3dd4a1887fb106e5154a128ebd00ca13a47398759043218747b7419d9dbe) (ReplayFast.packedGroup 6 0x3ecc87f811f214519963328fa3023242da332c11502263f1a318c8c31f9d18b647996431265186e00880070139182e2c283932ac514beaa18158849b158404497e6831f1a6cae3418b8efa156c3eb40f98ac20384076836d0fd21f9c42e886d084e14bc261401d803a03e40b340ab8912148a00ec0f91a6e28cc00e8d67065602ac30d8602815735a40558cf1003a0c946b340ab803a359c07c8d37178e0ccc0c585691466095c6aa823d187e19942e2860b2e45007607c8d37178e0ccc00e8cf1093e20c490b94951aa900766aa855b01f234dc0c5862d0efa2f1c19981330ad228d45188631049a1b146b482370afa1b2caa48159015602a41ce83931a8214540c7882f10622394ad9852710b621acad694b7094e35343eb847f06da00720c7cd4100ea2f1c07c8d37046e3284184818b1466543c11e8115187e02bc0ec818f09d201e47d246cb86121fc490b87910f2608f438786632b0e30fa362c7430b4e116c3d7424d8c6218b41268d69045a186e1a68237194109361848bc7066628cc11b8ca1049a1b1430d8355105e56cc2a294ec8d8b184424b84931a82353403a836d1ffa05b48d34631978e356c08680ff0a1244b2316c5830afe18b46b44611a5b211cc07b86a92c0d093605394730e6213f427b931301ae0e3a0c5c56901f234dc09c85030a36147c6ad8d551a8212a403a859b178e04ccbee857b01fe1fc43f992170fba04b409482b3057603743088cf11ace0c8c3be855b0fae1014126827f0e1e5892097c36d08fe467a07cc72d178e15dc362863111221f7444688e524261d14159831d027257dc65081111ad20d04aa494b72b5a564c0ac80a70d521cc46ad80f7274603e41ce83931a9a3504002856d081a145c03a84dd025e3ff406e818a8d8b2f1c09c8a3308f6120c6a6856d081a1b5c6b48785068e52cc2c486cb02221ecc3628ca10e0e08cc9dd8099187d1d163a28c3f0466114465046d7881a0d042bb847b0912350436b815b2b26029c6ad858507261a8a36bc57724261fdc44688ed296e1aa4b2d8d5b0dae1d6e28685928e8b2f1c0af8d610aee0c74b408ca12bee1fc49099217111a18c41ac848305e23534ae395810132198c6b39237258e33c438b8d548e5b057c6b040f581ea1eca392c5730b3d18c631885228e37006400984f28dff160427e84fb08b614d42d346f38aee57da375c40d065615bc34d923b01325724a7b92588db71a6cae246d78aa23552366c70f29bd1a062ba85510f8652522ead4dd0baa564a305c7310e8e182a335c3932fad16d63a1872103ea1ad21b8c335093d013e0ec8225247a013c0fd40af83b2023c057841486df160c37d40f98aea154c2418595111e216c44688e52426105c2c5877f146a28c45e3813306820564aa494b72b5a02a4055868101ee03e405386a90e62182461f93a319be022c1c984051a82209c213842b06e20dbc37f866b0b69186e159861b1ad2355428185150a1235046ad864f0e861dda30dc11d0a0635542848d5b0c362f1a35bd2130b2d0f5e1eb87748d6b161c3d7466599e20aeca6f86110ed62f1c2be862d0d6a03dc30d86648d6b537c3b5856f0afe1da43af8721294e17cc6aa832b0f0604e427d84fd095a095435a815301e2201401c81cd24d2189c1c6821f0cda3e4c28a8d408d6b537c3b58d550c22052c3368d41016a1a9603a85151f4918b65e38d5b021a03fc316469f8606158cb934681aa925754a3394b68cff15bca5394df0b8a5af2336c5670ccf125c9c14665866618ceb3781588c230c943088cf08c3715f41a081590fe21f943188d610afe3554b448515169a186c6a046318a263552316c57d0682056489687f10fca355428496890a2a356c5a68d410c4b15fc30dc569092e169a308c0e31aa9182e2eb8d5a8c07160c2b387b301ea1ed22f0d2392d0d13162ae80e50989175e07f88108bab21b43f941f58d961b1410741f183e207d417f45d38766219c9a145cf875e123c43193948b971704160824b0b8616dc17445c586525d4cb5c92650d0a083a07ac61d24ca195c07a45bd8e8a56922d7c6570c3e083a2d5c80105a249b22cfc5510b25150e32586f68a4f15f429345418fc6235c29dd57f2a8a021433192208a4f0d0490988e52a921eac05386a92b451446254857309ad0bb617c878305da000c13d872e8a17010c9ff83870bf21e82007c00f243113ce00795de83bb003c0ee44e9801e57ba25cc00f2e1912d60078df883e7003c0f94477801e5ada230c00f2d69113e00786cc887b003c392443b801e51e2211c00f0d69107e007957c883b003c6c8440f801e103a1c7c00f27250e3600793fa8717003cb0f4369801e4d721b3c00f2b4d0d96007952c85f7003c34042e9801e56f2158c00f0d6d0a8e00795ba853f003ca85429d801e1cb2147c00f0cfd0a1600792f083b7003c0ed4275801e4b7a139c00f0a4d03d600780f4841f003c2e94023801e008a106c319134908262c387430f5d068603582a324e5066e309805b107a565c1c641378aaa15d409b418d807e50d20c5d37302a505fe2ad949c82db00f41c04151808e4ac203dc7890f0617ac34e404d85725b1a013c0790072054a012c05f26e500160138f63004a3cb4002804d0eda3d541da818a809b009c7b180251e5a001402687630eda3ddc2678f54809b009c7b180251e5a)) (q (ReplayFast.packedGroup 6 0xa5a14cc2990ba308e4528429984720a6411b811113910a662e88073052617a424f882f046e0a4c18782988e5b16048344299a4260aec00f801502160a622f4c30f12f608d456e45d186660cd44bd4299853225944e696c70ef6289a14cc2bb02f25f74b8d893d183e251a149c01f002a042c0bc8a0d14ce25d456b82370486277c5798c1f14721cb439887372ae62bf211cc23902c10a36123973284730a34006801f01e216fc2e880730e5e005411c829314ce253438b82990bd2429c085851b0e96436c28a8a45058e1c6632787748bd305d407b80ff14ae0b1c9bd4299929a005400f810905322862149c29312ea17a457e82370222277a2f4c33305760c0c0ba8177093e5b1c11b882f1472277c117c349045d0a4e38b85e9052625ec352c3350b390a4e0ba90b3002a007c2de8109128e429c080829312ca1d0c87345e9866616722e3c45b09f916763d29494853303f4853423980e608e2146c0730136038c11cc9ef128628342ad8239142608dc4da8299061205d419397c12c86198c1a487932b3a27aa11cc9ef02721e142c1819b069a532c91f8a09064e08fc4c2419b846e26d2075c91d01be27ea04dc0e101c62402039c0eb0b4a147c006801500f208e42e3851b074216fc9bb801f01e201cc4f9825f01c2167448040738b4a147c006801500f2171c28d83a10b7e4ddc0ba817301c6097c0398fa11f3e3e647cd8fa3006a17a441e8a850336192c7d340738a3e146c2df800d26ee00542e383a100f21694071825f14f612a42818073051a1674489809b098a1c3c38c9489131e1a94043901c8d4b05d40b980c32032404c80a825b0336405c3b690208b3b147c006801500f205d40b994df0ed639ba146c0c72191097e12f828d21920ef485e428d87560ec485f425f9f423e7c1d28fa2847303ac28d851f12be2acc00a85c70742007c07f810b14ea16fc0069377002a01e403a8faf1f620e942d28fb281d703ac3c7832b0472159c0068015003e03c40af815304be0a342ce894d14c2038c11d89bb0692042450c80fd215116762b38667001a005403c80e304861a94542435780ea58d2146ca5104862afa12fc00d003651d4b09809e81d708e4006801f01d60a342ce875f01be1e0c0bb817901361eb47198161063e0bfc1a1835704be288a3d6c0870112265cac08a928ebf0c343c1817702f20394b43875f0fc63a2c0b09213063e0bfc1a18357068a0d1c12f89b92baa28fa3afc09b0ace17342df817702e614542848161063e52fc3af857f0b4e566424d95308ebf199c53d459d803e0034075859d04710a3600f800d01d608e4146859d923a038c86e85670a2a199c489428d803e0034075828d04710c0624e85a6851b566404d817702e60a34043808913260aa619481fa851b026c2b3866701be003400a80791ef601d44a9409b801a006c04d95812db90a2e325972484730a2c2b383010afe169c11c82b302ea05e4146874b055216744a1428d856627ac12f831f051916761458567060215fc2d3823905660b94196859d0fc6484c3af81750b7a4dec50980f72dbd08e62b3800d003e006c195878f294e057c4f780f1051a054c4f5843f0692027c4da947504722822180c9fb05160acc0ba8015003e27fc4a183010f1e057c196810b051a175ca4d89ea860324044fd828b0566250c180859d0fc6484cae089eb0b7a112c509459d920227ec14582b30f0605dc0bc859d05fe5a244f783430ebf097c4f5459d85160acc3af430185ca0c0418f89ef0666167454e87f08b3b15ec0ba81792b820564b0689ea85170a2c4a187ad13fe03fc2bd801f002a042c09985670f0600342e8847b0b3a27ec07884b10952142475490a51d4e03842a68901080a0caca5381530cc610cc04294c913ed1eb6006801f01e2159c2bf85a7001a006c3d6832b294e057c0a989ef087e027ca3a824314111eb64fd890101c242ec3d69581065200340bb8173003602740fd47ad920203843c1800d003626140b0809b010e0d5c18f8e33247d0a6611e89848517159c9c1425f8f32097c145801f002a04244a180fd220d097e145801f001a1e64075875f0f5a1ed4486825f1dea48fa12fc24702ea005400f8173065a0d141a3810911e623ec499813301fa58b43bf909d21e243ac3f8825f05311ed63d6828b0ebe05dc0bc8ef505fe1ed4499834d11f608e4b92864b12511ed618196c711e51eb606f801f001a1e64075828b21751e9e18697268f4b238c3e4849e8517007c00a810905150a3615b82b913dd0a2e00f800d0f3203ac3af817502ee05e43d2828b05fe0cb415b82b913de0d141a389b51286284c07e857d2c5a426c3fb828d11da084c3d6428b9cfa0a2c73b47a5856e1e643da89008ebf003400a801f02721e64075875f02121e943d38943120203f473a87b581c227ea3d3c01f002a1d7c0848ef302ea05cc3d382591d2e0a2c75f47a79cf60a2c73a47a5803e00543af8109001a04e43cc80eb128e241c4f580df1cfe39d408e80ff1d166004513475f85e605d400a801f02f21d7a3ccc00d003e05e40b996568f1f04e43c1832b247d1dee1a4817502ee08ba3afc2a70e8b58c4154472d856a5202115c2b52be9013e1a481d9045604e419382ff04a2094c027808f0126008a36bc1a3252d1b2e7c18f791f22030480646c58116022459446658cca) (q (ReplayFast.packedGroup 6 0xd9a17dc00d05f50ba600682e88563003415842a3801a0a8a14fc00d053d0a76006829c851f00341474285801a0a12139c00d04e5083e006820e80470034011405780ae4d32382c7050f391f0e33195fe8f7b15a4396400d8f7a079400647c18afe146cad047b58aea1ebe24688028f5b03dcaee47a7a4262394b65948b2b591e7e0c386bc8f330c7c0f947458dee195c37c473fab8e198c936471b83a200ec0e546ed8e7e094c155465f919e227c27c462da5361cb22e8c32b2f99043e0058007021d17361c993788b2f0c1c417883124261f942cb8117028914fe85c81131f9108e616082388a2314fc41642ed8f0e0bb21eec5050a2107c600181f0846b0c0c11a40b587ba02d2076c55d01d916fe1da88c288ef0eec3e0445f856e5c6a21dc6e72ec5107618d9680881f002c38d438b8686117a1a7c2c11d050d2e0018e0a8663024c20e42e986920ba2145c13b0cbd08e61a4847683f3161421d41dd884607720cdc5eb271105e6160838a82ef0d0cb614175867223620b9c34b081d04262c380f5863e0d1c04dc0f5255d01ce2c2936a803f0d1c116401b83b209a200ac79f0b2500363de8239001a01cc18d97c102ee05cc0fd809b0132006c0cd953903f205d400a801f02be0424ba3828b02f228fc5108a2b067e0cc20bcc175066e0d3c0bc895912f60cc44b5434f82ea2bf45538ae70663154c31641798cc603f419b834f0aaa15dc0ac87f1242e05e419889f6869f05d457680ad2c0e084c8314331861e1e4a145c9df138626e42e889d3127a157c0bcc4831115006e18d817702e607ec04d809902f205cc00d82cb2fa907e60bb81790f0a0d1c17f409b8136277c3a2823b15e5026e0bb8173063607ec04297c10cc643cc47d8745047624a2006c7bd02ee05cc00697c1241a0ca419387a70136299c3e1890c801b08e43de81f905160cb419881730cc605d400680150d221a4c11b89df13860c242af879311c61f241aa82b30f5a0722145c28b066308dc40a89d885271e0cba8428b8cc61a44349828b046e270a145d53902ee05e414582ff064e1e62145c785000a0cc411b89df0612157c3c988e30c9a1f24bc5972483f3198ca9c82390f7a17342df8175001a005400d89bb052607e40398a670516292c34e86ed00f20e8c326834f247e4d7c3d782131dbd1ebe0ba8edf137605cc1088ec91ce63d8c74a8f6f08d617740188f2d282e4b0a1a7c9bb001a005437680790c9a5c9400f9747069e0d2c50c8109129a03f40569072869f0b1c1a7462d89060aa63da92a28527198c3de817702e607ec19483270642299c48687af13dd0a2e042809921e6243211cc2390f7a05dc0b9828b027e0aa41498a670c5a1fb447195450cc648344f787c3ae522942316c56302ee05ccabf946d010a48d44f74293840e05d414382931c3211ac00283a302ea3dc476f42a98f060a4c154428b80e61ef40ba817702e60a2c1a2828705260c6c3c28eeb03f617342df81750d861a7404c862c851708e43de85cd0b7e00340bb801502e6243419397c103f60264525869d05161bb40e3807909324eca376c17502e6073432686ed148a01d423f8ff684731ef43e182b304710aa60b983291d560aa23e1c7c3027e0d443ccc79902d11f0e2e685bf02ee05cc039880b064e5f040fd80990d3a1f0c2e685bf00e6202c19397c102ee05cc0fd80990d3a1ffc3318175069220fc41d8309060657ec506483f92ea25644a3832f0abe57c4418483d869a0bfa41dc1752a1e064c4188aad15fa485c41ac55f2951064e0c9950e8f1f091cb4a42b5856a091caf64293868a1e3a039c29300e520b62a2846509ed2056121823b137501ce03981668d370c34abb45d1927a03f44dc4331866a0cc44f242a9801a006c15485d10d360272039c32500e50aa60bb817305260aa42e847a793de026e4058307105a155c04d8a0d102a5c9a04dc7a713f6026c2cc87e5111e03ac2bb89428f4f5ca42ab87a70666257a416c79910162b9c5019729157120561998974902312a426246d7857e1b5a3ccc073059a01cc3cc83210f79203e2c195a0901b160ca654193905e484c47281929017202c121892890170a2c1a88169059a01ca2cec30924461e4216dc59d05b65cca403c5772569178618385e0832755240c994b6900b3ff4896811321b920062aa85928f7b1ef414982cd00e6059a0a0c087028103ae289859e8137026c07547ff869a1f0e0ba81772a691ef6bc897250526003400a80790c9a17423dcc56f1d1917462e88a610482262a3dac215042641da3d7c5632dc655123d6ca832e491e3e0bb817906361deea9c82fe8d371a6c19497c08ebf0b3cae7419b858a066a3a2c31b001a05dc0b9801b2ab25f022e8c23d0486269a2e3c45926dd066e0ba8015003e05e41a18745033514ee3f292170a750a6609f816080e701cc149c2cf047305d4006801502e65a5cb92422f894657620cdc17502f23992039c23913f6174415d830300e6146c2bf8239002a007c94d895f0b4e066c56485bd0e8604242e387ae833705d40bb82372d8e543c4e48a23045e20ba039c01f002a042c0398293053227bc4a189ff2fba484c3fb882f11da066c3af95ad14251d7e4f785bd065e27aa0cdc9ef12861cc43af8a130b061ecc1a6819a8ebf0c240ba8179046e1cdca8789b513d60acc98145e98e6e) (ReplayFast.packedGroup 6 0x2b044b8857d06ba15641b183610266209c43484c3109e0b84543835f11b2044c23f83cc89f30dcc27c82e114ee11fc1708a7706ba0d7c24d9195236a4efc03a8fea89f3245c494855906c60d743bf83610cbe04cc2be882710d2130438784c30fae1fc43f1833506e623641a884f901fa23dc071890912061d2c160877292530dcc3de49179596245c49a84f905c2145454749178ad2090c57c872d06e7140c1b9851b122e2b7c486897c9243267448689388cbf197c47a482188fe208248bc9210b06532c28d850305c252c448b8333121a29f44e78a2908fe249c05680fd2cda213a493c35d06be01d41e649218a36140c121891d95a624344b8491b8afa209a489c38106fe001cbe9437392260cd448d83250a060b844aa8961128a0c0c15d80e300ea0dca48dc51b12261dfc28182e106ba0d8c1af8361123625544bb89670abe01d42bc83cd109e209c2d28f4092370b8423f89549227146c281890d0afa04cc19a877f06ba0d8c1b08ab50ab213e441388d9124620bc43480fd093e13042618a2914021c3c06e83230582523a486c57b112a4aa4bee490b8a2a247a205c35d06c2102a336c3251429180e1a686028cbf13e44b042e1892e147c170865f0cda25da47fc5670b4d178611e899889f30d741b1855d01c217fcb4442e18a3e1df427c890d0262158c4858335047a23fc324891312322a5407085e105c20acc4d0491981125be487949138c9213e419a865f06c60d84ad085710fae24e4474949f281123fe27c865f11fd242e48689130cbe25f432f89190daa242a48cc4f90cbe25c448bc80d046e24fa489c65f0aca38ec4be490b9216256a486c65f12c2243447a857f122315a42d3490d8cbe259c284835d06be47748e291a707b2031c7fe48ff848625c23f4c85f10ea135a27cc65f092e13e43f4894e91cf158c1ae836301c217fcad547e98cbe23f421785830cbe0d741b088e70ac623fc2d3856512b60224b3a87e910ba10b433786bf12e123fe32f83150a06258447f947d2d0d24163f2967491ff158c1ae8363114d239e139865f12ed13e624b865f11ce24144bb88ff0cbe25f44b0865f0ac604c43be835d06c60d84ad580e10fc61f9c413886d0ae215e426484c312ce1c3c38b85030726251483882cb0cce1dcc3bc8535119e5dcc3a5864709f2118444f490b92e20d741b084850815241e28f9598920b197c4a749018262225a47fc65f11fb057c47a48fbb00e2be247cc32b0c0520861ae83612c22158441048c58afa0d04ac98509118923deac98a592d12248a32fc65f11cf159c45bc51f0ccd225e1b183610ac20224a1b465f892e197c45b851f112e23dc4738adf156a248cad587e3242604444e785bd067a448c51448e78efa04cc1b183610af603fc4608acb123e158c41388d90fc60ce42de88e6918315ec099836306c214240c588c091ef1df42b4815f0b4e15c42c18acb15be29b42ad80ff0666236245bc65f0a3e225c3be813306c60d842be88b701fe2ad42ad88270fc656ac49188f38ad2199a45bc57d0682147c44b877d116e236232fc51f112e1df42bf85a70a6a153c1c997d701ee197c1a0857d11b1197e28f865f0afe169c1c988cf014e14d4beb80f724d615a444b8acb126a56ac3a587e31482484c19c81548cbf15fc32f48e7921256ac51248d982660d8c1b085310ff2056244bc51f112e2b642bf84970b4e15942b48ac5155224bc070854f0a6e14d41ae8361011259e43f4885d084e121457a83932cb649ac36197d7119e1d2c44f48978a3e199c2bd854f158a142444a889710e9184630880a702b651cc3fb873111da59cc24b839311a72124b2d48c58fe61f1444a48c38612543a460c875112922eeafb88fd0da2530a45bc54f0ccd197e1c984970cce044495b85350cbd0c062b28300916b04cc1b183610a621fe43f6815b0172051a459c5630abe2462205c66f081518461c9861091570d8c1af810309ae21f43fc95c0914f038426148a38af6225443e87f90656180c1969592914315ec44a887d0ff2112a44bc57b112a21f43fc813310be0b7cac9489586c60d7c07f84d691171c3c10e44cb86324b82263c4c70a4a132a444c14b29b203c2443c1870c86074a442c1d905ce09440fe923d0082008a0c9c3490346089c0c982f7056637da43fd77f1b9910c6218939b2529219e0c1963a90c7157c051485f86c20d8c3eb4857892648aa294c349298d05fe289949502fe2384294888101d5213603488d087df00f41f792b0873300fc1cc484b8aea15dc5fe48458aa6028a04dc347063e15ac04d46a389261a8a267c4d3099e43f241fc1ed1a0520ee2c08493274120b624694fa902b43f488284cf2201202e40580df01c62d5a405cb3d01c233fa401c6572da5060613092e303011ffe2f98659041d1e662ee862e801b00343cc409b801a026a07ac00d01e9042600681088b5f00342d741f5801a07d22e2c00d0b8919fe006867e8b6b00342da4603801a180a027c00d009d172e00685ca819b0034066400f801a003a09ac00d0269077600681dc8e0f003438344e9801a13a225cc00d097112d600684b483e700340f94239801a08e2230c00d08c1113e006844e887b003421e41f9801a07e2211c00d0845107e006841e866300341984173801a05ca1c7c00d071d05e6006817886d300341b44367801a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13961048a8f0a3a18ea104c6b9041103d60a2892510c2051449280f50aea1dfc1b18361280204cc47a40f582ae248c0a2892506c60d7c1b089350b0e23d4099857710ea243c1a380f50f66500479584e51ea503d60a289250a9e155407a892e90eb24d40ab89230486535449548018aee2002430c551123d21560a288511576156454f48518aa2154c54a480182660d841b1877d0aaa1f5c44788008cbf156c32f47f986c60d84099940087af3c641eb8f008fd30d8c1b085930fd2223416c82d7104d1b461218245158105ce1ae836306c23c4c787940082af055c36881728fd30d8c1b0801505ba0b7ca0046d181fe25821a7c35d06c2154c241834e8a17256c4a79807091a25c20b9c17306be0d8c2b984d70f8a224429185930aaa154c0ab891f152a2b141959613091a2b02283c23f1331136e2c480f482e7055c0a28aba82af05140ab817312d9109e195856f0a161ee4023956b070e17d42e8440b8ed61e721b9c0e306e505ce0b98579099a05141ae835f0aa2102c2138f011dee14841f085071c1d109e0b9840b0aa215e4266814506be136c2908f19084e141c70f44db82e6102c2a8857906be136c283c59306ba0d8c1af888d111e21cc43584d70226130a26dc4db1e320fb470a44db87aa0f6470f442780c65f4c27f440b8aa215e43bf836306c250021a7cae3084d0b860a2896d090258644b8417382ae05141ae836306be05cc49285730aa21c94446888f10e621ac26b84c30982040406e80e30e1e24244818e6902d105ce0b982e112fa156c0a2836306be25b42b9865f0e4a2514446887309ae03dc080834f12910dce502814503d90b860a2835d06c60d7c5748aff0ae615442cf888d111e21cc43584d7098603dc08080e314760d3c507417385c225f42a8857306ba0d8c1af94df294e1c3c2f984c110d221cc26b810102e62522170c14512d9055e0a2836306c204cc486857b01fe2254460887d0f8a1fe40ac82df10aa15442ac892514ba2ba454f831d2c2606620a2c40b02ae05140af84db05c20dcc47e8923118a24d2170c15708160b84494892c86e7136c283837312f9141e0ab855d0262141c1ae836306c21dfc4138869114d0dce28384db08162b7c07f83728a0f136c20585070afa15ec56f450789b6102c4b3857912f9136e0a2815f09b50dce0ab855d026205141ae836306be135c3f488750efa21ac57f888b098105160ab840b06e629641708a470a0e0d741b186d1121e157407084c310d221c490987ed028a0b44ac9894e8e230d8c1b0877f0af2209a368c15708160dcc52c82e1148e141c4a788c5118229b44518a6882af0dcc529886108160b841b1835f02be136c56f8a8f12fa15ec07f850f09ae21e443e88530ff2249c0ab95cd08fe122c05389e7155e2be42c0936a89b709cc20582e109b6259c4aa88fd12ee143c2b1961912e2122c388892712b614ec42844db86de1cc4139840b05c20d8c26d8ad9124203fc955833d0222278226dc42f0816136cb0c86d115a608ec4e744db86de1cc42bd877d02660d8c1af836101fe136c43a887d0fae1fe42b188ba90c3102c1708ab514ee24a44508960901f0d741b080890ac2109a205c51b08151ef69b9937d0f7119b61ce807888170dcc205880f0f7a29b452983730cda126c0888a63105708ec4de480f88160dcc3de8a6d05c2291c4158a4d101e122c531482b88160dcc170847f148d1ef61b982e10816291cacc8a4d08fe102c1b99599149a1dfc1708a4706c60d844a781330afa1ef4493884f104e156452947bd86e60b84523851514a519b61b982e1148e01d428a89308817057c49c857f05c222d420588b30f7a1584388856106ba0d8c1b08089084e218442e87ed2aee20ac33689770afa2bfa336c27311ed102e45a89391202102c2b0835d06c60d84044842710c221743f695770d3620ac00f88970cda198c2be94bf12ed225e1b0856106ba022421388610fda1a6c170801f112e19b63368afe92030b843dec91500ea242c3de48b588f624e42bf82e1090a24042b0847f150e58642d3856708fe25545458a8f249215f41a083151169240623f891491ef159ca5f85a70cc623dc3bf893b1202126c495493b8afa126c4b848f786ba0d8449a8af90ac251d42129137135d225e3bf81310112225c2be896112aa23dc07c48b385c222cc23f9619150d22ce13984171166586457a892b0e230d741b0871092730b84acc8a7100ea24e43de48b3916624bc2b08aa88fd30d8c1af87e892432b642878a8a89f34aa426b437386e624ec28184f90a362a64486895a89f324ec28d893b09f2140c1a881612eea08f4490493b89f20d4431649398a2a2a523dec35d06be1ef227cc24309f124c61ae835f126124de002854c9267568c48ed3650d4513e627c85030a36247227cc3732b322a8a1b9c373048613e4088823713b524c67f591b5277e46521b9c4f906e6160c24d85a70ad222c2496c50914f924a628a850f1569245e3dd9449301d20862c186bf0d4e126caca85a72ee6188ca6847bd9ffa469c9df91c48cbf0d741b194950e2e4b4a27cc91709f2197c1708a7704862b041b988210f7a247a32fc65f048615a41b982e10a2a1cb4543465f85c223dc2be865f0a2a245247bc51512a9197e18381310ab21dfc1b18361104e1f8cb4344f9922e0cd43bf824309f2) (ReplayFast.packedGroup 6 0x27c2ab813f028a0cbc1ba859305b2223c3f28165003e5a1c565443d8bf20dfa197c09f027e05140b282d7885a0cbc11540e584560b5c04f822b0aae0dd42bb82df157a027c115855706be0394b4e958b02e63cac7a983d5251510b6115809f0aae0d8c1b0877f026215d4a008513085a0d044b0442d8456027c2ab836306c21dfc09885752802145c2898a7706c60d84115809f0aea155c3bf813128020b5c04f822b0aae04c41b183612a0e223c3bf85752802165423d850311d2055a1ebc0e10ba1039655a8a010456027cb7680e50fce21b42e8437d8e8e1cf4107422b828a08ac9ef809e86bb0af4b58422b828a2aec0a2822b15de027c09f813106ba0d8c1af855d01c207b450280ef2dda1f8c3f3871110da2b3c26184c90a061454387871715022ba41c9831f0f3642f40cc979d007a57ca115c14506fa05141158acf12da15ec55d8509115508ae3a18587028a1ecc35a82ef05ca0d1c1a68a5d13aa08ac0a283d715d21e7429a870d0f3605141eb8ae90462268c34b81f48457051455d809f0e86161c3d9834714ba4adc51686b507ae2ba4387822b087a2812212c6970f410f5e0a281ed140a027cb948aba85bb0e4c20684912cb1027e04f814507ae2ba455d82dd140a051404f81ec85bb156c07182dc87af027c0a2892507ae09140cc43d790aa027c0a28a9f12da2aec49283d7084a0064577442582660d8c1b0877f12350f5ea53866329be1c3c1ae836306c22164434842d0992021406e87b885b70aec16d437dabce28b207ac7a52951027e04f80f50a26247a04fc0f506be027c16b85170a2629dc1be88550b1a0e4c24891be86fb145c2898a7705ae15d43bf850312c20d0446c80f701fa17345124373a9e656da0abc3930f561ea4354873111a5027e07a809f0a262b2a04fc0f502ae00641b940958656163ca7b868f0f7102460488095004500662c4856f0f0604e425c94df294e55bc2e287210e4e1ffc2da854d0962006400580d3013e1ee21b9c51315890cbe289850d1596007c55a415782ae03d4197851312c10cbe2bb877d0aaa04cc42f87f106c20d8c413888d028a16540b386f3091a144c56596190222276a16ec35d06c61c5ca4a92d10991055e0ab80f505af14342898ab482af03d428185170a26055c2aa836106c61df42ba8595111a209c099896082af11ec2468a771582120c3248a95081a16141c9965b029f41c41fc837d084503d60ab814f06e603d421285550aea1dfc1b1836106ea0cbca0082dd2b1e1cc42aa82d70b26223c90b87910e1e224c429835d06be5d944aa89610cbe2514165851d07ad0cbe3bf8555084a15d41ae836306be0d84a0085931126214c1979765148e14741c98f18865f15541b185750b2622643e483610efe500416b813705ba563ca3f85b30b5a0cbc39c88cb11721b642d685b1046e1ac2212c77f12ce15541ba40f5829e0dcc3bf815701ea259c26d8374869f601c0b340f5829e0dcc07a834f084a141c4b083510aea0d741b1855129be1c3c260886b111e1644241850a8a0f1dfc283980706ea1bac2a8899904822b02283c77f10aa0dd2212c14f06e625dc3bf865b06e90d3e0a783730aea1dfc07a834f14d2109455485530ff225da212c575158a1ae406e874f047a26aa1a7c14f06e615d407a834f01ba141c21286b90da117461ae83630aa2130a2c7c047287252342e8442581ba15d41ae83610f6e17842a9858f111e216c2128663294d1ede06e85750906178635c8a948a0f0d3c06e814f06e615d435c8a52869f03d40a783730aea1ee404287b70a0e298c1a78a4d0e9e09044c645078f6e03d41b9814f0fd21d3c3dc856f0f0615d43bf813906ba0d8c1b085e10b265004447886b1002174438784c10a0e2b02400c35d06be111421c8f0109ba3bda3f4c14f06e603d42ba877f06ba0d8c1af836110a2109ca0087e91e023bdc74084e7022a3a723dbc0f5029e1edc1b945e18aa217823dbc575048a214421381728bc321543a785e08d730d741b1855111e2167a1b9c14f01ea05140b3814512da2aec1b9857d02661dfc0a2835d0d722ba43db86cd098d1ede2be814510d2484c95a8a2d2baa53144ea46b986c60d842ad942306ba0d8c2ad84c28d1f4ffc2e8465b8aa22b1226dc551156908262b784da829f03d40ab8145029e082431d865b0d1e2b3c00f8a5c8d1f1df42aa868f06ea259a347c01f0d1e5354531468f8e86007c3db882a8cb72b6400f8a688c770d4423ec14502cd08260ab80f5029e082457f437586c60d840998577280108260a28aef100225f20a7c209028a0d741b194a729be1c3c0a78aef155e2b2c2a8868f09822be4435888f028a13c4577414f865608240a7847d15325604b09899d047e2b4a0a7c209028a139431d814f0aa22154567837514b9053ea6f94a70be616d4a6f870f06c60d7427284c110d6223c0a28acf091a053a31dc20908fa2b4c1228a9888fb537c23e94a689cb2a5455a8a5306eb161c04d414f829e259a104c209082e0cac2b78145294e537c331870f06ea2154272847d12ce2b3c2bb817289cb105c42a814506ba0d8c1b08aef15962be426084810cb621ba23ec5f30b69082620b814506ba0d8c1b094a729be0a7c331842710aa1c3c27284c110de2174212847d159e082457744e5956a0824565447d88f611f4272956f15bd)) (q (ReplayFast.packedGroup 6 0x33123d0cc012dd62faa3aac0df01c234523a9c55b0e2e377a39fc6c326d61bdc426883a812f566428f84a10aca1a4c91086f927d6025c32093768da30014234458d8286163424d86d116621c4636185428da32c3cb0c8b750afa0d04aea87f711da0b5c3d5458d96e2050c3888b0f0da22dd4b278b310a4e235c25e858c8e232dc45b28b0f0e7e1c443688b748e7f2dc41208b208e23593c598834503b249e446b94b5061e12f45a046d1822208ec59844a38946398a35cc7230e56108a07cc08908fe145407c46b58bc20582347c33901fa19a60709352893b159424e851f1c7517860a1815f0bc1197eaa49457019117860a185e10cbe1a3c4068d8f17a616049b580a72a921fc490b86690d4f147c31646698b024dac361883b109a1b0c25086ef0cc619a2347c5e10d1e197a351c0c520211a3e65697750466312232fc5e102861a3c5e9880d1b1e35f4361865f18921e5446b921311ca5b2cb1695492b5a03dc69a80a70e625c22347c1430bc232b41198c490cbf0c9c24d8d7d0c5a361428f8d71025f245c09745e18286178432f8d8b09261a3c5e981111b1e149c46b86688d1f198c3389629189119a624985811b0a156ca4a879319f20c4ca7a8c4901321d3cb1480af24fa13a4a4680b1072e1a8a32fcd8b1afa12140a185e10222363c32f866917a60904624864f2e7e043469a80fd2c0e1b7489046699afa19bc2428d7100ea35c46be8d8506da467cbc68381007a3fba32fc4971ae201d46b88d7d1b0a14541b6863b070200f432dc5a51ff918ee2d291a68bc3362c11d8cac8ba308f463945cd848631ca2dac243046e3362215c6770116237c470885d110220e421545b38476362a14bc337052d16c6adf967518c116b666e823b1be516ae24684831b89163e18790ee8b1b2d04a4a8b6a8a63223444788e5242e1eac3e187928287050c0b345078572574a17bc09b06260d042aa85952546223444788e5242e56b4bf887930dfa18242ef866911350af6026973f1ab9027e15e809e8287050c17b8def2c32066217bc14302c60bdc28385310b1a04442bb85551be612343d7859518ee223490992b51abe0764246857705865164b5880a71a4616ac187866f0e7e37222c6c1632e3a3012298d71d1be9141e17b814302c6141c285971d19ba17ec6f9450b973e08ec600450799b608ec6f842f782c611b417b44bb8a26377217bc14302c60bdc25d850b0aee15543799213111a165428384830a6115c634992b28a635864bba8dc88a0f0c74283850bac323372283d743046631da25dd61918090bde0a196191be9050e0b1814305ee37b40f68d1d17fe12ec66b81d9068a49e446b94951bad12ee0f68d1d061e2ffc1a0877f063a57545ff81332e1e3564af182b7048e5d5a17bc14302c612ec17b81d9068a142c2989279111a141a298c1d90aea3004283848d111e485c298830f097a2eca298d4b50e7e2faa285c1d9180637c493c848d111a376c29142f78972155426d8507111a484c272850706860b1417b45078aaa15d42ca80eb091a376217bc575111a223c909945b242e575417b824b19b23234246830f0e7e52d466244db973e0de460044bb82865cc40a181630976136c2aa857502ee139490987f7111a23b44318595296e11ec24486a90dea1bdc34986491b311396aea962d1939136e0b18143097615542ba8b9f067e5dd45f588450906223444792a311ca485c35487a90e621326167864b0de21dc4331870f258d12ee6018cdb2baa484c44688452eea371a216c183246e052c10641438286058c18e971118e208cc66b41438aea10b427284bb0aaa13240a185750f5e15542838d5b09b66042283c5750f5e0b14b26888d01d637620a1c57518e612342ca888d242658b40a18c3a89cb31d41208df0899315d425c855509760d0426487af19b202b4a8984db8a263762264cc1d2c9e31ca25dcb890f5e300225ccc0319b6593c6f8442d82c612e421682b308a110b618e970f09761554159847d085a192c07e98112dea4c3225dcc750466336a25cc163063a5c440b1831d2e1e0434216847d01fa0b3c883447d971208cc5cf442d987608cc64e441f805a5f6c1c543d785f622121bac56f0e250d8e32588670eed0d86b7f817c85bf162416f435f8ea64ad2197d6b905bd0b8600584b085bf1ecc39d841e85af1aa42a1422baade17120b9c49b0d4e1afc39d956f05f6077432086ee813f0c641259477013d059613686490df24c9437b861d05f5051612582bf1bed050e162964c81cb0e8400984b0813f1fc447495ad2d961cc407b802c813711f416b81430456027c2ab836306c2026c0b2877d026250042b980e5003e259a0a1c09f0136059421688e71595026e0a182d70136050c16b809f0456155c098814506c60d7c1b0940102e63d4c79583d5003e148204dc3510456027c2b9809b0a46223c42d886b05be203c27242df84560f5c04f409b8ae2026c07282e112b5050e16b842d013e08ac2ab8acb01c21744438886b0fda223c0a185230112123447d8aae82cb25dc072c09f0456155c2bb80e502ca0cbc1ba85930efa0b7c446888f2f0e484c3f280f70c7629a407f946d256a2b645078a3b0eaa00b20b2c0e5045615dc216809f0aae04c41b1836115fe1df418a8531104a217c3f688e1111e487c25d8aca81cb03941158577085a) (q (ReplayFast.packedGroup 6 0x2fbc5cd837917e522165b69491165d21f6323974a9067103424a846e829f14740a741dd8d225ae4419872103ba108c31c86f0829f12542c283930c92053c16e487997fa2eec0bf8c1090eb484c4728867aa92583ca5b48638a262f72415c58b1055218623284dc90bf04ecb4d442586521c9c212485d8a262fe2381c7030a01080ea1e948d040521662f78386907b1e140ec883c90ab20943a74851822a45fa421c20103fe01140ed483980ca49ca415c4a51c7e4772413c5772af520962b68099081a1122407c23719912006121823717451fe62b787470b891fae29a941c8fd31aa4a3f46998aea163a343c6990d0e083a3edc0bf016e412a3e5c2f1246d1136394923a88931124ac1844c8f874364894811522f509be001826e8f6f539c23b8af123111ec608d91748f5312242418da08f4b14d425687ea8f434a5401c83fe8c8b18f4322820e8e830e6c3a384fc8e7f145c2898da88e7745fc883811b1f9905fe071817e8e27170c2db872e8e23076434b46c180721ee21cfc39f035a18a235ac0f10046023c3dc46a789561c3234bc3272c6516d604785b48b5715442d5429384a20a4a328c0632e7518261b697648c0736046bd949519e9136e28e84da8bc315442a98be88b57154c6e0453b98223a4c607428d856e0a3226dc49902ad0d5e2c58163028f051c09780f92c4615bca5d815f09b61ee4ab6835689b7051c09780f929be15bc389815f1df20d5e18f971106ad0f7e009800701e10d5e18f970f059e192c1ad963b0396501c3bb86f707e614820c7c113217505c608a912c828f03e40a39713025d051e07c815f025e0d5c1788347068606640a3818f0a75051ebf2814707be05c4909888d0ba216521efcbeb0aa6136a0a3c1470b5637aa1abc0f9011a04ba1a9d6a727d503e60b0812f02ce03e414f863909361aec37b40f981f204bcac083de81f30d4c0b3812f0bc237142b388b71b560d5c5b880f91bb10d5e1928d1f29be1c3c6ec836d0a2a038c15d84c72c820d5a2f0c24306a72f4c1a98167025e0f7c19486031b1e15f42b383250b8a33e43678d852e7a34d407186b30a0614543338d7086d35ae41b445df81d636ea2e8c5510aa636ea2e6c721084516d6049802289b7136c602444fad721714ba9844f0e8260122d9c73b089d163634b8685041d12e6ad886c1069a192cae187b10e760bea1efc4b907bd150624d96908a7714ec66c8241183914ee11d823318e5149eb3a925f10c512e611e82411b150f7e2e68c4886a70d4c2938cac86a708dc2d942df8a9a1c2c25842d78aaa165492e879485a757a4b3a42bd8aee1f2c3794147891a370a097c143025e051c15e8df105a60b7c66d42d3857a37c4250823318ea1a4cb4842bd848608ec6c684b919b50a460c1820c828f04bc0a181471b1a300c121823d046e37c463a8cdb101a37d4b9f82bd1aba0434181835301fa34841669106828f04bc6e3814318060f7c6fa82d7068a057c5b980890ac2051c63a831129d61f8c14894c51ab9051e1a281d92c86107493c819705661f8c0a3946d05a63484a6d85db1ab912e6120973118e90b5e6018cdb097257543fb88ed09360b5ca5b43df82220d1c0978cdb047657f46f843678c961dc2097c16507be050c09783670a7615041848243047a17445c486c303251506184823d187601345c4453b847a31da1b3c80d06cd11f63c3929887bf05940a1812f022216b418482431be63004026973f1ab504be0b2847d025e05941ef83512eea0582170c2e126ed149e1218cd88137026c421412f828605941ef812f08fb08dc11e8c1c825f04bc23e849b046e333407c89190c9232e2097c12f08fb08dc662412f86a2126c35382371662333465c8327025d0f7e2da816486cf090c2e842df87be11f20b7c085244105960a185e10d6a05940b782df06ce0f7e25086c32b3220ec1ef86f686cf05bc0a182df08fa05921b0c6f90cc60d9c1b0447d8942160439f42df82ca050c0b7890709421604206809705be12742ef957482df050c0b2858d08fa05ba161c2c32e1e0b9cad4450b822e47c223ec1112b32147c29d85410fb6142c2938df31b5e377444180e106ae11f463b450b98022fd45ef888301c20d5c5c4847d856610720b7c1430b1a05940b7858109261034acc851f05be127404295752afe1f8c909850b08fa0b142ef847d0686499a24ed221291a49f216fc581000e0024499416f893a0dbc2178583068e1594249959905be1d949dd816f0bbf5a84bc4891c82df0d1c933416582de050c2c681650b5b126c388416582ca33145f580ad2c323724aa487f10fca56ac6dd4165acea1f8c3f6921311c658640b2847d058a13942d694ab0e1e08cc2d88cb901f233322d8c51f2d45139618d970e88fb13946af8cdd0672448a0b2d6750fda238c18a856309362fd407c8bdf0a3e11f432486f902ca198c165817d0e2e2eca2d6cc1d2baa31da141c66f2cd105c6afb92b5193905be2c682830f4205bc08885ac82df026c18a81310efa5bec1a085b10fc61fb43e3921311ca238cb1695ad296e487caa286090ca2177c37e87391192210c0b7817105c50a0e2c687a505061e84aea964f0fe224146e242838b1a0a0c0a145ad9be65bac6e442838b5a0dbc14187a10b0252c4ba280a10f5237144418c608f535bac0448d5b01fa40ba3d2ccd92dd6) (ReplayFast.packedGroup 6 0x8cc01044db8aa623c415e80510aea0cfc422888d11ca136c119979491e3148c447921727de007c028839f0aa60af445d833f2ffa4a8c39886a9046613245c748e781165e5a45dcc110f2a2e42442cc0d0f2a2e3243dcce90f2a3092438c3930f591a063378673171d120602c829e873f4fbc240868100a24fa4b1194a7053e1a2402286bb053e1d1c31c835b073e1ef2415c0f7014e1aa403f46c58e42083a240c68110e2154c36284710e7e12043d2c5170a2632da238c51708e11b163408e3f0d0221c42c58051094a20ac7a188850aa602843d2904b10f60dac36248858b0a1e0c2b794a729be0f6c39087ff0cfe137490547a58142239c82546818d02126445d46818a3a0e4c2c2907127de21c418f878311f60144442868102721e92442c5530906144c302c60519a91a0624185750aa61654446888f11ca1f94340836b11ce144c47894eb11091a062a98595111e1f9434094fb2cf2038463548fb8a3a0e4c2c2907127de0c7c3c1858b1ea201440b187a5ac4615bca5394df07b619fc3ff88030a9a002497b87a48f5b2394909858529da5b2cad685450f5923de1198b8c91eb090461248f1962a03b460d48e78112022c58a4887846608ec6404871803e4fba271c11509c5020e0ed80828507157c14145978aae165a2c4c87f110d0e4699c887084ef0c341c8426f84ee09ba197c589065d1c96282872482cb1e2c0b244cb8686132a2d4c5090b5117a619d85e891c301441ab48df87b24efa46cc1d928b11b5e1a486d68b970d242e545c78b0a171a469c5f92ea914be199852e919714349a4433183ee0cc22f4c1010bd123162c095948cff0a7c33f48c18aae164245dc51d072619241fc8893070e22e62fa86f8916b154c2a88dbc91670adc91748ab8a26379a295c2d70f2a19dc295945c914f08f460948a381c233da450c5131b81226e640866f1905222e6e983171ba9221e4438cb10482305a443c23b0466313243fc243046e08f461048798d824ef2022c195008a01043dc46c1806e1b02438d2ff0b5d13ce0e5941303a106be0ec81ae811f060cab8962f03960184279808f03f1212e01e838690831abc72b48258b6a052ca5e47518ea25d023fcd2872b5e07f23bdc783294e15bc3bd47e18dc2479a3edd1e92252412c8f191552282510c30082132a091dee382858c8da7195c30a86e70da51d5e86c912902263fda351c34308f9182625593d884a71f6c3518608835f06bc129877a809f38640d7804e87af06c43ab425384a606c41eb47cb97e660446a847a9a0f602ec7e347578eae0ab2340c51316d901462c5805102c518be29d87788c131f6c84745f78f0e1a1c775453b87f2100401e944489df460c7e6884122fd063e0c7910680cf019c02e81d0898f16dc9f844718a263692068c13b01a110b69ce854c83f3060caf2923680a34fbc02887f924a64fbc028856f0b8a537c39087f9294e5ae4ac096231d26007c18d858b094a10b43b58767083a0d6417886850ade1e0c09c869703f25ba4b2a97b10d6907e62c294e1073607e42a2967d0c121402216d3ef00a215bc2e287f900b30b3cb914051a7de0144154805905963adc178842c8553161428e864909320e4c37b86f920e21aec17d405980a24fbc272801f06361334425968106b20bc419697750daa192c34b84712caa01e403084c709d6140c2fb848900b2148c4469213055215dc95a8c85193605fc65142a98c5e2e7202cc4891b7e13bc154805888e35dd43258697110e07441c084eb24d2140c23885f680b312245fe8bbb0a7601645f945f79b7e162c2fb84830f5221fc67e86811b2d17de2fb82bd3022325a2fbcbad17ba05fc5f244ef8aee281c37944eba64a38e2218c4311f2a03048084431817602dc7c3405180a24fbc165843102960a42218c05127de1f2c75b4271a5f201941ce84fc84030df43bb4051a7de0c6cb8880510e9e15b404c93ef02720c6c2c2840d07be08043058005104a153421884ab0f4a53a4022868726fa0e6c81c847884035ba400480f080a34fbc18d971100a1053610085f703f501469f7831b2e1e162c028851d094a38fc425917b029a052c86c811f1fee024c960811522510536b9b87db2caa423a028d3ef0636212c1ac82f50272007c1388093029a052c3f0873d01264fbc18d835905ea0bbc09c858b00a213bc32194bd09d616d402e8077094a4b62277c7470b0a13bc02f854d00f2104c327974d06f9014602887792eba074a028d18300a11f862c287730eee1f842f6889f0e5e12ac99c907124d6171c1ce8e3f00f25ce2138d3ef06360d64178801f0b1608040fd82710bee1a742e484130e5e337c3bc87732dd2071402888892305212e16793ee8fc31dcc3bb94f30d334af4b784107835e041c9bd46758a96596c0024083804616d4041466d974e2e945c98ba30d322e6a321c66b0cda5f5a317cba502fe2e4a304d2c103a1028e6df8605111621e4051836b111e2edc52a8c0c8c0b212c2ca888d24261bcc5fe836b17f1131e321974a84cb09946ef4391848e037cbaf40598a26038c38b836d00b2131c33a886d11ba377a02cc51301c60db403a84c710de21c442987e10c120f44094860500b20e44317489787960efc7e84363859a0d8a44ac3df24e51206240836a8cf319e4075489387f200f420048918dee1bd431c82fa9117)))) (q (q (ReplayFast.packedGroup 6 0x223444788e50fca0dec3e7835d1735088e5f78b670aae0bf209bc0a3002a026c09b85552f0637446e3844b0a1a07be909888d09e100560f785ab002907be0f780150aa214942a780a301365a7468585d10bc2143407f844b06824aac9098737105e351c1b897172f7507be6df8014820b519408081ee802b026c05180151b920f744469213020a088c6c14105a7d21a8c00ad3e90a0e588c30283350aea028ca6f829f1d2618e418287390a1a005408282b303565c0a302d6230146026c0a382fd175e117c3028bc08a0f028c04d866d026e37241ee888d2426088ebee8bf2826f19b49f48729066a0d44051809b0446143417e83dd1cbe51fc5f8888f0e621cdc3548309242e2f0409b97810582198c38785292b0e5dc2111c3350aea371c5f583090a0e35241608dbb0a26167c111888d2c9a3312394c0a301361ca239cc09b028d1ca60a382fd07ba2ebc44c87c906e119b6051866d1b064fa4351c31d0136028c6e4850d17e61f2c0ef82c52d02332a336d3e90146026c0a383dd111a2394a3282fd17820bf4302c177179d04ae15d812a8b33037cb104591820203fc5de455381fa0adc12382168997040439b922c894b1ca4ac582c10d1219f4151836689071c5c40943f38d5214a21eec5730eb50a5e08082968147162c0b380a30b1618141ee43f181360d5a1eec4cb0906028c2a9809b0b1604bc2b9850d0b22223c90b83dd0b721664442868123ce47cc25296d507e20fcc1f291cb23fa4014bda91ac8b33154c28684830ae616444479217111a484cae68abd05a204442cc824121de308a302c20902c5163e1ba816289975d1405144c98712135a207c7551682038c5b543ddac32028a13dc24b057e060c13d961b28f5023e387808e85af0acc7354275848231420d6c241189d028e05193ee81a3034407840a38136028c9f4814707ba06b42a9850d0ae6120c2c8888f10d60c7413a962329be103c38797111026181213ac5530a1a15cc2418591111e485c45d82d7157a0b443c98c83048237f20d6c55301364fa40a3850d0ae6120c2c8888f242e0f7418e84c92c464fa404d8147063a0f7424185530a1a15cc2c8888f242e1324a6f829f0c7217042db85c3008a0b3cb81835b035a09d436095b900f1132628685730aa622ecc08970f10f5103e61982411a590f769f485530136051c2c584e5021a58f42729719059e0cb455e8bbb1796040415b910681474fa404d8147108a223447294650906028c2a982fd2c46537c387971717522f0c1b5c0e3119507be39b88768147154c04d814705fa15d42868593111a2394a328483014605dc39c40a38136051c2a985750a1a164c44688e528ca0bf426480a3097a07bc00e8bc90b1e2ea20f7c1d9063a04e416286a32e7a11840d1887c81471324241809b028e154c2ba850d0b262234472946505fa028c00e836b1729028e04d81470992120c2a985750a1a164c447921705fa0c7409c8343058a028c5d18ba50cda19bc125878d2c02064438782a3081e00b41c5806b0215028e16285750136051c2868593111a21cc47282fd063a04e419f83792ffa1eac39886a90146092c016838b17f2064407b806b07ba042c98083892dd2103cb1382ed2cbe132c0f781528993026c0a385530aea14342c9888d11ca519417e84e51792132425e88f1975216a45e144c98aea164c4479217111a23945ca833f2ffa1eac39886a90991106e20d84c291931c3c1b345cbacc222322cccc210f2a339217ec341157908e6325877683bf0cf455e40cb82f20bf406541078486374a082c01505722322074c74b069204e419182c10b96092cb388599020e4d44107810504725054074802304fa077c13748c9847a30e2182c305060630aa2cbc3330a0d138e18385570aee0ccc2cb8593002a138cbc344db96c6144c26d47cf961651b45d7428985121f3a460c1e1041d226e94e970e8cef2e3433b8c0c821304240b14673803e059a16bc89b05ae19cc6fe409ba7d2026c450c58b08da059a43dcd6b05ae310239ccb7f05ae2f220d7c003035d1ade06e948e8b330b04a0f4597860e16642cb950f0fc6047435b45998b320c1c2cb81232a1d1ab62bb86ac8e2b497c460442b8a3a10aa356c513145d136e59f8a2f169109ae19f877f04d5026e26d97b9013504262b781088137026c26d93ef27d22e6c18e8cc30a266044b878c9889b7026c02884db0466154462f452b891a266c18b44db8136014426d82330476319226dc09b27de586429588a109b514ae04d852b0a06145c2898be9067e15d415e95d508f61fdc6cb86ab91da055a295c0512fc208cc5c244dbafc22fca215c74b0855026e241809a88570b14136439f82fe2eda04dc39f0856136c04d808b0a560904672452b8aa614aa04dc4db085601441cf855327de13346108c23130219bc00f8c250aea2114877888d111e0b4490992172b1a4a8c96386fd0d561ab460d87150136232439c962d16f5136e215839f0aa64fbc26d82bd0a4f08cc00f80511721136e02885530aea0dac2ca888f242e0af4442442b80a20e7c2a993ef09b6007c2938ce910f610ac6124527a7de0e7c02884db0aea2114446888f2426485c293879529f62cdc18e970f19464ad45d24527908a22342ba8527063a2dec90992b52e1e3052293cb150a4e308a26dc05127de007c47884db0043) (ReplayFast.packedGroup 6 0x1126281833d0aee57dc15e819d0fee11ec23886ab1155056e04d801f067a5f842a8815b0891145e363809a889315dcafb9213111a148c244848d1b49056e2bb860b05ba029c354815b24261fdc44688ed0a4652dc2468de688574fbc00a84490855138e37a86f70c720a3a224c58b02c6026c2248487829e0bf2224c09b0ada149c36381e30632395c3548585092a053c20695750892054a215c09b0d8e007c0f18487085512462ba8841171a53f4588448780a2121c248823b10b91246028884111ed121e6078bfd0a562e42215cc0d06f230421b3cc0d1082304217ec51710c50b562ab8551161907c62aa85511bc9078e2aa855117f5067624682bc82cb155c2a88b6c809f0e4cb0a88590801005e2ab8551165d005600b80151726013c0b28c91300e324c2aa819d191a0bf43cd419d802a005c00f8c95009e0594648980719262e4c2bb89b300a2304c17b8489029e32220b2c01502ca323400a8b930a1a322c2a882fd30223254af38c8482cb00540b28c93002a2e4c2bb80510f5e304a0b2c0151726005c00f8c950682013c0068c8b0e8e154428984872f0e20aca894017802a321c00b8015009e2e4c2718b2b048a324c1998555157a00543624017802a321c1218c90802b4fbc16a819d03e200541a8801702ca155455e832d1d6d06760f8819d0b16058c2668015027215b400b88e10aaa078c3e585770b266044446921311ca0d9a0f1c2cb06320d0c125842b0e96078c002802d09be08e21b3c5e719490b569f79619033907c600a819d020e2e9c3638ba5063207c45cf81052e1e2e520f8c5750aaa0b2c18c8051173a2dec28980eb111e485c16a870f03e20d0c125874b252e09f40dc877083e30b2c5ca833b2b1e1cc41b3419d892206742bb80150d8e005c0f8850d0a26238466887af183507c62aa85770632164cc08888f10d607c447082fd19aa09ec65241f18aee15542c9888d24261ecc1a0958f2d961cc407b802d19421ebc60a40178aee1b1c1658ce90dfe484c4038ca30686005a0cec491174e15d400a86c7174a06745828679173906762ba86c7174a2e8c165831902721ed43d78b7b11c21d3c04c8105173a03740738b9511960d0c125870f032209f4b0081f104de0a8c421819d266d12463828555002a1b1c3e7801f06a2059428680ff3022579c2c58ca1021a44b4246912909221482382c0150d8e1f3c00f86c719b61c144469213100e579c65147cf803e2e8c5d28b9f0aaa0f744479217062e5d145bd47cb829e1e923dac48d17451bfe44686fe8f67309467387af19d11d562aa87548f37586464a470b96722cd458a87b5166d095638582548f2f02240438c2a831f063c08f811921511c6e0e5871b2eb1080628e82008f273eec7e681151f551d6e1198c6a8a57144c29541e38a96078a3aac55119a51ce6bba81368e532ca4a328b1885031c3c140470d81ba1d3a382c72519a51bfe0758cd28d8f15acb4e46c591c2229a055c51701551afe11b8c90841704cc07e975702aa0844105881c8cdb1ab433646af85ce4f1a356c6ad112e134a356c3b9078a0f1c7ea46a39fda5e3c1d98fde8cdb5fd47f54641808e0e0a036c06d021518c62f994ae8c0b187410744cb8af2132a15ad62d2dce0ad22f3c58510cd178607f96068bbf18fc10745af8a9a12ac230458d8a1240c2022c32b0ade52b4022444f8c8e061c0e9436989fa1fac2d79264865f0d34227853329821ecc363836884575ae4194956f065e08ac177858d254a1b143cd458d8a6a1a142c6879706d21c322ecc3090506517ca5a4529858e14a22e8c84d08e9172e24d86c3112116ae320868d0df11666211889080ab060c91b81f90bb201522a7d78d253e1be2283c6bf0a8513c610e94bf0be60c7c2b38783068a0764a9c87050b1a11840d3828689b7114c9b144d3a32e47541e08fec87e346848d484d3221d0dc6367862706bb1174114429383b20d241494305af7e233431842238a361d0c37f80fb8e8603ea104c2b70b3251b209bc58b02ce005600a804f020f0d1c75b404f802a162c02781070412059a083d3ef0136013c0a3850d020e0054051810d03de04dc8968223056e441c3b288be8447353c5e085552fc2044464c404f820e026c08680a3044615cc0f780ef2152013c26d8b0a844735245f58d0d0d5a36ea0c0c5e7030107be08080ff178104de6768baf1d96344a083d5e70029013e06f80e11a15005609b80a3009e360c00a8106809f026c05181371b92013c28685ab0f95013eb8b809b014604dc6e480151baa15541ee888f242e222c6338bf3063615541ee888f242e2234909850d01fe564c0ef94ef05a2332c05387930cc6490c775804f16d104de00a813703de028c04d80f9020a35341218d32820b14342ba833b0e6e0414292958e83df005409b82230a1a028c0f7833506ba0c141b885e11cbe51fc39886af0dae2e6a1b8c0ff05fa581c35781452f710d76051824317de08d468841ef8a1a2f3c0f78d7e844704dc04d80f8826f028c04d81370446028c286857506ba14942a88371020a2f021b8d6531a8d0d7617e83dd0b962f02111c57517d6352495a9213111a177a09bc137002a088c051830506ba14342f081ef83de112a1aec31f01460bf41ee888d11ca0decb888b9a860b2fbc45a82fc84471ce400a80a307e2088cbd282fd07ba)) (q (ReplayFast.packedGroup 6 0x2465d5852f17a10146006801700fe04dc2b6833f027202440a3848727de601c0f1849528fe1aa4028409b892a0142048c00d002e01fc09b93ef063a601c082970f179101fe00b8eb1005a2eec0108c1102fe2ff200bd3e90042003436a813700fe0d040488755002e271c6698abd2eea051c60d814f05ee122465b4017882e1b5400b81470aee03ac2c280a281230034010807f068204dc2b681390aee1bcc3fb88ed0f561aa4048809b028e02a42aa82bd08f6014620685850cea4b2402840a98de6484c1c5409b83be5dd422440918de6484c446857701d501fe758807f002a33a40bf8cd480ff04dc75886f32426223403f8de9015615546d497e1029e107a03fc5771d621c942cf8147029e1cfa010c137069e0036006802117f201fc606802d073d01fe006802117f2154403f8eb1181e2e8c0488b1101362174248409b91c248ec387844d0a49024603f800d00422e8c37588f680ff003404d8021826e003403f802111c202a42ba8165002a2e745bd80eb0b2608f4071888f172e205c048817f174902465bd830b008a1ac4a6f8091172905961bc855102af08cc5c340a980fe23840068eb1110e2e9a048c70f116501fe1cd800d00fe02440f18379002a2e942978b9c8123003409b807f0ae60244054801516f6117c2c9823d172a01143588b96815312341bd88ed11025642048c48d24761c3c0488015173a1a0c465870d160902461bc86eb05a901fe2b9848d1d622ff45dd85050a5e1b146088b130d9a0daa006c39b02ae003409b8165012233641a080150b1633442a8851302fe563ca89947f2f0e339439880a70d5203dc03f4091882e334400bc3410efe15dc09985510a0a12a4ac7951328fe500439a80a90aad00360b28157026e0674470800d025e12342bb8eb10eaa165444787e5002e1c2c2bb83410eaa090c0f8831d0ada04e42468595111a4a8c3548827014e10342c288710f5a535c00287a509ba217c048815326fa3e4a0f8c015196605fc6554017aa120052006c1370ad61e0c0ce848d02ca055c758858b0442154400b8ccd02720cac20685850a9a12ac0b381f10a46140c3d282dd0c16080400692ff0c3a0da4162889e83e310343c1856b0272223490988e50f5a5524a5b93630d5207c2110c48d068215dc2c585952b1a209c951888d0e621aa40b181f1a4265b2c07b80a70b16051c03fc07f02cd0676246822102cb055c09b8eb119ce3354758816511c223d20b2ceb1002a12342bb85510b2a223c90b949519d21f94b768b39111a484c37a95c1194a1bac75880150aa216544479217292a33a43f296ed167201143584157826e0674b2781570aa207c40b286eb0eb5055e0ce82bd08f65f8428186f30fee23b4b279213111a0cf42bb84710a1a03ac0ab8dd8833b3ac40ce83172fc23ac4455419d8de6484c4468137033a17ec24685232b2215447588de91bba1cfc11b8d89059e080203fc07f00191bd6758824319691b1e2c880f883bf15540ef46c58e2a5bb2358c00d0c7e0b3c1a187490356066cba781cd00be094436092c10402042a356d63b18f61c4c3b846abaf124dca34ac05f02151a0e28288108a4b13345fc852510222eda155c2e72fd9066e15582ad05ce06ac0f9419598f61c6c0cd8195000e49d233cc8a30ca7037c0718b5284130404104409b81362fba0c0c327030118f62ae96828c67140c35644838ab6120a149c13b0525095600a8c8e805b095c016402184ae008206cc0d904a90bde2be82f68bcf222407745bf8f4203c20c0c1390ef500c601881808b5f5ecc8a04593905a2c12100c31f001a1a5495386830c7a08022abc6530d621f5445e452f9c8e1c92295c0f70a5d149e2c285af29ad14965fc85051801145e4739777170912ee6ab94651bd110aeb6787b8883f143425d434f8b160d3a1cdd3ef04ae12f4016438b911a0b740558da686cf116c11443178aa2379a182d7bf060a23342df88a885db0ec48e042899ff63ed426a8fe083f3480c8e484d52261063e0c7879283af469426a910c82b716ec2db875880d73b5c7da402d804214349f783190ae6133400a813705961b1c0eb833d01fe564c0ef87f3242614943e2888d2556135c2918731071211ec14483430496056c016838b1cd25054035979305da042c0fc96e9051611ca144c50d01fe0cf40ef852525561cc42a88555026e1b1c45f8de92ca6355a0ebd3ef06325c3c0eb41f984960b2c0c88343063204e43a796010546107a0ebc13727de005401086c70596162c083831703f2075c75b82f104d2058a0ebc55507ba223c90b84cd021a14342c581d716fe2f2cbf897fd0e1e1cc41cd41d78aaa0f744468873111e1df42b98337020a04045fe8b91245a3ae488381d706260a2218bcbc9020a30420fcc42b0a1a078c1ee83671082223c5fe886b242e1c7c18b8b1317221d3c04c80dd29ba1c3c0fc442b978e0414607439b8ee20d5e3b986490a410a3e32781d282b7037419e8573099a077c07f85250c664aac1598731285e5f6c94b40a390ea223204dc417014500861ab842b27de0054010815a80a3103424a8585106655d41cd828f2af1008600a809b00a25864c0385772bee484c3fb888d11da0084bf0859f0aaa11261198c6c8043026c24a8051004259c435484e2804352dc010415b8a2e007c0ad84490aaa15440f8964f1bd1) (q (ReplayFast.packedGroup 6 0x15a46358509004a1afa262c5090d610096262841101fe112428c8c4d06665f742eb87f30fba14b40718025025a1b1415c8c810b7a0072362c7310e6e007436b8237184114b62bd80ff095213142088519189a5f743f987c509ae1f743f8886b089225bc09482bb0756009426183250ab631fa28cc15f08911316224813f011a0af41928c7f0b9e0d0419e8c8102223082046c411061a1314281851b18e631ac07f88110aba40c438b980b057631fc196808d189913162088c6b2dda1f8c90984c518e65c542258c3f0b7a3202262c57f061a5bb43f1851901ee03f461f874b09f6129c3f5852d0e1e131428a86bf916e3162296c2c70ee5146690996cb190216f4a698c3f1842091c15b92b50a5a085a208c1031605102606c854c819b1464066410391622c6c3188b250812040c59486bf08222c7458f851504762c5428d82cf097a53148bf8b17056e2c62208c4090a360d0420480cd892e03320acc57d068210440ac46bf964203fc0818b290afa0d044588b1b0c622c940ac87f711da593c39494c51629040e4588b1b003e040c59046b18576038c4b741038812160ca588b190af64ad43f987c502061bec398922d163d18c60b08b03163e18c459086bf0d622c5235fc6c50d7d18c6204857f0a36568424d88ff09360b3c32585432d221de435c86308d8b57543f987c50fe221ac2658b190686176c58b8483011a2c9a35fd61916511ac62d6840880ff01fc6364391881a124c2c083908d1b21ac31e439190ae0e4423a4353892615941a992208d075e249b288568d0316dcb5946778aca4faa33ad0e3226204548c0406b8cea01ac09281231f2d19d67d6910102424272338d15121f213548af466d8d022e143388bf08cd319dc5f7463381fe04045e346259d463a1a308c35f0e6228bc240c50309020662305c2b7048e1c5ca35459384660d3a146c5930b160a3412a45fb8506517cb954263848e037c13145eb8bde22e215ec2bd176d173e2bd80ff0cd10af615e802502c10af615e8d2d022232441198c31057a5d14696400d801a20fa2e2c00d0b9d16ce00695e2833300340cc459f801a5a3a2cac00d1741164e0068ce08b17003464f4577801a2d2a2bac00d19dd15ce0068d4a8ad7003469f4557801a358a2aac00d1ac915460068bf68a6300346a9452f801a333a292c00d1bc5148e0068c708a2700346f7450d801a2f82282c00d17d9134e0068bc4899300345da44ab801a2f52248c00d1ae5123e0068c2e891b00346874489801a345a243c00d1a4d11f60068d2888e3003461e4467801a2e2a226c00d18c511260068c78883f00346344409801a2c8a1f9c00d16ed0f760068b5a879b0034247439f801a2cca1cdc00d1b950e2e0068c0886f700346d84379801a302a1b9c00d1b9d0dae0068dfa86af0034671434f801a31f218bc00d1b650c460068d9a85ef003468142dd801a32ea16ac00d18ad0af62be80251686346407082bd0fc6484c22596cb2c5a57dc68f80f719e2102464842bda44a59e46958d112b0230c40a0c3110281009600682d51a5a0094678962d0fe61f74692856905ee057c67d82b901fa146c2bf85a7092e341409685151a3100960068d2505ee146c2b4857f0b4e11ec16a8d2d0afa1d2c01280f726f20e2468c82bd1a0a01d428a84931a220db41e6884f242657dc7668c90857b003469282f70a361892012c00d05ee34942b4851b0afe169c0128d190a2a0af2012c00d05aa34b4b6587f30fba0bdc3a58d2502be33ec28d82c70eee0c5c09480dd0c9e3ff416e8d2b0f720094896431780ea193c68242f785ee347a17ec05d0f790bde0068d2505ee057c67d42f7801a0b5469683412b261fdc47695ad0e6203fcb0386a92ca633c43f987c50afa349411e82dd186234ac0ed8d19035618fc28484a9099218a216ec2d51a5a0c240268cf1046e324490987f7105e23b446194b705660fca16ac00d1a4a057c67d82d51a3e534c35f42d5801a3464692815f19f60ccc11b85d719221cc40d742bd892e3412066c57d0c21027628d9598808342c487a811722ad005600a973d00820ac4193809c802b00541a4832703b204e423e973d03460b1c43e8460802b005404ec31b02c10106361973c802b236403e81d9019a00540fe804101390056346953900290336b9e88d90346076403e861b2e6a4bbcb9080cd030a4a442f581cc85630764ba4923c84431eec023849c840317ac94841f1892e236a0f6c7870f12083a0f1c57b0612165a0efc569116d06760ce81ae83b7159c2e241af869a51420cec5b3298505fe172882882cb018c1d0413788ce1372082c6a9014e0dca075c66d0c6603ac26983bd234103ae1e497c481571ea405f80c71f1902a619381db0b6a07ea051c603292a5cac6c3409b8b021532048c00d03d901fec1086710cde317a028c6710cde3112006d3e911420032016c40b055900860ec8180802f0c9c09c8016802b07641a4847d0562005200bc0af0d8600560ec834908fa491c0d881af05f607f2006c017001a00540108ba502fe2e72006d3e9027201fc19f8051026e15b401681470aaa005c006814f01360bf43f4402d80fe0cfc0288555099a005c0068739026e00b42ba858b020a14341ee958f111e1cc490b823701220c740518b7d17520c4cbf88495058a1c3c1ab85308147005c297970f1785) (ReplayFast.packedGroup 6 0x2d641a380732ca62d841b787310672175c5ab4347820a2d3cb878105169e05bc5ac8319167a16a45ab416f87ba146c0b742d3a87a5fca138c4d92bf905be1388b5d02de0904208416f87ba05bc5b0827116ba5664584964f165a04145a7834503b249e446b8b552e5612f459e427187ba15fc0828b4f2b422d540b78b61161209c4208879511ae1cb429a95b284e30f745849731165a02b4a3894730d521cc424d954704e25954b9b416f820a2d3c1a395fd16ba0526088823b165904160a4810516c20f74406839e820b2c2411b8b2d020a08f4039973f1639052611b8b2c820b1e2c914804c80e70414698856b00e6350c1398d4502922d1c5df816f186e0b4c6a098071a720284a8687e32426126caea9549192e029c3618f830dee06fc11442d382de090461b416f820a34c42b580731a8651d46a084f10476325a0a4c1051a62057c2b54073820a34c42b5807302be2d1a039c073192e05241198c36829301cc64b856b02922efcaea82d32c9e1fc469c8d410fca1a4c0b7957e829304146988073192e15ac6a2836f304e15ac1b78731177e0cf41aa4073820a34c40399731186d01ce03988831a8101ce0828d310ad6203425e8d4519d65bbc3f1921308ce30dc0a48d39177e5524b6580a700e64f320a4c1491a75119e08297311a610d562eb8d3a820b041411e8237186e325c12184b91a8104162b582431a82351424d810485771c9c9f34105977e041415d93cd06aa581a15dc2bb296e0d5635485430d090aee2b5857f0a360aec67583251a8623a447687e50fee5b2c08a922512222d1a082cbbf0afa15ac19a847719d60c946a1830908ce3b3c1aa85192d8234f441787310a36484c082954888ef2efc2b5833506063b3c24f8d3d10620c8490b8d43292a34ea233cbbf0afa14aa226c65910bd10ae37291fc883f001404d441b848636da09fc13f1016489468343f397ca56ac5ee439f84862d721c5c15b0edd0dce456937086d71b540cc42d9ae2e05a2135c49506c107762b0886b0fca5a1c070850909520b6420d87d6825b09ac233410983ba04b4084819902d23a4c233823d0955091612283df085507260e481cb0d822a0a0eec109071504b6084838b0332077409642eda4aa09da096c10908ce0424096426b84661652096c31f04665c442ca41098332059c0968109300e5c4c04882ed0b1e1a942c7857d04d64ad43f887e5073e1844297426b8afa0d7c39892b50fe21f94c03813304d6113420f869b145e120431842ed8ae6162c2ba95d50fe21f9434d85771d26050e119847082130c7cb88814301fa16cc08485548287050cb0c855482870ce40a181552c320bb20a1c091300e1fc43f2961906e60d5c23e869b07e60dd42c9412d86d6155c07e8091090e0adcb1687f30fba15f41af87310f1e050c167864b24a61ddc1bd850302590daeb0c836a85db02b41ab422b88ee133c17685cf1fc107be11581ef1a910e360f6838c81371594206809a810f0794358808716a919e62d185c68c1b18349cc46538cf2194c59d452d857a037c29646fba6e6504237ad12d10a24372379c6f3222e45b408c8fe08de71bcc87e811b1f891bce08e81251f611bae8b1916b07563f1a36bd0bf022a442a0b8c6d702e2047409190a882e305c486e46d7a2fe1b3685d86c5822e441a351c3272ca10cee18b82d506761a8a146c28d0a5d1ac6044808b08211a96247823304a91a8e411831b2bf11a3e3bf877d06d513a60a596bf09d10e7e12a839f2dda14ba342c2431a81182e2ad80e30c1516662d585988cff0afc3e643218b02146c47f427da1fe1ec47e3424f8642093c391827c8b9f133c1d78ff8899f11dc17683c5075a3f8a176c3c9078e0bb223bc6a32f1e0f2c1da91b6824f133c8b840f3824e1edc23b80f287373e7c7d183bb1f4d092626e9784845707bc07e8bea824f1edc09383bd074a3f8a093cfd50762463204fcbef0456374c04f8d4d0cfe37441cd81271afe15f40af8b670d1e36f204fc39b024e35fc5f7867f1ba209241158dd3013e173a33fc39b064a09260938d7f04922fbc07e8d4d0cfe5c5c6e8467f873609240938d7f01ee2fbc07f8dc50afe03f46a6878b0a93146c162874b0eee1fac27d94f30ee617b42a4975484930af41158dd3024e35fc1cd815f17de2d9cb65830d0fe21f94b438dbc84570e6c0938d7f02be2d9c1b7873104e637445f7822b057a5bbc3f1881b02ea16f46a6422b824e041c6bf4127901e2fbc1158dd3024e371411a9653057a05146a6422b87361afc5b3834d11f2374418481271b8a16f46a68bef0af6165a093cdbd024e374418486bf16ce2fbc1158dd30d4a08dc02686b08457534c4074127873636f435f8b6706a20cac1928249057a038c11e8c650d0a049c1158dd2824f0e6c19282bd0d7e2d9ca6f870f17de0ad46a6857d05760ccc390851b0cfe1b146ce8075024e1d02362c74b0c8a0b1c3bb46bf827e22c2358c2bd199203a46a645cf82be2d9a296c2bd01c62db2291c32104f5146619a88ee88bf12b407844498a3659c407d87430eee1dcc2f681f486b332f411b8d74869f123c1a7852308be11c2046c2cd0eed00965c68c73004a10440468c4d2fba1fc43f2968918d502362248025011a0af418c82cb0a320cb41ac45198892009404682bd064a31fc63984110b9e31aa012cc730892))))) (q (q (q (ReplayFast.packedGroup 6 0x329c0078d751ada15a40658d79249a0114396851b1aee35bc0a3855f179a57542eb82330fe21cdc621886b00e60c9c241827b19e5032e00b8270811f0034010800f002e16b46ba402182be003600b8491001a11b416e400d8332003411982d4801b005c248850d001a0c741ba837b0efa0c3c006833d002e1244b87821b00e5003e1b5801702be35b400786630cde529c6bb400f802e057c5e6800f294e537c38785f3011e35e40658341004201ccb1680fd0fe21fcc0f18721102e207c6b780e3048e0adc2f4846104ce0a5407c830b032e310cb6c81da8043005c0af8bcd001e023c6bc834101961b541a480e72a925b2cac980a701ee03e407493590d9e0082074c349294e537c2f9832b0f0604e407481d905360f5c0c040e9880e1a82073c15f002e003c04780cb01ce1aa4b9e823081cf1fdc476801702be2f3404794b71af1032e00b8bcd1af2593c653408f802e032a007c01702be493c00b815f001e04446bc400f82be005c6bb8d6d001e02140458c43064e603c047801702be2f342c080050ad204e4b16965301fa1fc43fb80f92c0e485c476851b0d525cacad685a719e61cc427480b1073a19e49d1400f82be005c5e68d6d090a35dc2c0856901d201cc073962d2ca603f40a587f101f2581c81796bf10b61aa49899273001e0a0c20294d681d3005c6b686d501d2052c82b80150b7103a600b8d77027203a4097844b0fe2485cb95879519e605e462140e9802e35dc09c80e91ade33cc2fd80e30e2e101487290e9257a5a62073c55f002e2f34039962d2ca61fc407c885b242e146c214878d1ade12dcc1440cb89b223e200bc24301964fdc1a880170b7a01cc0738103060e041428d80f9053e08dc65b4105a7ee005c08294d510410416065835106b1039e11b801727ee15a40658cbd06aa1cb2065d3f7002e20340a44017a7ee005c0958351073e106a047c01500e5005e0478017047a2e0a047c08f046e005c082408f8362005c919823d009a01cc00b824318b21b0c0d892330325005e0d88243011e36d45f28237197e005c68393f706a2032c039965301f259c42e5408fa7ee1afc081808f0132039ca7a849c81cf1afc081808f002e090c682801b046e3222047c6bf020604e400282350306023c039884704960afc33f964928f6039c38782a32c4a235c11b80a9173206a43d342a38ab6157c6cb408f846a1afc08183090486013415c8be317b6157c32582cd011e167211ac309002e08d41518072846b005c0f28243046e08d2151c04d1759005e35f8103060606c412182a31b6a2f942be82370b2e32fc00b807285471afc08182db17ba0c0c121857d046e165c65b8073002e36920d8c1b127ed0a762498353275a1a0cad142918ee61a643bb423585ee0af46448c2928ea00520d8c7a30486011415a8be282df040c192880b01de06c46b78cff1b2e08742b0816e8363040c0d8823502c2157410e816f8e1e0bb40b74235864a011415e823b191106c619281b12e2633ca0d8c1030aba159cb7687e30fce484c43681692912109419481db2ea613c4197870f179a35e417688132a925b2c0398d71014e03dc3a481b10a360da492042318482310a104ccfd2dda365a0f1c325008a0af41218cf282fb057c405412b9b5e36a41188d79025634242628be6825736bc09581031b5208246dc82311af20c242ad92490952142418b85690646078c12582c117ce090c099857b2fba36dc3f8886b242e1f5c202823501ba4ff413f943d0e1e05f42608663083236842508446846b142419980ff2d161cc446485d483c708246dc8be703c601ca118c12b0206057c18b4209862e0c945f38d09098a0a72095cdaf062e08d46dc8567064a34241868da90a121574b43881104121f9c38780730fba0874a44879d1af23174173812b046203dc60f8cc0846b36bc11a8d7905460a4468442bb8a120384b4f968685230a445f342a3adde1f9c43684831b5108d611a8dae853f040415c858c846b2f9c18a97dd1d9e08d411e87f105663424a378c5c852303fc2bd8317097a3304ae687f10fca0a446dc821d0e1e1a346d44291897a330419e82c92b7e4d4c62e80dd05210a760af8d78848b1ac459f41c986fe5e3415d41ab873606ac85f83c9218106ae1e183bd21a905a6050808720490116022878b02d21202022c0450a8500b6357802c82d3192c16381690d221294344867d05461dc4390829d03561c6a0b4d4a72e2e05a4ac280458f1611dc08480450c720a7c16c404588ce1e2c23b81092e2e1a4424384a502d215bc1958045048a0a7c20586210391121e3c584770212119c344867d054617343b7446788ce1be223bc47729be08740b0448189360422233c46708ef1c843938422810f021ca8c44678dd20f76a53981327ce05a21cfc51b0c590ad619283511b6e0af445894df0e1e1c9c3908da5098a038c07c82b500e60d64230874b0a510d562d2850702910d1e83280bf21fd052611b8111048632f2082c23d1831040e584810516be0f741a38b610b0609cc5a7814916ba51d408194cb04622cb21a3c161161215f40828b5f07ba0c9459e9717101601cc3598503068e1fcc40f87f1102e0f740828b5f043a1c3c192880b16122cf415b824702ea099c398830b163a01640ed4347961204145af962d02df5c5c0394105961204145a783dd02de) (ReplayFast.packedGroup 6 0x190200cc01f003219cc00f856901f622dc00640fb8ce6161c28d801f0ad2169c11682f301f616f409587430746088c288816908b64c4c469869925820c120bec3b9001905a6339822d05de03ec28d87430ede1a9c32381f4803f007c0b0412b8256024209ed43d00e504ae166844881e7145400640b181f252ec09740ab8afe146c1808393116e125c0cb88ce80eb01d400640818cda19a203ec4af08c101ae0358168809350f41e983d5036a17f427f806f0372012403e8081035202aa040c07d00920214a1e83d307aa06d42fe84ff04fa031c0c6407d809250f41e983d50bfa13fc040807d01e619840918125268a3e8a040c049287a0f4c1ea85fd09fe01f43308123023a04940be9345017e3e2a03ec07d009350f41e981b50bfa13fc365804901625e8a024d43d07a617f427f83d50092020406380c12e0102060408123032502067d180c51ef50126024813d0bfa13fca1e83d507a6037404080f3018e03147c2811d035502060d092fb010209ba03ec0490bfa01f41c3406b825601aa03ec06f009201f40118003027a50f41ea81b50bfa13fc221819b025606c4035418d8006012409e943d07a60f540da85fd09fe01bc0558f7f00fa008c1c38443036206340b441b181ae11a20d5d43d07a60f542fe84ff00de06e40d58f7b1efa0e4c98041ab83363e5c0d4d2f92e5e50120cdc07d0bfa4d7c0c6c18d0306512a0cbc5372cb611ac94d864f0a761d7a0c9d7a92f5d04de2d0813683031e5c122417d9f4602fc7c4417580b6546a0b7c0ff057505a6035853f022e046c7ce40f381e60494bd64149af86052408b81211f65027604e800c8293434c851811b1f4503ae0758403001905062b082ec827f2f5c07f8d8a8257045408e81191f49015e90d8056820b04340c74103801a06ac468825e81e73fac08e8fb281d317d49664001879a171443280012ac9039e02281988197037c0708c2c8163031c0609034813b1baca728fc307624582043c40104560032039c3fd01e60032010c3050019005e1b6800c801f02c4293400d801e00340b0400f801e01cc0108017001a040c0be967902820824ac08c552dda30a2039c021002e0034081813f002e003408196ef2dda369a010c021064a003a010c021002e003408180732afe021416580872b5659d4adf8d9718aa5ac465b964f1b4a3adc349817e810f00840068103002e01ccad581071b5101ce00b800f001a040c6d3968701c2567c07682d12cf2316c0428d9f00e636e41b7842f0e6218742eb8dad0e9a021a039c017001a040c07096791b3e176c039800f2c5a1fcc3e284cb1b5a12f43e08cbf047636d2010c017001a040c01083f2810f1a1c9104021802e00340818bdd01c2567c5c195812cf22f6a00bc0170042021c5d640218042003c13980170fc62394909809d010e3424aa496cb2b5a52dcb1680a701ee1cc4354970900e50276007802104e6005c3f19213010e3424aea8c88810f003c1928021801e005c3f19213004213340438bad001e1f8c9098021099a021c439831917ba041cb87812b099601ca047c1832f9d0086010812f011e005c5d6408f801e146cb38808f097a2e641198b8309361662047c00d02062f9418a87ed11c656640654021802e1f8c909812f003e0084039962d067203f46848155015a12f466040218bb6007c00780170fc6484c0738d08802f1f8c909800f0042005c047812f010f57042258086811f1f9c436801717ca00845ef848317b9021e03985bd0255005e01087e710da1f8c909800f001a040c10e870f002e2f7c31e8bdc802f003c139812b063e003400b96cb01ee4f340b78343058a07cc3a4819a8043021c039800f00420034081830d0fda238c3f38819003e023c13b870f043a0274065cbe317b652d45f2409d801e1f9c40c800d020609dc387821d24920c3415b82470fc6206c90987c7026203f419c962d042e0a5417181551982065c0ea80a7068a0892047c09d001d021e007851b2b320b141a18257001a040c06f808f0a360b143a58777001a06fcb87831b010e028407790170196407a047c51b0e961ddc3b985ed0ea2003400b816f0e5d00860748021001e16f4095808f0f1604bc04787e710da1f8c909848308962f72074c00f00420b1428d874b0471032e0928f7a811f008400782570fc6484c04780cb1b5a4adc5f28db901cf5b2c07b857f0a91032e010808f0fc6484c00785bd1b72112c5f2408f84ae0034077800f02fa51d4c03816880431f8c40d9213001e01cc0108045011e2f94b168db8804300340818073048e0adca528020811f0dbc406801f0e6204bc0ba829717310086b0c87e3242636a4b168bdc801f02440cc800d02060bdc06f800f0efa5bbc2f187e30fce1fb4331881911c6008432a8311011e01cc162800d0206003c2b182f7061a192c135408f83320bdc007877d001a040cb7787e301be178c33187e71032008418681e904c500860068103061a04c416a84e5063601cc123826302f60cec0fe84b903aa518c16e400f86f65c5c084400d8042005c248800d0926003c6bc8111019621542c4400f802e12440068139083e005c248800d2b322f3420684930ada04e42a3800f0d5217846b8860f29c1003e2a384a70afa140c20684930b0215b409c883b08ea0e2426e80a7028e552407f84f8801b00840068017011e)) (q (ReplayFast.packedGroup 6 0x3f4247817f0d2e07ec37492c1036e05020a1c49b0652058c18e970f02120c7c022868f093201d4048832f02b20c3c0a181690aa9050e24d832902c60c74b878109061e548c18f80450d1e126403a8091065e056419a95d50fe2485c0b4814302fe198c12ac7530a6105a612382b702d105661ab82550afa05dc2c580fd056e0d7c167864b2dea056219ac3290936058c18e832f0122126403a831f0daa02149b9804b00be018c19a835704aa15f4b8782cf0c96162c07e82b706be056487e85d322050cd6194849b093201d418f847b0b3e02b4064865f0fa2484c0aa80fd2e1e1552197c49b02c611b4194c49b02cd0c7e24d831e864b09ac7fe929f060d098e8c0916903aa45ca0eed1a722fe47140ea81c723e105ae2ee816a8263056c4254027a6e6009a076c64b09c61be434583650e3500be284855d01c212a42bc813101fe0d04225980b0bae17543f887f30e661f9443587dd0f8a03b4261812909ae07742f2802f03c6098c3df871c863f58640b342e78842027a171c2e305cd0c5e816904d023a40da18ac22d0462027a029cf9500a63f02188c4592fa10b2e1658ff0853f0a7c8cf4305860e0c12029cfcd200e40247ee8fbd00a600d4259430b80664b02183c307041209148c943079fd206c47ee43058cb618ec181c1e323890a5614a968085ef0bdc8ca8fd10412462217bc2f7048a078c8da42f79fbe06c47f542e785ce4662165c2cb23350bb68fa81b123990b9e8dc81e31fdd0b9637182e385c606ac0fe8fd685c7463c1158fe485bb3cbc0d08f4685b73ab474742d9a33e3fdc11c91e285af3e9c0f98fa085ab0b5c16a822b04463f2a16bd1631f8e08e48bb42d59f8606848b242d39f9a45a4115917a85a34484115910e8597078c11591ba824f15940939221093a1a0400383a110750b1616281ab03fa3f72162cfe90456464a15fc22304723fca13bc27723420b148c54277857e0b1411c8276857f0afc0d881e31ff109de13b8fe0858b080410581d51fa50afe8c691c1048a3f8a06fcb6f01be0aee68d80e11689032e0658410857347c40d091dc856b0ad48d391dd04563ff215ac2b5233e086c7ee42b582fa09147fb42a3a2ee458c0ea916a852f09ac14b8209041647c214fcff703c646fa14dc6e3085503460ec8349108e034214bcfe9237e47242d281a923890a561729374851317d4425428386920764b42427da53622da03ec38f013601f441d427ba00608d47ee4273a00208d47ed40c184e6030413b4273840206c413942779f9e08d47f140c181820914104903a84e73f54060903e84db09b4840908703aa4242136c26d20fe08d4844426d83620804841426b9ffa400c1008fe884bf3f6c0d58fe6849f46748de81e31fe904f60e988db0279093646d807282af4d540ab422f845e08040d891a8845f47bc0ea91a48427413c0d8904084233f9c7fd81b11fb505d63098174832319240cc4173a57e18d412f415791b60ab20a0c141042a084487b4141a0c6084c8374127aeb64eb207ac81501ea45b426a917c81eb134409340b3842e0a2204bcf810f763dea047c0f504fd02263bc877704d61bda02ac2cb1d6e0bbc0c8831b0122057c02a80890b42169416980970166050437b808f0e460d94afd41418ece1d8431c827f2da20bec07ad6af2bc102ce177817f0df20e643b3827e812f1a4c9f54089897a13941b14055845e147c2d884a30cae09ac136401b80362f442a8805517fa5d145c38089173a20341208bf88113006c5e8805517fa5d140ab405580362f4402a8bfb063e5c445ce815700362f442a8815f01122c3202ac05517f2006c5e882cf012e2e1c20e824e812f01545fc8551003609345e84089831a2ec42a8801b17a2087438795812e2e2fa40a08bc280ab154424d801b17a201145fd855102be2c3402a8be92cea1f8c47280890c960b3cb4886f70cc61aa4b31870f0ef21dc42d6851b0e622e745fa833f2ded01560228bfb0aa2006c5e8815f161a0c542b1864b059e12843e080970dee2fd45c386a92b7e1f8c3f688e511c659dc1b08bc28037090c5fc801b00aa08f45c3405584862fe40228bfb0abe154402a80b302e62ff2059c66304862fe40228bfb066a03d45d88237059a57ec0c18b9d034e02ca02ac24317f215042a8401b97d208f411b8055170e2e7400d8b0c80ab1544121823d046e2fe45c38b9d00aa20345fe424f84762e72126c15f11062c32059c24f05f501562a8805528ea09da02acbfb066a09cc13d8be917f60cd402a88e3243e5514387866305ae093202ac7c90fda02ccabf82b3010a015213dc277012e154213bc24317f109ce34f8bb084e3187cbe8426f8a260de4ae6835684d71c043024267a28644f40d8913884cb36546c582bd17ae1e3c69b41d783ae462a131c3a306ed097e1d183cc801b0f3c006424b87a20032122c3c1001908e61e1800c846b0efc006423188fe0032116c48b001908ae1de800c84470eec006421b878e003210bc50f0019082e1db800c84130ed40064201876600320fec3b1001907ce1d7800c83d30eb400641e3875600320eac3a9001906c61d3800c83570e9400641a9879600320d0c3c90019066e1e2800c80030ebc00041978c0e0dca047c2c9011d014e029860c83271b9c100418d864a02420b4c337041504ae187826481f707b4383401f8bde) (q (ReplayFast.packedGroup 6 0x72c01a807d0e9e22ba03ec04f000604e4069809b115d00d602781870006125c2b48581064e076409c83f907260e54086812d05de00d49b480d3247a49f42164035809e0c9cc0780db03ee12bc042400f809e00541938711006a003cb2e805f019e01e4c07874f092e0e4c33d8041a7fe22bc35e400f806a1c440578643095a117c011874f00ee0e0402783270ad2603c01a80150e22079409c85450a8e03642568825071e018c03b800f0c8e061c136807d0082099c05391852382432c08b9118814f43048878117234101f603e81dd040242f408b910880fb08d40ea91c4806b013c0ec801501ea1c44057802d015a0c9c2b48139021a01f403183e311be04b403c802305ea0e540988229014e11a425780d30eb2603c04282fb065a03e403881e502a600d2042c79f118100d604280f92ada5a640ae80c921da00d41f8415d8a12443489584bf2149032607c801b2b261fd490987f70fa620bc47680c909761b9446182648263013c2c085690e2219440ec812d05ea02bc031802300f2237c08680f903ca04e423584650d8615342578461030e41d40a98131006a142488f80bf20d504c683380bf221501f6027801503b203d4388802d064e01f40e081c70b5a231c35e809902624a44a4b838a8263013c11493ab092e4ffc1fc40f5869a5c1a03ec04f0e2202b400a802d02ba4eac24b80f9021a03d409c815b0c9e072c1fc800300fa04c20aec04f01f2043407a8581064e15a409c926f0452215c0ad86c90d9e1b0c15880fb010a101422a8347020203fc2c8863303de17645e4415591e6013a0a9c591048618ca068c45d06cd00b6016815310f203420a9c1df009d034602786db03b6109c01680d10ad20c9c205861903a1053e2d2804e81a318641b880ea805b013c0ed85c10db6109c2b4975329121e0c00a80ad005a034401087690c2a185c32280b3021a15fc424885f2d5211e2059c4fd0de603e410b80b303c6075a068c04f029e076c06896ba829f013c3608569116e4eaa068c04f0d9e076a016c04f03b652243ae87670d9e18a200ac04f064e07642b48015052600b42f386a2805b013c00a81db0e921b6c2138293069207642b486b5044e089493f82830c2a01940168020802b03443a780148293013c28f87f880430ffc010412daaae089a068c1d9064e034404994d881a30d241938139058e034201ac035285904ae45b804e8213013c2b4813908661f7a073d27d009d034606892fb05f20a9a05dc04f010e11ec14b40ad82be013a048c8d1000e4f0a027c04f012206640b380ad1136192c16786f70df21b0c35d8194815b058c0b38199015a0b3c02784510259013e0b384e5009d019e24c8e62809f0664084878b02ce0c6c04897432a460b3c32581632e220bc4196804f0d2e02ec053889f2e5a019c33180e7028e16cc0958599015a126426984c927560adc7d6412b8332192c0b382cf021202442e1927509e656e4354812b02aa1fc490b814902ba09542ba414988fa538c292412b81221324a71801a81cf192c2c282a9096a13cc3b892690e065a6205dc19902ce058c18d952305e209a417a97110c960b3cba181090f1654f404880bb015a134c26483790a0a165415b82470abe039c2c286ad02f6061c095960502fe115430484228257198c25a96ff0255039e0a385b3021a23ac10a90648177059c0cc81630636548c1788697009e0cb417797110c960b3cba185ab0b321be437b80890b861aa42818c7b03ee105436580e7004601e425782a9028e16cc08680db01ba02ea073c19902ce192c37c82cf06365c442cc85c318f607dc36581632a460bc4048801300c6233c2f38152817704a43ec921311ca564c137967709a5013e0af889b02be013c05d809101ce0c74ba1834f04665c4414640bb80ea01c418e82cf051e5c140c2831f2a4615c4bd380ba809f013c28e80748177126432680730bd60e1a027c17702be01d402783290175013e0af814f00ea01c40c881492626013c0af832900e9052603a8149065312640cc419180ea057c1c98091107219ac25681910b7d052603880c7029102ee03886cb0cc2052c09080bb018e41720a7c31f029e01d218fc15f0331039e0af80e6861f08dc1218ce485bb45040cd817d22710b1613d829f0c7608e48f8429f835209148d5427b84f63ff20b4c21b03d205f47e7415982b205a479981a91c3505a610d819b1c49056616e8e2082870b1414f4141a67e192c9be84f306b649d477c968c8023004403a8fe8802345cc0a091c50022434408a911d00be4b049b9803b208a44fc12c803d2326050c2d280c5237d050e048848d002e1222008c03926fa4eac008908b26be02dc82241418246047486893af2239030699f937c81131d1404440ad89360ca444d849b02c6126c0848329065e024424c8075063e11ec0ac80ad010a0302056c0ad0efa197c064847d0aaa1f4418785528183126c18f8495093201d4048832f0652056418e8141028611f42ba95d5046603f4a91835b059e192c3f9848f250e07443ee817f24d21ba401080c1025203740a985350a66597c290889f255a14020a1c49b063e126403a8091065e0ca40ac831d02121df41879523046605a4238855502fe575433187f1242e09520a0c49b063e126403a8091065e0ca40b18159066a0c74b2a95232e1e0bc40a185750466) (ReplayFast.packedGroup 6 0x7e67d98faf04463eda0fbcfff057e3f620e1d0c903aa42fa018c6fd097e00c20dec1c30379077e9d5815c82d30bdc0b482f703be3f4c0d58fe083e30bb48d741df85ee07f4115918a83bb021426d41c9862a476404f41c38392066c0e141c9839207a40be918c839307248cb41db846a47220ecc1d5036247c20ebc201235507260d891b6838706f410082352311065e2f28196837b06f48ca918b03e646820dec1bd236a07548ea41bd8356088c8e0404f8cee013a0dcc305009d06d614b804e835f4f8c02741a78cb6013a0d2c27d009d04de09b804e815702ac027419fa90e013a0cec301009d066696d804e8137026c02741958392013a066c0cd009d0646190804e830f0e44027418591fe013a0bfc221009d05ee31d804e82ef16c4027416b893a013a0b3c917009d058e71d804e82bf20ec027415d90ae013a0add5a1009d054e396804e829b199c0274149918a013a098c21d009d04b6c07804e824f568c0274125ab32013a088d221009d0416a5f804e81f7522402740f5a5e6013a078c57f009d036e28d804e81b3160402740b38a3e013a057c49b009d02a6249804e814f169c02740858b46013a041c5a1009d01f62b4804e80f7159c027406b8aca013a025c2c5009d012614d87e123c501062cd804e806f010401b80491fea088c8004049847208ac8f04041809e10342498565008201240358f5d23c23d7c10d804b23dd01ae027840d092615940d481a11e7a476c79f804b89ba5f8a024c04f0082124c7fa900103363fec28d97e28083013c20684930aca002c0208ff5200238ac716819b013609247fd4041809e1034249856500823d748f08f5f0136086c12491ee8083013c20684930aca06a40d08f3d23b63cfc124809a806f46a47ed81a1233900b602793ab006e237c93e4015809e103424985650b02049c14e97892eb61a04bb7401184625e7a007c00f0b5a013a007c04f001e069c0d1856902720054016801100821d640ad85c90b0203ea020c04f064e15a409c87850b06102441e4011809e003c0d1802d021a00540d381db034a02b41938011013216d4020879f033a4da438440418cb204440ad869c8023013c2a58545001e069c0ed832703b2231c91e814d037206dc32c869d002210d408480ea805b013c00a800f034e076c0d28711064e076428d873d008201ac024802d247a0534343939c805b013c388800f034a005428d81a7008201ac024873d064e02640168085009e146c32c804b06fa4ffc323802080d7069c0d28327000607b44638eeb0bee17d403d82f9104a13d40104049809e15fc19385690272153442f845f0b6a603a020c1a50e220c9c0df81b700f2231c35e93ff0047013c1c984e0802b013c00781a703b606940d18711064e15a409c80150afe146c0208023037606fc0db87750d7a02a42f984ad03da10b2020c04f0afe15a409c874f0bee49cc22f94f30a99008e02780150a3615fc00781a50e2207642b48139005a02bc01184ad09f613dc22c82f524ed00d624b804e805b013c28d800f064e00b43279257010e012402088c6805b013c28d857f0ad2003c0d381db034a1c4419381d90ff2001407581b90c8e1af4054844d0d390056027800f034a1c4401680150a3e236c03c844f26ee053c0a1401180221d3a00ac04f005a005400781a3021a06bc0d381a5015a0c9c0ec80a7089e020c0f680350212571a01ac06b006a0814327807c814f013c01681af001e069c0d181bf0409020e02781a3021a069c0d2832703b204e422781ed013601ac01a80eb24ae01f646880b2806b1fe4ab58718805b003c19381d9037606d40de88c70d7a02640168035008203aa01ac04f27fe07c4010402d809e05240164015809e003c0d1810d034e076c0d28711064e076409c85450a8e036417f821f0106034c257980f0e9e010400a81bb036a06f435e96990ede00b628f85a50499005602785450a7a15a409c8291009e147c03c818e801f00d4007802d09de005444a802d006a003c03bd6470e76049483e404b809e15a409c84da805b013c01a800f005a0c9c025980f0e9e01dc03e8497014d033e40280cf2cca3eea067c121023642a2053c32703b21fe4068802080fb013c193864f03860f9c32586470d7a4a44114845d060901de02785692705012e0568711006a003c19381d900964da40fd814d0386021c07580af070a0e5c03e80228097013c24b804f015a00d4007802d064e07649b481fb247a3c740e1802100ee124c02540778c5a013a025c2b106b900d602785a5006a012c008c04f03b2004404c927c8097013c0ec803500220f7c28d80ad0a3e003c0168327028623441d093b3098e4da491e4035809e005428d810d0a3e003c3a780350eda4ecc18a8756806b013c28d81048023013c28f83270292011c04c8202801f013c007851f009e1c44007802d015a0c9c0ec81e5040e4eac03c92c10452012c03180350e9e1fe405385a500221d943b581c10a3641d403b80f88193442c88a81d5224101de0fc86710c0e067c40487fd2ab605ac86382612365004602785a50e9e19d400881f30f8500d6009871101e1003e027802d064e003c15987110b5a00d49d580790452004c03186cf10ae0ac403b80a7838a064c35e4077864e0cc49928084806b013c0568015001e16b438882b3015e00b403b864f0046)))) (q (q (ReplayFast.packedGroup 6 0x13c0a780b3015a00c4047811f00e603bca1c943d2f9d023e00a80310166015606d88db03a100c60568015029e036c0598761117e00c442688d100aa186c3654055800e4ac40b5812701625e2420e86d280631d9c0988015029e02cc0a1804125624a7c0ae804300120444206846f083a1b0c97e40158166036c05680c101da005410681c501bd005606d80b301da02b4060808f009e053c02a87670ec20fbc0e2864b026204bc00a803101fe040447840318206041c89290a3221645040189126820f01bc0d5909e8207445403790a08193087c88e405581b602cc07680ad0182013c0a7810300c2072ca1e805500b20484b4881152ada0322081d37300f200f402c8121022a03260fd80c5019103b603183e311b613ca071c3150f85037e027814f0166585c96680590242045410180c9044606ac88c408f8bb602cc05684e50d560d0c02786ed01b6055c0a780ef27a20b0c0db81bf00c2595483a8079007a01640908055022a0964076818103f501be116852c80ab03bc02c81210a5a045411680c8809f036c059830b01b6053c01780b3021a0d0c1008142805f036c01980b32562075200ac0db0166053c00a864b005e0154037804f03a6072c46d80590bd64b32027c015005e0154037814f2a72150c32580830166000ca1e804f01ca0162037c08f057501560a7854306323adc17786b904fd00be05980ef0bb612f402a8140802b053c05980db005e005499f937d027a13ca00ac0b301b604bc0a780df00de176c083820d097a04340c187c3002a0c52037c2bd057601ba06fc25701de037c5bc8de5181a01d4186816e81bf023c037c22d21b100be06d812f0ece1d8445f8219005e095c077808f217601bc874408f84ae038c06f402f8c7e191c0f68761117e1d9c0418041029e036c09780b3020600bc18c97cf1d6e06240e282ef05e6023c13f820f267e5abc1d0854d0cba1964102402f9a362d145dc802f1a5d040e0a792cd25620fac019822d0cc901be059825704b60974077806f287a42ba037c14f0166036c02781c507c642ac8a081ab2159013e0a780db0166040c009821d00de01b403481d10cca0a543b0864b062a22fc0c3804e843b02cc0a1421996f237f46f2802f1819023eb68808e8407016436b81150405047e08f803683ab50f40e78033021a0a949908770823f07543328113023e07f487e42139f6e07cc7d941d5806e075433281151f6e07cc7d84037806e084c86581fd21a9084e01b826103424322108c4352f190736be88271122616dc09393770016503a0e1c1cd0356088c8e44135a33e04d48f1405980b2070a105c20b1c4e088c709420b834208ac7834209862a3fda100c06d021a0944a5c41f983f20b4411c81a1221507ae0fe820b2241078e0f5825503c607f480141eba3c646fc1058ff683c707cc12a41d59f8e3f140f98fca8243048415141cda33e464c0f991aa832313547ef413583aa46fa090c1210356088c8b74121a2ca07cc8b04105a6ca1bda072c06310c24d92065c6530a5a08fc06540b180d602a49f5408ba436559a03fc1110136010c9bb85bb0b6e039202dc3ed02d9016602c81f3044642f202cd0cb0356430201bc2d71f45007e01b801f23f500de0a7920323a607cc8f6401f8a06085c00f803700b201fc8e381e9045e016c8f0407f8a06080411a819b232246f402dc03d07d201e402f84fd025e01ec058405980b23f9c100900080b308240d491c6806f007c090801f00b201fc01b805a80ff016400f80f300c6237c9b980790076041409a86fb2412039c04582dd032207acb48807e8117116c3788229013e022c635413580b2007c46f806326fa073408b821109da03c409a953903c61e0c03d854d08a60642108d12f046a44420f1c50311be018c9be937300f2058403e86a301ce054c2dc41cda1c208d48624135859e018c9be88df003e078c09a817d046a189c1098f5d1ebe097c870413580c6007c2794105a0a608d482040598a06085c07c810500b20592082c217025e03e408288db003e04d41398f1d0399048628181a90242091487082192351016e715801f04e638b409a837f0f7616dc7d4811700b63ee209ac13523c206a47fa41358336086c800403781520e7401b401f8a06007c09a850300d6087209ac5030152007e00f82110c324f140e380630c8e078c9b9937d026a05f4a9c821308ba097c83080b72045097e08b812300b64412109d1790246435a108c075201507c630c805b810a0c4200fc05b03e2007c104929f0421007e7f38121048a433c00f919083e34f140e381e3036245c408e812322364ebc86741e3a2ce04740919111275e431202dd1c303c63fec9e281bf038a46948ac91450356016c30991db04261fec41b8781265a424c23181f084274ee4aad821303ca37820f1d1c303c64a7c8d2424f849e097c11581fd2321098610581f31f4509568e481a11fd1091e12382551fd207a47fb4255843608248df4247a3ba3ff40fe91c4846747c48d3822323b908a61238229046509368e591ad036247ca123c22923f908ce36e920484531b8436c91fe844f0b1c087422584f60a7c8f88239234d088618391a706063ff210fd113035644a210ec0d9014d085686081a11f3d081e06d8024840b0b9416586d905c5070e0e190d4840744240f9910e83f7409c81581ab2051) (q (ReplayFast.packedGroup 6 0x2cc006814f00061db4004801b003e3fda016c01500061db48d5800901b6000c3b6814f0166003400d802f00061db40a791e2803f02cc03a401b80c6041200ac14f000602cc3b680090036078c00a80b300061db40a7800900361dac3b280db1226073400f891300620684020803705b600b201bcdff1d5d00c646d803101b2244c717802c806338a47048e0d1c0e0d2c71680572acd00b6035807f08825234108800b000e092200fc06b0166036c0239447291a16dc00f83a0802b02cc001876d029e002400d80db002a1eec023806b291a1bbc0279365003f4cbcabc401b81d21be200ac14f00061db405980db002a00dc7448e870106244c016807e802b00240a79691029e02cca468031003600543128e1a803738740898ea4802b02cca468031000e002cbc6928b0422053c00187650eda036c00a801f081e006c124809a8063000c06d8226803f02cca46800700165e349458211029e000c3b2876d01b602b4029804101f21104124801b803e01240898190802b0b340014009829e000c3b5876d0166036c004878300f6102c1ee808f05d600540ca948d0bea4b34016801b058e043c3ab402da91a001c00585f5259a084401b80410492110200dc0030ed6537c0c680b300dd0056001876b0012537c04783dd01f606340a7876d0166036c00a801b005a01bc02c402d82ca00b41ed401b803601bc018401b80e208ac0378214802b000c3b5800929be023c07d818d0262053c06590d880130054021801b0006053c06d80b30012523402a876d05b1006e05980db002a010c004948d00aa000c3b680690456006a034c0690166036c00a804300aa000c3b6900280d302cc06d801500860024a46805500061db402dc223003501560b2802d098d014e00180db27b9002605980db11b6053c00383a126ca16dc2e08681098e049caaa806b0c6e05fc3518161050e0022021c043009f053c05980030eda078a024c1070221010e00a814f00061db405980e9002100560a780030eda02cc06d8005001a005402191e31e863fdc11c919f00fe244a021c005005e006c489807f1c5e06847b0402f8456014a00dcfdd034246aa00ac14f00061db405980db00c601240169373038207fc10383150b5d003600180b3029e1db40f1800501b60104008800d00b600f42dd80792756004c16782530962550421b400d83c64b340084003829e00540018767001a537c0b0400d8006003401780b101b602cc00d80e7002a10ec04c81608037103406c85d102bd000e006802f002a02cc06d801b00e60b5446d800303f204540608119009e5504073809b265e034cbc24003aa4e4c5c96e81cf0006026a016c06326ca00b4093401b801a006c031805d02b9006e0599373005e003403586368023070c09a400d829e006c008800d01660154017804305aa0464104400d8166003402a801b00d1025e3198d5b01fa3002034c063062a4df43e1401b8daa004402a80430166036c00688db005e005400d875d055e188c16a83a10232045403481f7009e4cbc04b8fd11f7e065c7f6409780aa010c08a8119016600bc06a809701723e3a06ac0b300a7088c801401b91b60ab40f780f901fe006c1188017233d004602a80430166036c00688db005e1d9c3b083e3109a186446880d9002217449fc841300a6083caf083df031d014e2f882d30232014a008c76701aa02cc06d800d11b601543b082ad11a20f8c021802f0021035607d938107b900460f78193031e0b4c99781190021030616a820b0232387202ac0550166003406d80ec80ab02cc006931500a9010e021814f0166036c00683e30182199432583148183036c02180b3001a053c468884d07c64cbc3654043829e010c059809da252088c8984043805e444a006c02f0166010c0a780c9016600bc0a7814301aa00340a780430166192c06080e2801b03543b0814f008600bc00a80b301b603e407f801b001a005c0f782ad037e050a006c0d5029e036c00a80f901fe006c3b394df01be1d84021802f016602740f78bf10ab6003204ec02f0ec2036c00a80f9013a037407f801b095204043b394df0166140c2ac800d1792130c43688dd1da6192c00e409d813a13548b08115217902768b3811521890036254862b0a060ab415580e1098621bc42981bf013a093c08c84d50019038606e8115025a509c04e40df81aa1d843b3862b0086005405980db0a06037ca6f80f901fe164400d8bcf17b20aac25480170ab20384437848309861adc5d540e190a608c403a824a81bf03543b08767008600540598503023e03fc2c8801b160e0aac070819f01be2f6208fc01501b603e206ac14f005e02cc06a813481bf03fc00d8b07179e12a42ad95ab002e17fa06ac02f0166037a047c18d29be03ba021c02f0166053c0a180db006602cc9d586950276035c06a80830082053c01780b3011e010c06fc14f0385023e0418041029e00bc0598043029e04d2021c2850cba11ca017c0b3011e053c021816d253e1eec017811e8087053c04780b30086037c0f1411184263ec2083c1eb2232068488a40df807a077a021c0b3002a023c1f592b10086058404a874f02be10ec088408f811e036c059891301be001ca468103800a01fa06fc0db0166244c03583a126ca170c2db812705c21b42047c0152a81013e33280319f3e088c7d34015802a) (ReplayFast.packedGroup 6 0xe414c8b51062a01d47fb832300fa009c02f800c80730a645a8832300fa00d403a80f3029e00347fe805f004d004607f80008017001c001929f087a1de2003c0030072001c0058087037a00f403c805f0021002e0018039000e002c015c0490029002e0018039000e11ec0da4007807600e4003802b058e000c025865100165914006402b8076001c0548912800f000c01f806b007200ac0ac80eb00760114222843501b224dc0b5800b000e5e12022c03b007e00ac01c800301d60564081403f800600e401580eb0076244a015c03b0072000c46f806302ca4dcc9b282cf01b2039c2a180f90012131c10b802b039100ee07882cf0076000c016403b80762354006403b807600e4001876f015210f40018224807700e4001876f0152116c22e80af059a0b3c0e080b503760344a9c8085007632bc3c185c7001900ee0ff8588807300e40e38003024a01d4002800d1c5e07c41924039838e000c01f40298656537ca538029244e50e4096402981e201ec01480a729be529c2f9832b027200343c180390d42116440182fd037100e60068109087e13b409693af037100a6a6f94a70be60cac09c800d00f61e0c27384df012a196435084330872050c9d7812c80270d04066400d807600440098029000200340e08039029e005422d806326e6011c0229051022e4092023c50b21c5011602294430ffa229402391b1046a47da023c6010dba1e62022d13b046a451a01cc0390ca2053c00a400d8076004400980290002011401c865104c604740a7800c808b0044000814f0dea0474366403b8022053c01481c70076000402286f4807700a40e381c50072004432893ab037e004400980290002053c01d8045823a011201dd1c502f6451c8ad9095230a2adc0f281e7049a01bc8284011802600a400881c5037e00ec9be806300ba011c9be805d00c646fc8cf914122aa423c8c281e503ce01a48254047808e02fc84240478356422c05b932f208900ee0148011038e004c00080470f861bd401d8053022a43440d590c680a745cc0d591688077001403183e326e654e409b8252802300a4009800500020044031807926fa4dcc01d80470466020c0298f430f8603940dd87da80a7004c014801100c64dcc0298223018a410a029c013005200440319373018a4152023c117218e05f486c401380a600a4023803d11be01e49d5806100e2071c0338073007a01e400993ab252a0b249b4825280cf00a401e88df0bf2019c1c1407380e644fc86891512116474403b91c880e701cc0f9908f21b245548f5914100ef022c9c64073a402425c8ae914921c6559c309942880e300a401e807900c2014c1f781ca80cf077c014405380524a1c01e88df03bd011e01480a902d900a60018029007f091c15a803f008e014c8f1821b2005014e0d4819b1fed011e12382b5007e0ae47fe403f807e03c4053806b253d00fe0928090805300a411280050002033ca1c8047042e046c033826b1c5e07743b7402980520e24038822080530004023802902363fa2014c02908ba033c01f8430805300a4023c0751ff900a601480f1019e01dc3b184fb059a117a014c21700ce1da403b4001800244a40548001225200d4000912900fe00a489882350352444c0b68fba80530004894802907ea4f148898047225a06c4039911c808f00040a7912880530004894814f000244a401a8fbb225a091404c40018002444c04480470052006c00091130052023423d80531126021c8988089029a06bc144807d25de40bc89986df05cd014e014800122260f647dd808d019e014c061902e805300a4044c0012226023c04d85ef011244740f481fd225a4b347dd40898136023c00091132ad23eec10d80888137023c0009113226206840f98fbb277e4472047c001222602340924001800205f4044c0032259000604480b100020fdc0924029811e026a000c0010dca44c2000c47b013a44c4058841700023eec0148172800302c409280b1082e44c423d809d07c2000488e40b1800644b40be809b018a40bc05f907302aa5bf204dcfbb018640bc05e9073263e000c0674047800611ec06c80a7278a17bc02380f481334a7c889408f811e018c9b980c5205d023e23d911d019207cc9e29130808f011c067408d87da0f948948089818e3eea029c03f1d763af40a58053073101fe0a7912c80e744b4039865111be00e488990a9046a44c40e38123220d01ce8968fbb048a06a4889913100e30544067406f887e3782034c14b0d55019e07c8131025d016e001815a80b3000c0b1405787f605a202ac64b000605b40de82af02ca0234389876e80a75abc04d404f831a03ba022c077008a012646f803d275605740b640458d8a01140d8817d22e6018c9b9937d216e405c22e80b720b5011610b90fb022e42d401c937d2756018c030907922c2452c30981750f01010e1a1920f2e1d010611b8ce6806f13bc1c28220801b00348e2403181de13ba00dd5db003600c416381768063000c24c801b0c9200c401b82c1011100de01886490006006c02282c709d500c62f98066805f000c03e8152805b4a6c053401f8006049200dc64900061264092801b0eee4c94317862307261d6200dc2cf0349005600691c503b6464a006c1d903ae469a004c185000702cc001876d029e005406d8009001a006c016805b01b6))) (q (ReplayFast.packedGroup 5 0x27c05681670056361a00bc033015a005c00d800f04762e5a013c14d0055006e1208b80802f00cc00d801f01b2000c03e8017004e029c003c0d90026001c0028003027201f400680f708b2581c01290710d52191c31f820f006e104cb2a8478804f02b401c8026802f02b401c80f9002e009e11d8cb4802f03fc056964f08961fc43f992170fba32a4242807d0256085c03a812901ba009c6598195002e32aa013c55f0cde1e54b95878d182e0a04643401b81b200cc056807d003611ec24280590012007c6c18023004e235c301401b8066007c00780ad003600c201cd5e7007500c6018803b04e900c6af382748037003c01c8145001602b400d80311b0233d401188d7002900c61208c4f184e5cac46b8023a42600c422580f88037002c1a4813900fa0caca6f94a726b21c8439383db0ffe0e341288023003600a201cc0d9001602b401e803f001200e401a8028807f00fc6228d331b0233d418980510c1635ea01fc1ad048230d4613962d0fde5caa01ec323004e090461a965301f2004c62381670055003e056800f01260364001802d007a00d4006403d81b2000c0169369006a000c00392c109dd003e788800e8077006401cc10d0d8e0002019c01102c100c690996cb01ee004c006402f8016090c020402b81e6005e00b817b233d009601580ba8047036417c82de802b1e2c00a40218016009200dc0352cb5005612b80a28017036402d80030036001c325800d00161ddc46a801480230b3c00880210062000c0b880d9000600bc99287770ef200840ce8011015a03bc99f956b0e5609e425e81b3039e553cb748023006a05349db81f52c3900c6055810c805f193c010c0ad00424cfc0089273001900860018011001a13bc02f96c88023004400185db015a00c2008c0110e96000c3bb81bf00850046001812501b200841a18003005e004405781850036192c097805527a2153c10b88db04ed00be05684e5014100462728021000602b40178039025e16e4019831700220202019c0330a2d00e6056804e80670044097402f8042000c0b84021805e000c010830b09dd008606c8003006a05340108009035e052429c803300da006c1a195e700060f8c27280392b9e4c9414592ff1c6d0086001806502165ba420e8021097a193c0d197032b9d00ce001802f09dd008606c806502165ba412880d70276000c0928033068608041858021070e015c22b80850a9a1e1c3c482e88073068c14a40218686000c32387790eee17e4150802101d600d4a5c402f806602b405240279af6009c14c802f16a1009e1a0809f007203340134039ac9e32a414c8b51028e582c0a28d32804f) (q (ReplayFast.packedGroup 3 0x13441788d7003a127c41a8791058e51a415e4017847a008200ac35102c2002c11e8b8d0016003c400400180160064af3810d012e0002009c351004500460088161003e03640058017015a2f5c01c8d95013e006c23d83150012008c0098d9310d2235c07c87952ca6313400e8027002a0af2013c0d90016027c056847b0012364c2af85231b0d006e0058017013e02b4001807d0036364c21380271b0d006e005809f015a2f5c01c8d950afa0d0409981390046235c3ca8c4d003600d400980f9027e564cb2987f10fe600743e28d870016000c2d484a90a12062c15e84d7223e10140bc8389113a066200dc00b064e) (ReplayFast.packedGroup 2 0x11048600441a8816101b200440018351003e00040078017005a002c06c813900fa000c01a800d000a00a422c85b920e200940f086470bbd00060058001002a0d4400480350026001c020401380ea003407c830b042e069a004c0d90016000400a8009061e002c04f83330612157c43f802f0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35754 : (runProg 6 (evenMask 217) (s35754,get4 s35754 0) p35754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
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
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h72 h76 h79 h80 h84 h103 h106 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35754 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,Z6872,(R u1 Z3 1)⟩,⟨(R Z1145 u88 88),Z4447,(R (R Z7841 u64 64) u128 128),(R Z1145 u88 88)⟩,⟨Z1869,(R Z5299 u79 79),Z1869,Z1869⟩,⟨(R u49 Z2576 49),Z5930,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,Z7130,(R u65 Z232 65)⟩,⟨Z1357,Z4571,Z1357,Z1357⟩,⟨Z2044,Z5505,Z2044,Z2044⟩,⟨Z2764,Z6193,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z522 12),Z4138,Z7346,(R u12 Z522 12)⟩,⟨Z1500,Z4732,Z1500,Z1500⟩,⟨Z2241,Z5611,Z2241,Z2241⟩,⟨(R u113 Z2921 113),Z6541,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z907 u20 20),Z4313,(R (R Z7722 u64 64) u128 128),(R Z907 u20 20)⟩,⟨(R Z1760 u106 106),(R Z5211 u79 79),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5723,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6721,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,Z6911,(R u65 Z32 65)⟩,⟨Z1193,Z4478,Z1193,Z1193⟩,⟨Z1940,Z5427,Z1940,Z1940⟩,⟨(R u113 Z2614 113),Z6002,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3774,Z7179,(R Z297 u72 72)⟩,⟨Z1402,Z4604,Z1402,Z1402⟩,⟨Z2070,Z5528,Z2070,Z2070⟩,⟨Z2783,Z6260,Z2783,Z2783⟩⟩,⟨⟨(R u12 Z580 12),(R Z4164 u106 106),Z7371,(R u12 Z580 12)⟩,⟨(R u93 Z1531 93),Z5096,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5641,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u124 Z2973 124),Z6584,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z960 u20 20),Z4350,Z7748,(R Z960 u20 20)⟩,⟨Z1815,(R Z5230 u79 79),Z1815,Z1815⟩,⟨(R u80 Z2474 80),Z5760,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3209,Z6755,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,Z6999,(R u65 Z67 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z4511,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1967,Z5453,Z1967,Z1967⟩,⟨(R u124 Z2665 124),Z6068,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3830,Z7251,(R u24 (R u8 Z365 8) 24)⟩,⟨(R u124 Z1443 124),(R Z4659 u106 106),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2157,Z5550,Z2157,Z2157⟩,⟨Z2822,Z6364,Z2822,Z2822⟩⟩,⟨⟨(R Z692 u16 16),(R Z4200 u79 79),(R (R Z7545 u64 64) u128 128),(R Z692 u16 16)⟩,⟨(R u29 Z1569 29),Z5121,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2320 109),Z5668,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3030 124),(R (R Z6625 u64 64) u128 128),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u84 Z1029 84),Z4384,Z7776,(R u84 Z1029 84)⟩,⟨Z1833,(R Z5249 u79 79),Z1833,Z1833⟩,⟨(R u113 Z2511 113),(R Z5801 u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3328,(R (R Z6817 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3679,Z7051,(R u65 Z117 65)⟩,⟨Z1327,Z4538,Z1327,Z1327⟩,⟨(R u103 Z2012 103),Z5475,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2731,Z6140,Z2731,Z2731⟩⟩,⟨⟨(R u12 Z472 12),Z3878,Z7281,(R u12 Z472 12)⟩,⟨(R u29 Z1477 29),Z4692,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2220,Z5579,Z2220,Z2220⟩,⟨(R u24 Z2853 24),Z6496,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z4227 u79 79) u106 106),Z7688,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5156,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2338 45),Z5698,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3086 124),(R (R Z6670 u64 64) u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u93 Z1083 93),Z4415,Z7806,(R u93 Z1083 93)⟩,⟨Z1853,(R Z5272 u79 79),Z1853,Z1853⟩,⟨(R u49 Z2528 49),(R Z5845 u106 106),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3439,Z6849,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R (R Z6882 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u24 Z1149 24),Z4454,(R (R Z7848 u64 64) u128 128),(R u24 Z1149 24)⟩,⟨(R u45 Z1880 45),(R Z5305 u79 79),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2586 49),Z5968,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3741,Z7139,(R u8 Z262 8)⟩,⟨Z1364,Z4576,Z1364,Z1364⟩,⟨(R u8 Z2048 8),Z5511,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2771,Z6204,Z2771,Z2771⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4143,Z7353,(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1504 29),(R Z5063 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u12 Z2246 12),Z5616,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u113 Z2934 113),Z6552,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z923 84),Z4324,Z7733,(R u84 Z923 84)⟩,⟨Z1765,(R Z5216 u79 79),Z1765,Z1765⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5737 u106 106),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6731,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,Z6923,(R u1 Z39 1)⟩,⟨(R Z1197 u88 88),Z4491,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1947,Z5433,Z1947,Z1947⟩,⟨Z2626,Z6020,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z302 8),Z3797,(R (R Z7187 u64 64) u128 128),(R u8 Z302 8)⟩,⟨Z1408,Z4615,Z1408,Z1408⟩,⟨(R u45 Z2084 45),Z5533,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2787,Z6267,Z2787,Z2787⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4174,(R (R Z7376 u64 64) u128 128),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1535 93),Z5101,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2302 45),Z5646,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z2985 124),(R (R Z6598 u64 64) u128 128),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u84 Z970 84),Z4356,Z7757,(R u84 Z970 84)⟩,⟨Z1821,(R Z5235 u79 79),Z1821,Z1821⟩,⟨(R u49 Z2490 49),(R Z5773 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3234 u64 64),Z6762,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,Z7011,(R u65 Z71 65)⟩,⟨(R u29 Z1267 29),Z4516,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1972,Z5458,Z1972,Z1972⟩,⟨(R u124 Z2671 124),Z6076,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3852,Z7257,(R (R u8 Z375 8) u16 16)⟩,⟨(R u84 Z1450 84),(R Z4670 u106 106),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2161,Z5555,Z2161,Z2161⟩,⟨(R u103 Z2829 103),(R (R Z6400 u64 64) u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z696,(R Z4207 u79 79),(R (R Z7556 u64 64) u128 128),Z696⟩,⟨(R u93 Z1590 93),Z5129,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2324 109),Z5674,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3034 124),Z6632,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R Z4394 u106 106),(R (R Z7786 u64 64) u128 128),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1837,(R Z5256 u79 79),Z1837,Z1837⟩,⟨(R u113 Z2515 113),Z5806,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3339,Z6832,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,Z7060,(R u65 Z127 65)⟩,⟨Z1331,Z4547,Z1331,Z1331⟩,⟨(R u103 Z2021 103),(R Z5489 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2743,Z6154,Z2743,Z2743⟩⟩,⟨⟨Z502,Z3882,(R (R Z7291 u64 64) u128 128),Z502⟩,⟨(R u93 Z1486 93),Z4703,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2225,Z5586,Z2225,Z2225⟩,⟨Z2869,Z6512,Z2869,Z2869⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4232 u79 79),(R (R Z7696 u64 64) u128 128),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5164,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2359 109),Z5704,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3093 124),(R (R Z6688 u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u24 Z1108 24),Z4420,(R (R Z7814 u64 64) u128 128),(R u24 Z1108 24)⟩,⟨Z1857,(R (R Z5278 u79 79) u106 106),Z1857,Z1857⟩,⟨(R u49 Z2532 49),(R Z5852 u106 106),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3455,(R (R Z6855 u64 64) u128 128),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,(R (R Z6900 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u24 Z1154 24),Z4464,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z1906 109),(R Z5312 u79 79),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2590 49),Z5990,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z282,Z3760,Z7152,Z282⟩,⟨Z1376,Z4588,Z1376,Z1376⟩,⟨(R u103 Z2057 103),Z5517,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2775,Z6212,Z2775,Z2775⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4148,Z7360,(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1508 29),(R Z5069 u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2253,Z5621,Z2253,Z2253⟩,⟨Z2952,(R (R Z6566 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨Z927,Z4332,Z7739,Z927⟩,⟨(R Z1791 u39 39),(R Z5221 u79 79),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2457 u16 16),Z5743,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3181 u64 64),Z6740,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R (R Z6958 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R u24 Z1203 24),Z4497,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1951,Z5439,Z1951,Z1951⟩,⟨(R Z2651 u20 20),(R (R Z6028 u64 64) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u103 Z345 103),Z3811,Z7221,(R u103 Z345 103)⟩,⟨Z1412,Z4620,Z1412,Z1412⟩,⟨(R Z2133 u106 106),Z5538,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2810 u39 39),Z6276,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4184,(R (R Z7387 u64 64) u128 128),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),Z5109,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2312 45),Z5653,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2999,Z6604,Z2999,Z2999⟩⟩,⟨⟨Z980,Z4368,(R (R Z7765 u64 64) u128 128),Z980⟩,⟨Z1825,(R (R Z5240 u79 79) u106 106),Z1825,Z1825⟩,⟨(R u49 Z2500 49),Z5781,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3259 u128 128),Z6770,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3653,(R (R Z7021 u64 64) u128 128),(R u1 Z99 1)⟩,⟨(R u93 Z1292 93),(R Z4526 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,Z5463,Z1976,Z1976⟩,⟨(R u49 Z2682 49),Z6092,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3861,(R (R Z7264 u64 64) u128 128),(R u65 Z440 65)⟩,⟨(R u29 Z1468 29),Z4676,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2198,(R Z5568 u106 106),Z2198,Z2198⟩,⟨(R u103 Z2833 103),Z6420,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z715,(R Z4212 u79 79),(R (R Z7604 u64 64) u128 128),Z715⟩,⟨Z1606,Z5139,Z1606,Z1606⟩,⟨(R u45 Z2330 45),Z5679,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3041,(R (R Z6650 u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z4400,(R (R Z7795 u64 64) u128 128),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1844,(R (R Z5261 u79 79) u106 106),Z1844,Z1844⟩,⟨(R u113 Z2519 113),Z5812,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3392,Z6840,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z141,Z3715,Z7066,Z141⟩,⟨Z1347,Z4555,Z1347,Z1347⟩,⟨(R u103 Z2025 103),Z5494,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2749,(R (R Z6166 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3938,Z7321,(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1490 93),Z4708,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2232,Z5594,Z2232,Z2232⟩,⟨(R (R Z2888 u88 88) u128 128),Z6528,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4239 u79 79),Z7703,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1725,Z5179,Z1725,Z1725⟩,⟨Z2382,Z5711,Z2382,Z2382⟩,⟨(R (R u124 Z3100 124) u128 128),Z6704,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z1128,Z4428,(R (R Z7822 u64 64) u128 128),Z1128⟩,⟨Z1861,(R Z5283 u79 79),Z1861,Z1861⟩,⟨(R u113 Z2552 113),Z5858,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3462,Z6859,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3566,Z6907,(R u65 Z28 65)⟩,⟨Z1167,Z4470,Z1167,Z1167⟩,⟨Z1930,Z5421,Z1930,Z1930⟩,⟨(R u113 Z2604 113),Z5996,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z293,Z3764,(R (R Z7166 u64 64) u128 128),Z293⟩,⟨Z1386,Z4599,Z1386,Z1386⟩,⟨(R u103 Z2062 103),Z5523,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2779,Z6244,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z573 12),Z4155,Z7364,(R u12 Z573 12)⟩,⟨(R u93 Z1527 93),Z5090,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2273,(R Z5634 u106 106),Z2273,Z2273⟩,⟨Z2966,Z6573,Z2966,Z2966⟩⟩,⟨⟨Z953,(R Z4343 u106 106),Z7743,Z953⟩,⟨Z1799,(R Z5225 u79 79),Z1799,Z1799⟩,⟨(R (R Z2461 u16 16) u64 64),Z5755,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3205 u128 128),Z6750,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R (R Z6991 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u24 Z1210 24),Z4506,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1960,Z5445,Z1960,Z1960⟩,⟨(R u124 Z2659 124),Z6060,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u8 Z357 8),Z3821,Z7241,(R u8 Z357 8)⟩,⟨(R u12 Z1419 12),(R Z4654 u106 106),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2151,Z5545,Z2151,Z2151⟩,⟨Z2818,(R (R Z6289 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4195 u79 79),Z7525,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),Z5114,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2316 109),Z5663,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3023 u60 60),Z6616,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u84 Z1019 84),Z4374,Z7771,(R u84 Z1019 84)⟩,⟨Z1829,(R Z5245 u79 79),Z1829,Z1829⟩,⟨(R u113 Z2507 113),Z5788,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3319,Z6777,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3671,(R (R Z7035 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1321,Z4531,Z1321,Z1321⟩,⟨(R u103 Z2008 103),Z5469,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2713 113),Z6120,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3874,(R (R Z7271 u64 64) u128 128),(R u65 Z452 65)⟩,⟨(R u29 Z1472 29),Z4687,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2212,Z5573,Z2212,Z2212⟩,⟨(R u24 Z2844 24),Z6436,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4218 u79 79),Z7616,(R Z747 u16 16)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5151,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u45 Z2334 45),Z5693,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3051,Z6660,Z3051,Z3051⟩⟩,⟨⟨(R u93 Z1070 93),Z4406,Z7799,(R u93 Z1070 93)⟩,⟨Z1848,(R Z5266 u79 79),Z1848,Z1848⟩,⟨(R u49 Z2524 49),(R Z5839 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3432,Z6845,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3721,Z7118,(R (R Z189 u72 72) u76 76)⟩,⟨Z1353,(R Z4564 u106 106),Z1353,Z1353⟩,⟨(R u103 Z2029 103),Z5499,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2756,Z6180,Z2756,Z2756⟩⟩,⟨⟨(R u12 Z513 12),Z4132,(R (R Z7331 u64 64) u128 128),(R u12 Z513 12)⟩,⟨(R u93 Z1495 93),Z4719,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2237,Z5602,Z2237,Z2237⟩,⟨(R (R Z2892 u88 88) u128 128),Z6534,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4248 u79 79),Z7710,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,Z5188,Z1736,Z1736⟩,⟨(R u45 Z2394 45),Z5716,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6713,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z1141,Z4436,(R (R Z7831 u64 64) u128 128),Z1141⟩,⟨Z1865,(R (R Z5294 u79 79) u106 106),Z1865,Z1865⟩,⟨(R u113 Z2556 113),Z5865,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3467,Z6863,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3495,(R (R Z6873 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z1146,Z4450,(R (R Z7842 u64 64) u128 128),Z1146⟩,⟨Z1870,(R Z5301 u79 79),Z1870,Z1870⟩,⟨(R u49 Z2577 49),Z5954,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z244,Z3737,Z7131,Z244⟩,⟨Z1359,Z4572,Z1359,Z1359⟩,⟨(R u8 Z2045 8),Z5508,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2768,Z6196,Z2768,Z2768⟩⟩,⟨⟨Z531,Z4139,Z7347,Z531⟩,⟨(R u29 Z1501 29),(R Z5058 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2242,Z5612,Z2242,Z2242⟩,⟨(R u113 Z2927 113),Z6544,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z920 84),Z4316,(R (R Z7726 u64 64) u128 128),(R u84 Z920 84)⟩,⟨Z1761,(R Z5212 u79 79),Z1761,Z1761⟩,⟨(R u109 Z2411 109),Z5724,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6723,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z6915,(R u65 Z34 65)⟩,⟨Z1194,(R Z4486 u106 106),Z1194,Z1194⟩,⟨Z1943,Z5429,Z1943,Z1943⟩,⟨(R u113 Z2615 113),Z6004,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z298,Z3793,Z7180,Z298⟩,⟨Z1403,Z4607,Z1403,Z1403⟩,⟨Z2073,Z5530,Z2073,Z2073⟩,⟨Z2784,Z6262,Z2784,Z2784⟩⟩,⟨⟨(R u12 Z581 12),Z4167,Z7373,(R u12 Z581 12)⟩,⟨(R u93 Z1532 93),Z5097,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2297 45),Z5642,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z2976 124),Z6588,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u84 Z967 84),Z4351,Z7749,(R u84 Z967 84)⟩,⟨Z1818,(R Z5231 u79 79),Z1818,Z1818⟩,⟨(R u80 Z2476 80),(R Z5768 u106 106),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3211,Z6756,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R (R Z7000 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4512,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1968,Z5454,Z1968,Z1968⟩,⟨(R u84 Z2667 84),Z6070,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u8 Z366 8),Z3843,Z7254,(R u8 Z366 8)⟩,⟨(R u84 Z1444 84),(R Z4660 u106 106),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2158,(R Z5552 u106 106),Z2158,Z2158⟩,⟨(R u103 Z2823 103),Z6368,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4202 u79 79),Z7546,(R Z693 u16 16)⟩,⟨(R u93 Z1580 93),Z5123,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2321 109),Z5670,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3031 124),(R (R Z6626 u64 64) u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u84 Z1030 84),Z4386,Z7780,(R u84 Z1030 84)⟩,⟨Z1834,(R (R Z5251 u79 79) u106 106),Z1834,Z1834⟩,⟨(R u113 Z2512 113),Z5802,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3331,Z6829,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3689,Z7055,(R u65 Z118 65)⟩,⟨Z1328,Z4539,Z1328,Z1328⟩,⟨(R u103 Z2013 103),Z5476,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2734,Z6144,Z2734,Z2734⟩⟩,⟨⟨(R u12 Z475 12),Z3879,(R (R Z7282 u64 64) u128 128),(R u12 Z475 12)⟩,⟨(R u29 Z1483 29),Z4694,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2222,Z5580,Z2222,Z2222⟩,⟨(R u24 Z2856 24),Z6500,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R (R Z4228 u79 79) u106 106),Z7689,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5158 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2339 45),Z5700,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3087 124),(R (R Z6672 u64 64) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z1091,Z4416,(R (R Z7807 u64 64) u128 128),Z1091⟩,⟨Z1854,(R Z5273 u79 79),Z1854,Z1854⟩,⟨(R u49 Z2529 49),(R Z5846 u106 106),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3451,Z6850,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R (R Z6883 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u24 Z1151 24),Z4456,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z1894 u39 39),(R Z5306 u79 79),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2587 49),Z5976,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3756,(R (R Z7144 u64 64) u128 128),(R u8 Z263 8)⟩,⟨Z1368,Z4583,Z1368,Z1368⟩,⟨(R u8 Z2049 8),(R Z5514 u106 106),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2772,Z6206,Z2772,Z2772⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4144,Z7354,(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1505 29),(R Z5064 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2247,(R Z5618 u106 106),Z2247,Z2247⟩,⟨(R u113 Z2939 113),Z6556,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u84 Z924 84),Z4326,Z7734,(R u84 Z924 84)⟩,⟨(R Z1786 u39 39),(R Z5217 u79 79),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2435,Z5739,Z2435,Z2435⟩,⟨Z3158,Z6732,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3602,Z6924,(R u1 Z40 1)⟩,⟨(R Z1198 u88 88),Z4494,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1948,Z5434,Z1948,Z1948⟩,⟨Z2628,Z6022,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z305 8),Z3799,Z7205,(R u8 Z305 8)⟩,⟨Z1409,Z4616,Z1409,Z1409⟩,⟨(R u109 Z2121 109),(R Z5535 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2789,Z6268,Z2789,Z2789⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4175,Z7380,(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1536 93),Z5102,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2303 45),Z5648,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z2987 124),(R (R Z6599 u64 64) u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u84 Z971 84),Z4363,(R (R Z7758 u64 64) u128 128),(R u84 Z971 84)⟩,⟨Z1822,(R Z5236 u79 79),Z1822,Z1822⟩,⟨(R u49 Z2496 49),Z5775,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3235 u64 64),(R (R Z6763 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3649,(R (R Z7015 u64 64) u128 128),Z88⟩,⟨(R u93 Z1281 93),Z4518,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1973,Z5459,Z1973,Z1973⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6078,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R u1 Z408 1),Z3853,Z7259,(R u1 Z408 1)⟩,⟨(R u124 Z1452 124),(R Z4671 u106 106),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2162,Z5558,Z2162,Z2162⟩,⟨(R u103 Z2830 103),Z6408,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4208 u79 79),Z7578,(R u80 Z708 80)⟩,⟨(R u93 Z1592 93),Z5133,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2325 109),Z5675,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3035 124),Z6636,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z4396 u106 106),(R (R Z7790 u64 64) u128 128),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1838,(R Z5257 u79 79),Z1838,Z1838⟩,⟨(R u113 Z2516 113),Z5807,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3341,Z6833,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,Z7061,(R u65 Z128 65)⟩,⟨Z1332,Z4548,Z1332,Z1332⟩,⟨(R u103 Z2022 103),(R Z5490 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2744,Z6156,Z2744,Z2744⟩⟩,⟨⟨(R Z506 u76 76),Z3883,Z7309,(R Z506 u76 76)⟩,⟨(R u93 Z1487 93),Z4704,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2229,Z5588,Z2229,Z2229⟩,⟨Z2872,Z6516,Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4234 u79 79),Z7697,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5172 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2363 109),Z5707,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3094 124),Z6692,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z1114,Z4422,(R (R Z7816 u64 64) u128 128),Z1114⟩,⟨Z1858,(R Z5279 u79 79),Z1858,Z1858⟩,⟨(R u113 Z2549 113),Z5853,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3456,Z6856,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,Z6903,(R u65 Z25 65)⟩,⟨(R u24 Z1155 24),Z4466,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5418,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2591 49),Z5992,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z290,Z3761,Z7156,Z290⟩,⟨Z1380,(R Z4594 u106 106),Z1380,Z1380⟩,⟨(R u103 Z2058 103),Z5519,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2776,(R (R Z6230 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u12 Z567 12),Z4150,(R (R Z7361 u64 64) u128 128),(R u12 Z567 12)⟩,⟨(R u29 Z1509 29),(R Z5072 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u12 Z2255 12),Z5623,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2956,(R (R Z6567 u64 64) u128 128),Z2956,Z2956⟩⟩,⟨⟨Z929,Z4334,(R (R Z7740 u64 64) u128 128),Z929⟩,⟨(R u103 Z1796 103),(R Z5222 u79 79),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5748,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3182 u64 64),Z6741,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R (R Z6970 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4498,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1953,Z5442,Z1953,Z1953⟩,⟨(R (R Z2652 u20 20) u60 60),Z6034,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3813,Z7224,(R (R Z347 u72 72) u79 79)⟩,⟨Z1413,(R Z4650 u106 106),Z1413,Z1413⟩,⟨Z2144,Z5540,Z2144,Z2144⟩,⟨(R Z2813 u39 39),Z6280,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4186,(R (R Z7391 u64 64) u128 128),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),Z5110,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2313 109),Z5654,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3011,Z6606,Z3011,Z3011⟩⟩,⟨⟨Z988,Z4369,(R (R Z7767 u64 64) u128 128),Z988⟩,⟨Z1826,(R Z5241 u79 79),Z1826,Z1826⟩,⟨(R u49 Z2502 49),Z5782,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3260 u128 128),Z6771,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3656,Z7025,(R u1 Z100 1)⟩,⟨(R u93 Z1293 93),(R Z4527 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2004 103),Z5464,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u49 Z2693 49),(R (R Z6098 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3866,Z7265,(R u65 Z441 65)⟩,⟨(R u29 Z1469 29),Z4679,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2199,(R Z5570 u106 106),Z2199,Z2199⟩,⟨Z2835,Z6424,Z2835,Z2835⟩⟩,⟨⟨Z722,(R Z4214 u79 79),Z7607,Z722⟩,⟨(R u24 Z1617 24),(R Z5141 u106 106),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u45 Z2331 45),(R Z5688 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3043,(R (R Z6651 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R (R u84 Z1041 84) u88 88),Z4402,(R (R Z7796 u64 64) u128 128),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1845,(R Z5262 u79 79),Z1845,Z1845⟩,⟨(R u113 Z2521 113),Z5813,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3395,Z6841,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3716,(R (R Z7067 u64 64) u128 128),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1348,Z4556,Z1348,Z1348⟩,⟨(R u103 Z2026 103),Z5495,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2750,(R (R Z6168 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R Z510 u106 106),(R Z4122 u79 79),Z7324,(R Z510 u106 106)⟩,⟨(R u93 Z1491 93),Z4714,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2234,Z5598,Z2234,Z2234⟩,⟨(R Z2889 u88 88),(R (R Z6530 u64 64) u128 128),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4240 u79 79),(R (R Z7704 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1729,Z5181,Z1729,Z1729⟩,⟨(R u45 Z2383 45),Z5712,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z6706 u64 64) u128 128),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z1131,Z4430,(R (R Z7826 u64 64) u128 128),Z1131⟩,⟨Z1862,(R Z5284 u79 79),Z1862,Z1862⟩,⟨(R u113 Z2553 113),Z5859,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3463,Z6860,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3572,Z6908,(R u65 Z29 65)⟩,⟨Z1174,Z4472,Z1174,Z1174⟩,⟨Z1931,(R Z5424 u106 106),Z1931,Z1931⟩,⟨(R u113 Z2605 113),Z5998,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3767,Z7175,(R Z294 u72 72)⟩,⟨Z1388,Z4600,Z1388,Z1388⟩,⟨(R u103 Z2064 103),(R Z5525 u106 106),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2780,Z6252,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z574 12),Z4156,Z7368,(R u12 Z574 12)⟩,⟨(R u93 Z1528 93),Z5091,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u124 Z2274 124),(R Z5636 u106 106),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z2967 u60 60),Z6576,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4344 u106 106),Z7744,(R Z957 u20 20)⟩,⟨(R u103 Z1808 103),(R Z5226 u79 79),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u80 Z2468 80),Z5756,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3206 u128 128),Z6751,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,Z6992,(R u65 Z64 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4507,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1962,Z5448,Z1962,Z1962⟩,⟨Z2660,Z6062,Z2660,Z2660⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3823,(R (R Z7247 u64 64) u128 128),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u12 Z1425 12),(R Z4655 u106 106),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2152,Z5546,Z2152,Z2152⟩,⟨(R u103 Z2819 103),(R (R Z6290 u64 64) u128 128),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4196 u79 79),(R (R Z7530 u64 64) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),Z5116,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2317 109),(R Z5665 u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3026 124),Z6620,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u84 Z1023 84),Z4378,Z7772,(R u84 Z1023 84)⟩,⟨Z1830,(R Z5246 u79 79),Z1830,Z1830⟩,⟨(R u113 Z2508 113),(R Z5796 u106 106),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3320,(R (R Z6778 u64 64) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3672,Z7042,(R u1 Z104 1)⟩,⟨Z1322,Z4532,Z1322,Z1322⟩,⟨(R u103 Z2009 103),Z5471,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2714 113),Z6128,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z455,Z3875,Z7275,Z455⟩,⟨(R u29 Z1473 29),Z4688,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2215,Z5575,Z2215,Z2215⟩,⟨Z2846,Z6440,Z2846,Z2846⟩⟩,⟨⟨(R Z748 u16 16),(R Z4219 u79 79),(R (R Z7617 u64 64) u128 128),(R Z748 u16 16)⟩,⟨Z1659,Z5152,Z1659,Z1659⟩,⟨(R u45 Z2335 45),Z5694,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3080 124),Z6664,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u93 Z1076 93),Z4407,Z7801,(R u93 Z1076 93)⟩,⟨Z1849,(R Z5268 u79 79),Z1849,Z1849⟩,⟨(R u49 Z2525 49),(R Z5841 u106 106),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3433,Z6846,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z218,Z3722,Z7120,Z218⟩,⟨Z1354,Z4566,Z1354,Z1354⟩,⟨Z2030,Z5501,Z2030,Z2030⟩,⟨Z2757,Z6182,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z515 12),Z4134,Z7343,(R u12 Z515 12)⟩,⟨(R u93 Z1497 93),Z4720,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2238,Z5604,Z2238,Z2238⟩,⟨Z2893,Z6536,Z2893,Z2893⟩⟩,⟨⟨Z883,(R Z4250 u79 79),(R (R Z7711 u64 64) u128 128),Z883⟩,⟨Z1737,(R Z5208 u79 79),Z1737,Z1737⟩,⟨(R u45 Z2395 45),(R Z5718 u106 106),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3105,Z6714,Z3105,Z3105⟩⟩,⟨⟨(R Z1142 u88 88),(R Z4442 u106 106),(R (R Z7832 u64 64) u128 128),(R Z1142 u88 88)⟩,⟨Z1866,(R (R Z5296 u79 79) u106 106),Z1866,Z1866⟩,⟨(R u113 Z2557 113),Z5868,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3488,Z6867,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R (R Z6877 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R Z1147 u88 88),Z4451,(R (R Z7845 u64 64) u128 128),(R Z1147 u88 88)⟩,⟨Z1871,(R Z5302 u79 79),Z1871,Z1871⟩,⟨(R u49 Z2578 49),Z5956,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z247,Z3738,(R (R Z7136 u64 64) u128 128),Z247⟩,⟨Z1360,Z4574,Z1360,Z1360⟩,⟨(R u8 Z2046 8),Z5509,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2769,Z6200,Z2769,Z2769⟩⟩,⟨⟨Z554,Z4140,Z7351,Z554⟩,⟨(R u29 Z1502 29),(R Z5059 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2243,Z5613,Z2243,Z2243⟩,⟨(R u113 Z2928 113),Z6546,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z921 84),Z4318,(R (R Z7729 u64 64) u128 128),(R u84 Z921 84)⟩,⟨(R Z1762 u106 106),(R Z5213 u79 79),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5732 u106 106),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6724,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R (R Z6916 u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R Z1195 u88 88),(R Z4487 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1945,Z5430,Z1945,Z1945⟩,⟨(R u113 Z2616 113),Z6006,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3794,Z7181,(R Z299 u72 72)⟩,⟨Z1406,Z4608,Z1406,Z1406⟩,⟨(R Z2082 u72 72),Z5531,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2785,Z6264,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z585 12),Z4171,Z7374,(R u12 Z585 12)⟩,⟨(R u93 Z1533 93),Z5098,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2298 45),Z5643,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2979,Z6592,Z2979,Z2979⟩⟩,⟨⟨(R u84 Z968 84),Z4352,Z7752,(R u84 Z968 84)⟩,⟨Z1819,(R Z5233 u79 79),Z1819,Z1819⟩,⟨(R u80 Z2479 80),(R Z5770 u106 106),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3232 u64 64),Z6757,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R (R Z7008 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R u24 (R Z1223 u20 20) 24),Z4514,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z1969,Z5455,Z1969,Z1969⟩,⟨(R u124 Z2668 124),Z6072,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3847,Z7255,(R u24 (R u8 Z369 8) 24)⟩,⟨(R u124 Z1446 124),(R Z4667 u106 106),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2159,Z5553,Z2159,Z2159⟩,⟨(R u103 Z2827 103),Z6380,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4203 u79 79),Z7550,(R Z694 u16 16)⟩,⟨(R u93 Z1581 93),Z5125,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2322 109),Z5671,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3032 124),(R (R Z6628 u64 64) u128 128),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u84 Z1031 84),Z4388,(R (R Z7781 u64 64) u128 128),(R u84 Z1031 84)⟩,⟨Z1835,(R Z5253 u79 79),Z1835,Z1835⟩,⟨(R u113 Z2513 113),Z5803,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3333,Z6830,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3690,Z7057,(R u65 Z125 65)⟩,⟨Z1329,Z4540,Z1329,Z1329⟩,⟨(R u103 Z2015 103),Z5477,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2736,Z6148,Z2736,Z2736⟩⟩,⟨⟨Z478,Z3880,(R (R Z7286 u64 64) u128 128),Z478⟩,⟨(R u93 Z1484 93),Z4696,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2223,Z5582,Z2223,Z2223⟩,⟨(R u24 Z2859 24),Z6504,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z4230 u79 79),Z7691,(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5159,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2357 109),Z5701,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3088 124),Z6676,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z1095,Z4418,Z7808,Z1095⟩,⟨Z1855,(R Z5275 u79 79),Z1855,Z1855⟩,⟨(R u49 Z2530 49),(R Z5848 u106 106),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3452,Z6851,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,Z6893,(R u65 Z22 65)⟩,⟨(R u24 Z1152 24),Z4462,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5308 u79 79),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2588 49),Z5980,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z267,Z3758,Z7145,Z267⟩,⟨Z1369,Z4584,Z1369,Z1369⟩,⟨(R u8 Z2050 8),Z5515,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2773,Z6208,Z2773,Z2773⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4146,Z7355,(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1506 29),(R (R Z5066 u79 79) u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u12 Z2249 12),Z5619,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2942,Z6560,Z2942,Z2942⟩⟩,⟨⟨(R u84 Z925 84),Z4327,Z7735,(R u84 Z925 84)⟩,⟨(R Z1788 u39 39),(R Z5218 u79 79),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2446,Z5741,Z2446,Z2446⟩,⟨(R Z3179 u64 64),Z6737,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,Z6927,(R u1 Z41 1)⟩,⟨(R Z1199 u88 88),Z4495,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1949,(R Z5436 u106 106),Z1949,Z1949⟩,⟨(R Z2649 u60 60),Z6024,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u8 Z308 8),Z3800,Z7206,(R u8 Z308 8)⟩,⟨Z1410,Z4618,Z1410,Z1410⟩,⟨(R u109 Z2122 109),Z5536,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2792,Z6270,Z2792,Z2792⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4176,(R (R Z7382 u64 64) u128 128),(R (R u12 Z590 12) u16 16)⟩,⟨Z1553,Z5105,Z1553,Z1553⟩,⟨(R u45 Z2304 45),Z5649,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2990,(R (R Z6600 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u84 Z972 84),Z4364,(R (R Z7762 u64 64) u128 128),(R u84 Z972 84)⟩,⟨Z1823,(R Z5237 u79 79),Z1823,Z1823⟩,⟨(R u49 Z2497 49),Z5777,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3237,Z6768,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,Z7017,(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),Z4519,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,Z5460,Z1974,Z1974⟩,⟨(R u84 Z2673 84),Z6080,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z429,Z3854,Z7262,Z429⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z4672 u106 106),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2189,(R Z5566 u106 106),Z2189,Z2189⟩,⟨Z2831,Z6412,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z712 80),(R Z4210 u79 79),(R (R Z7587 u64 64) u128 128),(R u80 Z712 80)⟩,⟨(R u93 Z1594 93),Z5134,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2328 109),Z5676,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3037,Z6640,Z3037,Z3037⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z4398,Z7792,(R (R u84 Z1038 84) u88 88)⟩,⟨Z1840,(R Z5258 u79 79),Z1840,Z1840⟩,⟨(R u113 Z2517 113),Z5809,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3361,(R (R Z6838 u64 64) u128 128),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,Z7062,(R u65 Z129 65)⟩,⟨Z1337,Z4551,Z1337,Z1337⟩,⟨(R u103 Z2023 103),(R Z5492 u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2745,Z6160,Z2745,Z2745⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3885,Z7314,(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1488 93),Z4706,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2230,Z5589,Z2230,Z2230⟩,⟨Z2878,Z6520,Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4235 u79 79),Z7698,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,(R Z5174 u106 106),Z1723,Z1723⟩,⟨(R u109 Z2364 109),Z5708,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3098 124),Z6696,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z1120,Z4424,(R (R Z7817 u64 64) u128 128),Z1120⟩,⟨Z1859,(R Z5280 u79 79),Z1859,Z1859⟩,⟨(R u113 Z2550 113),Z5855,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3458,Z6857,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3547,Z6904,(R u65 Z26 65)⟩,⟨(R u24 Z1158 24),Z4467,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5419,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2602 113),Z5993,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z291,Z3762,(R (R Z7157 u64 64) u128 128),Z291⟩,⟨Z1381,(R Z4595 u106 106),Z1381,Z1381⟩,⟨(R u103 Z2059 103),Z5520,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2777,(R (R Z6232 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u12 Z568 12),Z4151,Z7362,(R u12 Z568 12)⟩,⟨(R u29 Z1510 29),Z5088,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u12 Z2257 12),(R Z5632 u106 106),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2963,(R (R Z6568 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨Z934,Z4336,Z7741,Z934⟩,⟨(R u103 Z1797 103),(R Z5223 u79 79),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5749,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3183,(R (R Z6747 u64 64) u128 128),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,Z6984,(R u1 Z45 1)⟩,⟨(R u24 Z1205 24),Z4499,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1956,Z5443,Z1956,Z1956⟩,⟨(R (R Z2653 u20 20) u60 60),Z6040,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z354 8),Z3818,Z7238,(R u8 Z354 8)⟩,⟨Z1414,(R Z4651 u106 106),Z1414,Z1414⟩,⟨Z2147,Z5541,Z2147,Z2147⟩,⟨(R u103 Z2816 103),Z6284,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4187,(R (R Z7396 u64 64) u128 128),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1557 29),Z5111,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2314 109),Z5657,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3016,Z6608,Z3016,Z3016⟩⟩,⟨⟨(R u84 Z1017 84),Z4370,Z7769,(R u84 Z1017 84)⟩,⟨Z1827,(R Z5242 u79 79),Z1827,Z1827⟩,⟨(R u49 Z2505 49),Z5784,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3261 u128 128),Z6772,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3665,(R (R Z7026 u64 64) u128 128),(R u1 Z101 1)⟩,⟨Z1304,(R Z4528 u106 106),Z1304,Z1304⟩,⟨(R u103 Z2006 103),(R Z5466 u106 106),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2705,(R (R Z6100 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z446 65),Z3868,Z7266,(R u65 Z446 65)⟩,⟨(R u29 Z1470 29),Z4680,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2209,(R Z5571 u106 106),Z2209,Z2209⟩,⟨Z2840,Z6428,Z2840,Z2840⟩⟩,⟨⟨(R Z745 u16 16),(R Z4215 u79 79),(R (R Z7611 u64 64) u128 128),(R Z745 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5148,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2332 45),(R Z5689 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3044,(R (R Z6652 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨Z1042,Z4403,Z7797,Z1042⟩,⟨Z1846,(R Z5263 u79 79),Z1846,Z1846⟩,⟨Z2522,Z5816,Z2522,Z2522⟩,⟨Z3401,Z6842,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3718,(R (R Z7094 u64 64) u128 128),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1349,(R Z4562 u106 106),Z1349,Z1349⟩,⟨(R u103 Z2027 103),Z5497,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2751,Z6170,Z2751,Z2751⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4123 u79 79),Z7326,(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1492 93),Z4715,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2235,Z5599,Z2235,Z2235⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z6532 u64 64) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4246 u79 79),Z7705,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1733,Z5182,Z1733,Z1733⟩,⟨(R u45 Z2385 45),Z5713,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3102 124),(R (R Z6708 u64 64) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z1139,Z4432,Z7828,Z1139⟩,⟨Z1863,(R (R Z5292 u79 79) u106 106),Z1863,Z1863⟩,⟨(R u113 Z2554 113),Z5862,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3464,Z6861,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3574,Z6909,(R u65 Z30 65)⟩,⟨Z1186,Z4474,Z1186,Z1186⟩,⟨Z1936,Z5425,Z1936,Z1936⟩,⟨(R u113 Z2612 113),Z6000,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3769,Z7177,(R Z295 u72 72)⟩,⟨Z1395,Z4602,Z1395,Z1395⟩,⟨Z2067,Z5526,Z2067,Z2067⟩,⟨Z2781,Z6253,Z2781,Z2781⟩⟩,⟨⟨(R u12 Z575 12),(R Z4162 u106 106),(R (R Z7369 u64 64) u128 128),(R u12 Z575 12)⟩,⟨(R u93 Z1529 93),Z5092,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u124 Z2276 124),Z5638,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z2968 u60 60),Z6578,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z958 u20 20),Z4347,Z7746,(R Z958 u20 20)⟩,⟨(R u103 Z1809 103),(R (R Z5228 u79 79) u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u80 Z2470 80),Z5757,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3207 u128 128),Z6753,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,Z6994,(R u65 Z65 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4508,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1963,Z5449,Z1963,Z1963⟩,⟨(R u124 Z2662 124),Z6064,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u8 Z360 8),Z3824,Z7248,(R u8 Z360 8)⟩,⟨Z1440,(R Z4656 u106 106),Z1440,Z1440⟩,⟨Z2153,Z5547,Z2153,Z2153⟩,⟨Z2820,(R (R Z6292 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4198 u79 79),Z7533,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),Z5117,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2318 109),Z5666,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3028 124),Z6622,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u84 Z1024 84),Z4379,Z7774,(R u84 Z1024 84)⟩,⟨Z1831,(R Z5247 u79 79),Z1831,Z1831⟩,⟨(R u113 Z2509 113),(R Z5798 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3325,(R (R Z6805 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,Z7045,(R u65 Z115 65)⟩,⟨Z1323,Z4535,Z1323,Z1323⟩,⟨(R u103 Z2010 103),Z5472,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2719 113),Z6132,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,Z3876,(R (R Z7277 u64 64) u128 128),Z459⟩,⟨(R u29 Z1475 29),Z4690,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2217,Z5576,Z2217,Z2217⟩,⟨(R u24 Z2847 24),Z6444,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z750,(R Z4220 u79 79),(R (R Z7622 u64 64) u128 128),Z750⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5153,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2336 45),Z5696,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3081 124),Z6666,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u93 Z1077 93),Z4408,(R (R Z7802 u64 64) u128 128),(R u93 Z1077 93)⟩,⟨Z1851,(R (R Z5270 u79 79) u106 106),Z1851,Z1851⟩,⟨(R u49 Z2526 49),(R Z5842 u106 106),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3434,(R (R Z6847 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3724,(R (R Z7127 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1355,Z4567,Z1355,Z1355⟩,⟨Z2041,Z5502,Z2041,Z2041⟩,⟨Z2762,Z6184,Z2762,Z2762⟩⟩,⟨⟨(R u12 Z518 12),Z4135,Z7344,(R u12 Z518 12)⟩,⟨(R u93 Z1498 93),Z4730,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2239,Z5608,Z2239,Z2239⟩,⟨(R u49 Z2895 49),Z6538,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4251 u79 79),Z7716,(R Z905 u20 20)⟩,⟨Z1750,(R Z5209 u79 79),Z1750,Z1750⟩,⟨(R u45 Z2398 45),Z5719,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6715,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z1143 u88 88),(R Z4444 u106 106),(R (R Z7836 u64 64) u128 128),(R Z1143 u88 88)⟩,⟨Z1867,(R (R Z5297 u79 79) u106 106),Z1867,Z1867⟩,⟨(R u113 Z2558 113),Z5871,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3489,(R (R Z6868 u64 64) u128 128),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R (R Z6880 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1148,Z4452,(R (R Z7847 u64 64) u128 128),Z1148⟩,⟨(R u45 Z1879 45),(R Z5303 u79 79),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2579 49),Z5964,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3739,Z7138,(R u8 Z261 8)⟩,⟨Z1362,Z4575,Z1362,Z1362⟩,⟨Z2047,Z5510,Z2047,Z2047⟩,⟨Z2770,Z6202,Z2770,Z2770⟩⟩,⟨⟨Z558,Z4142,(R (R Z7352 u64 64) u128 128),Z558⟩,⟨(R u29 Z1503 29),(R Z5062 u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2244,Z5615,Z2244,Z2244⟩,⟨(R u113 Z2933 113),Z6548,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z922 84),Z4320,(R (R Z7731 u64 64) u128 128),(R u84 Z922 84)⟩,⟨(R Z1763 u106 106),(R (R Z5215 u79 79) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u109 Z2420 109),(R Z5734 u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6730 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,Z6922,(R u1 Z38 1)⟩,⟨(R Z1196 u88 88),Z4490,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1946,Z5432,Z1946,Z1946⟩,⟨(R u113 Z2617 113),Z6008,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,Z3795,Z7185,Z300⟩,⟨Z1407,Z4614,Z1407,Z1407⟩,⟨Z2083,Z5532,Z2083,Z2083⟩,⟨Z2786,Z6266,Z2786,Z2786⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4172,Z7375,(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1534 93),Z5100,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2299 45),Z5645,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2983 124),Z6596,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u84 Z969 84),Z4354,(R (R Z7753 u64 64) u128 128),(R u84 Z969 84)⟩,⟨Z1820,(R Z5234 u79 79),Z1820,Z1820⟩,⟨(R Z2482 u128 128),(R Z5772 u106 106),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3233 u64 64),Z6758,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,Z7009,(R u65 Z70 65)⟩,⟨(R u29 Z1255 29),Z4515,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,(R Z5457 u106 106),Z1971,Z1971⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6074,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3848,(R (R Z7256 u64 64) u128 128),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z4668 u106 106),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2160,Z5554,Z2160,Z2160⟩,⟨Z2828,Z6384,Z2828,Z2828⟩⟩,⟨⟨(R Z695 u16 16),(R Z4206 u79 79),(R (R Z7551 u64 64) u128 128),(R Z695 u16 16)⟩,⟨(R u93 Z1583 93),Z5128,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2323 109),(R Z5673 u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3033 124),Z6630,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u84 Z1035 84),(R Z4393 u106 106),Z7785,(R u84 Z1035 84)⟩,⟨Z1836,(R Z5254 u79 79),Z1836,Z1836⟩,⟨(R u113 Z2514 113),Z5805,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3337,Z6831,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,Z7058,(R u65 Z126 65)⟩,⟨Z1330,Z4546,Z1330,Z1330⟩,⟨(R u103 Z2016 103),Z5480,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2742,Z6152,Z2742,Z2742⟩⟩,⟨⟨Z491,Z3881,Z7290,Z491⟩,⟨(R u93 Z1485 93),Z4702,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2224,Z5583,Z2224,Z2224⟩,⟨Z2867,Z6508,Z2867,Z2867⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z4231 u79 79),Z7695,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5161,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2358 109),Z5703,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3092 124),Z6680,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u24 Z1107 24),Z4419,(R (R Z7811 u64 64) u128 128),(R u24 Z1107 24)⟩,⟨Z1856,(R Z5276 u79 79),Z1856,Z1856⟩,⟨(R u49 Z2531 49),(R Z5849 u106 106),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3454,Z6854,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,Z6894,(R u65 Z23 65)⟩,⟨(R u24 Z1153 24),Z4463,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u109 Z1905 109),(R Z5309 u79 79),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2589 49),Z5989,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z281,Z3759,(R (R Z7151 u64 64) u128 128),Z281⟩,⟨Z1370,Z4587,Z1370,Z1370⟩,⟨(R Z2051 u39 39),Z5516,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2774,Z6210,Z2774,Z2774⟩⟩,⟨⟨(R Z562 u76 76),Z4147,Z7356,(R Z562 u76 76)⟩,⟨(R u29 Z1507 29),(R Z5067 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u12 Z2251 12),Z5620,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2946,(R (R Z6565 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z926,Z4330,Z7736,Z926⟩,⟨Z1789,(R Z5220 u79 79),Z1789,Z1789⟩,⟨(R Z2456 u64 64),Z5742,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3180 u64 64),Z6738,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R (R Z6931 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1200,Z4496,Z1200,Z1200⟩,⟨Z1950,Z5438,Z1950,Z1950⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z6026 u64 64) u128 128),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z342 103),Z3808,(R (R Z7214 u64 64) u128 128),(R u103 Z342 103)⟩,⟨Z1411,Z4619,Z1411,Z1411⟩,⟨(R u109 Z2128 109),Z5537,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2796,Z6272,Z2796,Z2796⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4183,Z7386,(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1554 29),(R Z5108 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2306 45),Z5652,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2997 u106 106),Z6602,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z979,Z4367,Z7764,Z979⟩,⟨Z1824,(R Z5238 u79 79),Z1824,Z1824⟩,⟨(R u49 Z2499 49),Z5778,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3258 u128 128),Z6769,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3652,Z7020,(R u1 Z92 1)⟩,⟨(R u93 Z1287 93),Z4520,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,Z5462,Z1975,Z1975⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6084,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3855,Z7263,(R u65 Z434 65)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z4675,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2197,(R Z5567 u106 106),Z2197,Z2197⟩,⟨(R u103 Z2832 103),Z6416,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 Z713 80),(R Z4211 u79 79),(R (R Z7596 u64 64) u128 128),(R u80 Z713 80)⟩,⟨(R Z1604 u79 79),Z5138,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2329,Z5678,Z2329,Z2329⟩,⟨Z3038,Z6648,Z3038,Z3038⟩⟩,⟨⟨(R u84 Z1039 84),Z4399,(R (R Z7793 u64 64) u128 128),(R u84 Z1039 84)⟩,⟨Z1842,(R Z5259 u79 79),Z1842,Z1842⟩,⟨(R u113 Z2518 113),Z5810,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3368,Z6839,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3712,Z7064,(R u65 Z130 65)⟩,⟨Z1341,Z4552,Z1341,Z1341⟩,⟨(R u103 Z2024 103),(R Z5493 u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2748,Z6164,Z2748,Z2748⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3886,(R (R Z7319 u64 64) u128 128),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1489 93),Z4707,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2231,Z5593,Z2231,Z2231⟩,⟨(R Z2887 u128 128),Z6524,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4236 u79 79),Z7699,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1724,(R Z5176 u106 106),Z1724,Z1724⟩,⟨(R u109 Z2365 109),(R Z5710 u106 106),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z6700 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z1127,Z4426,Z7821,Z1127⟩,⟨Z1860,(R Z5281 u79 79),Z1860,Z1860⟩,⟨(R u113 Z2551 113),Z5856,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3460,Z6858,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,Z6906,(R u65 Z27 65)⟩,⟨Z1160,Z4468,Z1160,Z1160⟩,⟨Z1924,Z5420,Z1924,Z1924⟩,⟨(R u113 Z2603 113),Z5994,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z292,Z3763,(R (R Z7162 u64 64) u128 128),Z292⟩,⟨Z1383,(R Z4596 u106 106),Z1383,Z1383⟩,⟨(R u103 Z2061 103),Z5522,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2778,Z6238,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z569 12),Z4152,Z7363,(R u12 Z569 12)⟩,⟨Z1526,Z5089,Z1526,Z1526⟩,⟨(R u12 Z2260 12),(R Z5633 u106 106),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2965,Z6572,Z2965,Z2965⟩⟩,⟨⟨Z936,(R Z4342 u106 106),Z7742,Z936⟩,⟨(R u103 Z1798 103),(R Z5224 u79 79),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5754 u106 106),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3201,Z6748,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,Z6987,(R u65 Z62 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4500,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1957,Z5444,Z1957,Z1957⟩,⟨(R (R Z2654 u20 20) u60 60),Z6052,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3820,Z7240,(R u24 (R u8 Z356 8) 24)⟩,⟨(R u12 Z1416 12),(R Z4652 u106 106),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2150,(R Z5544 u106 106),Z2150,Z2150⟩,⟨Z2817,Z6288,Z2817,Z2817⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4188,(R (R Z7521 u64 64) u128 128),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1564 29),Z5113,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2315 109),Z5659,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3018,Z6612,Z3018,Z3018⟩⟩,⟨⟨(R u84 Z1018 84),Z4372,Z7770,(R u84 Z1018 84)⟩,⟨Z1828,(R Z5243 u79 79),Z1828,Z1828⟩,⟨(R u113 Z2506 113),Z5785,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3263,Z6773,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3668,(R (R Z7030 u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1307,Z4530,Z1307,Z1307⟩,⟨(R u103 Z2007 103),Z5468,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2708 113),Z6108,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3873,Z7270,(R u65 Z447 65)⟩,⟨(R u29 Z1471 29),Z4686,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2211,Z5572,Z2211,Z2211⟩,⟨Z2841,Z6432,Z2841,Z2841⟩⟩,⟨⟨(R Z746 u16 16),(R Z4216 u79 79),Z7612,(R Z746 u16 16)⟩,⟨(R u80 Z1638 80),(R Z5150 u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2333 45),(R Z5691 u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3045,Z6656,Z3045,Z3045⟩⟩,⟨⟨(R u29 Z1044 29),Z4404,Z7798,(R u29 Z1044 29)⟩,⟨Z1847,(R Z5264 u79 79),Z1847,Z1847⟩,⟨(R u49 Z2523 49),(R Z5838 u106 106),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3403,Z6843,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3719,(R (R Z7106 u64 64) u128 128),(R u84 Z177 84)⟩,⟨Z1350,(R Z4563 u106 106),Z1350,Z1350⟩,⟨(R u103 Z2028 103),Z5498,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2754,Z6172,Z2754,Z2754⟩⟩,⟨⟨Z512,(R Z4124 u79 79),Z7328,Z512⟩,⟨(R u93 Z1493 93),Z4716,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2236,(R Z5601 u106 106),Z2236,Z2236⟩,⟨(R (R Z2891 u88 88) u128 128),Z6533,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4247 u79 79),Z7706,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,Z5186,Z1735,Z1735⟩,⟨(R u45 Z2386 45),Z5715,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z6712 u64 64) u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z1140,Z4434,(R (R Z7829 u64 64) u128 128),Z1140⟩,⟨Z1864,(R (R Z5293 u79 79) u106 106),Z1864,Z1864⟩,⟨(R u113 Z2555 113),Z5864,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3465,(R (R Z6862 u64 64) u128 128),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3575,Z6910,(R u65 Z31 65)⟩,⟨Z1191,Z4476,Z1191,Z1191⟩,⟨Z1937,Z5426,Z1937,Z1937⟩,⟨(R u113 Z2613 113),Z6001,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3773,Z7178,(R Z296 u72 72)⟩,⟨Z1396,Z4603,Z1396,Z1396⟩,⟨Z2068,Z5527,Z2068,Z2068⟩,⟨Z2782,Z6256,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z579 12),(R Z4163 u106 106),Z7370,(R u12 Z579 12)⟩,⟨(R u93 Z1530 93),(R Z5095 u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u124 Z2285 124),Z5639,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z2970 u60 60),Z6580,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z959 u20 20),Z4348,(R (R Z7747 u64 64) u128 128),(R Z959 u20 20)⟩,⟨Z1811,(R Z5229 u79 79),Z1811,Z1811⟩,⟨Z2472,Z5759,Z2472,Z2472⟩,⟨(R Z3208 u128 128),Z6754,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,Z6995,(R u65 Z66 65)⟩,⟨(R u24 Z1216 24),Z4510,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1966,Z5450,Z1966,Z1966⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6066,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3825,Z7249,(R u24 (R u8 Z363 8) 24)⟩,⟨(R u84 Z1441 84),(R Z4658 u106 106),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2156,Z5549,Z2156,Z2156⟩,⟨(R u103 Z2821 103),Z6350,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z671,(R Z4199 u79 79),(R (R Z7538 u64 64) u128 128),Z671⟩,⟨(R u29 Z1568 29),Z5118,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2319 109),Z5667,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3029 124),Z6624,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u84 Z1025 84),Z4380,(R (R Z7775 u64 64) u128 128),(R u84 Z1025 84)⟩,⟨Z1832,(R Z5248 u79 79),Z1832,Z1832⟩,⟨(R u113 Z2510 113),(R Z5800 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3326,Z6810,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,Z7050,(R u65 Z116 65)⟩,⟨Z1324,Z4536,Z1324,Z1324⟩,⟨(R u103 Z2011 103),(R Z5474 u106 106),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u113 Z2720 113),Z6136,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3877,Z7280,(R u12 Z471 12)⟩,⟨(R u29 Z1476 29),Z4691,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2219,Z5577,Z2219,Z2219⟩,⟨Z2852,(R (R Z6448 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4226 u79 79) u106 106),(R (R Z7632 u64 64) u128 128),(R u80 Z819 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5155,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2337 45),Z5697,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3082 124),Z6668,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u93 Z1082 93),Z4414,Z7803,(R u93 Z1082 93)⟩,⟨Z1852,(R Z5271 u79 79),Z1852,Z1852⟩,⟨(R u49 Z2527 49),(R Z5843 u106 106),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3437,Z6848,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3733,Z7128,(R u65 Z226 65)⟩,⟨Z1356,Z4568,Z1356,Z1356⟩,⟨(R u8 Z2043 8),Z5504,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2763,Z6190,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z519 12),Z4136,Z7345,(R u12 Z519 12)⟩,⟨(R u93 Z1499 93),Z4731,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2240,(R Z5610 u106 106),Z2240,Z2240⟩,⟨(R u49 Z2907 49),Z6540,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4252 u79 79),(R (R Z7717 u64 64) u128 128),(R Z906 u20 20)⟩,⟨(R Z1759 u106 106),(R Z5210 u79 79),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u109 Z2409 109),Z5721,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6720,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z1144 u88 88),Z4446,(R (R Z7839 u64 64) u128 128),(R Z1144 u88 88)⟩,⟨Z1868,(R Z5298 u79 79),Z1868,Z1868⟩,⟨Z2575,Z5902,Z2575,Z2575⟩,⟨Z3491,Z6871,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35754 ok35754)
