import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s27698 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105564055535632) (lf 57349) (lf 57349)) (node (lf 130303739125901) (lf 9371864810638310735902) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 1130537656821645332) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17114718443)) (node (node (lf 1138699) (lf 131953073610798) (lf 1138699) (lf 1138699)) (node (lf 16308953267) (lf 9371765740242601426990) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215052822) (lf 1130533261996294212) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1024123)) (node (node (lf 5838921751) (lf 117653516222531) (lf 5838921751) (lf 5838921751)) (node (lf 12953526453) (lf 1080976072969388086) (lf 12953526453) (lf 12953526453)) (node (lf 1843423) (lf 8707691942095406694412) (lf 1843423) (lf 1843423)) (lf 3260709)) (node (node (lf 12148121765) (lf 963870381587218448) (lf 12148121765) (lf 12148121765)) (node (lf 4362543153) (lf 9372081014206750490710) (lf 4362543153) (lf 4362543153)) (node (lf 7986798663) (lf 9076861025044543668262) (lf 7986798663) (lf 7986798663)) (lf 3473749))) (node (node (node (lf 1597579) (lf 139651063988240) (lf 1597579) (lf 1597579)) (node (lf 61026184060943) (lf 8264925065921484406828) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966907023) (lf 792723697592205339) (lf 14966907023) (lf 14966907023)) (lf 132506990543024)) (node (node (lf 13758472331) (lf 131953475477556) (lf 13758472331) (lf 13758472331)) (node (lf 134702591025331) (lf 1080981569990737966) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973401685) (lf 1130534362313244752) (lf 5973401685) (lf 5973401685)) (lf 2089087)) (node (node (lf 5973155863) (lf 1144031964036055126) (lf 5973155863) (lf 5973155863)) (node (lf 1564843) (lf 7896125303430559924288) (lf 1564843) (lf 1564843)) (node (lf 876645) (lf 9002839848374808018958) (lf 876645) (lf 876645)) (lf 3506479)) (node (node (lf 11745419399) (lf 123151745450000) (lf 11745419399) (lf 11745419399)) (node (lf 55531042086981) (lf 1130517864806744072) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449976939) (lf 9002983999846767853648) (lf 7449976939) (lf 7449976939)) (lf 3473761))) (node (node (node (lf 11074084997) (lf 1008895937332641822) (lf 11074084997) (lf 11074084997)) (node (lf 8781442908838841073806) (lf 8265006130714777223212) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1843409) (lf 1130511270421233712) (lf 1843409) (lf 1843409)) (lf 16443662517)) (node (node (lf 26939175854093) (lf 1144014369366499382) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424767508519) (lf 864790090139303988) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827037) (lf 1130538762373087342) (lf 1827037) (lf 1827037)) (lf 3318163)) (node (node (lf 1548429) (lf 139654084190334) (lf 1548429) (lf 1548429)) (node (lf 16980123837) (lf 9371954901322555981888) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 9002902902068126203924) (lf 1892547) (lf 1892547)) (lf 3473723)) (node (node (lf 11879620745) (lf 1080958479172468766) (lf 11879620745) (lf 11879620745)) (node (lf 15503909063) (lf 1130512367516958732) (lf 15503909063) (lf 15503909063)) (lf 132507057873101) (lf 3244397))) (node (node (node (lf 4764917767) (lf 1008913530458210348) (lf 4764917767) (lf 4764917767)) (node (lf 16174686383) (lf 9371954890327439704108) (lf 16174686383) (lf 16174686383)) (node (lf 64327672045637) (lf 138001058168888) (lf 64327672045637) (lf 64327672045637)) (lf 16577781943)) (node (node (lf 12013707411) (lf 1135012670153392192) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 9298122882434240004148) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369941) (lf 972852293282758664) (lf 8389369941) (lf 8389369941)) (lf 3490065)) (node (node (lf 1843359) (lf 1135001672419213328) (lf 1843359) (lf 1843359)) (node (lf 8523341871) (lf 1135039061183922252) (lf 8523341871) (lf 8523341871)) (node (lf 7852564517) (lf 7674728322658879438870) (lf 7852564517) (lf 7852564517)) (lf 3162439)) (node (node (lf 8633859947400709554314) (lf 819741999237611550) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118761216065672) (lf 1130537656418992142) (lf 118761216065672) (lf 118761216065672)) (lf 9298240007368015970476) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117658683621392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812884133) (lf 1144001175227105310) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323533) (lf 828744798566572054) (lf 130306155323533) (lf 130306155323533)) (lf 140203773452463)) (node (node (lf 11476770955) (lf 1135014320159031342) (lf 11476770955) (lf 11476770955)) (node (lf 31339638579237) (lf 9298023799943902789678) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 1130538759554515012) (lf 119311441649815) (lf 119311441649815)) (lf 2089211)) (node (node (lf 100615985488007) (lf 16107724884) (lf 100615985488007) (lf 100615985488007)) (node (lf 499755) (lf 131953609834550) (lf 499755) (lf 499755)) (node (lf 14967038111) (lf 9002677718788222386190) (lf 14967038111) (lf 14967038111)) (lf 3260711)) (node (node (lf 15369412773) (lf 1144014369366392848) (lf 15369412773) (lf 15369412773)) (node (lf 12953559217) (lf 1144052859924365436) (lf 12953559217) (lf 12953559217)) (node (lf 16040911047) (lf 8707691961886615994416) (lf 16040911047) (lf 16040911047)) (lf 3408215))) (node (node (node (lf 1089541) (lf 819744752982736926) (lf 1089541) (lf 1089541)) (node (lf 91277957943850287122169894) (lf 7527082324569524437036) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 999913480043151502) (lf 1130511269750145062) (lf 999913480043151502) (lf 999913480043151502)) (lf 16443662515)) (node (node (lf 918828891447050372) (lf 864791194952532022) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025317) (lf 9298167915131978907694) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777879) (lf 1062968266563715099) (lf 1777879) (lf 1777879)) (lf 1148555360443678910)) (node (node (lf 5973155849) (lf 131956429054048) (lf 5973155849) (lf 5973155849)) (node (lf 2056363) (lf 9371864829330008408128) (lf 2056363) (lf 2056363)) (node (lf 843843) (lf 9002686729286012026900) (lf 843843) (lf 843843)) (lf 3391797)) (node (node (lf 15503515783) (lf 1008923970718318608) (lf 15503515783) (lf 15503515783)) (node (lf 15369609413) (lf 1130533257969762312) (lf 15369609413) (lf 15369609413)) (node (lf 15906726059) (lf 9076870070726705397868) (lf 15906726059) (lf 15906726059)) (lf 3162467))) (node (node (node (lf 11074183301) (lf 131951999082526) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 918828887621337132) (lf 1450033) (lf 1450033)) (node (lf 16174948557) (lf 96764002959387) (lf 16174948557) (lf 16174948557)) (lf 1135041812513980596)) (node (node (lf 44533509398543) (lf 918841539252813888) (lf 44533509398543) (lf 44533509398543)) (node (lf 93694038668630720082395158) (lf 9298023803242437673012) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827027) (lf 6493884492663606050824) (lf 1827027) (lf 1827027)) (lf 3514795)) (node (node (lf 10551816850382935736334) (lf 1144052852273938499) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548461) (lf 963882476215369804) (lf 1548461) (lf 1548461)) (node (lf 1925283) (lf 9076861015148939018260) (lf 1925283) (lf 1925283)) (lf 3375425)) (node (node (lf 96768164659336) (lf 783713202218582046) (lf 96768164659336) (lf 96768164659336)) (node (lf 14027382981) (lf 1130537656284774412) (lf 14027382981) (lf 14027382981)) (lf 139104396091621) (lf 3482023))) (node (node (node (lf 11208302727) (lf 1144008874291871788) (lf 11208302727) (lf 11208302727)) (node (lf 132504104607917) (lf 7084360467899201519662) (lf 132504104607917) (lf 132504104607917)) (node (lf 102762974726248130400632852) (lf 1130534360702631992) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140204310192311)) (node (node (lf 945853788350218387) (lf 1144019866924638272) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1515577) (lf 9371954894725486215220) (lf 1515577) (lf 1515577)) (node (lf 1843421) (lf 5534689831825006821388) (lf 1843421) (lf 1843421)) (lf 3408153)) (node (node (lf 319523) (lf 963865983540641808) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 1144031961552699476) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 936831192845123606) (lf 15906676901) (lf 15906676901)) (lf 3342663)) (node (node (lf 26941055082509) (lf 9371765731446508404766) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679563) (lf 1130494775867523092) (lf 1679563) (lf 1679563)) (lf 69826438324271) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 123151745310736) (lf 1335429) (lf 1335429)) (node (lf 8707655931444491223180) (lf 9371909846634584522782) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132620) (lf 1130512368188047382) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507192107217)) (node (node (lf 1155085) (lf 819754099167117364) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 1080976072432517166) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 108858631045147) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8389566573)) (node (node (lf 963857191810515078) (lf 139646433132611) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1007679) (lf 9371909859828724056118) (lf 1007679) (lf 1007679)) (node (lf 1843297) (lf 7674521152677973508110) (lf 1843297) (lf 1843297)) (lf 3391789)) (node (node (lf 8412526040113556504708) (lf 1008911876090232848) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 1130485978969063432) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 9003074054247129382960) (lf 15503777959) (lf 15503777959)) (lf 3359067))) (node (node (node (lf 4630585349) (lf 864777994370547742) (lf 4630585349) (lf 4630585349)) (node (lf 131403519221931) (lf 9371756731943835041836) (lf 131403519221931) (lf 131403519221931)) (node (lf 1071978770662473870) (lf 137999850209318) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2007157)) (node (node (lf 10671480971) (lf 963877534855512118) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759972) (lf 9372080992216517935150) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1007709) (lf 138004547862632) (lf 1007709) (lf 1007709)) (lf 8523849825)) (node (node (lf 1261056277933637640) (lf 1135030259721961539) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 8389140541) (lf 1135012667535818816) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 7969786154746709934100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522869)) (node (node (lf 8486322024707295297670) (lf 131956428505104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 1130485979237498892) (lf 1630279) (lf 1630279)) (lf 68726792478797) (lf 3178857))) (node (node (node (lf 1006706695) (lf 1135014319085289502) (lf 1006706695) (lf 1006706695)) (node (lf 35737416605713) (lf 131952938745900) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167571) (lf 1130537658700693552) (lf 5839167571) (lf 5839167571)) (lf 13798700558169410289718)) (node (node (lf 44533509398537) (lf 963875879145463872) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730989123407757334) (lf 1080976072835170356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056403) (lf 6124994647185017716744) (lf 2056403) (lf 2056403)) (lf 3211529)) (node (node (lf 86441664369572064459407374) (lf 1008893184392282128) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 1144026463994544204) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 6789194535126662774806) (lf 1876069) (lf 1876069)) (lf 3506497)) (node (node (lf 1400875) (lf 9371729702649489375262) (lf 1400875) (lf 1400875)) (node (lf 14027382921) (lf 1130504671069667342) (lf 14027382921) (lf 14027382921)) (lf 139104396091565) (lf 3162487))) (node (node (node (lf 13355835527) (lf 878301994572759086) (lf 13355835527) (lf 13355835527)) (node (lf 3691421747) (lf 9297969756748374245422) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 891820483057057819) (lf 1761367) (lf 1761367)) (lf 16577667257)) (node (node (lf 12147925125) (lf 1008918477656555596) (lf 12147925125) (lf 12147925125)) (node (lf 4362543157) (lf 7527136373262611120182) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 7674521151578461880332) (lf 1826911) (lf 1826911)) (lf 3359007)) (node (node (lf 1400995) (lf 1144009971319816208) (lf 1400995) (lf 1400995)) (node (lf 17114325175) (lf 138554572243028) (lf 17114325175) (lf 17114325175)) (node (lf 1099008066820014244) (lf 1062931982680129558) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3457357)) (node (node (lf 90671650296583557193433100) (lf 8265006123018195828766) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663115) (lf 882786895388696596) (lf 1663115) (lf 1663115)) (lf 16175194347) (lf 3473791)))) (node (node (node (node (lf 1335431) (lf 138546787147792) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 1135039058096914462) (lf 1433647) (lf 1433647)) (node (lf 14027382927) (lf 1130533258909286422) (lf 14027382927) (lf 14027382927)) (lf 132507124990160)) (node (node (lf 42334217707533) (lf 1008905283517022260) (lf 42334217707533) (lf 42334217707533)) (node (lf 93089501971846011145191444) (lf 131953072963630) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061472918) (lf 1130534361642156102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1139548161054703804)) (node (node (lf 7896026205551422750854) (lf 131955757334595) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548467) (lf 1135039059707527222) (lf 1548467) (lf 1548467)) (node (lf 15101305049) (lf 6789194530728616263694) (lf 15101305049) (lf 15101305049)) (lf 3359023)) (node (node (lf 10847144912193109418018) (lf 1008918473160097808) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1630403) (lf 882780298318929928) (lf 1630403) (lf 1630403)) (node (lf 197919140266084) (lf 972885278631592004) (lf 197919140266084) (lf 197919140266084)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 963859941058854942) (lf 4630683653) (lf 4630683653)) (node (lf 105015105872015) (lf 9371765739143089799212) (lf 105015105872015) (lf 105015105872015)) (node (lf 1513262256791060496) (lf 1130538757541249062) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 68727329169461)) (node (node (lf 11745222791) (lf 131953610481718) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 1080963978207084596) (lf 1499191) (lf 1499191)) (node (lf 680011) (lf 1130534364192292972) (lf 680011) (lf 680011)) (lf 3187075)) (node (node (lf 221195) (lf 1144037463741677664) (lf 221195) (lf 221195)) (node (lf 11658900736126696718380) (lf 9298122889031309770816) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1876163) (lf 8707691946493453205524) (lf 1876163) (lf 1876163)) (lf 3506487)) (node (node (lf 12416589991) (lf 139654083887120) (lf 12416589991) (lf 12416589991)) (node (lf 12027736550504384708614) (lf 828739305504964620) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13429788191944845590604) (lf 3309929))) (node (node (node (lf 1543626759) (lf 864785697394393132) (lf 1543626759) (lf 1543626759)) (node (lf 11879702701) (lf 9298122878036193493036) (lf 11879702701) (lf 11879702701)) (node (lf 1089988771729391762) (lf 1130512370469748792) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 17114783975)) (node (node (lf 10035389090457605734408) (lf 1008913531800387648) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 100617327796375) (lf 131953475616820) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321749) (lf 6789194527430081380360) (lf 6510321749) (lf 6510321749)) (lf 3490059)) (node (node (lf 12819095695) (lf 864785690750451728) (lf 12819095695) (lf 12819095695)) (node (lf 4228309039) (lf 9371909871923351961676) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 7674674279463350894614) (lf 7047258149) (lf 7047258149)) (lf 3195205)) (node (node (lf 11611234443) (lf 1080962877219045406) (lf 11611234443) (lf 11611234443)) (node (lf 14564335753) (lf 1130522263255973902) (lf 14564335753) (lf 14564335753)) (lf 139104127393965) (lf 3187075))) (node (node (node (lf 1122313) (lf 963877534318641198) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 7896026214343152943150) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 972885277557686299) (lf 65426780905495) (lf 65426780905495)) (lf 135256306548920)) (node (node (lf 5838659603) (lf 1135019269370642508) (lf 5838659603) (lf 5838659603)) (node (lf 12953526455) (lf 9298023804341949300790) (lf 12953526455) (lf 12953526455)) (node (lf 8523604055) (lf 6789194529629104635916) (lf 8523604055) (lf 8523604055)) (lf 3490079)) (node (node (lf 55528894341157) (lf 131953475354640) (lf 55528894341157) (lf 55528894341157)) (node (lf 9371810785588483047582) (lf 9298167937122211463254) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047274567) (lf 9002803831672416895012) (lf 7047274567) (lf 7047274567)) (lf 3293521)) (node (node (lf 90673421238057828838834188) (lf 918821191039942686) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388872717) (lf 1130522263658627092) (lf 44535388872717) (lf 44535388872717)) (lf 132507192058031) (lf 95668450738192))))) (node (node (node (node (node (lf 548869) (lf 105557613084688) (lf 548869) (lf 548869)) (node (lf 97318390243469) (lf 1008893184392724510) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939107644646129676) (lf 1130538756333289492) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 140203773485231)) (node (node (lf 1006739467) (lf 131953072824366) (lf 1006739467) (lf 1006739467)) (node (lf 16308920467) (lf 7527136368864564609070) (lf 16308920467) (lf 16308920467)) (node (lf 119311441748119) (lf 1130534361507938372) (lf 119311441748119) (lf 119311441748119)) (lf 1040507)) (node (node (lf 47832447049751) (lf 123151745450051) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515701) (lf 9298077847537477845046) (lf 1515701) (lf 1515701)) (node (lf 17114603743) (lf 7969876222341210996748) (lf 17114603743) (lf 17114603743)) (lf 3309861)) (node (node (lf 11611185285) (lf 1008906378532012048) (lf 11611185285) (lf 11611185285)) (node (lf 11806208975238779568176) (lf 1135039062526099552) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986798631) (lf 7674674293757002055728) (lf 7986798631) (lf 7986798631)) (lf 3490133))) (node (node (node (lf 1335443) (lf 878297595452440606) (lf 1335443) (lf 1335443)) (node (lf 25841409253391) (lf 1080959579623637036) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040648847) (lf 792723702625468452) (lf 16040648847) (lf 16040648847)) (lf 7986913395)) (node (node (lf 11610988677) (lf 1135006073083625524) (lf 11610988677) (lf 11610988677)) (node (lf 134702322573477) (lf 9298122879135705120814) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288983) (lf 1130537660848177232) (lf 6510288983) (lf 6510288983)) (lf 8523800687)) (node (node (lf 3825377289) (lf 1144031961552699459) (lf 3825377289) (lf 3825377289)) (node (lf 2056383) (lf 8265060184905422045248) (lf 2056383) (lf 2056383)) (node (lf 827459) (lf 9076626824669780443150) (lf 827459) (lf 827459)) (lf 3178801)) (node (node (lf 15503581351) (lf 16106815504) (lf 15503581351) (lf 15503581351)) (node (lf 11953940565911115702338) (lf 972852292208517128) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 109412288176133265261412394) (lf 9076861048134287851600) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3490145))) (node (node (node (lf 13221568645) (lf 1008893184392585246) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959783715651726) (lf 1080969475228434476) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1974481) (lf 1130512369932877872) (lf 1974481) (lf 1974481)) (lf 16980549861)) (node (node (lf 44531361898509) (lf 1144021519950659638) (lf 44531361898509) (lf 44531361898509)) (node (lf 30239992635415) (lf 7896071253637961613364) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810643) (lf 1130538762775740532) (lf 1810643) (lf 1810643)) (lf 3326211)) (node (node (lf 1810573) (lf 139654083887171) (lf 1810573) (lf 1810573)) (node (lf 12685058221) (lf 1135039060378615872) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 7969930269934786052116) (lf 1892515) (lf 1892515)) (lf 3506491)) (node (node (lf 12416491657) (lf 9297933719155262193694) (lf 12416491657) (lf 12416491657)) (node (lf 14430036103) (lf 972854491231772684) (lf 14430036103) (lf 14430036103)) (lf 132507057873069) (lf 3309933))) (node (node (node (lf 4765048839) (lf 131952939393068) (lf 4765048839) (lf 4765048839)) (node (lf 132504104607919) (lf 1135039059036438572) (lf 132504104607919) (lf 132504104607919)) (node (lf 64327135043605) (lf 1062950674377408539) (lf 64327135043605) (lf 64327135043605)) (lf 16577650871)) (node (node (lf 14161191059) (lf 1135012667535679552) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 9371909858729212428340) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369933) (lf 9076861008551869251592) (lf 8389369933) (lf 8389369933)) (lf 3358995)) (node (node (lf 1843393) (lf 1144008871808172048) (lf 1843393) (lf 1843393)) (node (lf 8523341855) (lf 1144046260438679628) (lf 8523341855) (lf 8523341855)) (node (lf 6778560549) (lf 8707745990788493377558) (lf 6778560549) (lf 6778560549)) (lf 3211591)) (node (node (lf 1417261) (lf 8264961087021922041886) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1130538755930636302) (lf 1663051) (lf 1663051)) (lf 9298226494919463764140) (lf 3441021)))) (node (node (node (node (lf 1106053) (lf 117653516083216) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 8265105202209998159902) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 828744803063103510) (lf 130305886822541) (lf 130305886822541)) (lf 16040911023)) (node (node (lf 11476787339) (lf 1144009973803499566) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864371) (lf 9371810776238875213870) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415255) (lf 1130517868967493702) (lf 135804250415255) (lf 135804250415255)) (lf 2056435)) (node (node (lf 118208171532423) (lf 138549404860500) (lf 118208171532423) (lf 118208171532423)) (node (lf 499739) (lf 8265105215404137693238) (lf 499739) (lf 499739)) (node (lf 2089183) (lf 6124994650483552600078) (lf 2089183) (lf 2089183)) (lf 3309863)) (node (node (lf 15369281669) (lf 918839882200645648) (lf 15369281669) (lf 15369281669)) (node (lf 12953526449) (lf 137999849668635) (lf 12953526449) (lf 12953526449)) (node (lf 16040911015) (lf 8781478938181588418608) (lf 16040911015) (lf 16040911015)) (lf 3424599))) (node (node (node (lf 872488965) (lf 819741998096760862) (lf 872488965) (lf 872488965)) (node (lf 91277957943850287122169870) (lf 8264952087519248678956) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071971074081079438) (lf 1130512369261789222) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 16577880275)) (node (node (lf 1171471) (lf 864791188510081078) (lf 1171471) (lf 1171471)) (node (lf 134702591025301) (lf 9371954891426951331886) (lf 134702591025301) (lf 134702591025301)) (node (lf 1843417) (lf 1130533263338471512) (lf 1843417) (lf 1843417)) (lf 1148555360443547838)) (node (node (lf 1261038683465875464) (lf 131956428505155) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1126004373065187498) (lf 963875879145603136) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 942187) (lf 6493992585651732906004) (lf 942187) (lf 942187)) (lf 3424565)) (node (node (lf 100617059360903) (lf 131955757334544) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758931077) (lf 1130534357481406472) (lf 13758931077) (lf 13758931077)) (node (lf 16040943787) (lf 9076897092324469669996) (lf 16040943787) (lf 16040943787)) (lf 3195235))) (node (node (node (lf 13221666949) (lf 131954482855966) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622125) (lf 9298077842039919706156) (lf 35737416622125) (lf 35737416622125)) (node (lf 132506252353741) (lf 138000521297968) (lf 132506252353741) (lf 132506252353741)) (lf 2023543)) (node (node (lf 26939175837705) (lf 105564055699520) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407855654) (lf 9371810779537410097204) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827019) (lf 7674476113383164837896) (lf 1827019) (lf 1827019)) (lf 3547567)) (node (node (lf 10551960965571011592206) (lf 1144052856904466556) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980091053) (lf 1008918473160163404) (lf 16980091053) (lf 16980091053)) (node (lf 1990851) (lf 9076897043945958047764) (lf 1990851) (lf 1990851)) (lf 3408193)) (node (node (lf 101166211170440) (lf 8264925058224903012382) (lf 101166211170440) (lf 101166211170440)) (node (lf 14564253893) (lf 1130485979371716622) (lf 14564253893) (lf 14564253893)) (lf 132507057823949) (lf 3195253))) (node (node (node (lf 13355786375) (lf 1144021519279570988) (lf 13355786375) (lf 13355786375)) (node (lf 16174817457) (lf 7527082325669036064814) (lf 16174817457) (lf 16174817457)) (node (lf 102762974708232082422267924) (lf 1098979471933243419) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 9372058511608756486326)) (node (node (lf 1220629) (lf 1144021520621748288) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 1135039059573309492) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353229) (lf 6493920523659648335884) (lf 16980353229) (lf 16980353229)) (lf 3424537)) (node (node (lf 417827) (lf 1008901980485435408) (lf 417827) (lf 417827)) (node (lf 17114341567) (lf 131956428505172) (lf 17114341567) (lf 17114341567)) (node (lf 16443547845) (lf 8707800033984021921814) (lf 16443547845) (lf 16443547845)) (lf 3375437)) (node (node (lf 59926672416805) (lf 7527136360068471586846) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772262603) (lf 1130500273425743892) (lf 15772262603) (lf 15772262603)) (lf 69826438291503) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 123158389325840) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486540) (lf 1080987066475216926) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854107422429315212) (lf 1130517865746268182) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507192107185)) (node (node (lf 24740152582155) (lf 864790095440904244) (lf 24740152582155) (lf 24740152582155)) (node (lf 64325255864357) (lf 9298077843139431333934) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191327264458147414166) (lf 138001997692998) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 114852565098911132447113276)) (node (node (lf 963870386419851410) (lf 1008923975214694486) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 417835) (lf 1080987068085829686) (lf 417835) (lf 417835)) (node (lf 6510321753) (lf 7969669057857863204878) (lf 6510321753) (lf 6510321753)) (lf 3440941)) (node (node (lf 1368103) (lf 131954280759312) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 1130494775062216712) (lf 614467) (lf 614467)) (node (lf 1108016365720617126) (lf 9076861030542101807152) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391835))) (node (node (node (lf 2483134469) (lf 918821190502998046) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221927) (lf 7084369473998944649260) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 1130533259983028262) (lf 1712209) (lf 1712209)) (lf 68727329415253)) (node (node (lf 11745222795) (lf 1008906383028650038) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 7084369478396991160372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778323) (lf 138004682096744) (lf 778323) (lf 778323)) (lf 8523849793)) (node (node (lf 1261056277933621256) (lf 1135030264486920288) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4094074925) (lf 1144019866924777536) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 8707655917696434176020) (lf 1892581) (lf 1892581)) (lf 3359031)) (node (node (lf 11879637157) (lf 1135030259721961488) (lf 11879637157) (lf 11879637157)) (node (lf 1468229559387742274) (lf 1130494775330652172) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 68726792478765) (lf 3211625))) (node (node (node (lf 1543577607) (lf 1144003926154002462) (lf 1543577607) (lf 1543577607)) (node (lf 1369129474381430828) (lf 1144008871808499756) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16309215443) (lf 1130538758212337712) (lf 16309215443) (lf 16309215443)) (lf 17114783987)) (node (node (lf 10035244958226898321416) (lf 1008911876090232867) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93696104730988573316399126) (lf 9298077846437966217268) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056395) (lf 7305586267904576503816) (lf 2056395) (lf 2056395)) (lf 3293449)) (node (node (lf 10671546511) (lf 131951998779408) (lf 10671546511) (lf 10671546511)) (node (lf 4362592303) (lf 8265105227498765598796) (lf 4362592303) (lf 4362592303)) (node (lf 7315726437) (lf 7674638250666331865110) (lf 7315726437) (lf 7315726437)) (lf 3522881)) (node (node (lf 3154485291) (lf 7084360459103108497438) (lf 3154485291) (lf 3154485291)) (node (lf 14564253833) (lf 1130511268139532302) (lf 14564253833) (lf 14564253833)) (lf 132507057627309) (lf 3252619))) (node (node (node (lf 11208417415) (lf 864786796906020910) (lf 11208417415) (lf 11208417415)) (node (lf 3557187603) (lf 9371756733043346669614) (lf 3557187603) (lf 3557187603)) (node (lf 65426915254343) (lf 1130512371275055172) (lf 65426915254343) (lf 65426915254343)) (lf 16443449529)) (node (node (lf 98966046916740) (lf 1008918473160097859) (lf 98966046916740) (lf 98966046916740)) (node (lf 106115288719541) (lf 864791189650931766) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338135) (lf 6493992581253686394892) (lf 6510338135) (lf 6510338135)) (lf 3408159)) (node (node (lf 1466531) (lf 864790088797028368) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 139654083887188) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 9076861016248450646038) (lf 1892455) (lf 1892455)) (lf 3490125)) (node (node (lf 90673421238059478307651620) (lf 1080969474288910366) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 1130511268542185492) (lf 1679437) (lf 1679437)) (lf 132507192090799) (lf 3506559)))) (node (node (node (node (lf 1597575) (lf 138551552344080) (lf 1597575) (lf 1597575)) (node (lf 26941189349415) (lf 1144046257351671838) (lf 26941189349415) (lf 26941189349415)) (node (lf 16040845521) (lf 1130534358420930582) (lf 16040845521) (lf 16040845521)) (lf 132507124990128)) (node (node (lf 9887652990688889487364) (lf 1008905279020490804) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93091568025198314593337364) (lf 1135002771931168814) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 1130537660177088582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1139548161054572732)) (node (node (lf 1543675913) (lf 1135024764781297750) (lf 1543675913) (lf 1543675913)) (node (lf 1548459) (lf 1144046258962284598) (lf 1548459) (lf 1548459)) (node (lf 15101272273) (lf 7674638246268285353998) (lf 15101272273) (lf 15101272273)) (lf 3408175)) (node (node (lf 10847144907794593103878) (lf 1135019264605519888) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663171) (lf 1130511267736879112) (lf 1663171) (lf 1663171)) (node (lf 197919140266084) (lf 9076861041537218084932) (lf 197919140266084) (lf 197919140266084)) (lf 3375457))) (node (node (node (lf 4630814725) (lf 963857187447791646) (lf 4630814725) (lf 4630814725)) (node (lf 131403384938639) (lf 7527136367765052981292) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712333) (lf 828759092217905179) (lf 1712333) (lf 1712333)) (lf 13724936101522781798452)) (node (node (lf 11745353871) (lf 1135007172595253302) (lf 11745353871) (lf 11745353871)) (node (lf 31339772796967) (lf 9297978767246163886132) (lf 31339772796967) (lf 31339772796967)) (node (lf 679963) (lf 1130537662727225452) (lf 679963) (lf 679963)) (lf 3195139)) (node (node (lf 1220749) (lf 138554572562556) (lf 1220749) (lf 1220749)) (node (lf 12953559221) (lf 9371909865326282195008) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 9002839851673342902292) (lf 1876131) (lf 1876131)) (lf 3522871)) (node (node (lf 11879637129) (lf 1144052852273938448) (lf 11879637129) (lf 11879637129)) (node (lf 1761479) (lf 1130504670935449612) (lf 1761479) (lf 1761479)) (lf 13429788191944845590572) (lf 3342697))) (node (node (node (lf 2617368583) (lf 918841537910636588) (lf 2617368583) (lf 2617368583)) (node (lf 106114751783085) (lf 9371909854331165917228) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327135158341) (lf 1130517868027969592) (lf 64327135158341) (lf 64327135158341)) (lf 17114783959)) (node (node (lf 1204243) (lf 131954281570368) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 1135006070466052148) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321741) (lf 7674638242969750470664) (lf 6510321741) (lf 6510321741)) (lf 3195149)) (node (node (lf 14966841503) (lf 963864884028997648) (lf 14966841503) (lf 14966841503)) (node (lf 4228309023) (lf 1080987069562224716) (lf 4228309023) (lf 4228309023)) (node (lf 7852630117) (lf 828744801788035094) (lf 7852630117) (lf 7852630117)) (lf 3227973)) (node (node (lf 15772000427) (lf 9297969747952281223198) (lf 15772000427) (lf 15772000427)) (node (lf 118761216065732) (lf 137998239596558) (lf 118761216065732) (lf 118761216065732)) (lf 9298240007368016167116) (lf 3219847))) (node (node (node (lf 1188959098322862084) (lf 1008901984982138926) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12148170899) (lf 8264961095818015064110) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 1130522266879852612) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16510550200)) (node (node (lf 3691241495) (lf 1144026466477916236) (lf 3691241495) (lf 3691241495)) (node (lf 12953526455) (lf 9371810780636921724982) (lf 12953526455) (lf 12953526455)) (node (lf 6376054815) (lf 7674638245168773726220) (lf 6376054815) (lf 6376054815)) (lf 3522847)) (node (node (lf 10773348927599370608674) (lf 1135006070465789968) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1581121) (lf 9371954913417183887446) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 828752498369429540) (lf 7047274535) (lf 7047274535)) (lf 3375445)) (node (node (lf 90673421238059478307602444) (lf 8265060166213724373022) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 137998642249748) (lf 59928551661581) (lf 59928551661581)) (lf 17114734831) (lf 98966985670672))))) (node (node (node (node (node (lf 548871) (lf 107215269134352) (lf 548871) (lf 548871)) (node (lf 130304007577765) (lf 131951999221790) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 1130494776001740822) (lf 114912724033677) (lf 114912724033677)) (lf 16040943791)) (node (node (lf 80396297311661228071944203) (lf 1135002774548742190) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8929043885775664726162) (lf 8265006131814288850990) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122610110881943) (lf 1098986069003108379) (lf 122610110881943) (lf 122610110881943)) (lf 1007723)) (node (node (lf 100615985488019) (lf 123158389325908) (lf 100615985488019) (lf 100615985488019)) (node (lf 1581241) (lf 9371864823832450269238) (lf 1581241) (lf 1581241)) (node (lf 1827031) (lf 8707800028486463782924) (lf 1827031) (lf 1827031)) (lf 3162407)) (node (node (lf 15369347237) (lf 131953609588752) (lf 15369347237) (lf 15369347237)) (node (lf 12953575609) (lf 1144046261780856928) (lf 12953575609) (lf 12953575609)) (node (lf 6912794663) (lf 7969822198936891752496) (lf 6912794663) (lf 6912794663)) (lf 3539285))) (node (node (node (lf 1597587) (lf 810737553727979550) (lf 1597587) (lf 1597587)) (node (lf 61026049777679) (lf 9371729710346070769708) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040845455) (lf 1130500274633703462) (lf 16040845455) (lf 16040845455)) (lf 16577896691)) (node (node (lf 13758472325) (lf 1135006070465912884) (lf 13758472325) (lf 13758472325)) (node (lf 134702322573461) (lf 9371909855430677545006) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288981) (lf 118754235842587) (lf 6510288981) (lf 6510288981)) (lf 115457101795695841518534718)) (node (node (lf 5972860937) (lf 1144031966183538774) (lf 5972860937) (lf 5972860937)) (node (lf 1466539) (lf 1080976073640476736) (lf 1466539) (lf 1466539)) (node (lf 876647) (lf 9076861011850404134926) (lf 876647) (lf 876647)) (lf 3244337)) (node (node (lf 12282290311) (lf 138546787287056) (lf 12282290311) (lf 12282290311)) (node (lf 11953940561512599404548) (lf 1130522262853320712) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040960235) (lf 9076861052532334362712) (lf 16040960235) (lf 16040960235)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 1008913529518686238) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959783715618958) (lf 9298023798844391161900) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16175079633) (lf 1130517867491098672) (lf 16175079633) (lf 16175079633)) (lf 16980549813)) (node (node (lf 26939175854089) (lf 918839888039215168) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424633258023) (lf 8265006135112823734324) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810635) (lf 5239505895649074839560) (lf 1810635) (lf 1810635)) (lf 3449251)) (node (node (lf 120958896734348) (lf 139654084452478) (lf 120958896734348) (lf 120958896734348)) (node (lf 1548469) (lf 1144046259633373248) (lf 1548469) (lf 1548469)) (node (lf 1990891) (lf 9002983966861419020308) (lf 1990891) (lf 1990891)) (lf 3277117)) (node (node (lf 12416589961) (lf 9371720695450234617886) (lf 12416589961) (lf 12416589961)) (node (lf 15503909063) (lf 137998105378828) (lf 15503909063) (lf 15503909063)) (lf 139104127639757) (lf 3162479))) (node (node (node (lf 9597689991) (lf 1135001675037114412) (lf 9597689991) (lf 9597689991)) (node (lf 12953460909) (lf 1144046258291195948) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726248130400632900) (lf 1130533261190987832) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140204310421687)) (node (node (lf 12013723795) (lf 1135014321366990912) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1080987067951611956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305037) (lf 6493893502061884063756) (lf 15101305037) (lf 15101305037)) (lf 3391763)) (node (node (lf 15033958558) (lf 819750793317302288) (lf 15033958558) (lf 15033958558)) (node (lf 12953575607) (lf 9372081008709192351820) (lf 12953575607) (lf 12953575607)) (node (lf 16443613413) (lf 7674737329858134196246) (lf 16443613413) (lf 16443613413)) (lf 3227975)) (node (node (lf 59926403964965) (lf 1080963976730689566) (lf 59926403964965) (lf 59926403964965)) (node (lf 7181279307) (lf 675621316220600340) (lf 7181279307) (lf 7181279307)) (lf 9298240007367613317292) (lf 3473789)))) (node (node (node (node (lf 1138821) (lf 117660831105040) (lf 1138821) (lf 1138821)) (node (lf 6936768500368374268044) (lf 1080981568916996126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132676) (lf 1130504671606538262) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114718383)) (node (node (lf 13624270987) (lf 1144009971319988270) (lf 13624270987) (lf 13624270987)) (node (lf 29140480991253) (lf 918829987132964910) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 972886377069330459) (lf 118211661586583) (lf 118211661586583)) (lf 2056427)) (node (node (lf 118209782210711) (lf 138546787287107) (lf 118209782210711) (lf 118209782210711)) (node (lf 516147) (lf 1080981570527608886) (lf 516147) (lf 516147)) (node (lf 1826975) (lf 6493929531958414721038) (lf 1826975) (lf 1826975)) (lf 3326247)) (node (node (lf 99517413499013) (lf 105558753935376) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194305118384) (lf 1130481580922486792) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577781959) (lf 9002839867066505691184) (lf 16577781959) (lf 16577781959)) (lf 3490135))) (node (node (node (lf 1409359877) (lf 878301993499017246) (lf 1409359877) (lf 1409359877)) (node (lf 91277957943850287122137102) (lf 1080962878158569516) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978771065159822) (lf 1130517866820010022) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 16309182643)) (node (node (lf 25840603766799) (lf 100061195821110) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322458773) (lf 1135039059170656302) (lf 134702322458773) (lf 134702322458773)) (node (lf 778333) (lf 1130537661385048152) (lf 778333) (lf 778333)) (lf 1148555359906676926)) (node (node (lf 1261056275651919880) (lf 131956429316192) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4362575925) (lf 1008911876090396736) (lf 4362575925) (lf 4362575925)) (node (lf 876611) (lf 9002758786880050085908) (lf 876611) (lf 876611)) (lf 3473717)) (node (node (lf 127005875364007) (lf 1135024762163740688) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369543813) (lf 1130537656016338952) (lf 15369543813) (lf 15369543813)) (lf 9224444023324234301610) (lf 3309923))) (node (node (node (lf 13221798021) (lf 1134996726899245086) (lf 13221798021) (lf 13221798021)) (node (lf 26941189365777) (lf 9371864818334892130348) (lf 26941189365777) (lf 26941189365777)) (node (lf 16175079633) (lf 1130533260654116912) (lf 16175079633) (lf 16175079633)) (lf 69826975162455)) (node (node (lf 44531361882121) (lf 105558753960000) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 918833285667848244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056415) (lf 6493893499862860808200) (lf 2056415) (lf 2056415)) (lf 3383707)) (node (node (lf 10551960982613777399830) (lf 86867055984656) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2072765) (lf 131955086229580) (lf 2072765) (lf 2072765)) (node (lf 1990819) (lf 6493992586751244533782) (lf 1990819) (lf 1990819)) (lf 3440961)) (node (node (lf 101166882275464) (lf 1080959578684112926) (lf 101166882275464) (lf 101166882275464)) (node (lf 13356277897) (lf 1130494775464869902) (lf 13356277897) (lf 13356277897)) (lf 132507057823917) (lf 3277173))) (node (node (node (lf 10134610055) (lf 810743601377476654) (lf 10134610055) (lf 10134610055)) (node (lf 1080969475564880044) (lf 8264952088618760306734) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 102762974726246480931749908) (lf 1130537659237564472) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16577896665)) (node (node (lf 5704687637) (lf 112155823800387) (lf 5704687637) (lf 5704687637)) (node (lf 3825655861) (lf 1144046258828066868) (lf 3825655861) (lf 3825655861)) (node (lf 1810637) (lf 6493929530858903093260) (lf 1810637) (lf 1810637)) (lf 3490073)) (node (node (lf 1351843) (lf 131953072652304) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 1135030259721961556) (lf 12819292335) (lf 12819292335)) (node (lf 16443547813) (lf 9076734915458884042774) (lf 16443547813) (lf 16443547813)) (lf 3391821)) (node (node (lf 59926672416781) (lf 864777995511398430) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758980235) (lf 828743699054944276) (lf 13758980235) (lf 13758980235)) (lf 1648378493627318318) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 16107462672) (lf 1138823) (lf 1138823)) (node (lf 8707709974640019669132) (lf 9298167906335885885470) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730827) (lf 1130522263792844822) (lf 16040730827) (lf 16040730827)) (lf 132507191877809)) (node (node (lf 42332338626571) (lf 864790088998453300) (lf 42332338626571) (lf 42332338626571)) (node (lf 64325255864341) (lf 9371864819434403758126) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 1062958370958917659) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139104664527037)) (node (node (lf 963870385950048390) (lf 1008923970718318659) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558540946620442) (lf 9298167919530025418806) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288977) (lf 675618016410648590) (lf 6510288977) (lf 6510288977)) (lf 3457325)) (node (node (lf 30239724199943) (lf 1135012667535654928) (lf 30239724199943) (lf 30239724199943)) (node (lf 680003) (lf 1130500272620437512) (lf 680003) (lf 680003)) (node (lf 197919140266084) (lf 9076861034940148318264) (lf 197919140266084) (lf 197919140266084)) (lf 3440987))) (node (node (node (lf 4630618117) (lf 89620801552414) (lf 4630618117) (lf 4630618117)) (node (lf 131403519221903) (lf 8264961094718503436332) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750395921) (lf 1130534359494672422) (lf 53331750395921) (lf 53331750395921)) (lf 64329148440629)) (node (node (lf 96217938911367) (lf 1008906378532118582) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 7527091336166825705524) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1007711) (lf 138005084799080) (lf 1007711) (lf 1007711)) (lf 8523620417)) (node (node (lf 253979) (lf 1144037461594194016) (lf 253979) (lf 253979)) (node (lf 8389107765) (lf 8265105220901695832128) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 9002803822876323872788) (lf 1925349) (lf 1925349)) (lf 3408183)) (node (node (lf 12416508069) (lf 1144037459110920208) (lf 12416508069) (lf 12416508069)) (node (lf 1468220762288046086) (lf 1130500272888872972) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 68726792429613) (lf 3228009))) (node (node (node (lf 2617319431) (lf 1144001175226966046) (lf 2617319431) (lf 2617319431)) (node (lf 1369121227842879504) (lf 8265105209906579554348) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134419) (lf 882806686598234139) (lf 14430134419) (lf 14430134419)) (lf 16577880279)) (node (node (lf 10035389090457605750796) (lf 1008911880586788928) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101717107859607) (lf 9371864822732938641460) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126021967398977738) (lf 8707538817509052563464) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3326217)) (node (node (lf 12819095703) (lf 1134993975837704208) (lf 12819095703) (lf 12819095703)) (node (lf 4362592287) (lf 1080981572004003916) (lf 4362592287) (lf 4362592287)) (node (lf 7852597349) (lf 9002803823975835500566) (lf 7852597349) (lf 7852597349)) (lf 3547567)) (node (node (lf 7181033515) (lf 7527082316872943042590) (lf 7181033515) (lf 7181033515)) (node (lf 14564335813) (lf 1130512367651176462) (lf 14564335813) (lf 14564335813)) (lf 139104127590605) (lf 3277175))) (node (node (node (lf 13355901063) (lf 95668451049518) (lf 13355901063) (lf 13355901063)) (node (lf 7717953587) (lf 7084369475098456277038) (lf 7717953587) (lf 7717953587)) (node (lf 48934106488855) (lf 936856480001851419) (lf 48934106488855) (lf 48934106488855)) (lf 16510779608)) (node (node (lf 1237015) (lf 1008918479804039244) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 8265006136212335362102) (lf 12416639157) (lf 12416639157)) (node (lf 8523620447) (lf 9002749775282748817420) (lf 8523620447) (lf 8523620447)) (lf 3440927)) (node (node (lf 1351717) (lf 963869282075574288) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 1144052852273938516) (lf 17114325167) (lf 17114325167)) (node (lf 7449944167) (lf 6789194542823244169252) (lf 7449944167) (lf 7449944167)) (lf 3178833)) (node (node (lf 90673421184014633310388236) (lf 9298023791147809767454) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388921925) (lf 1130512368053829652) (lf 44535388921925) (lf 44535388921925)) (lf 140203907735783) (lf 89620801110032)))) (node (node (node (node (lf 1204363) (lf 139648916504592) (lf 1204363) (lf 1204363)) (node (lf 26941189316623) (lf 9372080983420424912926) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040730767) (lf 1130537656955863062) (lf 16040730767) (lf 16040730767)) (lf 1085498367919390896)) (node (node (lf 9887797105876965343236) (lf 1008913530995081268) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93091568007182266614972436) (lf 1144009971320127534) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1777753) (lf 1130538759688732742) (lf 1777753) (lf 1777753)) (lf 1139548160517701820)) (node (node (lf 3825393673) (lf 1135024762163740739) (lf 3825393673) (lf 3825393673)) (node (lf 2056381) (lf 9372080996614564446262) (lf 2056381) (lf 2056381)) (node (lf 1013431976714764496) (lf 828740403741523982) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3440943)) (node (node (lf 10847144912192639614982) (lf 1144026463994478608) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728707) (lf 891787497707888648) (lf 1728707) (lf 1728707)) (node (lf 24160051302) (lf 972886378143219782) (lf 24160051302) (lf 24160051302)) (lf 3408225))) (node (node (node (lf 9463472261) (lf 963877533244899358) (lf 9463472261) (lf 9463472261)) (node (lf 7010555477762724118670) (lf 864785692092792876) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101206733) (lf 828759096714264624) (lf 15101206733) (lf 15101206733)) (lf 13724904574675183108148)) (node (node (lf 783713206178758790) (lf 1135014320695902262) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772796951) (lf 9371765743541136310324) (lf 31339772796951) (lf 31339772796951)) (node (lf 614427) (lf 1130538762238869612) (lf 614427) (lf 614427)) (lf 3219847)) (node (node (lf 1548437) (lf 138554572243011) (lf 1548437) (lf 1548437)) (node (lf 12953559213) (lf 1080987068756918336) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 7969876226739257507860) (lf 1925351) (lf 1925351)) (lf 3359035)) (node (node (lf 12416508041) (lf 774706002963824670) (lf 12416508041) (lf 12416508041)) (node (lf 1892551) (lf 882782497342185484) (lf 1892551) (lf 1892551)) (lf 13429720636300764741676) (lf 3506539))) (node (node (node (lf 4764852231) (lf 1008900885470511148) (lf 4764852231) (lf 4764852231)) (node (lf 132503030849709) (lf 1080987067414741036) (lf 132503030849709) (lf 132503030849709)) (node (lf 64327403610181) (lf 1130522266074546232) (lf 64327403610181) (lf 64327403610181)) (lf 17114783927)) (node (node (lf 82814444134824463330082835) (lf 131954280783936) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968320663) (lf 8265105214304626065460) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 882780300735184904) (lf 8389402717) (lf 8389402717)) (lf 3408145)) (node (node (lf 999903581552427150) (lf 1008900880973791248) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8523341879) (lf 9298167931624653324364) (lf 8523341879) (lf 8523341879)) (node (lf 7315693637) (lf 8707691947592964833302) (lf 7315693637) (lf 7315693637)) (lf 3293509)) (node (node (lf 11745452171) (lf 9371756724247253647390) (lf 11745452171) (lf 11745452171)) (node (lf 114362498449544) (lf 1130533258372415502) (lf 114362498449544) (lf 114362498449544)) (lf 9298240007368016167084) (lf 3375485))) (node (node (node (lf 1122439) (lf 1008901980485607470) (lf 1122439) (lf 1122439)) (node (lf 16308936883) (lf 1080963977804431406) (lf 16308936883) (lf 16308936883)) (node (lf 103366625961301253300994070) (lf 107759119400987) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16376332472)) (node (node (lf 5838725143) (lf 1144026463994478659) (lf 5838725143) (lf 5838725143)) (node (lf 1515703) (lf 918834385179476022) (lf 1515703) (lf 1515703)) (node (lf 8523603999) (lf 9002803818478277361676) (lf 8523603999) (lf 8523603999)) (lf 3195173)) (node (node (lf 10773348923200854310916) (lf 1144013269854748688) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592313) (lf 1135039061855010902) (lf 4362592313) (lf 4362592313)) (node (lf 7449927751) (lf 9076861023945032040484) (lf 7449927751) (lf 7449927751)) (lf 3391829)) (node (node (lf 130304007577771) (lf 1080976071358775326) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114947140) (lf 1130533258775068692) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 140203907735727) (lf 100066497314832))))) (node (node (node (node (node (lf 548875) (lf 5637693456) (lf 548875) (lf 548875)) (node (lf 130304007577741) (lf 1134993975838146590) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960662733) (lf 1130500273559961622) (lf 130306960662733) (lf 130306960662733)) (lf 17114718439)) (node (node (lf 9597722763) (lf 1135002771931029550) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 1080969475362652206) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 1130537660042870852) (lf 135804250415303) (lf 135804250415303)) (lf 2072827)) (node (node (lf 118208171532435) (lf 16106815555) (lf 118208171532435) (lf 118208171532435)) (node (lf 499763) (lf 1008906378532257846) (lf 499763) (lf 499763)) (node (lf 17114587351) (lf 9076861010750892507148) (lf 17114587351) (lf 17114587351)) (lf 3211559)) (node (node (lf 12148056197) (lf 1135007169977434128) (lf 12148056197) (lf 12148056197)) (node (lf 12953575601) (lf 9372081019704308629600) (lf 12953575601) (lf 12953575601)) (node (lf 16577847527) (lf 828759095439196208) (lf 16577847527) (lf 16577847527)) (lf 3359063))) (node (node (node (lf 7158066364012550996100) (lf 810734798842003486) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91276186993368266130636814) (lf 7084360466799689891884) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071978771065159878) (lf 1130504672680280102) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 16443662547)) (node (node (lf 13758734477) (lf 1144013272338382900) (lf 13758734477) (lf 13758734477)) (node (lf 101716973625493) (lf 1080987067548958766) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272279) (lf 138003205652568) (lf 15101272279) (lf 15101272279)) (lf 1148555360443678942)) (node (node (lf 5973155861) (lf 131956428505123) (lf 5973155861) (lf 5973155861)) (node (lf 2056371) (lf 9298077853035035983936) (lf 2056371) (lf 2056371)) (node (lf 942183) (lf 6493929535256949604372) (lf 942183) (lf 942183)) (lf 3375413)) (node (node (lf 15503646887) (lf 139646433132560) (lf 15503646887) (lf 15503646887)) (node (lf 11953940565910645915652) (lf 137997836943368) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726091) (lf 1108015258624950376) (lf 15906726091) (lf 15906726091)) (lf 3539297))) (node (node (node (lf 13221601413) (lf 131952335372318) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 9371810775139363586092) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206733) (lf 1130522265537675312) (lf 15101206733) (lf 15101206733)) (lf 16443547829)) (node (node (lf 44531361898505) (lf 918839882200670272) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633159703) (lf 1080969475765305396) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 6124949611188743929864) (lf 2056413) (lf 2056413)) (lf 3482023)) (node (node (lf 1302559) (lf 1144052854756982908) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 9372081002112122585152) (lf 16980091061) (lf 16980091061)) (node (lf 1925315) (lf 1098959680724336660) (lf 1925315) (lf 1925315)) (lf 3350935)) (node (node (lf 101166882275492) (lf 7527055295275178770462) (lf 101166882275492) (lf 101166882275492)) (node (lf 14430036103) (lf 1130534357749841932) (lf 14430036103) (lf 14430036103)) (lf 139104127639725) (lf 3285391))) (node (node (node (lf 10134560903) (lf 1135014320024813612) (lf 10134560903) (lf 10134560903)) (node (lf 16174686381) (lf 9372080991117006307372) (lf 16174686381) (lf 16174686381)) (node (lf 102762089264516544363790356) (lf 1071957873766367259) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 140204310323383)) (node (node (lf 14161207443) (lf 1144019869408149568) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 9298167918430513791028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980386013) (lf 7674485122781442850828) (lf 16980386013) (lf 16980386013)) (lf 3375385)) (node (node (lf 303139) (lf 864786790262095888) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 131955757334612) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 8707754997987748134934) (lf 15906676933) (lf 15906676933)) (lf 3293511)) (node (node (lf 59926403964941) (lf 9297978755151535980574) (lf 59926403964941) (lf 59926403964941)) (node (lf 5167996939) (lf 1130485979774369812) (lf 5167996939) (lf 5167996939)) (lf 1957999) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 123156241842192) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486564) (lf 9298122870339612098590) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117504253868195217548) (lf 1130511268676403222) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9372026984762366017710)) (node (node (lf 909820592747806859) (lf 1144021519413788718) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 64324987412517) (lf 8265060175009817395246) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116066455) (lf 1130522267014070342) (lf 135804116066455) (lf 135804116066455)) (lf 2072701)) (node (node (lf 819742003734659206) (lf 139648916504660) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516139) (lf 9298122883533751631926) (lf 516139) (lf 516139)) (node (lf 17114587295) (lf 6789077437138304417806) (lf 17114587295) (lf 17114587295)) (lf 3375405)) (node (node (lf 125906229502117) (lf 963875879145439248) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 1130484879457419272) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 9076626843361478115376) (lf 16577781927) (lf 16577781927)) (lf 3539287))) (node (node (node (lf 2483101701) (lf 864780749256523806) (lf 2483101701) (lf 2483101701)) (node (lf 91277957943849737030778894) (lf 9297969755648862617644) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071978771065127054) (lf 1130522264866586662) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 9224480056519836713138)) (node (node (lf 96217938911371) (lf 963870386754863158) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 1144046258425413678) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761939) (lf 1130538760896692312) (lf 761939) (lf 761939)) (lf 9408965512754617893054)) (node (node (lf 1261056277933637652) (lf 1135030262339436640) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4362575917) (lf 131954280923200) (lf 4362575917) (lf 4362575917)) (node (lf 942147) (lf 6789194534027151147028) (lf 942147) (lf 942147)) (lf 3506485)) (node (node (lf 127005338427527) (lf 1144031961552699408) (lf 127005338427527) (lf 127005338427527)) (node (lf 1026932878448541828) (lf 1130538755527983112) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1941613) (lf 3342691))) (node (node (node (lf 1105927) (lf 1134993975838007326) (lf 1105927) (lf 1105927)) (node (lf 35737416622097) (lf 1008900880974118956) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728595) (lf 1130534360165761072) (lf 1728595) (lf 1728595)) (lf 69826975031351)) (node (node (lf 44533509398541) (lf 963875884313002048) (lf 44533509398541) (lf 44533509398541)) (node (lf 93696104703966975552176150) (lf 8265060178308352278580) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728715) (lf 7674485120582419595272) (lf 1728715) (lf 1728715)) (lf 3178761)) (node (node (lf 10551960982613777399822) (lf 963857187447488528) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 1135019264605585484) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 7305658333195195957270) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473729)) (node (node (lf 101166882259080) (lf 9297942726354516951070) (lf 101166882259080) (lf 101166882259080)) (node (lf 14564335815) (lf 1130500273023090702) (lf 14564335815) (lf 14564335815)) (lf 139104396091597) (lf 3309941))) (node (node (node (lf 11208351879) (lf 819750800632234030) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 1080962878292787246) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 1130538758749208632) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16577896633)) (node (node (lf 12147925139) (lf 963882476215304259) (lf 12147925139) (lf 12147925139)) (node (lf 4362543159) (lf 9372080995515052818484) (lf 4362543159) (lf 4362543159)) (node (lf 2072797) (lf 6789077436038792790028) (lf 2072797) (lf 2072797)) (lf 3522841)) (node (node (lf 1368227) (lf 1135002771930857488) (lf 1368227) (lf 1368227)) (node (lf 12819292319) (lf 1144037459110920276) (lf 12819292319) (lf 12819292319)) (node (lf 15369543845) (lf 8707836062781040951318) (lf 15369543845) (lf 15369543845)) (lf 3440973)) (node (node (lf 59926403915789) (lf 7896071241543333707806) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925323) (lf 1130504671472320532) (lf 1925323) (lf 1925323)) (lf 140203907735787) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 138549404860432) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488437388) (lf 9371954882630858309662) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040730823) (lf 137998776467478) (lf 16040730823) (lf 16040730823)) (lf 132507057660081)) (node (node (lf 24740152582149) (lf 918833285130903604) (lf 24740152582149) (lf 24740152582149)) (node (lf 64324987297813) (lf 1008901980485746734) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076770979996205891734) (lf 1130533262130511942) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1139548161054703836)) (node (node (lf 963870386419851398) (lf 131955757965398) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564861) (lf 9371954895824997842998) (lf 1564861) (lf 1564861)) (node (lf 12986944728738600517712) (lf 9076473702282449567758) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506477)) (node (node (lf 10846928735012479320070) (lf 1144019866924613648) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1614019) (lf 1130504670667014152) (lf 1614019) (lf 1614019)) (node (lf 197919140266084) (lf 891820485338775620) (lf 197919140266084) (lf 197919140266084)) (lf 3539291))) (node (node (node (lf 2483200005) (lf 86867056287774) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971407) (lf 1080963977670213676) (lf 131403384971407) (lf 131403384971407)) (node (lf 184723389906960) (lf 1130537658029604902) (lf 184723389906960) (lf 184723389906960)) (lf 68727329300565)) (node (node (lf 10671480967) (lf 1008913531129298998) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424645268) (lf 8264961099116549947444) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778267) (lf 138005219033192) (lf 778267) (lf 778267)) (lf 8389402689)) (node (node (lf 221203) (lf 1144037459110920259) (lf 221203) (lf 221203)) (node (lf 8389107757) (lf 1080981571198697536) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 7231952420594004721684) (lf 1990885) (lf 1990885)) (lf 3424567)) (node (node (lf 11208532105) (lf 138554572242960) (lf 11208532105) (lf 11208532105)) (node (lf 1468229558381068294) (lf 828739301008433164) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 68726792233005) (lf 3260777))) (node (node (node (lf 4764803079) (lf 1144021518340046878) (lf 4764803079) (lf 4764803079)) (node (lf 1369129474381430800) (lf 1080981569856520236) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16309182611) (lf 1130511270958104632) (lf 16309182611) (lf 16309182611)) (lf 16577880247)) (node (node (lf 10035389090457605750792) (lf 1008911876090257472) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 135802102669463) (lf 1008905279020630068) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 7305658325498614562824) (lf 1810525) (lf 1810525)) (lf 3358987)) (node (node (lf 14966579351) (lf 1144001175226662928) (lf 14966579351) (lf 14966579351)) (node (lf 8523358271) (lf 9298122895628379537484) (lf 8523358271) (lf 8523358271)) (node (lf 7047258181) (lf 9076590800270807924758) (lf 7047258181) (lf 7047258181)) (lf 3178821)) (node (node (lf 11745468587) (lf 8264952079822667284510) (lf 11745468587) (lf 11745468587)) (node (lf 14564237449) (lf 1130517865209397262) (lf 14564237449) (lf 14564237449)) (lf 139104127590573) (lf 3449251))) (node (node (node (lf 13356032135) (lf 963865988708352046) (lf 13356032135) (lf 13356032135)) (node (lf 7717969971) (lf 7527091332868290822190) (lf 7717969971) (lf 7717969971)) (node (lf 65426915254295) (lf 1130517868833275972) (lf 65426915254295) (lf 65426915254295)) (lf 16510779576)) (node (node (lf 3691175955) (lf 1135019264605519939) (lf 3691175955) (lf 3691175955)) (node (lf 12416639157) (lf 1080969475899523126) (lf 12416639157) (lf 12416639157)) (node (lf 6510338079) (lf 6789149493632830849036) (lf 6510338079) (lf 6510338079)) (lf 3473695)) (node (node (lf 29140078338053) (lf 1008905279020367888) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114325151) (lf 1080987070233313366) (lf 17114325151) (lf 17114325151)) (node (lf 7986815079) (lf 8707655926492527198244) (lf 7986815079) (lf 7986815079)) (lf 3244369)) (node (node (lf 90673421238059478307651596) (lf 9371810767442782191646) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162629) (lf 1130517865612050452) (lf 59928820162629) (lf 59928820162629)) (lf 16175194343) (lf 86865915133968)))) (node (node (node (node (lf 1335435) (lf 139646432993296) (lf 1335435) (lf 1335435)) (node (lf 61026184060967) (lf 7084333445201925619756) (lf 61026184060967) (lf 61026184060967)) (node (lf 13624729743) (lf 1130538756467507222) (lf 13624729743) (lf 13624729743)) (lf 132507124760752)) (node (node (lf 11610988683) (lf 131953476263988) (lf 11610988683) (lf 11610988683)) (node (lf 93091568025196665124454420) (lf 8265105211006091182126) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348821) (lf 138002668781648) (lf 53332287348821) (lf 53332287348821)) (lf 9335178535360133824700)) (node (node (lf 5972877321) (lf 1135024766928781398) (lf 5972877321) (lf 5972877321)) (node (lf 1564851) (lf 918839882737614912) (lf 1564851) (lf 1564851)) (node (lf 843877) (lf 8707691943194918322190) (lf 843877) (lf 843877)) (lf 3457327)) (node (node (lf 12282355879) (lf 117653516222480) (lf 12282355879) (lf 12282355879)) (node (lf 1613893) (lf 1130512367248523272) (lf 1613893) (lf 1613893)) (node (lf 24160051300) (lf 9076861042636729712710) (lf 24160051300) (lf 24160051300)) (lf 3440993))) (node (node (node (lf 10000343173) (lf 1008893184392323102) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959783715651750) (lf 7896071249239915102252) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948557) (lf 1130504673351368752) (lf 16174948557) (lf 16174948557)) (lf 16980549875)) (node (node (lf 9346855575561) (lf 1144014371850010678) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772698647) (lf 7527136372163099492404) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608356753915930) (lf 1130537662861443182) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293443)) (node (node (lf 1810581) (lf 138554572824700) (lf 1810581) (lf 1810581)) (node (lf 1581245) (lf 9298167925027583557696) (lf 1581245) (lf 1581245)) (node (lf 1990887) (lf 9002893894868871446548) (lf 1990887) (lf 1990887)) (lf 3391803)) (node (node (lf 12416589989) (lf 8264916051025648255006) (lf 12416589989) (lf 12416589989)) (node (lf 1630343) (lf 891789696731144204) (lf 1630343) (lf 1630343)) (lf 139104396091627) (lf 3195245))) (node (node (node (lf 2617434119) (lf 1008900880973979692) (lf 2617434119) (lf 2617434119)) (node (lf 12953460911) (lf 9298167914032467279916) (lf 12953460911) (lf 12953460911)) (node (lf 48933972254741) (lf 101162049536027) (lf 48933972254741) (lf 48933972254741)) (lf 16577781975)) (node (node (lf 10134659219) (lf 131954483134528) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1080981570393391156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820749) (lf 891787499989942280) (lf 6241820749) (lf 6241820749)) (lf 3457297)) (node (node (lf 1581215) (lf 131952938418192) (lf 1581215) (lf 1581215)) (node (lf 4228243487) (lf 9371954907919625748556) (lf 4228243487) (lf 4228243487)) (node (lf 7852564549) (lf 8781478923887937257494) (lf 7852564549) (lf 7852564549)) (lf 3342661)) (node (node (lf 15772016811) (lf 7527091324072197799966) (lf 15772016811) (lf 15772016811)) (node (lf 118760544960648) (lf 1130534357884059662) (lf 118760544960648) (lf 118760544960648)) (lf 8855504637150434525356) (lf 3391869))) (node (node (node (lf 1122437) (lf 1008913530592428078) (lf 1122437) (lf 1122437)) (node (lf 12282388627) (lf 9297978763947629002798) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 138001863475268) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056315)) (node (node (lf 5838659591) (lf 1144026468625399884) (lf 5838659591) (lf 5838659591)) (node (lf 12953526453) (lf 8265060179407863906358) (lf 12953526453) (lf 12953526453)) (node (lf 15101321431) (lf 7231952416195958210572) (lf 15101321431) (lf 15101321431)) (lf 3227941)) (node (node (lf 10773348927598900822020) (lf 864791188308672528) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592305) (lf 1144046261109768278) (lf 4362592305) (lf 4362592305)) (node (lf 7449927719) (lf 6789194543922755797030) (lf 7449927719) (lf 7449927719)) (lf 3424597)) (node (node (lf 130303739125925) (lf 9298077834343338311710) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 1130534358286712852) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16175194287) (lf 107214597963792))))))
set_option maxRecDepth 524288 in
private def p27698 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c34c44598d0e1a5a142c17305090e761ce84588d3f1a1c34f47bf8a161efa334c3710cd11ab634486ac80ef01dc6ef4e9b864a0c8417043b38f72167210bc57907223a141d9419d8af605a4744819c8423084418d82169c131ad457647bb80721eea3ecc14702c91d862bc8e9b1c1239ba382c1690af20e4473787b10fb21c143b08eb5033936fe1b68dbe9dc30a1c0794edf82a602f21dbc57907220edc2ce470d8e8e1c3276ec37302c93a6e0b483910e0a1d840ce8e9b07713b6e1f484109c8705a410f8e429c37141c70d4ed9807238bc6e987ba9daf192c33b4ed5899e126a769c50d07d2109a3bec7e10ef91eee1c785570f753b1e1c88ec69da30a4426a80e708b10e9e1c783a69d9f05a40ce4eab82d215ec7554e8f82d23a8c1128e8e9d9b02fc03d41b180e605bc16e81b09d9715e47264ec98166009a763c475077139f60b48e7c9d8b15ec7484ec38aae15d42cc4ec1819601ea749ce930ef93afe2aa8e6e9d7b15e474043b78f621f643b083b69d7708041954eb99ba639ba369c6d30da9399673286d48f7f183470d47238e1a14c43a387ae8843108426a463d8fb61efa217c3e909a910ae21584cb085d16f62af84630c7915760f6855d07f616f212ac72304a93ade0a981108e7b1fac39e83149d2305a47484eb582020ee2759c5010a393ac615f8e949d5f198c1724e8b80c63a2a746c0631d1a394a756c663092d1c8e39187049d570afc0ce4e8b9d163a1c7294ea987d210b2729c1691ca516f62d085bc9d4f0e4416384791d2a3a1e74387669d4b054c0894e8d9d1a1c32751c57d1c993a8602b8e4c8f57194c2a7475d80ae3a2a34ac7db0f5614c20fec5db0bbe1a540fe46c18d821d723e8c7d90fa13a7e0b480551ca7160c7294e9d871e00c41d34e9b88e20ae408a4e998b0a38fa722c1df06551d6672287589d2f00c473d4e9582d216140ce4e938fc21e7428b4e91843a066a747c7671d0e066a746c7470ed2393a745c3910b0211cc1dc4e898da61c32743c7990e1512162a9859a8907121424184d49d0b39fc2cd4e838b363a067268e7f9c621ec273ec21f033539ee1c7855f08ba0e9a24cc6d50e8e1da472643b587220ed224bc497099212623ddc45f074d0ade16382b68da71d1c3dd859688f3160423c83b885cf1e6436942e585ca0c7c1734e79807a397a01bc167006d0ade0b482b69cef05a4160819d1c82167215bc57b00be067215ac2b706320ad273ac5050776124270bc50b0bf61a9a6f0c3751bc1045e198832d065e28ba089c117002e044a2f2c65d1c2d17861f484288a6b179429a85e09ce707dc738c7e50e2b1f2438a4e6f8af2166a736c1d3045539ae2b781909cd30db416f4e6781be0442732c7470f75398e06f80f29cc3021c05e4e5f810e02a272ec0df010e009a72dc16f0363163c0d84e59859a1fbc39bc7d70e6d395e1cb856f075d1f2e3ed87ca9cab05c40ec80269c7f015c71f4e5385820672728c0190a9d393e2c28e4d87220eda725c39100c60ee23e6c7c70f9939260b7858b0a9d391e3d486ce9c8b1f6c36847258fa61c92721c599033639063d487b08ef31e643bc47238fb21c8a3bace310ee938fe1c883b71c7b01ec3b087d90d9d38ee3f1877f8fae1dfa71cc0bd085138de2a7868b1c6b18ac26a43a5871e0e92719c391076538c63ec876082fb059c0be42918d160a42313c38f0aae0e920fec1fd06550a4631384d4806f0a442ac803702fd38be2ab859a8d5b143c1bb86ac9c5b10d406a46698d12141c33486aa9c5704d41ad80fb029938a622486209c4f1a241b586ac9c4b11fc711c6c50de9388659e8b850d662e0a34ec4eb0d39387e1f7868d0a16180435683210b591af6343869b0d3a18942b2854e8d77002435e86ba9c3b1a2432986ab099218ba375c7d70dd5386e1ba86ae9c3315640be4e1786e21aa270ac5750b39384e27481649c230a041954e0f84f20b82705c1531c1602f2706c04b01e5382e00e81109c131f643d84e0781be0452357c6890d5d1f3e1cb87ce9c0b0e5c0b6804d004d380e2a085330f9f10ec1d747c58fb21f12360c6c10f9d38065ef84d49bff1bf43d94dfd8f321d726fdc153021e007405e46fd8fb61bf26fcc0e1065537de06f8df5809237ce15680f29bcb1ac453146f19bca1bc26f8c6890d5937be34481b10b16163c3574ded82de06c26f5c0df021d37a60eb82590485379e05d82429bcb1fac3cd4de38176075c1214de18d12142c30686ac9bbf05bc2c881b08f8316bc0f947318fa61f02365c6cb0e6137761a38ddb8d0e1a723c5c7db0eb11e1e3f587868e231f8438846c58d8a1e2a3c6c78d0f4a1ce26ecc25f07191c0e3ae87990e05375e182867a8d531a243544005800a00042ab83a51bab166c6e9c7590fb61eca6e8c5a50bb9373e0eb823e9b9b0c1c1664dcb864a091a6e4c17102e60caa6dcc1d704251b36366873305991b861a88db88d8f1b1c36f80d48d931b243704dc783020d0c1064dc585361d2c394c7e10e51370e1cd839d09a93706228847e9b7f09e46dec1d706860caa6ddc343042b060410a4db984e20b323d4c7d90e091d4e36587528d731ae43d485308e3f1f2438f47198fd61c626dbc0df004d1f7e3f087de9b6b1d246d9c7eb0de136c63f986f98f4a1be23f4c7eb0fd136be1a1820e9b5b04d427b83550299) (q (ReplayFast.packedGroup 6 0x10860188e3e883f107c2104e418afe39f20bfc29302fd37fe0918d9482ff15840bf457d8afa00ac0668e3e9b6f09e417147d39b2a00cc67187038246158e09d8d4888eb054c6b9445f8afe0154063822500f6391c0cd423b824a36920f4cda3037b1064692417d823635ca019c0331b4d00ee02f82bf1d9d00ce019803b07a6367a01dc03300760f5c6cd403b8076360403fc0630af63bca01dc0331b4e0f4c1ec83d71b3e368c6cd85791d72341c77a805d1a4a00ec0db8d7c80b31dfc3a0403d8982125201bc7b90b3900ce6d2803300b2367c0be8da71afa15e42ac803d037a36542cd87b30f621bf471880371a92037c770817f0002393201ecdff1b2600a4021803f007a01fc6cd41bd837a3ad46c0417d80b2367c6d38eb5036e360202ccda51bfe364c02c80290086010401f803d1b3635f403fcd491a0e117c0f4817c80b300cc6d280591a4a0e64033807f1b020f341e88d9b1b4e368c2ab857b0b321f5c3d98d070f16021c01d87bb1afa35240b68db680ff05bc1cc8067079a0f446cd8da71b4616743d9878b0f7637bc6a48e5d1a0d01660198da501560f346cd8da70aae01fc6c0859d0f661e2c37e87bb1a92037c0db8f188067369c02c8d9f006608ec03f8d80847735cc78d8da480b335cc0198d2500b2369423a823b1b02369c0db85791afa0ee42ac8eee847711d402c8dff1b2608742c287d3077100ce0198d071ae636942b18d7d0e0636040de8da70ab208ec6cf806108ea15e477783b8847705bc0438065007a0e641e68d9b007615d46d48f1304763c2a381c5631afa1c0c6cf83cd1b36369c2bd803a8e07158c6be85851dee1ec47208da68ac7070c790417d8ac605f438183a6806736946b98dff1b263c6c6c081211b2a070c6be8da7006607a42ac857b0eaa1bf478ec7b30b313c6e0de8f209bff37fc78e407f879a01fa6ffcf1f1a9207140e08da71b2a35f42bd80371bfe3c6a791c1e304061d546be4f1f9e3e367c79183d31b493c9615f819c9e3f3c8c6d283d71b36369c78f8d2500ba3bd2791cf1f1a4a3c8c6b9806701be3c946cf805d037607046d38d811afa15643b04f25893a3c7c0dd8d81079a01fc6d34f23838a3c860908d949e3f3c8478f8d9a9e43369c79081bb1b020f346cf8ef91e353c862bd8f1c9e3f06ec6d38d811e3e15ec6838f1b0f661ec43c58ef71bde367c1e88da29e3f06ec0e08d811afa15ec78f803b1b353c7e2ac857b0b321ec477b83cd1b3d00ee01d85590b321ecc3c586fd074a05f41f981e31cf13c760dd8d809e3707046be8e418ab2166a03fc07f1b3636946928e411b26016c2ab857b038a36547758ed90b360afc6a487b31ae61bf406f81c11e3335f401d8ee102fd39062bd8e409e2f0f2c7178d9a8e6b1cd41664f158b0a018c10f87e09e1f05bc1cc85911e1a3c3c6f64eb98aae3ae46f74f1384763c462c58dec9e1f009c08280bc9e1b067c05d81129e17009c05e827f06de0b8a763c0611d8d3c2631f854e84030804783c5a901113c161b2838c8a4314842f64f0382760ad2780c1df0a9d132626484cf08591dd63ba8e4c8bdb08842f64eff8a1a0572044c08903c13bf61fb86269df70fa42064eab80be3aaa720ce411c853be63d88ef79c621aaa77ac5791de7393471887b11c5d3bc615c819c9ddf38c43d88e6e9ddb1e2c3d9859c9dd7155c0ce47758eea10da6f7c0351bdd3ba62af83a69d0f3b3c74383b89dcf04041dc4ee58aaa166275aceb50d553b8e286836f02b93b462ff842a9d8b1ec42cb4eb59cfe1672758c2bf1c153a9e13d80e88b3f0fa4207459d8b3e147c2ce4ea38ace3b6a74ac50f02b93a3e281851c9cef0fb40474e419c8238ba72bce2f0aae00e43d9878b074d390e02d8ec49c3315ec0cd4e0b8d5637ee7438e4e9bdf0fe431347eb8cfa189433d47d580ba1f523f0c7d30d551f6e26484cf08511f5e1fc80350aae375431347d58d56161410e87d38ed21c340cd47c98982131421441fd8aca07f23e3cdc31da11ef62bd8e768f5f15ec72147ad8afa3a3a3d2c04d1cad1e8e0368dfa8f3301b4705479782de37ba3cac0551d211e4e0318ea688f30e4423c479180c63ac23aac1671c31052609a8148829f04d40a746938d021a4a0bdc16702f505fe0b3817e87470e3c1d146e185d61b820a8c13502a1053609a814c829704d40a5419782d2065a1dcc3910771066e0b4819a833305a40cc46a58d061a9239dc7550e751bee3aa86fa8ddf1d5437746bf8f4a1afa3c1c7a50f451dce3d287828e8f1e943b946ed8f4a1bb2361c7470d851b563a386d480131e6400447678f321d9a3b8c7c90ee11b7e3e486de8e571f5c39546e58fc21b9236cc7e10db11b5e3f086d68edb1f843b6473f8fd61cfa06ec7eb01b902163f580848e671fac39943398f8e0ce23bbc7c70fa91d163e987768db71f6c36d45a38f7a168a298c7af0a611d0e3d68530897f1e5c25f47418f2a12fa39fc791097d1b963c984be86731d1419c43158e860c52371c74106291b6639f831481bb1b8c06e46d78dca0372042c6d701091afe36c808480131afc00446c38d860022735c05d1d45393e0318e949c2f05b47354ddf8d12385a355c0631c9d1a76343869c8c5f1a2c31741e182e20782353c6890d4d1a6e34486aa832305b40c843af872e0eba2d6c68d0b591a66343869a8d2f) (ReplayFast.packedGroup 6 0x38ee27086390d2638ec7794f0b869a1a62779c451094211a26bec4ef1af93bbe197824b1d713ba62a286489dc315b40c842458cb6141c34d4241848a0c841204ecd8cb6377a3dfc65b0f7d3ae60e981f69d0f173c2064e5d833e0b9271fc5fd06ea37c2716c4e71bb537fe1e385e09be70d046ed415189fa0d8c32781509b630fc40474dab812207c20a8c1030d4a36c40a84da98e7a1c3c0f94da79b3e08aa6d2c50b1c4d368e32e869a9b3f1be43904d9b8326071a6cac56d0ad21a7a3b9c27105da1cbe14d87270e5e1cf43b984bb08d1364e2db8d8189c61a4a6bec34d1bb5353e38887291a9d35ce186829a9a9f07dc189829a9a93191434c44b3896611a2692c1ab1cd1341e2e685c30a9d33461a58cd099c709e415943f587ea119266bc1a505bd1e363c682cc99a71cdc37a4cd189ce1d5265ec18105611f4e1e2854e8ecf01bc01347558ba2376a382c77f08c91c0e138873c8933067c11e441f813202b4126814f1c5a03e636f86f68107020c07c806300c2334207cc08319ae017c669408380a6015402b8d4e8067037c7024029810603e40198ce30052015c3aa4029810603e401487548373038414240299b4e15e40198ce3037200a40188d9b005a35240158d071c9a369c2bc87670f72107c6be856f1b4e3b9438141b99b4e15e420f8d7d093206e21fcc06f1e2506e60198ce300f60fe46c980d10372368a1fcc0830066338c0df81b31b2a360408e81231ae6352403683f8883f369c2ac87d31b3e107c041806d1ae601bc6c0803319c6015c382441f8066338c6d387d31b3e15e4017808301f2107471f8da3019a03446838d93010e08d405e813b083e35223e9c083084603e23bac22b0e3e1b8a3aac4231b3d1b4e0a981188c53118c77443f981be16140198ce300aa020c0a98eb71bd611c415c8e86847708643d141b981f21074041c03319c6349402886d31b3600c43aa807b0d9e38c436886db047606e46c0813b1a0e020c04e83f91b4603e420b86288eab34940198ce3017e1d523b1c73d0e1e07da369c6d30eab341c09d823a8e0736ac1568191014e0eba369c1b91b0200cc6718da70af634940be86cf0f52014476782e70f721c0c3698d948e0706e46c0857b0476012c15f8d730b36037c2ac85551afa37cc6d546d3837236040198ce31a4a369c2bd817d0d9e1ea43ca87031b2508ee0198ce31a9237fc0198ce31a9208ec6d386d31b2600cc671802d03723604692805101f21d5405f80c71a0e368c1c58615079e367c35587630ed21bf43868f231c32086413647559b4e1b4c6c981b91b0215ec0198ce3005a3494028807b0e070b9c3dc85990ab206fc6be46d3837236040198ce3005a349402880c51c861c2c173807a8c531aac6cf41b98372369a2d5c32b084318a414241e98a161a6a0dcc03319c6349402881b91b2603140f48d9b0062158a0f4c1e91b3e00cc6718d250372364c06280510841158e01b807a88430f2c2d541e98066338c0dc8d931a4a03142b18da5084207a46cd44218af200cc67181b91b26349406284208ac700cc67185791a4a01440dc8d93018a12642b145ab9b4a00dc2b141e98066338c02881e91afa15e43d283f307aa1dd46d145638066338c03d802f02523b846be41e98af200bc2ac81e88a43078419544758b5607820dccda71a4a00dc0198ce302fa341c0dc87031b290ece1b8869a806f0b9c01b42d581c60e720dece311d9505f601580511d9903e61d980f91ae605f46838da91b4e15d40198ce3037a013c02a805100ae36046928d9f0832368c3eb8d9b079636940a9803319c604940948d491b2a0b546f541bd8066338c0be8d070056369c6d4807b019a02fc6d18d25037a1ec470a40f98066338c0be8d070056014c07c8d7d076601ec08e80cb0a410ece6d48da70aea0b9c1d941bd9c6236a46d38575083239346cf40f99b4e36a42ac85750066338c0be8d0700a611d46d181bd1b3e16641c8816700a600ac3d987b10f721bf471882e70eaa0ee403d80f901261aea23ac02b0aea03340f441bd8066338c0be8d07037a369c2ac803319c6014c0be8d07005636a42ba81e98da601ea0dec0bf037905f66d3817d1afa15646d4857508ea1b4c0f444758066338c027805300aa01446b98d811a4a1f4c6cf81531cc20eec78641e98ac61f4c6cf803319c601ec23a8d93018a03440f444759b4e05f46be85590fa6367c6d485750066338c23a8da3018e166469287b100e21ea409d8d490246107c6ca8e610372397223ac7d31b3e00cc671813b1a9204941e78da482fb158c0198ce3027635240be8d2500a211d403d8123018a14866ca81bf1b2511d60be8d251b52369c2ba86cf05ce3ae43e287b91b2614842cc441f8066338c08d847482fb01143e98d9f073205b40388087004e04ec6a485630066338c65e8eef1b26080c72f84ed083e039c0be4eef9b52369c20c8da300e215d40198ce301a20eec0928da51e2e1ee4173807b00a601546b98f0f1b013b860da8d949d7300cc67180511b4e36a436787a90366360473ec2251c31158e019856319c5397610c8e191b011f4e0198ce30fa6158e01685628fa700cc6718e5d1b361f4c6d183d5027636940928d488fa700cc67180571b52369c2ba8e471c7e15640688d7d1b2606fc3e94e5d9b4e155c0198ce300ae36a4723c5751d05))) (q (q (ReplayFast.packedGroup 6 0x3dae1a2813f04ce06047b582ae9b7f0d4c1a88aab1b7e2c5a7d6c10309f605327d5c1a3038d3e4e0488eda9ce7077424c4c638bce08a21bec54f1b0a06b4170430f970e2d0449c89351c4239cc1818c63061e0df41a9835115562c5c7c986771f53195c7d14f93927224d43208fa286fb2dbc2548b7b08a216bc49c893506fa29841288f930cee3e7c1778b1704f2195c7c38b5f01323e8c5558eef0e1e36cc7bb8a1706de0d1415885691b0a3e9634685a906553e8e130819f039a071c1ec85691f1a187a7cfc64b04a20cc41c187490e961d3439987110dd60d147cf8b17020204bc7d482cc9f3f16bc49c893504f23e1c1588b5f02ea02640fa4f9389c20cc43188f8b0fc61f943f3877f0e2a1d4c234838301d60bbc1a28b17028a09e404882af02ea07d21bec331127224d42e185cd06fa19dc325837f1556093c6c28b1705de3dfe1c187490e661f726c2c6570cc2153a3eec101059a09bc65e437f927224d412e8cbd063e3dfa1bec34308a213842d783310c623e2c3ee87e30e661dfc23480eb028a082c10382af04de09e458b82ef0202366c164430f8b5e0cc449c89350cfa19ec7c587e50e2a3e4c187835306fe0df41a88aab1b0a2c5c12e8f8714c22d7c7cdc09903ed3e4e19885af0cfa3e2c3f387530fca1c5436f87e30efe2dbc27086410c8e18c433d8939126a3e4c5308f8508863e6c5558eef01322d7c7c382ef162d3e6e49c89351f1a098430f4f93927224d41a185c30a9e163432f8b7b08a23e6c2348465155603ac1cf824f028a0f6c1ef80911f2310cc03c80d898c72d0463183531f222aaa631c3031f4619f42548b7b16de2d047d2864b06623e7c53082511f26195c58b810105de0e0c631874906261b327c9cb4106063e8c33e84a91f4a3e4c299866b04f206241a282b09f2317fc7c84f938cfa12a45bd8f9f14c209445b78fa5127224d47ce8aab03a6318c1778b170cc23e4a631c4e10d020cc41c1874b0e220d147d5869118c607cc36c817504de0ac27d5c77d18d63bcc36c8fa981d609bc1594fa784561c643a44fa58cee3e8e3238641127224d422186191f4317c42fb854e9f3f099c0c0862107b2073a7cec939126a3e347c84f8b8c621a4c2708b6e9ce72d041988939126a12747c5830f06a60dfc1a88aab162e0bdc33e867b0c62191c320866116de3e342a784e11f22170c2e085af14c22d7c34980991ce53e6e49a89391f1a09747ccc4430c3d3e5e0c081ce9f1712747c583030cf93e561a1825d031e075c1074f8b893a2d041988939126a18c4323864116de12842708b7b1f161d2c3ef86930b5e0c0c33d865f1f27153c2f88f91888618627c7c3bb092d3e362f985f90a9d3e2e49c8935060619ec32f86630a9e2c5c17783831f0a09241278a611556170c2f9861a883f0d7c20f4f798a023de27c4c57b09093a8e1f48ea29efb09747be4f7389e63dca75bc5551e61257e127895e9c770cd471d414b89f6052a65ec34319793a460368eb69cfb015473e468580b63a4206ec13701b9168e34285a28daf04dc36b46bf82721afa042c13901093dbe12c8f88887b140421e4f69868e3dba314c50b1ed100e601c86289b270cdc6c9447980c211e27c1c50d1f053cce2b48f329ea315ac7a84e2d868238b2785c4ef1e15385e0268e169f130dd430481a31b9d39a60cf8e689f0f195c3308f2c8767140c1d9443d87d210f4216444b89ca112c28e4f85865e09441c14f8386e602ec0ae4ea39d46103a7c0c1d706920834051809f004e06840e34f7f9efa153c345827d1b791d9e13d87669efb068c2fc8dce9b5b03ec6d64f7b8bfa1ab2771c10d1dc53896712814c81af053c07c80d69ef3111421684c50a393dde27d80fd02993dd66d987490dea1cdc177824f1b9b37341c14f73893e370224cc36d09313dc628783770d353dbe32286969edb17ec3564f6b864a0c640c0820e8ecf08fc12180870ecd3da630386590d4d3d9e2fd84450c313d9607d81489ec7111428e4f618cb61a9a2ecc5d90d393d7e300854e9ebb14440b24f5b887e3b6a7acc3750bfa1aa23d5c6590f553d5e1bb850f0d5a1a6c2fa87aa9eab0abc0778e549d2b0ddc74a4f5386a2092c0e98383062a0aee15d82269e6701141058190874f159479942d18af2155c73780310f661ec43c58e31074e128479a42cf85a20c341674e1980aa38626eac5571baa3a5a7a8c04b075d3d3e0338e069d0310ec2f0411980da04623f0c0630fc11eb603187ac9ca3006c72847e18b0a1f82360ce811dc916f636085bc9e9b03dc35d4f4b80aa01ea7a4c4fd029d3d1e3a583829e8b1c543a74f4386020e3212ac21f04aa39027a0c79b0a2d3cfe182838c9e7b0e642134e3b81da38ea79dc423047d3ce631f86989e6f25b44c9895f8496257a78fc0491e3d38f602b8e3d0eb91ebe03187ae9e6b015c1dc4f338b4a3922798c5770b353cbe29e85e29bfb0fec1d24759874a1d6403d47c38f8637f41d2414b81fa052a796c5c10b96153a795c34d09de3c2c6ed863f1e313ca632f83c10bf2068c2c94ed188860eec05d8ed09e4f1cdc3a64f2382e205bc11e4f21820e042c0134f1f855a3b8278dc1dd04853c662e485bf0a9d3c5e27984f516753c4e1e083da9e1f02940a241fb899e132c24a41f583f60c240fa4f0d815610c276ac5051daa10c2754c43f1d51) (ReplayFast.packedGroup 6 0x3dc432e81b080cb09940b2817b04ca099c71088d511b206040e583430d9a06047b8865b00ca3c4474a4065830201946c48dbb203603bc07880b09f2b179c6f84d8981463622788cff71bcf019c08a4d8f817608f26c6c00f0229362e0d6823e9b130d0c09d809f1fa20aba6c3c2af0276371a6bac1cf038e01a472d41a580d23c420bdc37b02f606945c14cd7a002153c6c281a705c11f760848cd68e631ccc37346cd8cba3dc20d2c17b200e05ec1a181810d9a09e417a82af01e203bc710868906e21974496832b034a0b82366c17b1fb23f0c0bd8f7506620d0c1c187490e663884344830302ca0ddc7b886291c3a192c32d86cd16ee191c3ee46ff84ba075c2ac46fd8b9a3e520bdc17b04ba075c2ddc1650ab30dcc6f34525814608320bdc34303c60a1c817892f12662aa4127818104ce0c0c7fc81cf00d205ec1779031162905ee6ba8d870ab205ec37f87010dfa1cc43e687b30b2e149429385730aee15d42dd863b1bda363c6c58d891b1a195c1d3503989423702165c7190e6608a435182caa06f198c08682e2a06b03ec166503380f20722817c6b3205d40c613c81a7197a0abc32080f101de341c72a820ea05f0a1c1bf502d814600fc6e38325055d40ae0328efea05313f471541d583aa17a411447db8fb6124a0d8c50f06ee06c2813caa9142a3d9458a4ff784f6037c15741e59b1235d40f28ff6a04b26fc7de8a209bcf17fc6f34f93887e3e4a7f7cfef03e1408e21980d6a043192c2f386a4a03f1914785501d812202640a284ed16b9406e3238189056936ee3568f710f56076c2d28dba9eaf1ab42f78f569fef30f461d8ff7055d40667c28f459e8a3bba80bc5d11af940566e186bca027061c1574fa9830e0ad21fcc175056106c60d883f91f5140462858ea8a01f173c34e4767863e0c943b3500d8bfe402e21f861ea01314342ff80bb1d51401e6f08e20a00b05cc7e85003863e0aba800c68d03b60caa7ffc343031e191c1584fcd826a36cc38c8fcd0e793ef627e8fbc9ffb02c47544ffb8cba07a2363c3450d021c4436c8dbf04de1b1c5ad4feb86ee143c3568f711c3a0fe42c38feb0312071a1f6c3ed154d199e05386669b57142c6f846c7855e13b40ba8dab028902de36386f6816302dc0584db59b6a0e0a7fcc2670302071a7fbc26f0e793fd61af814e9d9302e47644dbd84f636f27f9c2271fe30c4c1694fe3816a3f8a787c0f11e1d3fbe0ba82ae9f3f02b41af8f9e86ff0dfc0b24fed9cc2002c72f437f861e3db41bf4fe98a1617ec6f84fdd81de03c40134fdb86e209e470e85e50cba3f3c33485ef0bea3dc417082e31ca2392401281109b6b36d40a4479788c6395a0d2c1a51ca90fb60568a1286ff3fa4187837f07d902c60588026836306c43cb806f1d291f765898fd90fb93e3e2548f8e9eeb093c55343ed8bca3f0c3568331154e284c589824f015a0fb4325865b16ee13ec0818f75029d0fb62f286ad14261a9c278814f1b661d247ec838286ff3fa41f6837f1fb60c3a1fcc3f90f2e01cc0ae4fdb9fda191c7e7867d0cb6197424e8fdb04da3eac7ee8fd901d6363415a86910ad236227edc18f056a03ac7e18331154e2ddc5898fd90202093c7ed83829fdb05941bb8f711c3a3fb2366cfc306623f5c5bb8b13154e3f6408081db049e0e0c195874904de1b327f6c5871fd718047eb4fe99bc20c3a7f3c32506363c027f2c32506360ac27f1c0af004d3f8658580fd13c53f7e13e862e8b7b16f401c4fdd94ba2ddc5898fd902020d447c28fdb825e1bb43a84fd985de2c4a7ebc929125a153a70ec27d0c8238727eac41307aa104270dc65b1c353f4e1f785ac9fa309ec0134fcf8c8e19da7e6c227058605227e5c4e10fbe1a4a7e4cdb3029d199e276814487d70cac1f584d48ccb199c33243ed86060dfa1f5c3eb07da0782780cdc91e020caa7e3c24f04a228827e1c3531f853f16080847e9f870d4453d4fc184fa0caa7dfc39707320f6a7dec0ad029d3cf61cd8f3c9f77370c72a4fb99b6a0e0a7dbc047075d3ed600e81148c5718ac2a74fb3815603d477f4fb1811607827d5c25114b93ea628783770d5d3e8e304854e86ff0dfc18746658cca153a7cdcf6d02c90dfe5738ac5066237845728ac514da093c1bf4dbf8b6e3e6a1bfcac506fe3e8c1c18ddf0e92196c6d98dbf15b93e8e56282ef156e19747b881649f3f13ec0a74f9d88763b6a7c5c349014e084a7b2c0ad1ec93dae3a483829b7f3ddc7b689d68fcf17f412e861a86ff0d4c1aa8a6d1ef6275a187cae9061e131c5c38b41066224e449a8e2106063dac2d7837f14c209443f3867d0cee12742548b7b1b7e3e7c1778b1704f23e1c32b8fa316be2aac04c834503a607dc158870f0ad236cc6c28f770b52285c7bfc36f065536fe33e8677127224d41a9835115563ea458b47e7970e131c1bf8a610b5e0cc43238f8b08861f9438a84ed16be178c04c85a51dde187c1308aaa86ff0cc449c89350b8617346df87e70cfa19dc254864b1b0a2dec58b837f05de2aac1278f7e8fcf16bc1988939126a19047c58d070fce1d4c7ce838305de2c5c1338181034e071a7cec249049e2aac0c08faa9ed72e1c1878e2116820c0c276834516be3dac53085b701323e747d782ef162e09e409f82b29f5f050c6804f9d8662191c3208f8b1f3a1f9455587151ddd)) (q (ReplayFast.packedGroup 6 0x7cc0fa822b066e02642f3900b16b92a3e5548aab14f613f471586770de61be432587110fe61a947e585e720162a3a71ac3370db107e65a585af095a0b4c1a28249049a0e345548aab063e0d3c1b2833709fa0ac41598a7b0cfa19dc0ba80eb01f638ac24e864b0de61bd438886eb0e6e04b403c80cb039a07e40c98ff096970b4c1a2815f16962104422826b071a0c7c19182b10566062409f86770c3618846d3cfa10836105471a4b4b868a057c16984ad1b4e2d2c0e99059015a09ac1c68365212e1bdc38f822b0bce186a5a5c34505a62aac27e836304d60e341b28b4a9f9702642db81f49b4f0924126838d13962aac1a7836509fa2d2e53d86771c56186c32586f90bce1fcc35244ad9fd201941698a21068a057c4df835f015a298481286f70dea1c7c3758737095a09ac1c6831f06ca0acc51a80eb01f619f433b849d0c9604b47f9807903260732256c4ad00ca28841a2815f137e0d7c53090250df21fcc27e82d304920e3418f82b1031219dc32586a50bce402c84544ad80ca28840af89bf06be298481286f90fe613f4169826b0c36408433b42d39fd2369c2d78fcb0c620d140af82d3049a074c2568a151082211419b906713f613b45a587e30fca1dfc38a81f7012210fc1f48145140603ac2708ef3141641a48174b4b8c621a4c2708a02895b0d140af8fcb00ca369c2d782d303a6093482c8631015a12b4048809904d60e341b290970de61bdc3ef871f044e064c5a584ed028a3c7c0e34b4b96962d7427083370d2512b605681d3049a41642568b871f7a09ac37986f70e221b7c38f81f501a6089c0ba8193206512b619b81f70e1e1c546d987e5029e12b434942d39f960d140af90591b4e16bc032863114be26fc53080ad204a13f437986f70dea1f7c38f86eb05a6293c27086930612190480382270456064c2f3826b039a187c03c9022a00f02440af89bf10ba21842b2824901960e341b28a3501f6422c2768f2d028a03ac78f812d038e127480343a7838e073c0348dec85a73f2c0af905900ca298481286f70dbe26fc05688611b4e0b4c06980d504d601e421981cd0c3e19041d342d39f960d140af905900ca298481286f50e6e1bdc38f86f30fbe26fc0568a5f1b4e15942d7863104920e341b28a3501f6293c270869306120c1c84584ed211a051478f81c7032608bc35182d2a11b2174430840920d2187a845c5e30b4a3e626d3cfe9212a02440af908b0132369c84989fa9b4f09ac7e5908b211a057c6d350979f7a3d9458b4da7815a074c82c86310c8e190484c861b212e179c6d3508b80ca09ac845508d9f960194124908ca12b09ac84a50979f7a24d449c908ea12b3f2c1a2815f20b618c403286470c82425484b8e292133074c30d909920ce24bc4998fa0a13323c447a8fa0a12f41644df8a61015a3ef437b86df01aa10cc310509580ca4236126908b90c221748454fcb955242342d7806514420cdc1a2815f04d6272c318905b071a2aac1b28a7b20522a5c7e586f2a12713b47ad508d9fd22aac135908ca12303e4069508fa0d241da846c065144218c41a2838d02be0d944e58a7b20521bcc3ef8d931c522a3a845d0690c3542260fb87630e2e12f4843c74708014216127824d1481420e1de8426a103064c170507f8312072a1fcc26f07f207c283ec49d0cf941ee13782790e7a0d6457a507990c221747af5077887e186283ac0b120d5413e227904ea0e71a246e4905ea0e309e458a506f9266417a836c1cb00f204b2835c50d1d5241a632386411f41419e19b8d931ce236fa832c50d1d51418e7d08ea8a0c30d641b08b169f2b0d7c6d98719029e08ac2788f94a0bf191c3208f5ea0bb093452e42bb8de61bdc36c871f0575416e1b5838ca0b30d7c1b08a169fd30dac7f4505788860f8282ac56b081941362fa86a880cb01948268f0aa0a703d409750518a1e370a827c77d08d141363228064a09716bc6be4f0d8eda1b7c20080d507c63c32824c401097312e4234504788a2389627d8e249f77055c08481051f7540563438f710d5a143c2c390149d770d9c1c64d878686099417f838d03020bfc1328343063e0c846c342a18d0e0d0c2778f0b1afa0aac1508ebb028941161d787a5008e0832821c36704b60e320c6c343031a14927aac3430bb21a1c2778f0b1afa171c10381fd054a0512332c50b1be21a6c30086649a37027c047406580ca346c1b5837702c9346e7aa8d1b04ce3882820c3bd08553d561818f5500c9346e032838500ca346c7aac321063e0d0c7aa4fdf88a619543208fde9fa7341c7e9854e9eab06046c34d1b870e01960328de11a363d540b2502b88a238927aacf5500ca075c2ac8d1b1c41401e2c7867a9eab01946f08d1b00ca09747104d8980e63e0a68dc30100ca096c6c4417b84f20b7a032c3031eaa05947aa80650302073c803817b11aa236481581810686346a81fc0b11dfd3d560328d8986860e3268dcd891b8e0c947aa4ccd999a33940668d1a99b7130426284309993333466480c319b540f61f48430a077019c08750319a321e8c6a8502f877640b62828426a057019c815500783020d0c8164065860601927fbc32b09a6023a7ecc39d09a936962f38da49ebf142c3148f5f1be13f4613d80e909a20caa7e1c153011d36ee1a1818d01e20aba032c26502ca019413282671c42) (ReplayFast.packedGroup 6 0x5ae181816a8f830d1407890128e27064c16f46c78326318a31bc6f50dd604ba25bc63101d63bca256c42d08560fbc3e943f986de40da187c8f111ea009a116cdc309da23d20eac9cb155640a453d416b83aa05ac0b286cd00ca05ac0ea822d04da3fac0b242b586e2368a116c16b1f36075680f816b050e0c3c0b58e210d8e312411681d500ca05ac41f84ad065e074c1b08683068a1434359892f126612dc1c1874b0e220fe40488099203a2d7407880ef027e10fc15a80b11d4609f483143f98e220d141fc81f1176e05d478144b7926624bc286834505de2c5413c867705620acc330865700920624077854f1f4202c422183ef08590ad62768345056236a40ba87c11eb5075662486c7045a05ac46a88d9167e019441f84ad03aa12dc2868b3f066e235446c81d30d0620fc1a28b23013236fc2db870f056a03c4077813b01622edc67c8d0120f6184c30b82b1085a06241f785e2856b074c19b883f1b7e1c5c3a3870f0b6e419c271809911aa236434182b50566062413e907b1f4212f45f68c670806118c2f58e5718bd075646a88d903aa2c8c25bc43f09da14341a2867d096e03c4077813b0162167c1e585e0896f143415a82b32036061c13e827b1f423ff20eac33703a61a0c6df870f0f0e075413c907b15ea12dc25d867d0952127433b8b350c963f120eac1d3066e36fc38986eb0e1e1e1c2db90670132143446a88d9068a0ac41598b2d009203ac077813b0c6e18cc05881d515ea0dbc771903f166a03d408484f90942114423e802707620fc4221842883ab05d433b867d0c9612740ea81c10366331c08e84a9166a13e46e04ce580ea0452663c12d057e331a0eac8d711a60d843418ce503aa031c2218cfa895b29043598a5e845b05ac710863100ca05ac41f86c7189208b40e98ce9095a13b449c8935068a3574674816b1892019441f86c7045a18c40e984ad127224d47384ce982d638840b58d5b126624bc62480650d8e08b41a28ce909da35740b58ce9126624bc0328e71814a04ec1a2906b211e41d40ac81531e0e3f42674c647167e24cc497836100ca20fc1a28b5d0132143483484431ce218642d785e31dde1a342d483ef0e2e1c4421686c90e9602ac0ac815301a63e141958123023a0a946744e7196ba02643238b3f126624bc03283450a1a41a422186190b5e3c1c2f18eef0d1a0fbc388842d0e9605647c2832b05de41c26d4c345012204ec7f74d5b80ca05ac41f86c7189208b4710863103a6419c6ad86b3068a236446a8b2309da35760a280f101de41d26adc0910d6618c40e9906711b223545968b2309c2348c2d7908e9a470cdc0fb8e710d2531265548c4915551f761b787dc989305ac3598a8496bf09e47bf43f98e220fe436c4b4b83a620fc37986f70e221b7c38f80d5045610cc2f386190b5e07dc7778337167d2a3e15e8fbc944318c476b483f9f8e421454246c782d60592256cb8720ce2d7a116ca4103eb297c3598a6082d7407c1a2815f0d8e0dac1c68249045a12b40e9816b142a02b41af850b1c4e179c11587210df23e7c813866916f105ae0fa815f142607d4363822d095a0cdc34081d3026a0d7c41f86f30db209bc11684ad03a60cdc1a286c706d60e3412481f502d62a3c7ca870f1b7e1a241598a21027e04ec2d78f9d16b52a3e0af83ec829736cc0a54a2185620cac0ba81d103e51f9627d84a1205508b603283450d8e0dac1c6824902d6057c51089bf1b4a08b41af80ad00ca21843448dc905620cac0c481d104561c8433286f91eca28d2116c065144226fc1af80ad04fa09e451a8f650dee1c7c116819300ca28844df835f146a3d9437a86eb01f641f483c8189203603ac83646c783ea2e0c0af81f51426057c0fa816b095a41640328a5d026a074c12683370d020d145c28fbd0de61c4436386d91b7e04ec09f826f16b60ac40ba87c11f3912b60fa8aa682d70d140b5868906d63724837834502be07d40b5836b095a1a246e487e5151e21141b5905e951f18c41a2836b071a09240e980ad1f2a1dec1af8135066e20fc37986f70d8e1c7c075822b16d6179c2708e271de6141c5bb483f86be3d947cf8b130cd22dda3f2c34506d621fc83944ad868a0dac3448dc900ca218482f42d387d241520b5c1f502be284c032815f03ea297455382d3170602b482c806514ba074c12681350c620d1419b816b04f212b437986f70efa1c7c113819305c21b1c0758b6b0cc613847798b76895b3ef45c2416b94ba0cdc34080ad20b2074c1268135212e2c4c37986f701f60aec36c871f04de05ac13b8227058a12b42b28fa50bb912b612681d320b208ac2f382270afe18c483387e50f4612b23f2cd5d0b6a16cc49586951e3a356a256cd0f1a46044c282848f207a2d6a169cb8302be41641b29097015a074c12681350d020cdc58980fb05760e1c81841f59fd207d215ec6f9062907d625682d3068a057c5a585af03ea272c50a8a17108620fc12681d320b21a0419b826b071a0c7c1b282b10566278c501817501d613840f9870f0e2a1c643f286930c6e18cc33e849d03aa01e40e68193088608a40fcc5e70c3d07560e981f30e261bac3878719026604b415f82bd045207546d485eb0d723b1462441f5969616bc25682d3068a07e4135838d063e0d3c1b282b102ea2a3c0e980ad212e1bcc37b87110e3e)))) (q (q (ReplayFast.packedGroup 6 0x3fec072853107d2120a298c111001601f477081ca8547057c59e428f85fa069c0e681c700820642049d00701263882145c7110db20a3c0f94093867e284c7878305012609941c68edd069e2e0c09a80650d022a9c5728b13015a425c19a828984e203ec17686f30dea1b6439b82c9043640c2049cb8305120a8c29a833f1e1e2a9c82c8a5d03a60cdc0328ae50d023b141828a13026a2d6c049809920ce3ebc1458762851313b404940978de61bdc36c871f04de4204113409394260cfc7878aa7015a416452e81d3066e019457286811d8a0c1409a8b85124e24ac7de86f30dee1c4436c871f04de09c413a82730456089c58985eb0bd2064c1b282df05c2198c3cc85bb1b1a0a240488097012607cc0a285b51cce14c402786c28b7709d4137833717a20cac35c8d1f03e616a414785bb1a411ae62da86b90f62165c68e500782be38826c4c2fd1b0a36227fec2910c910a8e1518a5c9e730d2c79c4ffb85fa0b827fbc18504211b8617586e08e27007c00c80bc86270c4c1378713044d3fce17583829fe30bb41664fef867a09947f5470386b21c0a7f5c36b1e7d39c60c18fe28be70bf47e8836d033e096471085f3038e06146c28feb1ce118b6316845505093fae14082e08473075c11c81a31f8e341a7e8c259033e0db46e74fcb88ae18ba72cc35d19d2193c0808e589f8f1a2c141832a99d313e46744fc587760f827e0c621083a186a7d6c2671f57174c71445d9869617627d4c16d02de071a7d2c1850c913e8e20e8efe9f3f395c4974f9d9eea2cf278ecf1d15c9366e189826f1b353e5619e82651db93e461768b149eff0d441ab8b169e9303f409741e783ce1cf2793c7ab0bab13ac2ea4f2385d62c4a6d4c1c71b52073278ec2f116793c6e1a08f0f86ce097c79f4f0986821a622eac5d50c861162781c4eb0d3a1a642e285d51e113b761b28ec985f20e32762d05d154d3aee27585cf1eb53a8e1a9836116813a6e1358f3e9cef418453d835d1555034e03c80d29ce70d8c27e825f06ce067c17c8e730df21fcc1c6831906360b84810823e9ce70be412f836309fa08d40a680ab01ea397624c83251cd137461b88ffa9b830bb41788af4846f0d447c2408b846e022a6d4c0411dc1366e170819304513636189828903e1356e12681d303e2356c0fb4d89833e3a6c72e8153093135fe0ba8d9a9ab716bc0ba86211f22073a692c6310ced1b863708f27070534661ad8fac99a71acc5744103820613ec1668cd3029933e61318eba99b340a45c247c18c063e8a3b3c7c11b1a02a2246c0bb1f0614346e186050ece177c2d3848c998f0eec21847db8a1a370c3ed4b5d865e07da032d01f00c91f6e13083730ab203e40d18fe68f83005400580a88ecf3e0c28683e9091b10c426a848d0f8d101e27e836302990a960559040846b0d8c7a441af88860ef41ee416b8bfe3aa2032c1af054a05ac11a80650d9a0984710437f975a1a445d442a5835e0592151c5b716b508d60d7834502ca01940b5826106060dcc71086891c3a09147b886ad0cb208cc11a82310c063a54195827b1bce045483f8e5083cb07740508e768213024408441af82d6097c032417b877614143ed40f9817603e20abcfab1679019618180648257040407d8a0a821303ac0a240f98bfe0902034c0d301f20522032c16b068a331c032827906da3334034892f126605941be810880d3331c032816b00d205940848de1025504260848279020a0db41a282b301e203bc09f813b02f639a40a9815709320ca46e1417b804e3f8c0ee8ff6825704242038279068a0db4666837c82130db40b78f2302a605ea034ccc700ca01a40b5410582123492034c27911b2235473487c102ca1f740a981051ce6009a032ccc702d606bc710860d00ca05ac0d7837f14be331c59f8b1506a23eac19782ef1f0a1d24034812b04fa24cc4978dc11ab504ae1a282a505461d9c0f24069998e0dfc59f8b1506a2019452f82ef1f0a1d34375874b0e2206bc7d58c3b187e30f40b2832f126624bc6e0834502d60cac0e881dd0db236a467c901d01d603c40778fe3004e346405f8cd9025601a41618d7e8ecf16ec2a382a502e60d1429a856509da1f4c6e8876702890dfe0d78cc7050e2cf471086a106fd16ee2b285dc835f06bc1928cc70b7605aa0d7cdc1198e0d140b58065035e24bc4998a5f162a2cfc1a8832f04a205941778c3f1f0a0cac3a581d10e2236a467c901d013203c40778b5d1fc6346406184491b0506be0d78de102d506be6e08cc702d605940d785ff12720d14158816d056603bc078816b1fc63c6c1208d89004d06be663816b0c8e19040d78e719cae24e47c64e5791aa39163598934835f331c0b2816b068a37046668065035e24e646c84078d6624e20d7cda30c82191c1a2854f0c36187c2f18409080e1f4c0a280ef1fc63c6c12081af004d37066638edd02d5368e0b8816f047d35762b485dc9ab7356c192827b04863b240788fa89ab70d143e08ccd05660ac407781891d92153c680c1a3048133a632786a486fb09e4323864106f933363468e448c0b1814305854e999304240828026998f05ac19d8eba98cf1a2c7e04475868e3522045c08b08e9318e5428a41168227c48308fbd015a2d2a62fcdc917d931266648ccd017e031c67d4bed89de35f480a85a50d591f4e27683451e1d) (q (ReplayFast.packedGroup 6 0x17dc2f88f5b081a02940508f21051e0c8c26a8b2d08a6115431c80ed0a9e03cc2b58d3a851f142481f813b08aa03a419384d4851b18642e585c111aa236428683e9084e08a47fe86768453163471b41f38546075446a88d900ca2b145a082fd03e60d347858d7d1e56403c32185af0ba22cb433081a716460a3c52082290cf60b9404c82490c260ccc542849d01ea164c0e983b1091207dc59a870f09f211443c3847c83e70a8c0ea88d511b2019459f81f30be608a617e8261033e07340e38041032215a41f641f3854607540f98165167e01941148b2304ea2cfc17e88d511b22b1468e85af0b8617346c286770fe21a9213aca85148220fc0e987ec8453235446c8065158a38a42e985c10b960a3c2a782810fdd07ce1f583170546075454282671482074c1248ea300ca2b1459f833505fa2d0434188d511b21fb459184ed03e627c409a80ad1f7a2d2c04b80911f0e3d6a0f9c2a303aa0c640328ac50fde0a8c0ea82fd06320fe459a8b41150a09241338a4103a61fb4591843f09da0c5c7518065158a18642f381f30c9a13e40e986830cee19f4325849d097507ce151826703aa2d0454282491482074c17e87ed164610fc30c85e706320fe459a84f9062e3a8c0328ac5066a1c6c3888275045207cc146813d1a7108a615181d50492099c5208a8503a61fb459185b50b6608a213ac4ed14822b147c98d8c84530a8c13381d516822a1452081d3087e18642f382fd07f22cd42768ea311aa236446b88d300ca2b1413a8ffb0c9608a424e82d30cf90fae15181d502ca0a8c0ea82fd167e09241338a41150a074c3f68b2311aa23640328ac507d63e1c2e586770fde1fc614086488fdf16bc352c2fd07f21a923f6c065158a1c76833863916590fae15181d500ca2b1417e84ed087e18641f5864d0cee198c352cb35090338ec59643eb8546099c0ea8b41150a092452081d3087e18642f384ed06de3a8c0328ac5066a0bf4341848107d6193433b867d0c96198c24e8b3509f212ee35287ed0fde1fc415e86c50e3e12ec1158fb308fd193646a88d905a510460768ef287d70dbc5208a8504de0fe459a84f90e361c446c680910822133c26584d307d5120615181d504ce29042d985b5150a3a8c0328ac505fa2d04341864d0cee19f43258663093a2cd427c822920ee179c35287ed057a1a446354229966a13e41b78a8504ce29040e9824905fa0ae446b88d300ca2b1413790770bce09d435282df0fde1fc407a86c50e3e120470582288c9b0a8c0ea84ed11aa236483b861505a70b4c28683e905223e8213ac4f904ea09bc12482fd032606cc114871d0e3e1bac3f886a50c961934171867b0d2a03d424e87b3025e165c1468d7a8e371fb438d86a50c96366a663c43f081929b637a8737060d1b8e1ad8363162d0fb62ff861a857b074c19986d8853f174c7c541d5867e09ac76e80651e1e0c140ea84ef1e1635f42e882bd028a3c7c14f42bd9e660a7e0e7829d838e35d40d282898cf608be1ec861e83ab09ac182833f02be3b747878e7700ca07545748b871556285c58b8681066a02b47b281350511075615e826b060a3ea419f8f3f06460c840af8edd1e1e39dc032822f0cee192c6ba8185053a16bc2e9829f09fa075437c87f306131a942f38f98860f09c41769034853f275c50a8cc70c72280a14ec2130c3618840a1841b1b86369a117c2bd04d60c147d4833f1e7e0c8c190815f1dba3c3c73b80650c621b8c1f685af0ba6331c27e81d50de61bdc37a86f90e521f7c38f86eb0fe60a7c29f86250fd60e9c24e81751e660c1c0a284d7053a29b45738ab7015a1a4c07d83090886187c2f3822f0d4a064c16081cd00f204c214ec29d1a2a03b45b64d15866a1a4a183c1750c6203ac6fa829d003a005c06f8a6d156e02f46f680ad01f6345c6858d0f1a2a06543de429f80ca0cfc1358edd1e1e0c143718648853b0c1c14f829d066a3e42183c30704e22c546c08afe998f275c50a89e313f60cd4176827109c61a4c3f1872b053603b450143ed8426186c3108143082a331c20d8290857b09ac19f815f1dba3c3c73b806507da29845748b871556285c58b833703a61a047b2813504e20af21f6c26b060a0cfc0af8edd1e1e39dc032868307da13f40ea86f90fe6347c33b864b0d4a179c30d8d211aea064400580411cb60732690c5330ad20e9a68fc33f04d63b74787830500ca1b8c68f8d211dd2178a690c26b067e3b7478783050dc613b4324853f074e3ccc78f814483ab39dc7de81d49a3f09ac68ec4430c41331e7d0841b1b851b8e299856d074d0fb603289d7142a26fc4e589e3066a074c126827105da30ec37186df0e2a356c6df89fb087e187c6c185e701861dd2151c09305460fb40b24b5b8c0a3f42241c2fd1cd10fb61a683ed04ca3b74785863100ca3c3c1828e7715ca284c5898cd916d609c417680fb0de61bd407687290e6e0a746bf82c887db0d34787848307d92a9e2828cc687db0fb45c249278de61ca414d46c39e0e07840a2800d801a007407943ed80ca2b94589827107d9120e5c2834d06ca1a1c78583051e1e35f42b284ef0906177c2d4832b04de0fb235cc4a91bad16ee0918ef28a63026484443ed8d06019452e8aa707da2b94509833303a6416411a81350579120e2b280650b8a24b43438dc91b0a3c0c0d3867b05ca) (ReplayFast.packedGroup 6 0xde419540cf81a2033c6624c638b22153a3f8c40b0fe1063e323818f0ae1317e2a781db1fa52e162db8d04970709345234b6b863e0c5c1584b5b803a003c0544b4b89b6136458f4b3d80ae3bd2572c4a5131929b626e84d91661297625284a31655284e4b189710496265a03bc36506ce01da496c35f15011f6e26087da84fb09ec193827d1fb124a61a2900505660ac40b68fdc924f13b4206414b82961e6a469c5331e5d1fc62b38fb68fdf1bc40a647ed82a603a23edc4c5084d15161a285451f62319a3bac54503c11d8e26e84db09b22d3a23dc4f308f5005600a8fb48e8f130c317422386be04d4111472b8c52142c39585c51c3d1cae7818f27062e1a6a391c35f1eed1c762b285de844736cc399873d0292088c164471b890226c238bc27105791b862b286768d930cfc764412b82563f82361c35b14d907a61b581e88d4b0be417f828489771c4c25d854e8ccf153c00981908c9b15b4324462b8ad206422acc33f1fd5138e70b81910ad2103208cc4e30231055e1a484ef02ae35f2240c4810ab20592240c09306d607a4049855906d6019424082450c962b945898a1316ee09c417681028be70c0c80d4525830614922acc0931ee20ddc12286cd00ca16d40af8b1316ee04042ac8de11f3916d61bb8689069a317a2acc64b16262cf45c18331167a2b94298c3510dc1138e00e8017017912f66e1862b09a912ee728802101791246211841d07b512362eb86430d2d12066e8809288a709c4081c35b020508e62618e7483e70d2433341df86ba33a206bc0ad01ad07561b08fbc83a30d0476e4157840e0512061c32d0535024e5c280c300ca07540f9809303aa074406181df1e1618c46be837b00ca2b945898b6b065a08e40ab8453142609c466c80ed124d114e31f86430b8e3f5c0d181d706e6363a11cc06515ca09c41968b6b1e1618c41ab823883bf3c2c318825906ae01945728b1316d62974196827103be3e121f5c04904190756061837b03aa0faa1f6c27f09050fae0498f0b0c7e190c0e8836d0d0e0d346e48d7d01860dec49683eb07da2d6c0ab43ed80ca2b94196892d0c7e190c0cf835707061d246d983ed142608d4055860504810fb6321819f05fa36242e38da887d70194572832d125a3c2c31f864306da1a1c1a68dc9033e0d5c12483830e9236cc1f58a1309fa053411a80f5015618146e5848287d70db4343834d1b923c2c31f825909de190c2468d7c85a704347c142a382d21c8c0cc41d1818601940e881f301263c2c31881d101863dd41ab806515ca2c4c5b5828d865a09c411cc38303bf077c3a541f39e462b920e8c0c3012607441bd81d580ca3c720e8cf7500ca3c2c31f86430c620d346be84ef0d0e0bf41ab837b15ca24b40b2832d12522dac1b7838301da1d2c394829b04de0cac66b85a90d85034e0238e5e8187019415181d5158a07cc57a82711682030c17480d30d0e13bc1a68f0b1afa403c31886430c7e16bc2e88b2d16462904076833301320a6c393872d1b661c5481489f10fb62a1441f8eb881a70a8c06980f98bfe09847cc40d380ca0a8c0ea8ac5167e0cd40f980c305d22bd413888d511b22d0411c85e71cb22cd425482d301a616bc0e885d3051a2c8c33a84e30c6234543f1872b01f22cb20e8ca8511aa2364520883f03a6074427685f70a0a0fa4796868b08a613520e8ca4100ca2b1459f871d1645034e15181d500ca2b140f98af504e2030c1748b410472179c72c8b3509522a1419a835d0c42034c1a4868311aa23642fb841b082e17c420a854f030a083c1f681d107d5105632a845309210fb61a4820f04220c840ec80a31e423e8a169c065158a2bd41388b3f05d22d042f38e59166a2a1412482670c26185452081d30e3a2c8c27688d511b20b4c76d809118c50b4e28284ed07d23b6c05280a11e420a3c19184d508aa02c46ff8026847308e47cc428d8caa197c68340d3907e034a11cca8500ca2b1419a827106ba1a0c12482671482074c069871d16460fac28686190b5e019456288d511b213b42e085cb07d2109c1148481166a12a41e2867505223cb2069ca851482074c0328ac5066a1a0c16940c391aa236403280c304c2034c7858d7d1e5617440d18da881a7030c2ff80d283bf1ca407cc0ed0535034e061826111aa236430d80d302ca0d2413083731bd2373c11c8e711f01034e130861b02ca09842ac80f91f0640240ef81a30bc614dc2b286770cfa122c33540c380ca2b1457a827116820d7434188d511b22a14061834d1afa3cac80785af0ba22cb45918a41107e137c04c833303a61d8c0fb9089097a1c5c21987470d9217dc2019041077a0e7c05580d307b9030e061816484eb086c16440c396820a3459f8065158a2bd4138835d1b820fb42f38e59166a030c13a8d2111aa23647d084a90fd509d657a8ac51b822d0413885e71cb22cd446a88d90c4214247e085f7082e10541d3818503063e8432a84530936042c0838f211caa346a061c065158a0cd45428683148220fc13a81d3187618846c187750b5e030c3b143ed851a3e6213ac275087e2c8a146c065158a2cfc19a8a8515ea09c41ae868304ce29040e9828d07d727c409a8a8e85a710cc21f8b2309c616dc298428d80ca2b1459f8af504e209d46e08b2309da10fc14685e70c26396459a850909da235446c8ac507d2))) (q (q (ReplayFast.packedGroup 6 0x48660b8e151835032608e8ba680770734000c0010192324c1e9803a8193000409381b71dee30c201dc001024e1ea40e18c61036e30c40e08c4b0076305c345868901922f6c10e805b0d0a065c72985730572124465b40c9836e07040e1800118960f341cc81270f523184618868d0652134c2668323098e05b4211823f19660f442bf821f033203241608229196d032663f8ca70ad215b465a845d0c3a2a6201dc05f0f220afc7208c93032e1c246594001824e38c43d481c3038206dc19183270ab616743d9878b00020b7c064857b1c8604840ca805f007639045e88c6918ba3b1c2118c58832b1a2c266868909a230345e58c15032a307c1108c110926018c3358e410b0e306a110c68d09a61334263816d0732163411484770ad215b46078c19183a0a8c20c8c12832b30541608e8b04410486090819484430664608821f0846306a0cac3d30d563042090c57b00760f4c3558c58819306dc00081271c6230140648e291856018472640c9800206dc60281c3184e0f4c0908c2e800306dc2ce87b30f1600042b9857b032a38a2000c1b70382070c093855b0f521a2c34480010192390c0cd8ecf04320ae411083c10eaf1634248c48f0cd50f0671887a91c823b3c15c819b0432390c269868b099a131c34484d1078219ac2c387a31c010f0623883b90f462f52110c2b90386088412bc7a317a1088609387a91ca61e8c5f140c9800206dc0938e310192393461540c9836e070c2ce87b30f160c8c19380c905c206541108be904ae0f3461442579db20f4c617422187823d3a0cac1b707320104346868b02da11dc2a78c290ada062461b80391cc62fa2064c3990d1a134c26684c702da16341e9822908ee30bc1e885690ada30a46168c33054630da000c1b70382070c093855b0b3a1ecc3c587a90d1a134c34584cd098e1a240b68001019206541cc858d07a6123c11484770cd615b415c8221185e30a473d8c368443390c0cc82190f322f645e98e7b17c106560648001036e07040e181270ab616743d9878b0f520884031825709221d5c10f8c990b0e11dc639841d0c4e06541f98efd1bde325c5e0820b1cf11d5e0cc82b90f451246194868b06461a2410c823f0332161c15c84770cd631cc2458c8f0f7639ec5fa8df7193508860db80c90382049c2ce87b30f1638c41948323044208fc2c38477185230ac02e8bcd00021a34345868902da1074248819509163bf43358e91186600942b48d84844330ac02e8bcd0eae1e62064c1b70382070c093855b1c621ea4064822104ae30ac02e8bcc84af390c0318bd48443088412b82190fc2018c0cc82c119391f86193832305c230ac0a981130eaf11c47194257864e0c8c3ab422198b2018c6134195985a018c64540c9864e0c8c0db81c305c2070419487e112ca06dc0e081c3024e156c2ce87b50e4a1ea40ca80c91c862f8c1608bd08193309c5e680c907a230b2064c0c905de095a0cac195044125961cc8327064606dc0e182e10382049c2ad87a90d1a0ca4345816d188e08f44b282211c86087c5ef858908ee153c5e98569082e00145ee83f717ad08861cc868d0d1605b45e68221186a162423b854f185215a420b800518660fdc616496583322f341e88c2d01922592623c327064606dc0e182e103820ca43f0cf3b0f451d5e17087a28ab71ea46128c3f0af63aac603859d0f661e2c2ad8c530582394c7278c4307a6311c3ab83cd18811d5e00080411db239ec5f58c51055a398a2adc59d0f661e2c718868d09a61334263816d0ab6311c3558c4307321634114847707a215a42b68c41188a31341518c508ab738c41e986ab1885049e0e087b1024e167462541278f621d5c0e181b70b3a3184618812719263a342ad47778d1a1a2c0b684770a9e31fc2b680391969156e0db87b10b3a30c43ab812719261f8465b8127192606dc61881c318c21a2c344821f043a32cc5ed8587083a3ac47058c17057219ac24583db08ef1a34345816d072e15bc2a742a38ab611741fb83a2824f1a3426984cd098e05b41cc83cd18fe049c65b822907a615442b4856d194e32c465a845d07460fdc1e88c9e824f06dc0e081c3079a31fc1c7839918623184346868b06460c9c0b6864b0b060b0417081270a9e15442b4856d196232d401c862317f60a8c65984770e1308742118bda88ef30c4160858303321c243bb865108e23d3c1e98c170242329a151c21f0b420a8a093cc3105820ca41918589047e32cc10f83c107a629e46538477024e305c7a78bfa9c6f12147728cba9c5315e42bd8c2a8f5f38a45ea8bcd0f5e2f7a714ce310f52390c61a8e6b1855321e2ab8555190d387e1808cf89bff155c7374de98af6166a2dec2950b79372e1aa832d04e20e0c11187489a930d1c2738d489b830dac34d4da781f638ac17686368233054c08c47c380563b022aec5851c9500d61fd80350f8615726cdc6b116e5363e190838c9b1b13642798e931de536261a0900e9b030dd43544bed869a2fb26bfc2f71fb535ee1818ff8891b0d2c246428385063f2a390c7211ea51d8603187609a9f0ccc6a74a7586ba29d26adc35b06c62a0269cc35706a60d445404d1f9e7a009a68ec58d0cd5341627a84f709e62842674c56b075d336627a84f712ad335e1aa8f76999701cc7334cc5815a3fd2060cc49018a03040648cca98d7) (ReplayFast.packedGroup 6 0x161c65984cd054605b4263868d09a60e5c1148c930cbe36140be829582462fea0bec7ad17b601b406f86d28193032433681c281930e7c01882a30d1a134c18e84cd098e1a1c193816d02fa32c410280c90c26178c30b8cb3193e103c22f80451e662f6c159806d010e037c68f417d996a157c151831d064e0afc14a82b301be05f41dbc13b178905f601883fb074a1d7c36a812902fa329c5ed848b1d210a562d78cb5073e134c2638191009201145fd8bc508260a5423183fb15990afe018820304b22f141fd83a50ebe1b54094817d194e2f6c24587988547015434586890a6615b40c5856f031232d463f83b71926161415f8ecf05720a8c33543b798fe32d402a868b0d12123c33582b9057e3b3c29385bd05590afe383878b00720ab67318bfa8547122c0e1c129194d06766fd855c80ff016c0008ba680b7020c01d800106460c9c0e1819d17262e6c2bd855700fe2e7c151805b171a0afc1708baf05820ab42cb42df88462eaa156c001175e15ec34586870f621ea43e881990432046423884890ca22e943118ed9175a2e3c2b682ac857f0e64000868d09a61334263816d045210642b4800517420fdc5d442a3800201fc5cf857b0d161a2415187b10f52394c7678baf05721d5a151c5571bd1067610e819c844304dc09c8b8b02d2002210ec59d00ae3af20cec1c3010600ec0b6819d185201543de8c730d161a24644821d091e16342a88ef10cd50676776803b01060a8c15f82df0442067461b803917d106762ab868b0d1201540ce82b902460ee45fa848b1a390b7e2ab8031074a0fcc01d808305460afc346868702da012406f82df00aa04a40ce82b901e606240c085e3076e325c09d812117810ede34684d3099a131c1cc8ce50452122465742df81be012434684d3099a131c0b68c2b18720e64114818901e50afe2ab8323064e192c2bb82e10b361ecc3d8878b0f523a7c6158c3700ea3a5c01c8c2f17d2122470342a38aae1a2c343856d054615dc2cd87b10f523a7c1db42a38ada1a34269868b099a131c343816d05460e6411482be855b0ab432442a3993a04a43368c8e843b1a3426984cd098e322463983990451070e04181c3043a0b7c1e0803b0772037c151845d090e15540948cac890f37a43dc812905ce1d840be806d17b1117600081cd08ba11dc34385530aaa2f2465d82030816234a22ec0830386087416f82a31df237a21e8c12517d10f062b7868b0d0e192415683b98252048c5fc42df8386087402b856f01061a2c34382df077230dc1dbc649055a0eda1dcc4770ae61b021dbc12317d10b7e10e81c308ee020c01d82df0b0e19b423b857307720edc0918c00877311dc2b9856f009a037c1d783d50772328465187ad0aaa2f5c036876087733bdc3d88ee5197e15f47c48bc9081632ea16fc1c3043a11dc2b980831d1a0b7c66183b79df23b9216fc56f0d161a1c15fc649055a08860918c02843b070c0008eb51725070e00081c3043a2e7a0e1c4770002073434381c3043a30ac64b8055040a032446986170816322c5e080cd0056158a10ec56f072e1a3426984cd098e05b411483cb0cf5070e041821d079611dc266856f02da0e5c263868d09a608a42a985730442070c151c129185d08860948cae843b154c04184770ae630ac0e18c9d043a1ecc31e822104af04a4647422188ee161c64c85a10cda326c34885b907e61e9210ec4770ae612120e1ce891d3d049e0918bf4810700ec0008323064e05b45cb8c2700aa049c62b821d18b2020c17084770b1231a4630857300aa070c2ce8c60843b31840008b97184e01541db4127984e049c62c8c610aae00045cb858500aa3a0a093cc61184e05b401d8001172e01540418c6f0b060c9c19182e107320734093858918d238bc02a81c38f621ea40cd8e7d0432095a093c5570b0600045cb8031071e01540b4868d0d161a240b6854f0ad215b46328c6d1c5e188c3d987b10d2a1e2c3d485a11dfa066c6348c5b04321854307408387321a34269868b099a131c344848f0b1a08a4335855105720674630403b80021a2c1918689064e0b7c0418b97184e3184606857b007631bc0938c571c5e06dc62c858d023e19ac2438c5c836f15ec02a87b10f5238c47738e4e824f00045cb8c6100aa1a3426984cd098e05b41cb856f0452316475e8001172e31840db812718d906de2bd8ee4824f047c3368c5c807700040418b97184e303463082b70f521ec401d8eb718da3c7c08d8bee807700ec0418c61184e303415b87a90f6215ec102848518c9048601585531bf9020e0418121032a020c090812700aa1ef20cbc11d183103263468687019104860008ba717262e4402f87bc819308146ae4083864e0c8c16f8001010603245d38b9317222ebc2bd8eab0b1a1ea423b87b11c5e2e6a064c1270192163409040c980aa0e64346868b0d1205b423b854f0aa215b40ca81970cd6121c06441979e4a307a064c57b00aa3c942cd8c0f183a305406487b2832b047460b40c98f163a5a041c32706460b7c00080c908ee020c0ca8197174e2e4c5cd82bf1dd5065e08e81958d161a2460b8c1f1822303c714866b08e20ee473f8dfe819300040648b93024f047460240c9800203242c38baf0243047460f40c98002020c06482bf182e304475e8120819315cc76787a90f620484000859d0191)) (q (ReplayFast.packedGroup 6 0x2e4c0158c29007606fc612803718560b446178673186e00b43dc4037806e30bc3398c370ce230e475b87b30f721e2c016c2e7005900de1cc868d09a61334263816d006e30e4114856d186e3bb474b40378aae00c434586870aee3cc476c87b317d21e2c1538e7b0c9a30da016c03100722fa402482a701e6037c6028053027601ec0658bb2805700040198b93007606fc612805b005a30ac01583c9185900ae01583cb185d00ae06884770b1230d470a87b30db6047c0928c0517d2037c03a82a71c0a385c09d808103c62ecc015809a805b00040198b93007606fc612805b076200dc1f080330076016c0df8c2500022e4c01b8c2f076211dc2b983290646018c015802d17662fa42028f51186e155475f87b11c623cd43ae8ec708e230e4602858705ae08fc08c87ae80c700cc01d805b037e30940008b93006e30bc03180cb176604ec1e84063806600ec02d81bf184a00045c98037185e015c23b8e3d00f630e417385870f72385461a4037806e0f5461640378ce630dc2aa805708ee01347238e6f01a230d43d887b90b0e38c41738c3908f201ec602802d17d20a9c73140338066000402d806d0f6200dc5cf80630379017e00084771dea2e6a01bc033000200ec0df8b9500b601b43d887a91c862e34211800100b615ec019803b037e2e5403687b10f52390c5c6807105721a2c3448bab1c82017c5c880370eae2eba01bc03b00fe192c01b867480ff00cc000803b037e2e5402d806d0f621ea47218b8d0af601c415c8671175e0adc5c884891d4901c60cc8e4f043e0b7c5cf403380661ea43d8806d8b3a016a02ac20b0bc500ce01d803700aa00ec0df805b006601b47208e430af63b3c15c8e19043201c4042807f197e2f842118c9b0f4606dc60e408580aa00ec0df805b006601b43d88e411c86320c5e984231dee31ca03fc055007606fc02d803300da01c43dc82e70f861ecc3c587b7190e386410d8e430af63b3c1ac816905d219fc1c780310c4e3a7401c845b1cf63d2c110824f049a01fc34a82770c4618cc31a808507ce1aec07b86d70e6902160438339062901fe01d81bf00b600cc03680710f720b9c0188f4b01a21ecc3c58e7b00aa321c74e845b08c200e4313838f0f861f2c70c821b1c82390c2bd8ecf02d20ba429583e500fe021c2d785b10e7218ec1388095056e04bc373808501ba1aea04ac05b1c3200ec0df803300da0ba42bd80551d9e0d643dc82e700623d2c138824d049e0ca4269831d0646131c343816d060e0b3407a8101060a291447289f51672060c1478212810f1bb435f8f4d025d01fe1f290870b4501c66438de880db15ec02a81691882155c01b8c510b3600c41c787b30f721e2c1738627007201ec5f58049054e03cc06d86bb012a04ec5da40378d161a1c154864c8067016c01d81bf08ee00cc01b806d0b123854627406d806e310c75f8c510ade1a2c34382a90c9100de23b80550f6238c401b8c4f0b123b2c62140379cfa2f3c3d88e310ade0e5c2bd80551d9e0ae470c82190d1a134c26684c702da1e8c60382b70202314c79a8229188500ce02a805b0af600ec720807f00663284068803705520a9c65f8bff0aaa00b42cc8e651e9500de02a8e411c862f7c2b783970af63b3c34684d3099a131c0b68071198208a464c80370f862f1c7998cb91f121ec4718855d0202306c036808680e301547208e4317be11dc32582b70b26306c0388087178e00dc3e1408780aa3ccc0438cb91c0a3e2406f87b917fe0b9c016807a8067016c2ce805b00aa01fc75e84770b0e16247218bd5193a322c15b80d1182200dc03680550f8601ec5e0802d010e00cc5fa407f88ee0134701405b807630c403f8c17060600045d38055037e312c346868b02da02fc02d8c7f006201ec36886cf0f161ea47208cb30192324c1cc85890a9e15442b483a519620fdc20b8c9e81931e4c08f8cb70ce2329a02dc055189611dc70b805b03c6324c3c98cb70b0e095465940bf81962f1408d808382762fea03fc03b05fa0c0c6188001174e06fc6258329064601fc63f8031017e05f47a580c501062f6c064823e82fb0e640008ba700aa1a34345816d0da21b3c3c587a91c8232cc2c4854f0eee062c1564083818a020a05fcba718fe00c46188c4b1926161405f817d17b61a14062870b05ce3d2a0bec0311d320326068841d193d02fe6188c4b1e2a32ca03fcc3106520c8c23b8e1700b6324c03f8587047e32cc3d680838f462f6a03fcc3100b6324c02a8c4b196e01fc5e287c30faa1b3c5ed8e310aba11c4752407f80b6324c23b8573009a0e5c02a8c4b02da01fc1ea8ca70eba1da43868795033608ec5ed407f9896327c06887d517b601b4043802701be2fec0168e9880b7078c23b80551896162465983c9193e034412a403b80020c8c193803b0106016c03f81cd1862032417080bf192605f41e581c282fb032465b82c109a6131c63f817d04ce08141018cb108262f141fd8b0082fb0a5406f8f1f0cf2122467240bf8106016c618807f007600040e680c9196e3a7c38582e705820c9c19182e100aa05f463f8031033a01ec091847102262fec0a98bdb017e0eda0bec05b00fe00ec0418001039a30c40648cb71d3e1c2c1d882e700aa11dc2c9817d04062f14015807b019a02fc64f841d17b505f633b8f1f052903260648c7f08ee) (ReplayFast.packedGroup 6 0x152c1cb8021120a1924079863903e634d46a08d3f061e0e846a385790b321ed43928253043202b405e8d0881b717446f940c986d6091205fc0130042362480b80a8813724140768032812b0d340a2408785e63c1203fc33b00fd0216275847481070d1c15940818d0e13bc6e1407f84f20bcc159407b926616dc43040758732006c1cd80210866142c038cde11c7101b61cd83971d0d018e6c7820c80c3139c747405f87320e5c22083da80bb192433e405b90ae02b444740578d622392017c02f02fe158414987010f9a18ea02ac11105c9014e46f86b51289014607d81011079013e2a385410a72152c7eb804d928a1ac449f403b89da370a01cc481102500de43888231a32091443c40358676387a019c81300ca2272018c5330a7a177a016c7f11ea20512015c4e71e1100a622880591de5000601b802b036a015c026802918b2324c00085690ada062c0c48c97193601842ce87b30f1600e47318bf48003014c026802b006e00a464985570366310c0da8c5900ae00c40168001006601540c3803500b6326476187b30f721e2c173862700f604741f9804f00a2304401d8bd502a6398202dc68d0d1639246218c59063a0c8c1c68381100900d664b868d09a61a2c2638bc1082600d40f683fb1932216c7244055800200cc0148037192e01340158c930aae06cc621868d0d1605b40c88667008a162c5e08035193100ce01581b3006e00a40da8c5900ae0ca418e80330425000601580370052324c0da8c5900ae013401881b300021a3434380550f661e2c313811d07e6048c60885e317ea3e5c0c18e6280ab00dc014859d1925014e014803700ae00ac0d98c4301962f040da8c59006704ec093402982da00ac02d8189031615b42b4804d0052015c0da81b30066312c61f8c51189a311403083cf00b900ce0b6802b00b606240c581850ada15a4026802900ae06d402a805f006600ac0da8057005205b402d856d009a062c0c48055032a3182019c03300c6065a019cc0d00a600cc761841718d1018e030811d183901862ce87b30f1600e4090811d17ce04ec5d8405f98b60474609405580aa327c6518e6317ee16746e9803880ab0f3c02e805518c10176018805518da31747768e7a80ab398c1dc404d805a00a402b8037005606d46398c7718ae04a41e78c7a805b00a402b8037005606d40b6856f00b6316464583d504ad00a602b802b006e05b4014856d00b606d462c811d1822048c6fb8bf48053015c01581b5036605b4014802d009a164402d84770aa2062c0c4805d00be16643d9878b00aa315c08e8c0e80bf312c63f8c1701a200c41fb80530eb10176731805d00be01846308c5718da1e5c5f7406180c2034403187790f72121414a40619882314c628806117d5018e21b83f702462fca030c6230b79017673183b918c2315c6368dd518b9013601685af0052015c01b802b036a31646498e370f661e2c0948123191e2fd40268c7300ab00c477e404d89a6131c3d2813b1fa900b602b8037005606d419484d302da00b41cb804d0ade11dc02d81a70352316408e8c1102462fd406f8deb027638347e18928805b00b40148057005606d402a8569031606246328c81197638dc3d9878b007204745fe8e6318310156016802900ae00dc015868d0d0e05b402d8c9b18e63b9401887d70f662f043c5862707e6015464b405b8d1a1a2c1cc8c62805b00dc015868d0d1605b46498cb107321644016402980ae00dc01581b503661a34345816d0ae611dc02d8029192632c41cc802d8ad2153a014c02b036606d401b80570ae611dc000816d00b600b4219868d0d1615dc01485690a9e0e641ee402998ca00a465d859d0f661e2c74b811d1956017c60c405b80b600b662b8c7f18e615dc644811d181e123c016405b8a3e00c41fb83a50eb61e2c3a287b30b3a312c068843680af00dc01581b50366000434684d30d16131c0b68ba7172e2e7c1cc859108ee153c5cd85510ad215b40c2818917522eb42ce87b30f6218f43c587cb0f8a015c5d58417174210341fb83a300b60dfc2dc405b863a0c8c343852b00b618ec79f82f1164d016e31c85b31451015e5ca8ba717522e6c26984c70d0e179c2ba85a100ae2e8430e840d07ee2b445b086390745015e20c85ed171900ee19483231cbe090a01bc02b000200dc5d3857900762e942ce87b11c62015c5cd84770b1e2ebc2398e3280af000401d83b1073e0f7a01dc001006e2e9c2bc803b1736155c742816d0d161a3402b8001005600dc5d3803b1736016c5c8855700c2018c2a780251d9601747488b8c80c7068c0d3858b175639ac08c8b8c80c311c410b405f891600b202dc001006e2e9c0308eca80af000401b8ba700762e6c2bc85330ad215b40c58189175a38dc3d9878b00722e3c02f80611cc62e4201dc02b07621a34269868b099a0e5c2b78e4907aa109a01bc02b0366087462581b518c200dc01d87650e8a070c1ea8c9f0f4a03441f98436807700dc23b85731d4100de015821d036a318402b8c7f006200dc3678e3100ae39341da858108e232dc0168194806f00ac0d98c4b036a318403d80cb0246020c5e2403380621ecc3dc878b05ce189c03d83f3019603145dd8e5f17a100b634586890b1e0b74335402b800200ec0df805b006630945c9802b185200dc6158dff0f661e2c019805b0002))))) (q (q (q (ReplayFast.packedGroup 6 0x3e320bfc0051b0905f60028f20824f00147954125800a3c62090c0051e5904660028e5481ef001472440df800a1af205fc0050a9d009e0028026817b0cec09040878a0e3d8203ac2bd0e9501561e28ed480a70c9418d82ae80a3129452940378f3602ac7e440338efe1dba002c051006600dc002807500aa014a02bc64b1ee501561a6900f00ad013628186a6800b0014028803300aa013200dc3650035013e1798e0e80270d9c12d8dce800b004c13480051f3100961358edc80370bcc6db4013809e13bc05f833f0036151c29c80250026376c2ef840902320512027c04f0886006a026c037009901c61b18f7680db09ac18281ce80d30d0479f4021826a1a0c1b18a8e803700141cc806d08563b4c00d8021017a01c4131806880e300141cc87db072e01b477d85470a72177402ac3411e1e0152027c051009d01b62a3853900da177c0288005073201c4027c033006e013a038c7db1be501b61358069800a187a02fc32903290016002803300a312ac02f400580a20014034807080af0094009802100ad01a609380250026008403a8057869a13bc80f901701ed01460af806d0d6201a402880710732009400d839b004202fc40d885100ae02f44448429015a14140bf406980da001403881270d6a1ac403480bf103610d447c406980d210d4464408189de037a036c071024e001447f84db00a2208421a80810c26021c1bd812707320e5c036833f09ee3b744618e2b1b661e6c28b849d07b5021e09388ff104210d4009802100ea23ac2e8886b0152094404c8cfa810301c409380811afa01d2040c071000a014409388ff104210d40098021017e252c310826910d602a404c8b8480f70cec043406d91d6057c42b4069900a1ad441040578bfe01c2028c44300e10016038843f00e2049c036807500ae0fcc2a08399004a006c1cd854b072e0084493861302be0cfc76e805b017a043c2f085050cd601441cc83971ac235946b68d690aee001477a405b867e3c3a02bc3970866015c1cd892680af01ec03886130ba610cc036802500360e6c1cb802109da103c048805b00ae1ac419f886710a2206c76e85ff021e22f405e888901f602b41268d0c80b710cc038812707320e5c435885710423efc25483dd0bfe249403c805b111e03f41af824d00d101ee038843300da049c0af807580ae252c35b88ea80af1ad402b407180e200cc01b807480e301d4092851b00e2146403d407582fa151c29c818b00ea0e5c1cd8541073202043e4840d0bba0d3421485010066183c78780528103062c03a85470a720e6c1cb8425124e02042ee417d80ea05f40c5c1250956062a0cac001041d062e02785470a82020428080330982183c02986870a8e14e4012854b06ce0d046f985df03ae096c19586a5071901d6092851b00e9061e1b38dd882fb0e6c1cb84ed014e103a092c399072e0f6c02f8033006e04920b4c0b7029d049602f8075809e106c0404037806e057c09380370a1e02040b4405180a222c407e882c80770cec7a1403782fa13dc03a850b1eba0dac15a8dc1048a192c01b835f00761ffc4068e2b01f6128c7128db3095e3d0201bc50b1eba37043258de106d6091415a807502fa13dc01b887910e236cc25180fd06b61e6c28b84af1c4900ee03a84f7024e1a24056835f029e36cc3cd803b0102049428b84a5121105fe088891f01fa34420bec127109500de1b58dd11bc200da0b4c93f0d6e237a038c50b0732006c1cd802100e1055e28b87710f4104fe251806319ad04a61bb8244824f0e6400d839b0042142c2fd84311eda378405e412589ba136c47c411f81da369a031c6f10a2d015603185d900aa00842a381e1069a1a1c29c80250026152c80f8191050a0cac1828387024d01567858d7d00c6057c1a68edd05f20d9434384ef0bb2004c01280210a8e0784195827901e60514204805507320e5c1ee40558732009400d839703760f6c33684a900a9035e1af80d680c702fc6be84ef069a1a1c2a38539004a152c2ef811f00c60514100820b024a3b74142832b070a049e2a083a6824b35f41a684ef028a082c090838505410486801838c80c702fc6be85470a72177c08f8f0b069a04ec012801301e637d41558062823f00940098157070e3d5407940bf869a13bc05f8145004a004c08cd01f01e501ee34490508073173c6be403380660a1c03d8039004a004c01084ef069a35f480785d101ef02a406fc0f3028903766a7874a81370d2c3aa406d89d601b203dc033007201ec13380dd050e24cc04d8539004a004c2a589050c9203cc31c8d3481bb00e406e88d91266204c127887f02ca3dec49c407b90c201ec06e88d900720984409887f06a6037c1788f8481bf074c124893301ba2364198803907360e5c3a587111b7e23d427680df0122104c30b840e81bf074c01c839b072e2d742d78cc680f7037446c8861102609440b280dd1266026c2a3853901be03dc1168dc307e601ec09f85e31a6503de344893881bf0374499850f1271037601c833f006603741358305023203dc17680de81ef09ac04d80f71a5d046619f803910c2204c1268cf910fd037601c82690066057c1bd80dc81ef057c4228813067e006c01083051e1e3b7443f80bd116e37ac05680fb05da343a06fcedd116d03760f18287108a204c499809b0a720e64012801b0026) (q (ReplayFast.packedGroup 6 0x33d40f58cfc85e70c1433e42c7874a24ea15bc25110c5094e40a80ad1101040e3278102821f058c087421b860a3ea2087c21b04a60b3415b810f02520b1c485410f856e086c25384ff04a60b3400c80231c26242c28e86b3121e095c32d810f07561a9a15bc2531195086e0b082cd056e086c3fd831b1125086e129821b11950b9e32782e684370b340b082b7066a1a0412982f30a06095c10d82570a060bc41cc8839122e22bc71f80fb074621da1ccc83505e20d547bb8db30e920e0c1278de110e9086e17883350d0220243fa87fd026a0d547bb80fd04e21bcc37a8db30db2205439b87491c7e0b241c1821b0ff10bce0b082cd056e094c16342dd8a023d8a163c6b3121d0ade0118019022205cc45182f311c2213440b891b065a0d5466b8db30e920e0c12788851276120c45d82dd0c96193c7ac894684a70e6c008802301e614ec2a682cd0c920064274816107320adc470882f0c720b1c1d08d2904a604421d9c2fd0cf10e860b780f501fa233c17e8eae858f20bc00c8023021e0e8445442b78032008c17882c7109a205c15b894704ae043c45d80fb17ca0e8c6f088848747093c6e542b786aa0bc427e893b074622ec1d982b701fa246c27f84a71ec50ece250891b04a7198c12943a381f640a437a873705ce192c12942c78c720e8c16386b310a50b1e0b78d2d0032008c12b810f105234a408082c71072196c6a543a385e218e469d84e10032008c1aa828f07460e9448b850304ae129c32d82df021e14741d5c417092d0e96359894087471acc1d180190046140c12b8e3f021e1c4c6948d0901f61ff4056886e8747006401182fd021e22fc1d0c0fb1a510e660b082cd07310e6e16680ed02c20e663fd889311460c6e1cc8893059a228c19888250a06095c44880fb07020c6c71f889e863720941aa886d0636093c6da43998d66229a166c4ab05990e5e36c8f4687030bb4177889286ff1a1c1a68dc886372094056886c862b140c71f42f98d6a1acc49742f391460bc447042e784e23fc216ec2eb08a50b5e2df82d71be213042658ddb063616b216bc3170642376c26285ac819f17f435740c1989203040678ccf0196339a154c7830e710a8e1218da303650a8628283bb1d010a4e34084e10dc90186149806116260a8457b88b9055229f41a986b50d6e0a8c58d8b1913ca0874277834d1e162c040a286310c86136c0758b09051e0b8458642a980c22c4c1508af71bc21ad458d429380c22c4c1508af705260a9e35b8b18852701845898091054627941508af7130a13dc35a8b1b054e28dc6f08a7d05263312153c2a115ee018458986b51636050c45c862904b50a8e0308b1305422bdc45c86b50d6e2c6c5f68b1885270a8457b806116261bcc3888eef0b5e1adc6be8b18842b19643048d8080c312ac10a8b1905261104030429382c2279425582a115ee2c6c15384ff09560aa210ac2a115ee0a4c10a8ab905422bdc0b089e506aa0a8c5868b0909c203b431c828e8547140c1508af7042a2ae4178833102c227941aa84ab130a0b5c1228db306ea1d2453e824f0705085658482a115ee12ac0b082a3068a0cc44f28355130a13a4359851d163610cc16b86f71b661b7c38f8749042a2c3408980fd09420a5432586a70d360dd453e80ad083a344a10ac3551172196c12286a706420dd42f38a7d049e02b4115838301aa074c1748091146e0be410a42d786aa335c586865b0f7e1a9c53e8315015a03d40a442a38a0613fc16e8b1a85430a840b18b128543057c4f284f705ae3c2c31884ef130a0a8458d8363161211d425284d915720b9c07682a3051e2c34179837d88d2113c2548e7485430b5c6be8f0b0aca0a8206fc0df0d350a861b588b905410b5e0af89e51632058c589898509ba13dc3588b1b0d120dac1228b0d01fa128c16b8db30f36145c21a8b0109da0fa46f0850b09aa29f434d844f06be192c712433988aa041c24a4327803a005c00243158a02125c24a841709861472145c28b1a290c3e27b8cc485f3196c7ef82df0dc20822179c36309ea1dec6d9814d029e1ad407a80ab0d622bdc58c898503aa0b9c53e82a30c160152147cef3051e3dda151c64b0cbe0a8a173c34d09de22e410b825b160228dc20f8f0f14f90b8632d863f04120b7a059c1d7013e02cc6d842df8a0e1a9a16ec9e5054f2c3407e82a685af33146f08a7c85a313bc6be8f0b04b61c72166c4e7057f110475942b786aa0ab631b814c854f13f41b1814d0dea1bac1538b0909422c3427f82a989d2110428e42a78d661ad458c8b131a922ae4178812f01da2c22151c29516190a8631f81bc852b03f43f242938d662c6a147c77f0de908263038601017d07fe0ff8209065509de240880e84c71a64260869b1b92066212dc34b1e7212346ed85c7017d037e2c38ddb0b4a037a12bc65d076509562d28589017d094e2558674847f0eac052840e8477179c21e422d88a213cc23e422989ee1fbc28b4047808e1fc41d7856b0d3d001600289288443001462f421f800a3f7210ec0050e5508660028cc8842f0014781420d800a0df2102c0050c09080e00287c08387001425641bf800a3e820dec0051ebd06de002903e836b001433240b1800a02c20d9c0051fc5068e0028f00833b00147f3419b800a3d5a0ccc0050f55065e0028f86832b0014683418b800a) (ReplayFast.packedGroup 6 0x440be40938022049a040c0110249009e00881208047004405f401f8022009a00cc5b502c9004600c801101260d2410d81650636007c011880f103a1ad4400401f8022024c1a480190436059418d801e80330e0408780190022024c0b78d7a8033004404985490a7605c40b6810f1b5e371c05385da802300441308019022e020411d4019803202066f08010803309dc08b8240802304f400c801102c609da008c13d0022045c11d4019802204f40a0401186e204f41bf88b907120dc409e8011022e15242a1853b003215340b9816d0186043c1a182b105f20c6c31880eb1bd612ec440835901022004470882f119602b4270816f01f60a3c6858d0f119e0b0432d8d168103153429d85490a8612ec423808107d90e261bf813d022e09dc49d86b711b50dfe132801086e30dfc09e8011022e0d241b8823b04ed050608b814086e31a241b88dc886ff04f408b82570483058c0a0414381f60bbc6da413d84ce004200fc13d1f3d004608b81430022007c0b1826b090208ee49d86b11281007e12080118286045c124826d0022221443281d3003e0e247cd401f910a23841a985490a8614ec2a6813d128e24bc1f2837f0976213437b80ad0e3e08ac2f384ab1ef100461368143022e09241cc813d1cae0f9c087830300222164473816106c2074c2a485430a76153425d882f015a075437986f70e221c7c15b822b04762312008c10f002200640b9816d003e1acc1a9816110a613a41a28005055e18c4487844d095603ac270851d051e13fc49043e790e61acc445439984da045c1cc83f7021e0c0c22685fb07cd0fde1fb86b71eda20ba1fbcf6d10810e660a3839902c90fb617780fb1a1d0f9e08785030a9214ec0b686191be21a9c2f18b6b0cda112a0a1c117102e050c13688010d6e1acc407881d071305841cc4143822e205c1c483e7028620721f3c6b102c6203a1ccc54d0a7615242a184bb0732178c7b343e582c224ba1ccc5fb20210dfe40b888503aa2132120c33f0285045e011837f070e20041c0880f02ca0ddc08b413d873204f447340b9834202e412043df8d6a26ea1e8c341042d0f2630f85a50c4102be05a80af004e08641f642db84c201060e68041038d0b6616d82d906550f0632b828105c50ee670982dc876f09746dc43b5869a1a5a1d5c00f001604521d2c2191f0508b61dd8eac841b0bdc10641ff893e08b2000c00103fd08fe276823e8673142419c4327867a410a067c375019d0c760078326809f0d94027419d8642067202fc31d00bd0aee1ac82ba86270d647e642cb86ba0b2a186c7510e410c1e1868312858f00543b3420d86da08320e1c505038508860df822085870cb429842b7866e36fa155c3650d91094e1ad8306836b0dc40da419d865206720f6c50703d70d041b580df81be389a05bc24d016d07a632581e8828705c40b9868906d60caa0a0c2c711b5030e2a485430a76153449d88db0d6e0adc7eb407585d609c406140238d0e008c1a58dc90282050c0118381202e01d20adc24f016d050e011834b06360e041bf836b02c9008e1bf802302830e1c10d40238022007c01180a90282403c1bf814306ea0e0403ac07504ed050e1c081650022007c01180a907d20dfc0a181410d0e15242a1831b02b6056430784d50992102434e40238702008c0f581ed1d7612041a6831b00e907b61c0816503d7086c1c3837e8103094c4234023804605bc0b6834d012a072c78582ab010101d60f588da8047008c1c0816f00f207141d281ed00ca217444c809906fe0d3c1c388d502ca0bc41b7815506e633bc67b8bb9176e3e14459887b058601d20f6c24909b610d41da80d90dbe1d3c3d0838109de0dfc1a7838702ca0dbc1bb83ab03da239c27a8517094a232a0f6cf8508ea07b21d5c3ab10b10ed61c0809906fe0e1c0b2885906ee0eae35a8868874b008c2a4853b074a177c277834d1bba02021d2c38111e209ac462816506fe0ddc35a88fa874713dc20f43a181323bba1cdc6110c2e09021c0cd49021d02de18780ad016d0be60b9816d06860aba15bc303021d0a5e325829483df13dc71541e784960e0a049cfa90606008c10d80931f522004337810f101e05947b881178d6a2072049cfa90606043c011821b1002203c78586b7102d008e7d4821b0606043c0b2809310b2235408b80231e162382011c3031126043c46a81650022008c46580f301da129431c86b11a8a239c3388f70822f0c0c33786731ee2239c08b813d8d62238208bc8930022008c1bf88cb01e60dcc07684a510e6093469840939f52086c181810f02ca004400f813d022e19bc7b881e7069a13bc0a280a9201e024c0f5c6b51281079e7b882f8822f04f47d4821b0606043c0b282fd05d23c2c08b838106360ddc0a0839b03de3db445c85490a76177410d82b702da0d4413883830e92079c0f541ef8d6e228a0f5c6b710c9079e0f581ef052e308c6108cf303ce35da1cdc89910ba094412288b30032008c0b68115122604046938d4d052e35521c0cf0b1f520c0c08783811e160e6635b86b5128d0e06722892e827b3ea410d8303021e059409e831b0276020417cc2f9126a1adc4a3431b8d120ddc6e441eb83d636420f7cd2b19d607bc699409589de025215bc8db056e20520f6c38111220bc445440818022008c04041eb83d607bc0f68d7883d7))) (q (q (ReplayFast.packedGroup 6 0xe241cbc6b711d10e2619f8389057e24dc26e8681072a0e4c09a84f7097e1bec18782fb9c56250c44688c105f633e21c8c455020e03bc753438982be215212dc25b1afa0e2447e85cf12850e2612d831106ff246401c88ee86233c2c1888d7c84b7096c6be8f0b12862464188c565036d096e1f9838f072a0e4c6be8f0b012616bc01481270c62096c23287810ee20c441fe425b9202096c488431188660b44314892285a312a4789425b8bea021a0abc6290125049e15f81271206137c479412789b2136c4764007871e0e541c984d9072d000e0018007024e096c16888cd01fa055c47686b7120e00e4486415789b613cc1c7839507220e4c0ab84350a2e1e6c3ce87870eda11ec1fe864b0b5e3dc46be831107da1ac447443118d6e1ad44a442d18006049c12d82bf02c9096e07e825a841b24343588910824f001c0018127041a096e0af8836841b000c00382bf02ca233435b86b5041a16d4488420d927a3db44a4415782ae200c35a88370b6a207a0abc8190d6e200a0a6c83310623624424412787220e54279847d0f1e1bec09a8389029a0c441bf84db09ba101c466891111da2434285820c808f142c0f5400780060afc4814003857e096c09380071086000c0238931057e057c04ec6b311ad011e01482bf071e057c17088d71022226c1ab82f101da011c3a5877d00970b4412a4047857e3e142ec885e80530d342778047012a012c7a883af0ace0ed2001c2bf000e049c0018029013a137c27088f312620afc40881238072120208dc6730d31027615f838f072a0f443bd8467010703b41894029871e0e4463c8c7107a62e62001c007024e00a426f800280ff0afc1f24029857e0e3c1c8802918f231c44088065113603b45f883cf027631d40668404805313e4341838f072a0f441bf877b0139000e00382bf11e624ac09384f90d06000c40882bf0726019444d80ed00fe35f449884e10c7200a203fc2bf0b5e173c71d893080070afc479892b08920e3c294852318ea31f42ca87b30f6a1b6c3a2800308721014032813b113603b45f84007824e14bc1c785290a460e440ab807f0106001c63c8c7107a62e6463e85950d621ecc36d87cb0006101409d8bf101da048c31d8c550ce63212003c12702ae020c03f85290a4614b41c883eb000e0f2c65286b10b2a1ecc31e86db0b72000c65487f10809027608d8466800f0e4464883eb0a52148c29685950f6618f436d8003080a1fc464a86b10b71000e0038003019a02721f5c3eb191a0f5c5ce43eb87960f345d1408389b213e4341852f071e0e54294852307220f441bf877b08ce1194076811b0d6218ec3e587b3010616541f583cb079a33821f5ccdf07ae3672041c38f0a52148c2ca8d99071e0e446cb83d319b901fe09386b509b213e41c783950722145c3cd879d0f0e1df423d846708ca193c318807f01da03ac455889507fe0bdc041415789b2049c27c838f07260fac206815707f9103621a812704b60fec35a880287d70fac0934405871e0e445df8bc307962ef21fdc15f0fed0fae1f584350b5e0fea1ffc6b111c50fee3588d7d10310fb66be884f02be238a1f5c4d909f20e3c1c983eb0122055c1ff43eb80fe136427c838f072a145c3ce877d08ce03ac04a86b102831ad4471407f82be136427c825b071e0e541c885170f361e743c3877d08f6119c232864f01d603b4318807e824f096c15f8141024e0fb449b88550d6e0faa1f6c3ed057e210c35b88491fd220c21f6c3ed07ef1adc7b6815f11b90fb615f8f6d12550f9e0af88d68627226c170c2bf00ca2042093c949109e0afc49884d9071e0e541c88f710c9611ec3c4877d08ce03ac07688a5127a17cc0934141871e0e5418984f309b20504170877d0f3a145c1f388fd0072250a1f5c15f11d10f9e21a881e82831364279838f072a0e447858d7d0b6a18c42b284650ef61e1c23e8101028220aa189c2bf126e16d4421425b857e0e541c98135071213ec07e825b06261e3c36286fb029a0c443a084d909be235c49888f3067e403c1f2c481102101fe415807f104d0f461ca83930d0613e439f43a59d9a23721c5c1cb071607221bfc39507220dfa1ccc4fd0e7d0e5e02c8466871313ec12d8e2319ad0b0e08082c287031d4c3658d7307050dfe10d878908f90dc61f883db07c2010c05f431389f604d41ca839309420a4c18942bf895613a415f431b826a0e541c984bf0df60532189c78904b50be632d8e7485c31194168c6311e1509de382874084b70e541c880fd08f9095623584af08dd090609d83eb01e508ee03289b284430d5c34181d3065e0e5a10fc1d7063209fc10783b7008a007a041c2790105087613381811ae9086e1c983950dc9086651286b5143d085e198868106aa0bbc1898f6a841b0dac1a084eb01bd08262b285a70045004600883d0815f004405740df8022037a0f5c01103d507b600881ec840b00441d24203802209520e1c011041106fe008825a837b004416841b780220b820dac011044106ce00884bc8337004410f4199802208720cbc01104310656008821683170044106417f802208120bec011040505ce00881c282e300440df416f802206f20b6c011036d050600881b481630044058413d802206ca093c011033504960088198824300440cb411780220652087c0110315030e008817e817f) (ReplayFast.packedGroup 6 0x874112429384b608d43588269067e3b740898b0f05260ba4176838d15c20b3e19080bd8302371c09d80bc8527283c19f82691dba2c3c07d80e31d360c14190829f16ae10d4136c4431ab108d6071823516f2120419f8f0f14aa0cdc071806515ba282c19f8a9f03a600841388025161508d611a825b8d622df211ac26b067e08d41748cf9067e0ba41c6834f0d62038c5078a591546075405683a303a6093437b8b570e3e10fc0fc822a846b0cfc07186b1141e296476e8b0f022603ec11a8f0f154508d61268225860a354210bc6171af9006e00d8ccb009d077608b821e836f13bc06d40e38526077417080e3049206dc4b481dd0526095c4c08235131e0d444ad826d065e074c02689ad0d02085c4ba827105d60e0c3a4825b0e79085e0ee829301c606dc11a826d009a26b44b4895b03a6263c197824904ae26041a8830305ae044c4a782ef01f6085c1c187490e6617ec6ef8d5f0c960894167404d9afa024c30986590099038e0ee8293036e25a4071895b05c326ac13ac4450435087637986f50db21cdc13a41b783ba0a4c28181b681c708d44c781dd0526095c4c0821d12ea0bac138832d06a2092c1c1874b0e221ca407189ad0d020af412dc13504b5038e1968f0b1afa18c42d7829b01c63bba10ec235131e077414982570a0606dc4b489ab05c2092c4ad8d7b06063e5c10e81a500990b860ee829304ae260411a898f02c2253c07d811305de0c0c6a842dd843a19ea16bcf6d052726bc4d58293135a077427382a189560b72149c6b3131e08d60b181dc82df142c0b741dd83ba26b411a89af02ae26aa13bc3691d3508d64d486b5131e08d44d489ab03ba26b480f89750d6a263c4cf84f5094a03b46d3898104d607420eec9a90d621adc4d781dd131d098e3618e2a82df1a6c329816e84b705844a740e586e6378a039c0e500e508d60af894e80e701cc08a422d8c5206fa10dcddf0bf6194c31481170c3108361348edc83bb3fa44d541b79c7e26aa0ccc1b70e8e070a0b5c68708ea3da41a38645098613042e485bf04c6049418f862f0d4e17d404041278cbe1954011412383ba065a025c5ef05ad00ce1dd83e9087640b2001c2bf0096000c481803309422452019c04b057e048c49880331086240c18984e1057e0e3c1ca80ed0c7211b43bd8199076a24da091c2bf0096204402582bf0246049c02582bf11e600cc421890302d606640078936833304d41ca83930d060e620b5cd7d0b5e3c2c318838f072a0e4c3b5877b080611b4071c09101d60252019c2bf0096240c0af82e111ae204444d80ed01c624c40198d7d090217442e7885f013223ca0a6c50908760fa415084d5047e11540584033857e012c481838f072a0e4c7858d7d125618c42d785cf11e6049c201803308d9038e15f804b1206000c25080e31229050628480bf02b9038e15f86b3025224da025c0030096144c252814109ea1a0c24e86b501c6057c41b8363063603d407d822d1159050625284a31201038e25288cc8097000c02584a5122101fe01c844300520f6a025c0030096003c03f40a98142029400f400f8a1613bc34381991e1635f431481bf0c7e190c10481b709aa0e7400e800f01c602a404a407f9292243424f83e480b30ddc0b6404b8d62000c02584a5106e057c35883f7072d012e27b868109ba04d410d86f3028e012c15f8165103e128c064880a809713dc0a382bf061e059419f82fb1fd237844414007882a0f6c1d481708007096c02586b104b6012c0018007123a016441d814106fd016600180070096096c35a815f11a1001e12d804b00b201fc0af8007106e0dec27a838f072a1364785863108ca1df43ce8517029a10d41fd400782d6362409a84f50d06241c80f800701da22820b5c141026a13d4341901f11da225c0768006828304d427a8683071e0e541c984db0e7e1dec3cd8f0b0a2e18c421a8465100d01fe02c825b0096057c427807f11ee2064282813509ea1a843418395072624f40a086f30dca13641064141846a0754055816b110d01fe12d8135009613d434183950726136c39f879b0a2e10d440c405984b6012c0a0825b00961ad4025838f072a0e4c02c88c709b63c2c6be86310b5e233423287810ee20ff421a880280b300e446e404b84b6012c02c807f057e407c44d82f105da09dc46b4059857e24c402c807e8107069c0114059857e01640af884309fa020c13bc8b502370d9404ec33f1d35020e09a82bf072a0e4c71586f30526240a02cc2bf0139012e15f804b11ae046c42184fd026a1a0c1c783950726240c35989311e1624ac3188039024e09da025c2bf0236210c481808309fa04d434182bf071e0164498804b09fa0afc3bd8db31c5622d440881d51ce621f202cc3950726138402c83d082370afc1f383a5057e0fac1c4881102360afc1c78d7d1e1612042e885cf1ea2217c47980991a05046e1a684ef057e0e3c6be8f0b090217442e78f510236217c479809919fd0e2615f838887d704ec1d243d1871e0e542708466874b0afc1c7890302be235c170889b01da1acc49884ef069a02546be87f11a6e046c69e43898d6624c2023c4ef008d096e001825b07120f441d288d11fd224621d2c0c907490f461e883e5923a3b3449e43d1857e0f4435b891487a30afc35b83b59d9a24aa1c4c00304b6252440f82bf126e)) (q (ReplayFast.packedGroup 6 0xdcc7c1817f01ca07f40838284867303b4178832d049e0d4c1c1874d1f1e1bac82942df87b6010c1f041c38a0a3f7c32d82df0d360e940e1423984ce1882003c4a9087e14141dd8007006507ee3588b3083a31294502414d89da05320dfc12902c9066e0e8816c82ef1adc5b0415d886a2c92085c4ef0cbe06fa05fc4a5134d023e25289a4807b12a401e80bf0692042c11c8144807b0ce4284834902ba125c0fd803d06420f0c0bb8145011e066a01ec4c300790e9618f83031ffd06a61b08a74821703c408540bf813e02fa085c10b020e06a21ccc2ef05e22af208cc32102b903ce0858107023203ca05fc0a3017d03ce0838349017e03cc04f8145098a023a12cc1d704b20e3a1cbc0a3030608421c7c3490a4905de04f817686eb13641ba40559fbe063c32f85f700a9063e08b818f03690e2626c84db13f10dd626d8b5086cf27dc35889f485c317f470d42cd94360a763588a18852726e435889b6840f1a84070901713250746058810b035302fc08c82e081c3038435b83de81c3265c358899481b7353c3ce401d828605a41a08f0f02d2036c0a1801d09de37cc80f8f3304d606a206dc14302d200741a080db06ce3a6a06dc143012a03840b4801d1e1613bc06d8f1f03530d0476e8305053a01b2070c16904d6007206fc30f015a424200ec0df0286007404a816902c60b34277834101c6407c6f98f0f03a2156418284811e6603840088409038e06a42c58e612081037e0a1816909de37cc00e8095040e038c1c382cd06821a1c12f8201065609bc06f901f14ae283455081d316fe2b7c199802081bf05a40a184ef070e037a00ec169003a3c6c0a1401d81d605a40b182cd0286038c00e836b06ca1204682901f141a2b7c58680691b4d03866828293141a0e246d9879b054a145c034c4a516cd007609d8169028601a41ba84ef06821a1c80f8df30b8a0074706843b0b3d007600e80e10a410dd6071816902c601a41668481141a295c5aa83a315410a4e1498b7680d305a40a1826500d1037e1a0850b01bd0b360af816884e702640768d4e82f303b403a416982d20b340a1407380e608f20b4c16902f20dd20b4c169166a0dd40b2814304e60d2e05d82eb8bfe110c16cd041012509ce0a185b516f60d5c5a980e300ca2b7454f82d914aa026417882219f0a1d2c388904b1ddd04de09b827304410b6680b814282d30dd40b481798072050a0b4c3750286038c2778d7d1e16026c2d7863105b21ad41a584ef01360bac2ff8de116b2296c682838f142210d41288099012605e40b442eb89de026c049862905d50d2e0a180e30b6a2d6421a8093203e00a45b48ae3028616d45ac80e314b6026412882f101da353c36e80d900f206ba16cc14309de026c0718b21147e10d404c834b13de13dc78586311afa16bc16c434b9642038c0a184ef013628fc04c84351e1618c46be85af0b6a3c5c16cd01f15862cac26d8a5d01da145c3ce876d0efa4122152c4d909b62d220bcc443054905de051801e800705dc0bc8002848f13bc116420581da04ba059c34b06e6075c1ca8687016602ec7c1820505b2028c1238029012a05fc02486430bae15c21bac0e309020dd41c9c393166d014e17a818104f2014c5af43938d6a2dfa1bac37502c9014e02987dd1b760764077801e86eb16d40a143319ede17f41ba87e70d52194c08b40099f4a35d2001c00900050bae5088aa516b20e8c52d42a18156057213dc5af1df5050e0a1827b0542004c1758b7c8543058c009414382860a841bd80131bc20e4c19843958d1638421c7c35706aa2842001c0030e85002600180088287004c150838f02850e4e0b082ea871f05841bd82ea82870a84071814300250cc63598b7e828705841988a0d15420d7c05686b3049e2dfc12b814300c10e361348faa841b0cf41064389998a38ac53c437f89c218e468a432981320c9e0e9824d03ed0ade12681d3056d0c6e320864702e10c4e272844709563a3a150c01302c60a8212ac39f04a90bae25583b88543004c59b84e9054109ee0b08012846b0efc2f0401384f62de411a80e30026120459a86b31eda2dea16bc36f1dfe0bac0cb84d30652346a13dc2d7046a004c04e8f6d053d063612e81d706920dcc37e8c67031a043c12182a301de36f413d84d10fd904163e9834504f20bdc6718105063a066c17dc13d03c90b5e009823505ae2df2175c1971f760b861f88d1a85af2ce435a8f6d17010aee127835303a63e9c7c2429f8d6e2cda149c43516a908d60af80138026059204ec6b10d6e2cea009c09d01c6120404e80131fd22dea04ec013013a08d46f08b7e846b02740098a0d16fe1564124826501c62a8452b821d861e02b41af81d30dee1c7c6d2822a813b027410e422581f608a204ec36701390876009821d044a09ac14980e3061e08d426e833f1dba36cc3cd86f50e6e13dc7f58e9b060a2c44190829f16b210d428b849d05ba19ec571864b04a508d619f823505273fa4552423581c60c3c76e8113015a04d43408feb060a296c5888337049a074c07d82bb1aa108967f48a10843b004c7f48b808027038c11a829316f2120419f821d153e09a4505836300ca2b7419382e91dba2c2c095902904e21bd439b82c9032617fc009421d84d2019456e833514160d8c341833f03aa282c09a8edd1616044c09582ed04e2) (ReplayFast.packedGroup 6 0x10cc78580930c7e190c32f83c50bee05cc2138593011a133c0378edf0935014e1a48052824f0fcc0934049809208b20d6c35d035908660cc8e2083fb002400e41fb865e0c320dec4a31b1906b608082e683530dcc151413f89f604fa0bdc127021a1ad41888b62824f00dc219815d021a05ec01b8433024e1ad40bfc435137105ee08686b5006e10d42198043025226e20aec4a907760f6c16f83af0ace415c0c781c50c410436288810d02c9049e1dd84a90cb60be47c784551f8a40ec0bf83b2821b00dc219810d008712a41dd9057024e063c1ed81c50086159c7e041278a120eec254842906e205ea086c15d1325037626d84d9169902ce0fd8b3280ab2bec3588af8806f3d7401b81290166038201bc0370252015435a8971016702cc06e4055825200dc1a986b500aa02ce08681a880ab002406e898912c6284c4ce82ef065e136c1c180bf134e1d2c80f8f0b0efa25f402a863101da12ca01bc037150e024c4b3865f0bee0f140de80dc806f00dc2da834d1afa3c2c2b280b30b7e06b41b78ee31f620e540b88081024e0f140dec1a70b2506b6785863109de03744bf898b12b2265c1ac84db03a61a0c23a898d15ca25cc07683330ee502ce6be8f0b0aca0d3427780370d0e14242ef847507de16942d48aa709aa054c0ac80b30353198c7c7405592fa02fc178851700aa1e9a0bcca890d622a2a06ec0dd0352002476681ad049208943588179049a2a2404985f71f3105e600480dd03523b340d682250d6228cc51d8a4509b605e20d6c0dd035206b40fe84f50d62086404c81bd09b614140498d7d0bee0f142d782210a2e127403f42218f3a3c343d041bd8132136c0de86df0f42145c2528b30843306a406e81ad03fa2a0c57881d31d9a028c27a8093203e197c2fb83c50b262d2c58f8abf0326129413882ed0a2e0b2c3cd41fd9d9a2a2c59481d3013206f436e8711056e2d1c80f8d7d159616bc19981f6835b3b340048a331476291c26d86b1148a05e6049901f1e16197c51e8a270c62129407682ed035a04bc07a8f8e81bb06a40048ecd1a721ad435b81fd01ba0944127821881bb34e40bc8221013234e480f8d7d1e160a0454e83990b5e18c45398f8501da0372140d01f1afa0e642d79018844334e451c82ef203e3c2c5298a310c620a320bcca4d160a0cbc17783830e961ca480f8f0b16a22b54318817883fb3b345b28a67163a0944197809905de0e0c3a786df037b07f406c41a9801208841168511037e0a1459284db037a1a0c0d48a43150e2bdc04c81d31afa3c2c2d78645158e09c41999088837b1a1c00485051516291c1d189f71afa3c2c1a684ef0062191431f81bd041216a42d28aa705021352142c511037e0662110c0090a2206fc69c81990d6a29945b18aaf16360264177822085030564059422d950e0934521422597062a2a024c95f04a2288a022c1910092011404a419b83ae066a107ccd9011e0774358895512f6269408f898683bb255c4d3897d023e2622047c08f0d6202fa021c043075d06b637486eb0efa1e7c25985168357018c6ad8228833706ac1958281035a07720c7c67d02ff0f6c0bf83e0830b1ac45b0417f808633a2085cd9b16e1002601b800902161ae20aac5050952110c1dd861f0c4210542fb8116829f274435889ce80c713dc031830e80bb1fac02e411995361ac454e4009801200dc1808119059e00ea004c037067a3c3c28284a90776105408c8037029e12a419e8edd0d72002433e414f860a00da08cc265006d03ce093867a81671344316832a806f00dc05990171d9a038202ac753070500de059901701663eb401b8f5c807b2b2c3588ac8806f05fc01b80b3007a015421a80a3964e1ac459440558a12015405186b116622b2407684a508860eec25483e107b6350c01f83ae81472ccc5a38acb0c72129422183bb095210543248da080ab17341a4850904ce0e5c0c28fc101e6046410740378166405c0598fad02fe1adc35a80b30146287401b8aef06aa0d0c27b8b6509b610d45ba84a50452145c07a879b1b66053c18780ab156201540eb86fd04ba411201bc6b502fe1adc0518a1d01661adc35a8b6509b610d45ba835509ee1adc35a8155163a063c55881d704ba17fc1b684a5048600dc28b418f86aa093c116415586aa03c6252822481cb0d5407240a38d6e05fc35a80b3050a2bbc01ecfdf072200f432f818f0162066c22184a902aa05ea01ec391014602c401e40a39fbe0d0c28480a301e205142618339031e0f1424d815319b5063e0c783ad03690ce62fb8171075a063a142c6b70d6a1bfc5588353049e2dd4116c32d05e20e0c3a686eb094a03b409981fd80f20eec254905682ff3b3405940e5849e0392059c0b30386264c35a89b9048a0c7c043865b02fd070e4c986b7136d06660fe86b50d6e2e22059c0b30bb214440cc81bf03f9066605985d90d6a1adc5c4866902521efc1228b1914322ab41a7824f061e070c6d98aeb0e920cb47f940b3833202cc116901f03f908b628881be83fb2d143588b4283333d74059815d1696066435884f516862b1c597810b1e1618c407684a50a2e1e743be837c833304a45a240b381661adc35a81c3203e2e220bfc48d033208b2072cfb9061d02ce7ae86b70d6a04a45768b7317121a1c277810b091a3c2c6be8f390b8e129419c8aaf0166)))) (q (q (ReplayFast.packedGroup 6 0x136c11280ae81f3128c26d82a3007a038419984350132145c3cd879d0e661c440ee8b470b6e03e402b41dd8d6206b457c41b58062014c02f815f1e2e136c15c801d094606d434384ef069a024c6be8f0b0cc216bc318802d03ba083c28b80af0f3a25cc3b6809908020f8c28685f70886420a107c43303ef17dc0d783bd0c3e06ec2c940af8c62128c26d85170f3a1db43be8411015e26320eec959144e28f421a81ec836b00c4029805f02be00742518f1709b60a8c01e833301c210d404c85170f361e743d087190e221b7c17e809f02ea2d1c2db805682eb0384151843501321ac45448361049a074c22181f101b207dc0ba80790b5e072c363861880bf014c02f8f5c830f193c14a418183a61cba02fc031003a128c19f8d0500be407c01a83010236044c0c38211043e060421a829d02f606d407e835b0de6269c3ef90471442364a0c3c11b006a407c358826b03ba273c4f3829d1386093408084350886354a02fc05f0236024c29980451e160cfc182826b030e36a40368d750b160a2202fc031003a0cfc682805f0236060421a820e8303084410f84a309b6145c3cd879d1b661c441828187030206d415b814e8423128c26d89c512c6084451c41b592ae1c8c4b8405f803a128c19f8d0509b61ac401281b50f36145c21a895512f6017c4c342258a2e0aa40d6420786760092102c6451ed20bdc2e485bf03f3030c33b418d8e62081202fc64f04c5015e54582251d71014e80b80570062057c78b809d00be07e4565818d00a6099c1818d7b1f2e0b740d2822e83f32d1c25184db01c210d428b879d0efa02cc0cfc6390821017e018805702be02742518f1709b61ac402f8ac9040e10d428b879b0f3a1e1c3be819f15f2193c08090390165067e1a480b50165017e10382670d62128c26d84350a2e1e6c39981ad15f21e743be87e900be2a241b080b3082218c417e867720423e6202fc36f0692075c02f409d813a2ce202bd0170062341426d851100ae004c25181f902ba2d1c07e8363033d07e610681f9043f128c26d8a1d163a26ec108c0fd06b610d411441f9841a09a425184db03ba0a7421a85170f36361c0da41dd8946136c07e836300e208a437c8433086a1fcc0bd81f903bd06d66d9873300e2279c0d689da82971be43f981de80af00c468284db0a221ac400984a300ae05740da834f06be2a2c0eb825d0bfe265c0a58242836b03f425184db033f08a40cdc43501c1015e1a48f0f0062083408982690946341426d819b086610d40bd89570202346430f86210dea17dc2e686c5036a077418086410cee015c4d3419b841a128c28b879b1b6606044f481011b0e0c144ee82ed04d90606715892d1eed052e05584350296145a024c0491e6d01ce1bb80731d29048e04581e1002a3a5205ac27905ea060415784b71979020e57d810105bd014e1a4827905ee0dbc8008fff00a635ec3458082815f2bcc51e8661013210041f182fd034e14343e382e4813f0bf4130819f05b602bc24c81231cb9017e02f83950b9a045c0878d8a80bf09740eb836f06920edc02f809f03360cac11e80b5043d07b607681bc83b3084c108832503b2060c0cb82e28347128c7a441078c2635f201bc1ed132500c61738037051a0dcc288822d00120be43438f8305a6041c7858d7d069a190c322863f006210840d142f982520862173c0371da20a3216fcafb1666081456542cf84c2186a165cb1d05de08da151c2a3148e1adc53342a38d6a1ac4522420585da081214ec9570d622552146c511045a0592142ca650d6a290a140c2610bf23402116c05b006d08266f28a6483db1ad44dc418f92fa1ac44bd417b93121ac44c3415d86ce1ad435b8a1c81e313dc0c740518f3636cc7158060806f00dc0648051006e03c454a86b109ea2a4c548834102e62a3453584a502be271c08f802514ed03c602880f102ba2abc26d84f515321294004896d144610d428b80990f3a35f4785901f0eda1df42d7863114de100407684b882bb03c401b80930cbe1ae2078c05102ba036e55786b11559014601b80c900a2136426d84d7006e036c1a0847502be0dd41c48b4d0136009407840db8ec6014205fc26b1dba2c0a028c0370192036c14080bf006e036c0ae8051074605ea028c00902fe014403181ec817f036c0ae817f045a1a1c004803709de057c6be8f0b203e336401886310c7e268c05f897d0a0a145c10480ed0f3a413c26a422d81b608b4140c15d16c508b600480db006e0574149817b074629920f6c15f138905ee0af8a1a81b700dc35880db02ba2d840bd815f13f905ee5a684a509ea05ec0f68b00831f129408f409786ca074c12683610d0604d40ea80ad0dee025c38f8333044e2b4c027c193009d05ee5a6811f203e2b42078c13514922bf45669029024e1bca06dc0db02be00da06dc037060a036c21983bb0952063a06dc22d006e05740bd800906c213d46be8f0b203e01842d7863101e2254c0e88a051382276404c824d0a2e0bb407680da845b00dc0f6c6630d7103c607889a3074629420bdc0090d621a841498a630746057c14e415d82ba00da0b9c6451fbe3da418080810cbe19da0aec3bb0952110c182818e824f0d843418716821b13bc0f640438886010a046c44302b901be2c5861e806f049c08680370d6a1adc5b08ecd16c900de0bd8505006e) (q (ReplayFast.packedGroup 6 0x18fc80783170baa012c092904d004503e60d681010942063207bcd9f1cd903761788dc5016901161a684ef1b2a0112040c2010b5500ae716802b0c7e02042df85c91a920c141358da901ee163c30f851b1bad03660a58d18817f173431040b982e2187a051c2710205025e7e381a8810702bc017802d012e2c0404180a302be27f40f786f50d8a03ec2858dc10c963dcc5a640af805e3db40348f5c814705dc592409d95a61adc55f40979ba200ba041c031028501a67f4802f805e00b45b1805f805e00b402f86b51649017e0af8069005e00b402f8f0b203e27f43188b4d01ba020c5684069805a0614017c06906ea00ba034c02f00d2057c35a8b4a80d300bc26c84af005a00c41528389094603f41b18e250c9e2bf435a811b169500be017802d012e13bc04d8a4d069a1a64318803116b201a40af847516522b545a882f101da10443c287530d96015c03a8a95013e2c12034c09709de0d3434c8631006200b40178b59140201a45948cd708ea1bcc56a811516a101a6017802d006201a45ac4097805a00bc5b286b7165200c45ac815f00d3267419f84a3140203f40348ad5006a0c0454a806306be0c3c21986f50d8a2d4482381ff0c960ec433b863106360a3c3ed861f085603ac0a282691fd901a60348025160901a60788b50805f00bc80f802f069a13bc6ed85bf0b921a6431886b5005a00c4034801d012600a40af8abf163e03b420881bd0ef610cc39981ad15e2030c0fb4069805e13bc1a686990c621ad4016805f094601a408d8abf13d62c7c041c36301f101a603489d513f2277c20881ad0e761e12034c0fd00e20d8c0418acd00d22ad2041c6f50e6e1bcc3be8411035a2bf202fc031003900be35886b5005a00c40518b570946017c0af8035060227fc0178a93133603f41b1820d14962d3c04b864b208d017e0af802d15a600c45ab833f13fe01c437a8737035a02fa017c4a3010601c435884330df22c0c3f981df0bce09ac30f402d8062136c016837b0d6e00bc057805f1ee216d43258b7d0d9a13cc25180610202027428b879b0f0e40e45b8409d8b6a0272057c6b506f614441c9821909de3c2c23a863115da2dcc076817f037900be016837b0a2200bc00c80ae816b0bc41968382815f00bc01686b506f6136c018805f09de35f4785809b0c62024c80f80290a1a05a425180af086a02d44d3897d01b206bc076878500f21bbc09940af894613cc2fb85af09b6145c3ce87a10e221db43be86df01720364128809901aa08842008eef015616441f180af073610b206cc9a7082225f205cca310822294a05ac2f112f900be0178f6d00bf00b41bd8f5c80af0cbc1a981e6805f00b41bd819b005a1ad435b80311702015c50e84a309e60dec26d85170f4e1d4c02f82a3005e2ac404f82cb01c100be016837b00621ad435b8b8100ae287402f82a3065e128c26d84f30a2e1e9c3a987a10dbe1e743be87110f361e1c1a9824b03a60e0c0708b75013203640f8811d0b763dcc311802e80bf1ad435b8b810946136c27985170f4e1d4c3ce877d06f6017c37f8ab106a603841278383065a099c2218aef0606360a02fc34905e20bbc5778b1d016a2dd202bc37b09b6066c09f402d806200b4028805700be16d42778f0b072611d43188ac7165e03b405c81bc80bf00c4016805700be144410c80510d9a01840808f710c96128c27984db038610d428b879b0f0e40e459740b9886a264a02bc15f00a300b402b8051008e27cc016805700a2011c6be8f0b0aca13bc01880b90bbe169c2d28689166e128c07e850b1b561a9c26a834f0c96113c71240b980ae091c028c02d00ae01444f9803100be03f425184db1ba22bdc1ad8229013b10d40e14051806201445068a191fde14d404e8fef138216dc25180311ba2044c03081011ade35ac1ec83cf07aa35c466a8d67167a358a028c031003a014421a8dd100c2142c6e0864b06b60a544d140518062014400e409d886a254a02fc29f1671014625184db09e6145c6e8805080af00b404e8b4502fe00c402b801d1e1618c41a6805f1a0a136c28b879b0f3a36cc3be901f0172136c7bb835f1e1e02ba04ec02d0062015c00e8f0b0c62017c68284db013a10d44a98683026a01c4379877d134611441fa86e4813b3c2c3188083203e027208ac77d082103e6076828e817327742088a08815f2a742088a72813b27640f68a04810703f41b1822880d3193c823405f894601a202bc0570a22086419f82cd0062014c07e84a309b608a41af83631e1e2aba02bc4350525014e12d8b7e805b00b47b6851102ca3fa4016c4db0062014c02f815f1e2e00b480f82a3013a128c07084350132145c3cd879d0f0e1c443ef8303010602bc5a383370b6e1a4c02b86311f0617fc130831d01720452057c6b115f204043278f730165020e80f80e1054610d426d84a30a2e0c0c3ce871106de027c0598083168e0adc545408388a2136c25180e1086a145c3d086df0f3a1c443cd87870e320a8c04c86830d6205d4544830b049a1cfc28680d508860f8c05584291dfe0ec407a81fe805b00c4029805f02be3c5c26d81b502d2128c07c868709de024c6be8f0b0b5e00b428b879f0dd6020c0b484a309b6145c3cd8787015e2acc560807f8202193c81c402d89de0d346be8f0b005a024c10783bd0cda01fa057c1690946) (ReplayFast.packedGroup 6 0x13e80f82870012013c6f08198809f0d141438f0f00110016143800901760144002828700120d1406c804f02be402403840738d6a2dd2038c11d1d2a1ab4181807100e500160028051a03e020a002c303010a0a1c0048373009e1f4c02880f3000a068403e81cc81e7191c320810f04860a040ce4051868a0dcc01d81990d12014435686031ee23874195812501e606247f240f38c8e05f43564005863a0bec00240d984f20dcc1a28105199a062a057c50d1d0101ee1e9859280e70dcc118823318ce072c0c4817c80e307040e28f1080a30c9413c8072809f0dcc1c887d3027a07940a0401b89b2018a004c0f300120054000805100f609246e8901f010611c400d8207059a0a4c1af8f77015a082403886f703a6192c38f804f044d01460798001002a0024057811906be014480f8083087e0c04135810b0c3e05ec2f3831b01b219dc14b89a68233407c04180af00a20a74085c4ed087e0fa4180833b04d63a6c31083c90c3e0c7c19185cb063617dc15986770cfa06cc09d8425081e0f5c06040e781ce2c62057d01f00a20b342388113015d039e3588b1a815f407c14980ad06be3ddc37a86c50dee1c7c37980fd0602361c10481d3049a00c411380710d46042c09a81ff1c160b041628b89181638d2038c35f052a042a028d01f010613b41b58e1d08e2046a00dc27906023ffc1b2833b03e64004061801a805b3ddc37a86eb0de61df414a864b03463bcc1748d248013002480f814280130144016801500e20022018c24d1cd90026064800900620d7c27b80af0526331405682090dee074c126871f0456179c01940af810a00c2028c02d00020144038c00700610146018808501920b32024c33b01cd00b6038802d0002012403880af00a2046435b8b56823305ac35a8b5880a3014459040af806201c60b480070091012e0138618809300540008049166e1adc80f8b7c809300c408e80850cd209141a7807100921adc58c84f700960bbc07d8dad055a36cc075874903e6015c5314049810a01c408e8245010e19a457b85e7069e07bc37b871f0012264c0248a43015a39b2038c9f30d6e2862034c4dd09b22dc2025c4a516e10056034804b00e229c4358801480e301c4034804b1b1229ba038c04b06f601a4000805114d5012e0348a690d6a1adc5378a7314e2012c057406981e60004038814f0d62048c7f48069154a137419d802512e203f4251901f06022a040d5835b086609ac30f811906363b5c14a40698246001c034407181e60004091814f00d2407c7f48ab1000e2a8c03886f50d8a407c19d8153004a29fa0a9cab100fe04620a7c123203e3fa40a74123a03e036c04180c906d613b470e811b8d12142c1f4816f09aa0b542f940f380023d72077c17502f1039e17f826b20b500565378fe914e5004e0168ad080030054000801302be3db456340a98bb200ba053caed0d622baa045c24d1459017e6c4802e802b0004009815f002901060e380410c55016651786b1146100fe25480f2802b2b1c565805f007200f2000c001002a3fbc05440158152000419d850f06ee1a2406482b503621ab40b78601024617cc0c4838b1bf2379c01f8058800302a47b6850f06ee1a2428885b505f2046c00a8001010500562da8015010500061a287d307d213b405381f309aa03bc13e80b1073a05b429b864119ca17843e7841300020c0c15840158a1e0fa434484ed09aa0d141bb827d0656005474a808b0d59005607380150eea0e7208ec19909d605da054c15f005e02a41a384eb201e05da054c02f01c2066408e802f087e0fa428687d309da054c2fb815902fe009c34584d508ae02c411a80a882ff0c6c2fb85f1087e0fa42768927075205c4181868b036619da0acc43f0a1a1f4c2768345028a3d6c2cf80ef0c2602c42f083cd018104763e9811d0331054e27687d3068a14341f4843f02fe419413e80ef028a05640a980e909a20cac100861882ff02c4832411d9fbe0e44284811c82ef11d40cc41758d6a1adc558414b8b6a00ba09fc039005d04a635b8aac82431ad435b8aee80331adc575401380261adc1bd85110032046c35a86cd15da02140174019815e00e436686b515de02bc13c82f70fba0fa427682f706de006418d831d0cee19f405481211fa900667d683e9087e143421390650c320ef42a2802680271adc00c8013136e407c4bc401382ea02bc1bd851112de261c17780e102523dc4009864b0946040409f86e70e9204bc02b80eb03e6258209fc7871ee6269200cc6b706f6144409f814b15d61ad400c8aec8297407c1bd851116322ab41a8824f04320be47b880130c9613cc251817f08a22dc209fc13f0d6a052c0ba8a70829702bc0428f6d156104fe35a814b027e05d601c80ae82970d4c057808502961e9c3a98f6d0d6a0dec58e82ef1f0a05da0a5c0af02963db40ba417f85de040423f878f0ea61cec6e64175810a1ad458e817509b22dd20bac4a309e6021435a837b0a2e2dd4228817502ef3eb415141758866040417780570e921d343c386eb08fa04c41d880c71da6179c15d414b86f605a47ef850907221f4c08ec43f0162047475485e10b96080a09fcf6d15dd0476276850907d202c47ad8429078e02a208dc6cd043104561388359057a1cd2081c3350d021f7c14540238b0e008a03fc4f900fd012e27585cf08b2))) (q (q (ReplayFast.packedGroup 6 0x10a009c0050012003e0008007001e0062004c009005e00e40048001000e0046002803c801300140ab80130002001c004814303fa0b8404380150bce004451786b7144d00260098009086a006c00080070139006e2fd8ddf0c52194c0254009800e00dc00980090236001c00d86b702b628bc04c8ad2803700040038abf0746289a004c4710026001c0108331002a002435b8adb00a2006a004c001000e29b40048ac08043001c01080151eb217f410a8653004e0b3a010c0130002001c0108063093e2b6c35b8ac08043004c18786f9015a04d40008007096213745648a2f002207ec2f385e51575004e0028001000e25cc35b815712f5004612680f68003001401080130022009400383411e1e0002012c00713b1004e0088021000e029c4ec86ad0c1a0002008c02500221764016802e802300941a08f0f004a001c00a8045005a0c1401281470042001c009801101b200fc00e402d808e00960108007014e3fbc0108007014e00dc0108007014e00b4012808b043900de6f08014805b001c5164025800e25e2010cfe900be00147f48007005e008401a802480433fa4003802f00420e3402c4021800e008402d80148043078c7f48021049a074c187835f015a03dc37b85e70e3e089c0c9826b060a01040824025800e02ea010c18f000f008400380f3004a0a140548198804b001c0798021033200bc27583330d0e00947858631005a136407684a5009e094401b80530f0a10442348169089e1424217405385e20e02027c021000e03cc0cc834d005a00bc0ca8f0b0d0e2d1401b814d0042001c0798199005e13ac343839301f22bdc1f4850d05fa0dbc33087c7017900de0108f5c80670bf40fc402d8042001c0798b2f0d6a2dca012c021000e03cc01b4021800e03cc0198021005e17640af89c100660084079802f0bb2013c1438045000e03c40088a36804300cc78586310682001c079828703c60114017815f1e1e0044010833300c207445028a1b139a09c4176835909b203b43418180804300cc14381e3008a03cc0178011000e0464010401180220c140af83650cc2069c05e8ffb0716019c13f803f0221008601983411e1e0c146be80f3005e17140128f0b0aca001c5b9802d03aa367c010402581e6001c019815f12a60094078802f002203b47858631137226141b186610166375c25480e28067001c079802f02be0b3427b8033041207f40f98f95094603ac6d380e68067001c079830502be0b34149833f1e1e036c18786f50dd61bdc38f835f015a00bc276828703c6074c12680f7044e179c0c98055086614541f48033047e014c27180fd039601e406f81090259015600380f3060a057c166833f1e1e036c1af8293049a0c3c37b871f015a074c113819303c613dc01784ed01ae02dc03c8091028a072c78f82f3093a01a40314021815a0d84199824d03a60084137827100c2089c1b280c32101013e0038a50805b001c54c40259346001e00380f3005e09848064007800e03cc7d6802e8013127c031400781e60094003813f01dd001e01280f3000e04fc151400781e600b409f835303a601bc126802501e6020c17880b501ca13b43a5874d0ea20574388877d0dd61e0c00484d9094a03b4099843f000e05a427984510a2e119c066839f04f62d72016c0f3027e01bc01280f3050e00bc276804f06c2002453680ed07d200b40ae850d00da17042e5800702d203e402a80c31ffa0bf433b406d81e6009401783e9087e13b430c8edb124e02940508007075205a40b880f900aa0dbc0cb82fd078100b6004802f049a03dc01685e70066050a027c0f3004a00bc27681d300de09345a384dd009e057400484a501da18e421f806d0b5e0dfc69187e301221dfc12a859e80db1434079802f07d210fc27686191db6249c2f885f7014a0ea40b8868b052206cc33a8283079602c4057404f89ba03cc01781d3049a04d4027830f01ee1bcc2f381030b5e41da012c0f3005e0a1c19f84ed1f5a00940368e17087e3bec799859e80db0c14135806d038e0694805406f81e600bc01c80f301c2057c079802f07d210fc7d684ed011e038419f829d19b20a1c08a80eb028a0294271826b060a00940e3806f074d045607980e11b4e00940bd410584d6186a079c00f1bc20454288812102460be40b48f710c961b340e1812501e6093c161810481e7045409081250a22048408a812305f205a47b8864b0d9a2bdc138810105da0d640798b2e824b04a454341239eba04560af8fef008e378408a40f7861e02b41af80f6822b3744064801d0242018418280c9022613cc2858dc10c96098c50c89c1139a1a0408082ed18120452090cfe90241039619680e482433db47ae411d849e0b0a072c2f101c9012e21f804a8237110c10d411981e20182087c0051c11010e021802e82170014563401980322b1a082c2a715ed03ce3c68f7281b32bb456c89d915720d840c340bd85c60b9418c81a7032902ee4ee86b113b5002e1d380411a4206440058dec807b048401e40b389b20a3a021c11d158d001e0038042811b001c046407385fe01ca015ccd100550216270819e809f0d54027407d868233e2039c265017901c61258136807f0d042ea869d0b8a00fa028cae1093e2b6a027c36306be2a2a01ad0090001002605986b700e50016027828700121444002803502c9) (ReplayFast.packedGroup 6 0x57c05390290df21fcc13583090086003400880570d6604240af80a7022a009c81486f50d8a0c041a28e9b01ce01fc00e8fdf064201cc03286f304d61f7c32586771f9e18c46c980190209004680f800d801a059400681090022015c01b80268023001c013400d80220d9419f8132800f001c34780450075001e01c86190d1e0114002861f04c200ac02480510b7e1a3c022800519a23524343834d1e16013431f837900b2025400681e1000d01665ad808080a31a3c02281610009012601c85cf0c3101161028d7d0ba2024c02285c90b7e030c01c82fd034e19ec0e3807b039500e601c8f0a8077111400240398c7e190c0b8400f869e0d441ac8109001e00ea012c6b300ad006621f80b8802b004c084803702c900160028049002a006405385b50086045480f8131010e039c07c8168803713e40374019802a01240028051003613bc00c8025023e02a42da8029809e03cc05e80de804b009c0128165004e16d408c80b50e960bc401c8d7d1e1616bc318802900c603dc13980e080533c2c3188d7d0b5e024c08c80b50e961ca438887490e6601d407580ed012a016406b8091035a3bbc0b48f2901b5009600980af011e03f42da82ef00ce08dc3a4874f0f0e1b7c04980390116020c014809900fe03540b4843305a1006e00a8049000a009c00d802500c209441a5805e80c3004c054806100fa04fc2da804f01f2037a03ec06d04a2023a028c015004e405c00a804900a202ac0138217020e0b6203dc1bb00f501460b285b5004e04c4055805105d60092030c0f304a2018a028c01300a203cc07e8063023202d43a58711012600e46be828101ee16bc1d0810280a305a408080510c9e00fc033804f1e160cbc138811901ae18c407680dc80a3011404980391e160a040288d570cde35d2028c3ab058e398c04a401580920014078809d00a2015c00a806900fa009c03080471ee23dec325811d0215018613882ef004e193c72c82c30bce09241278251021601841b982cf1efa075c04b4049800a01240af805080fb04c405d4049800a0124009815f014d01be09880e28093009c0db800500de01240af80b080df057c02f4049800a022401380491b1201f4037408982be02ba03ec09902be02ca037c00502be0ccc1768027009236241a086871afa3c2c2d785bf00de2d6c2108f1b021e02240e9824d064e0cac3878385070e30ec61e870280df3c2c3188d7d0b5e0ccc176827106820254075829b0e5a1c541938f0f021d01261a08277014d001601387d9014601246c4807d015a001427e8e2b0dea1b14067808300fe023403740cf836e13f4067812901b5033e27e82630c9638ac3798135024e044402c4005822a03dc08180fd03aa1bcc38890171afa018c2d78004815b012427e801301ce045471586f50d8a01fc0b980e280fb0c1403e404986823c3c1a0813504d6012400980fb1fd6046c0778041015a019c067814904e2405c25a86f3057a00fa07dc14701f6000408680ee8093010c0248010814705040788057002601a417684fd04c6192c05186b9017505067f48046815b010c0568040817b03e405e41178212027401380bd002601b406f84ed013638ec2d785b700b6110c11c40bd826202f204bc3730692096404b8116827f04c40b4413d8d66035a09bc13700aa0d84027413786ae0d4c02041339d36009a098c08d004d04ae3418681008d049605f80b8823f004c036402f81ea00ba007c25f04d6058c00740cf85da03ec1ad8271002238ac37a86eb0e6e0b240c9811f026201e4067411f824a098a088c111023d033e2778009003209ac02281c88023057c0538115010e004402b80e7019e010c27e812984c6047c092c64b022312746eb40cf89de07ac08684f1003a128408f401182be029c08a808701ce0bb419a868104e203b431c829b0e4e1ccc129864b002203ec6d98e2b080e088c2788043019e0442091c5670c410486211861e80030004095411b80021b8a08cc0011efd04560008982822300044b5410f8002272a085c001155104260008990820b00044cc4103800229ea07ec001156d03de0008afe81e7000457a40f180022c52077c001162d039e00089a081cb000450140e180022c1a06fc0011659036e0008a9681b300045b640d780022dba05ec001166902ee0008b78816f00045bd40b3800227ea058c00113c502be00089d6815300044f840a78002254204ec001167d026e0008b22811f0004515408b80022b3a043c00112ed020e0008ad680df000456e406d80022b12034c00115cd019e0008ae880cb00044ae4063800228d2030c00114bd017e00089be80b7000452040598002293a02bc001136501560008a8480a3000450a404f80022d02025c001142d011e0008b86808700044da404180022aaa01fc00114c100f62e68ff6806f00043598f6d136900d60008cd2805f0f04324402d800207d2013c0010e350096000883e80433d1402b401b89de0066000809b09010056000823a802700040324011800226c2007c001090225aa004c0010901001e0dc8c6a800b0ccc1944001800e0024002810f000100160028009001d00060048001000e042a004c00502420024008814b000e048401a80098012000400389dd0d6a274a008c0070002048400840098002001c00480130332005480f8e08802b001c00480130002)) (q (ReplayFast.packedGroup 5 0x82007c0090886000c004826b067a3a6c190838f00220da41a7831f1e1e0c147f580bf024a188430f800f0a7e179c24e83a7041636c400b801f08ae055400e8001022603a40758014802f0024001826b0c420c1419e8f0f024a14fc1d3820b01823a6c1908013002e01ac3e482410289005609686e71b661fa47bb803703be02c2001c0030011004600d816302be00640088001022601e40118249018a032c06880270886344467880150c41008e0af81630032004401e8113000201e401384431aa6188406380cd1a1a33b400ac0150816034a008c079067e099418281cf039a060c0118e9b071a01dc008402382c6009a00cc4a900310046221801107b9006e0b1803d0555006603c8fc502c6110c013400f8792008a003c37f01c1000e00780030032001c0344019801e000c03680410069000e09f800300320594003809d013e010409b80df0c72138408b80ed1de638ec3bd85af0e32006c04d85b700b6099c1cb8fc105ad006e04f8055000e045c1b7800d1f5a016c286843f1eb6186405280a10bce065c1508030800700ac07682f100520cb40b2801906de003c0068041000e027c17e80390256011c09b824f07061d343758003005a0d241338d2f0276009400d805d0b861274019802f025d000e006824f05e20cb41c1874d0dd61d2c39487490e3203b41b7807103a604c40b484a1025e03d407f8eff01560aec18385eb0bd20a6c14c873d0c6a04e40014039800e027c085402b8052001c06c40298052010409e40298082059407686390032003404f82fd026e00e4021802b04de1e141fc808502d100660208005005200fc0208165000a00a40228119027a09c400686390d6603b400c86ff0075011601f8119001a09c4021c0390d66035c31c80ed003100a601480419fd23e6a01fc6b301dd00f613580088037084c0ed82fd0186006a01cc24f007100ee0278251007d00e63598040804719f433d80230c3d008601089ed02c60392010ca05000e281c01d80e500420c4c4fc4021940a001c503894d01ca00e44de80990d6616dc504831504ae27244f082ef004100e650280e5007209d450440398072281201dc6b3141100e600386b3140d00de05b804b0e460102011c625004500ae1968052804b099c01e401b86de076200cc32d01b9000e0b38002802b04841ee401182460eba007c013001b003400780111afe009a008c0110212010c013800700490046006800f040e009a007c019001e192c7b88165003207a4007c019022a0034007801b01c600440af80a7052a039a008c00d0022015c00a8026803703240df40198022015c08a804306ba006c3598109004e) (ReplayFast.packedGroup 2 0x15f800d0002004c004800304d6001415583050c3e18842ff85f700150016221800880030004004820d000500060048003067a09ac7f58e9b069e0da400780ab1f8216bc0aa801d000200240018005002609ac7cc85e70022052437987df002a054400380fc802b019c71d80d68023004c00180891c76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27698 : (runProg 6 (evenMask 217) (s27698,get4 s27698 0) p27698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 51] [12] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [12] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h56 h64 h72 h76 h78 h80 h84 h100 h103 h106 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s27698 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4006 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1131,Z5284,Z1131,Z1131⟩,⟨Z1948,Z6224,Z1948,Z1948⟩,(R u103 Z2827 103)⟩,⟨⟨Z194,(R Z4406 u56 56),Z194,Z194⟩,⟨(R u93 Z1293 93),Z5531,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2214,Z6552,Z2214,Z2214⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u12 Z522 12),(R Z4651 u106 106),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u124 Z1452 124),(R Z5676 u56 56),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6987,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3493⟩,⟨⟨(R u84 Z920 84),(R Z4843 u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u64 Z1624 64),Z5862,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2589 49),Z7625,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4048 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1158,Z5426,Z1158,Z1158⟩,⟨(R u103 Z2021 103),Z6353,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R (R Z2892 u116 116) u128 128)⟩,⟨⟨(R u78 Z282 78),(R Z4455 u56 56),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1337,(R Z5573 u56 56),Z1337,Z1337⟩,⟨(R u12 Z2246 12),Z6616,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3211⟩,⟨⟨(R u12 Z575 12),Z4690,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1490 93),Z5719,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2491 49),Z7125,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3542⟩,⟨⟨(R u84 Z968 84),(R (R Z4884 u72 72) u106 106),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1729,Z6000,Z1729,Z1729⟩,⟨(R u49 Z2682 49),Z7800,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4234,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1197,Z5459,Z1197,Z1197⟩,⟨(R u103 (R u100 Z2061 100) 103),Z6456,(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,(R u124 Z2976 124)⟩,⟨⟨Z356,Z4511,Z356,Z356⟩,⟨Z1369,(R Z5601 u106 106),Z1369,Z1369⟩,⟨(R u109 Z2313 109),Z6696,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3326⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4718 u56 56),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 Z1530 93),Z5746,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2513 113),Z7262,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3594⟩,⟨⟨(R u84 Z1027 84),(R Z5218 u56 56),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u100 Z1799 100),Z6068,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2763,Z3813⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4352,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1234 84),Z5502,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2153,(R Z6512 u116 116),Z2153,Z2153⟩,(R u124 Z3034 124)⟩,⟨⟨(R u65 Z440 65),Z4546,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,Z5641,Z1408,Z1408⟩,⟨(R u45 Z2335 45),(R Z6863 u116 116),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3397⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4811 u72 72),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u29 Z1568 29),(R Z5812 u56 56),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2531 49),Z7354,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3642⟩,⟨⟨Z1091,(R Z5251 u106 106),Z1091,Z1091⟩,⟨(R (R u100 Z1869 100) u116 116),Z6160,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,Z2784,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4026 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1139,(R Z5297 u106 106),Z1139,Z1139⟩,⟨Z1966,Z6249,Z1966,Z1966⟩,Z2831⟩,⟨⟨(R u65 Z226 65),Z4416,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1309,Z5540,Z1309,Z1309⟩,⟨Z2224,Z6564,Z2224,Z2224⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z555,(R (R Z4660 u56 56) u106 106),Z555,Z555⟩,⟨(R u29 Z1470 29),(R (R Z5689 u56 56) u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2421 109),Z7050,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3503⟩,⟨⟨(R u84 Z924 84),(R Z4848 u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u80 Z1646 80),(R Z5871 u56 56),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2613 113),Z7638,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3718⟩⟩,⟨⟨⟨Z35,Z4206,Z35,Z35⟩,⟨Z1170,Z5434,Z1170,Z1170⟩,⟨(R u103 Z2025 103),Z6412,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z296 u72 72),Z4470,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1348,Z5579,Z1348,Z1348⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6633,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u12 Z585 12),(R Z4694 u56 56),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1497 93),Z5724,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2497 49),Z7185,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3564⟩,⟨⟨(R u84 Z972 84),(R Z4889 u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u100 Z1750 100),Z6012,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2714 113),Z7844,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4239 u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1201,(R Z5474 u106 106),Z1201,Z1201⟩,⟨(R u100 Z2068 100),(R Z6469 u116 116),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R Z2997 u106 106)⟩,⟨⟨Z363,Z4520,Z363,Z363⟩,⟨Z1381,Z5606,Z1381,Z1381⟩,⟨(R u109 Z2318 109),Z6719,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3337⟩,⟨⟨(R Z745 u16 16),Z4731,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5796 u106 106),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2517 113),Z7285,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3614⟩,⟨⟨(R (R u84 Z1038 84) u116 116),(R Z5228 u106 106),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R u100 Z1845 100),Z6092,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2771,Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4366,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1242,Z5510,Z1242,Z1242⟩,⟨Z2159,Z6520,Z2159,Z2159⟩,Z3044⟩,⟨⟨(R Z455 u77 77),Z4551,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1413,Z5646,Z1413,Z1413⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6901,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3433⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4820 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),(R Z5842 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2555 113),(R Z7371 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3651⟩,⟨⟨Z1107,Z5257,Z1107,Z1107⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6184,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2802,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4031 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1144,Z5302,Z1144,Z1144⟩,⟨Z1974,Z6260,Z1974,Z1974⟩,Z2869⟩,⟨⟨Z247,Z4422,Z247,Z247⟩,⟨Z1321,(R Z5555 u56 56),Z1321,Z1321⟩,⟨Z2236,(R Z6577 u116 116),Z2236,Z2236⟩,(R u64 Z3169 64)⟩,⟨⟨(R Z560 u76 76),(R Z4671 u106 106),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1476 29),Z5697,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2435,Z7060,Z2435,Z2435⟩,Z3528⟩,⟨⟨Z934,(R Z4854 u72 72),Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5968,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2617 113),Z7679,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4211,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1178,Z5442,Z1178,Z1178⟩,⟨(R u103 Z2029 103),(R Z6428 u116 116),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2946⟩,⟨⟨(R u103 Z341 103),Z4492,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1355,Z5586,Z1355,Z1355⟩,⟨(R u45 Z2300 45),(R Z6656 u116 116),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u64 Z3267 64)⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4703,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1504 29),(R Z5736 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2505 49),Z7231,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3570⟩,⟨⟨Z988,(R (R Z4894 u56 56) u72 72),Z988,Z988⟩,⟨Z1765,Z6040,Z1765,Z1765⟩,Z2742,Z3793⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4248,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1215,(R (R Z5490 u56 56) u106 106),Z1215,Z1215⟩,⟨(R u45 Z2084 45),Z6484,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3023 u60 60)⟩,⟨⟨Z372,Z4531,Z372,Z372⟩,⟨Z1385,(R Z5621 u56 56),Z1385,Z1385⟩,⟨(R u109 Z2323 109),Z6766,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3352⟩,⟨⟨Z750,(R Z4779 u72 72),Z750,Z750⟩,⟨(R u29 Z1554 29),(R Z5801 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2522,Z7332,Z2522,Z2522⟩,Z3618⟩,⟨⟨Z1042,Z5234,Z1042,Z1042⟩,⟨(R u100 Z1851 100),Z6128,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2775,Z3850⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4376,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),Z5519,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,Z6533,Z2189,Z2189⟩,(R u124 Z3088 124)⟩,⟨⟨(R u78 Z502 78),Z4602,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u12 Z1425 12),Z5654,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2382,Z6924,Z2382,Z2382⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4825 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),(R (R Z5848 u56 56) u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2574 u116 116),(R Z7383 u116 116),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3675⟩,⟨⟨Z1116,Z5263,Z1116,Z1116⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6193,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u103 Z2816 103),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4043 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,(R Z5308 u56 56),Z1148,Z1148⟩,⟨(R u103 Z2010 103),Z6276,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R (R Z2887 u116 116) u128 128)⟩,⟨⟨Z263,Z4450,Z263,Z263⟩,⟨Z1328,(R (R Z5568 u56 56) u106 106),Z1328,Z1328⟩,⟨Z2240,Z6588,Z2240,Z2240⟩,(R Z3206 u128 128)⟩,⟨⟨Z564,(R Z4679 u56 56),Z564,Z564⟩,⟨(R u93 Z1485 93),(R Z5703 u56 56),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2474 80),Z7107,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3536⟩,⟨⟨(R Z958 u20 20),(R Z4871 u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5989,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),(R Z7748 u116 116),(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4230,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1191,Z5453,Z1191,Z1191⟩,⟨(R (R Z2056 u36 36) u56 56),Z6444,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,Z2965⟩,⟨⟨(R u103 Z345 103),(R Z4498 u56 56),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1360,(R Z5594 u56 56),Z1360,Z1360⟩,⟨(R u45 Z2306 45),Z6676,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3318⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4708,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1526 u14 14),Z5741,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u113 Z2509 113),Z7243,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3578⟩,⟨⟨(R u84 Z1020 84),(R (R Z4900 u56 56) u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1789 u36 36),Z6059,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2755 u56 56),Z3799⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4326,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1228 84),Z5497,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2133 u106 106),Z6500,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u124 Z3030 124)⟩,⟨⟨(R Z379 u16 16),Z4536,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1400,(R (R Z5634 u56 56) u106 106),Z1400,Z1400⟩,⟨(R u45 Z2330 45),Z6818,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3368⟩,⟨⟨(R u80 Z758 80),(R Z4802 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1564 29),Z5806,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),Z7345,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3633⟩,⟨⟨(R u93 Z1076 93),(R Z5243 u56 56),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1862 100),Z6144,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2780,Z3866⟩⟩,⟨⟨⟨Z141,Z4400,Z141,Z141⟩,⟨(R u93 Z1281 93),Z5526,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,Z6541,Z2209,Z2209⟩,(R u124 (R Z3102 u116 116) 124)⟩,⟨⟨(R u12 Z516 12),Z4616,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u84 Z1444 84),Z5661,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2394 45),Z6971,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3465⟩,⟨⟨Z901,(R (R Z4834 u56 56) u72 72),Z901,Z901⟩,⟨Z1604,Z5855,Z1604,Z1604⟩,⟨(R u49 Z2578 49),Z7509,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3694⟩,⟨⟨Z1120,(R Z5278 u106 106),Z1120,Z1120⟩,⟨Z1937,Z6208,Z1937,Z1937⟩,Z2820,(R Z3994 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4007 u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1133,(R Z5293 u106 106),Z1133,Z1133⟩,⟨Z1949,Z6228,Z1949,Z1949⟩,Z2828⟩,⟨⟨(R u1 Z195 1),(R Z4407 u56 56),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1299 93),Z5533,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2219,Z6556,Z2219,Z2219⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z531,(R Z4655 u106 106),Z531,Z531⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5678,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2411 109),Z6994,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3495⟩,⟨⟨(R u84 Z921 84),(R Z4844 u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1627 u16 16),(R Z5864 u56 56),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2590 49),Z7635,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4200,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1160,(R Z5427 u56 56),Z1160,Z1160⟩,⟨(R u103 Z2022 103),Z6355,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u78 Z290 78),Z4462,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1342,Z5575,Z1342,Z1342⟩,⟨(R u12 Z2249 12),Z6620,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u64 Z3216 64)⟩,⟨⟨(R u12 Z579 12),Z4691,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1492 93),Z5720,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2493 49),Z7126,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3545⟩,⟨⟨(R u84 Z969 84),(R (R (R Z4885 u56 56) u72 72) u106 106),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1733 u36 36),Z6001,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2705,Z7810,Z2705,Z2705⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4235,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1198,(R Z5460 u56 56),Z1198,Z1198⟩,⟨(R u103 (R u100 Z2062 100) 103),Z6460,(R u103 (R u100 Z2062 100) 103),(R u103 (R u100 Z2062 100) 103)⟩,(R u124 Z2983 124)⟩,⟨⟨Z357,Z4512,Z357,Z357⟩,⟨Z1374,Z5602,Z1374,Z1374⟩,⟨(R u109 Z2314 109),Z6704,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3327⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4719 u56 56),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u93 Z1531 93),(R Z5748 u56 56),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),Z7265,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3595⟩,⟨⟨(R u84 Z1029 84),Z5220,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u100 Z1800 100),Z6073,(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z2764,Z3816⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4354 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1236,(R Z5504 u56 56),Z1236,Z1236⟩,⟨Z2156,Z6513,Z2156,Z2156⟩,(R u124 Z3035 124)⟩,⟨⟨(R u65 Z441 65),Z4547,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,Z5642,Z1409,Z1409⟩,⟨(R u45 Z2337 45),Z6876,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3401⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4812 u72 72),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u29 Z1569 29),(R Z5813 u56 56),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2532 49),Z7357,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3644⟩,⟨⟨Z1095,Z5253,Z1095,Z1095⟩,⟨Z1871,Z6164,Z1871,Z1871⟩,Z2785,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4027 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,Z5298,Z1140,Z1140⟩,⟨Z1969,Z6251,Z1969,Z1969⟩,(R u103 Z2832 103)⟩,⟨⟨(R u65 Z232 65),Z4418,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1311,Z5541,Z1311,Z1311⟩,⟨Z2225,Z6572,Z2225,Z2225⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z556,(R Z4666 u106 106),Z556,Z556⟩,⟨(R u29 Z1471 29),Z5693,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7055,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3505⟩,⟨⟨(R u84 Z925 84),(R Z4850 u72 72),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u80 Z1649 80),Z5902,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2614 113),Z7639,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4207,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1172,Z5438,Z1172,Z1172⟩,⟨(R u103 Z2026 103),Z6416,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u113 Z2933 113)⟩,⟨⟨Z300,Z4471,Z300,Z300⟩,⟨Z1349,Z5580,Z1349,Z1349⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6636,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4695 u56 56),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5732 u106 106),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2499 49),Z7203,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3566⟩,⟨⟨Z979,(R (R Z4890 u56 56) u72 72),Z979,Z979⟩,⟨(R u100 Z1751 100),Z6016,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2720 113),Z7846,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4240 u56 56),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1203,Z5479,Z1203,Z1203⟩,⟨Z2070,(R Z6472 u116 116),Z2070,Z2070⟩,Z2999⟩,⟨⟨Z365,(R Z4526 u106 106),Z365,Z365⟩,⟨Z1382,Z5607,Z1382,Z1382⟩,⟨(R u109 Z2319 109),Z6723,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3339⟩,⟨⟨(R Z746 u16 16),Z4732,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1535 93),(R Z5797 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2518 113),Z7290,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3615⟩,⟨⟨(R (R u84 Z1039 84) u116 116),Z5230,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R u100 Z1846 100),Z6108,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2772,Z3843⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4368,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1245 84),Z5512,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2160,Z6521,Z2160,Z2160⟩,Z3051⟩,⟨⟨Z459,Z4552,Z459,Z459⟩,⟨Z1414,(R Z5648 u56 56),Z1414,Z1414⟩,⟨(R u109 Z2363 109),Z6905,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3434⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4821 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1583 93),(R (R Z5843 u56 56) u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2556 113),Z7372,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3671⟩,⟨⟨Z1108,Z5259,Z1108,Z1108⟩,⟨(R u109 Z1905 109),Z6188,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2805,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4032 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1145,(R Z5303 u56 56),Z1145,Z1145⟩,⟨Z1975,Z6264,Z1975,Z1975⟩,Z2870⟩,⟨⟨Z250,Z4426,Z250,Z250⟩,⟨Z1322,Z5557,Z1322,Z1322⟩,⟨Z2237,(R Z6580 u116 116),Z2237,Z2237⟩,Z3183⟩,⟨⟨(R Z561 u76 76),Z4674,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1477 29),(R Z5698 u56 56),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u64 Z2447 64),Z7061,(R u64 Z2447 64),(R u64 Z2447 64)⟩,Z3530⟩,⟨⟨Z936,(R (R Z4855 u56 56) u72 72),Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5980,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2626 u116 116),Z7680,(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4219,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1181,Z5443,Z1181,Z1181⟩,⟨Z2030,Z6432,Z2030,Z2030⟩,Z2952⟩,⟨⟨(R u103 Z342 103),Z4494,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1356,Z5587,Z1356,Z1356⟩,⟨(R u45 Z2302 45),(R Z6660 u116 116),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u64 Z3268 64)⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4704,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1505 29),(R Z5737 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),Z7233,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3572⟩,⟨⟨(R u84 Z1016 84),(R Z4896 u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1786 u36 36) u39 39),Z6052,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,Z2743,Z3794⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4250,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5493 u106 106),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u109 Z2121 109),Z6488,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3026 124)⟩,⟨⟨(R Z374 u16 16),Z4533,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1386,Z5623,Z1386,Z1386⟩,⟨(R u109 Z2325 109),Z6770,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3357⟩,⟨⟨(R u80 Z755 80),(R (R Z4780 u56 56) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1555 29),Z5802,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2523 49),Z7335,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3619⟩,⟨⟨(R u29 Z1044 29),Z5236,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1853 100),Z6132,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2776,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4378,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1260 29),Z5520,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2197,Z6536,Z2197,Z2197⟩,(R u124 Z3094 124)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4603,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1440,(R Z5656 u106 106),Z1440,Z1440⟩,⟨(R u45 Z2383 45),Z6947,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3462⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4827 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),(R (R Z5849 u56 56) u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2575,Z7390,Z2575,Z2575⟩,Z3677⟩,⟨⟨Z1117,(R Z5264 u56 56),Z1117,Z1117⟩,⟨Z1924,Z6196,Z1924,Z1924⟩,Z2817,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4044 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1149,(R Z5309 u56 56),Z1149,Z1149⟩,⟨(R u103 Z2011 103),Z6280,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R (R Z2888 u116 116) u128 128)⟩,⟨⟨(R Z268 u14 14),Z4451,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1330,(R Z5570 u106 106),Z1330,Z1330⟩,⟨Z2241,Z6592,Z2241,Z2241⟩,(R Z3207 u128 128)⟩,⟨⟨(R u12 Z567 12),Z4686,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1486 93),(R Z5704 u56 56),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2479 80),Z7110,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3538⟩,⟨⟨(R Z959 u20 20),(R Z4874 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5992,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z7761,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4231,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1193,Z5455,Z1193,Z1193⟩,⟨(R u103 (R u100 Z2057 100) 103),Z6449,(R u103 (R u100 Z2057 100) 103),(R u103 (R u100 Z2057 100) 103)⟩,(R Z2968 u60 60)⟩,⟨⟨(R u103 Z346 103),Z4506,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1362,Z5596,Z1362,Z1362⟩,⟨(R u45 Z2308 45),Z6680,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3319⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4714 u56 56),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1527 93),Z5742,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),Z7245,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3579⟩,⟨⟨(R u84 Z1021 84),(R Z4903 u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u103 (R u100 Z1796 100) 103),Z6060,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,(R Z2756 u56 56),Z3800⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4336,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1229,Z5498,Z1229,Z1229⟩,⟨Z2144,Z6504,Z2144,Z2144⟩,(R u124 Z3031 124)⟩,⟨⟨Z406,(R Z4538 u56 56),Z406,Z406⟩,⟨Z1403,(R Z5636 u106 106),Z1403,Z1403⟩,⟨(R u45 Z2331 45),Z6821,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3373⟩,⟨⟨(R u80 Z760 80),(R Z4807 u72 72),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1565 29),(R Z5807 u56 56),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2527 49),(R Z7347 u116 116),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3635⟩,⟨⟨(R u93 Z1077 93),Z5245,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z6148 u116 116),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,Z2781,Z3868⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4402,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u93 Z1286 93),Z5527,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2210,Z6544,Z2210,Z2210⟩,(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩,⟨⟨(R u12 Z518 12),Z4618,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u124 Z1446 124),Z5662,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2395 45),Z6974,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3467⟩,⟨⟨(R Z905 u20 20),(R Z4836 u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1606,Z5856,Z1606,Z1606⟩,⟨(R u49 Z2579 49),(R Z7516 u116 116),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3707⟩,⟨⟨Z1121,Z5280,Z1121,Z1121⟩,⟨Z1943,(R Z6212 u116 116),Z1943,Z1943⟩,(R u103 Z2821 103),(R Z3998 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4008 u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1134,(R (R Z5294 u56 56) u106 106),Z1134,Z1134⟩,⟨Z1963,Z6244,Z1963,Z1963⟩,(R u103 Z2829 103)⟩,⟨⟨Z218,Z4414,Z218,Z218⟩,⟨Z1304,Z5537,Z1304,Z1304⟩,⟨Z2222,Z6557,Z2222,Z2222⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z550,(R Z4656 u106 106),Z550,Z550⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5679,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7011,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3498⟩,⟨⟨(R u84 Z922 84),(R (R Z4845 u56 56) u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u80 Z1638 80),(R Z5865 u56 56),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2591 49),Z7636,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4202,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,Z5430,Z1167,Z1167⟩,⟨(R u103 Z2023 103),Z6404,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u78 Z291 78),Z4463,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1343,Z5576,Z1343,Z1343⟩,⟨(R u12 Z2255 12),(R Z6629 u116 116),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3237⟩,⟨⟨(R u12 Z580 12),Z4692,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1493 93),(R Z5721 u56 56),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2495 49),Z7165,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3547⟩,⟨⟨(R u84 Z970 84),(R (R Z4887 u72 72) u106 106),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1735 u36 36),Z6004,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2708 113),Z7825,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4236,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1199,Z5462,Z1199,Z1199⟩,⟨(R u103 Z2064 103),Z6464,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u124 Z2985 124)⟩,⟨⟨Z359,Z4518,Z359,Z359⟩,⟨Z1375,Z5603,Z1375,Z1375⟩,⟨(R u109 Z2315 109),Z6713,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3333⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4720 u56 56),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5749 u56 56),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2515 113),Z7275,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3602⟩,⟨⟨(R u84 Z1032 84),Z5221,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u103 Z1808 103),(R Z6080 u116 116),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2768,Z3818⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4362,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1238 84),(R Z5505 u56 56),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2157,Z6516,Z2157,Z2157⟩,Z3038⟩,⟨⟨(R u65 Z446 65),Z4548,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,(R Z5643 u56 56),Z1410,Z1410⟩,⟨(R u109 Z2357 109),Z6889,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3403⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4814 u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1580 93),Z5816,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2553 113),Z7362,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3645⟩,⟨⟨Z1102,(R Z5254 u56 56),Z1102,Z1102⟩,⟨(R u45 Z1879 45),Z6171,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2786,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4028 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1142,(R Z5299 u56 56),Z1142,Z1142⟩,⟨Z1971,Z6252,Z1971,Z1971⟩,(R u103 Z2833 103)⟩,⟨⟨(R u65 Z233 65),Z4419,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1315,(R Z5552 u106 106),Z1315,Z1315⟩,⟨Z2230,Z6573,Z2230,Z2230⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z557,(R Z4667 u106 106),Z557,Z557⟩,⟨(R u29 Z1473 29),(R Z5694 u56 56),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7056,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3506⟩,⟨⟨Z926,(R (R Z4852 u72 72) u106 106),Z926,Z926⟩,⟨(R Z1654 u128 128),Z5960,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2615 113),Z7640,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4208,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1173,(R Z5439 u56 56),Z1173,Z1173⟩,⟨(R u103 Z2027 103),Z6420,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u113 Z2939 113)⟩,⟨⟨Z308,(R Z4487 u106 106),Z308,Z308⟩,⟨Z1353,(R Z5582 u56 56),Z1353,Z1353⟩,⟨(R u45 Z2297 45),Z6644,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4696 u56 56),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1501 29),(R Z5733 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2500 49),Z7224,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3568⟩,⟨⟨Z980,(R Z4892 u72 72),Z980,Z980⟩,⟨(R u100 Z1754 100),Z6020,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2731,Z3773⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4246,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1204,Z5480,Z1204,Z1204⟩,⟨(R u100 Z2073 100),Z6476,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z3016⟩,⟨⟨Z366,(R Z4527 u106 106),Z366,Z366⟩,⟨Z1383,(R Z5618 u106 106),Z1383,Z1383⟩,⟨(R u109 Z2320 109),Z6736,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3341⟩,⟨⟨(R Z747 u16 16),(R (R Z4777 u72 72) u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5798 u56 56) u106 106),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2519 113),Z7308,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3616⟩,⟨⟨(R (R u84 Z1040 84) u116 116),(R Z5231 u56 56),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R u100 Z1848 100),Z6120,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2773,Z3847⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4370,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1251 u72 72),Z5516,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2161,Z6524,Z2161,Z2161⟩,(R u124 Z3081 124)⟩,⟨⟨(R u12 Z475 12),(R Z4595 u106 106),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1416 12),(R Z5649 u56 56),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6920,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3437⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4822 u56 56) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5845 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2557 113),Z7375,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3672⟩,⟨⟨Z1111,(R Z5261 u106 106),Z1111,Z1111⟩,⟨(R u109 Z1906 109),Z6189,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2810 u39 39) u56 56),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4034 u56 56) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1146,Z5305,Z1146,Z1146⟩,⟨(R u103 Z2006 103),Z6268,(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2876⟩,⟨⟨Z251,Z4427,Z251,Z251⟩,⟨Z1323,Z5558,Z1323,Z1323⟩,⟨Z2238,Z6581,Z2238,Z2238⟩,Z3202⟩,⟨⟨(R Z562 u76 76),Z4675,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1483 29),Z5700,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u64 Z2452 64),(R Z7062 u116 116),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3531⟩,⟨⟨Z953,(R Z4857 u72 72),Z953,Z953⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5984,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),Z7725,(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4226 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1184,Z5449,Z1184,Z1184⟩,⟨Z2045,Z6436,Z2045,Z2045⟩,Z2956⟩,⟨⟨Z343,Z4495,Z343,Z343⟩,⟨Z1357,Z5589,Z1357,Z1357⟩,⟨(R u45 Z2304 45),(R Z6664 u116 116),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4706,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),Z5738,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),Z7235,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3574⟩,⟨⟨(R u84 Z1017 84),(R Z4897 u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1787 u36 36) u39 39),Z6056,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,Z2752,Z3795⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4251,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1224 u20 20) u56 56),Z5494,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u109 Z2122 109),Z6493,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3028 124)⟩,⟨⟨(R Z377 u16 16),Z4534,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1394,Z5624,Z1394,Z1394⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6774,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3359⟩,⟨⟨(R u80 Z756 80),(R Z4782 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1556 29),(R Z5803 u56 56),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2524 49),Z7340,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3620⟩,⟨⟨(R u29 Z1057 29),Z5238,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u100 Z1855 100),Z6136,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2777,Z3855⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4394 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1261 29),Z5521,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2198,Z6537,Z2198,Z2198⟩,(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩,⟨⟨Z512,Z4604,Z512,Z512⟩,⟨(R u84 Z1441 84),Z5658,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2385 45),Z6956,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3463⟩,⟨⟨Z883,(R Z4832 u72 72),Z883,Z883⟩,⟨(R u93 Z1594 93),(R Z5852 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2576 49),Z7501,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3689⟩,⟨⟨Z1118,Z5266,Z1118,Z1118⟩,⟨Z1925,Z6200,Z1925,Z1925⟩,Z2818,(R Z3982 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4046 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1154,Z5312,Z1154,Z1154⟩,⟨(R u103 Z2013 103),Z6284,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R Z2889 u116 116)⟩,⟨⟨(R Z269 u14 14),Z4452,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1331,(R Z5571 u106 106),Z1331,Z1331⟩,⟨Z2242,Z6596,Z2242,Z2242⟩,(R Z3208 u128 128)⟩,⟨⟨(R u12 Z573 12),Z4687,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1488 93),Z5707,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2482 u128 128),(R Z7122 u116 116),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3539⟩,⟨⟨(R Z960 u20 20),(R Z4875 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5993,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R Z7776 u116 116),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4232,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1195,(R Z5457 u106 106),Z1195,Z1195⟩,⟨(R u103 Z2058 103),Z6451,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z347 u72 72),Z4508,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1363,Z5597,Z1363,Z1363⟩,⟨(R u45 Z2310 45),Z6684,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3320⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4715 u56 56),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 Z1528 93),(R Z5743 u56 56),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),Z7250,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3589⟩,⟨⟨(R u84 Z1023 84),(R Z5215 u106 106),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u103 (R u100 Z1797 100) 103),Z6061,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,(R Z2757 u56 56),Z3808⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4350,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1231,(R Z5499 u56 56),Z1231,Z1231⟩,⟨Z2150,Z6508,Z2150,Z2150⟩,(R u124 Z3032 124)⟩,⟨⟨Z429,(R Z4539 u56 56),Z429,Z429⟩,⟨Z1406,Z5638,Z1406,Z1406⟩,⟨(R u45 Z2332 45),(R Z6842 u116 116),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3393⟩,⟨⟨(R Z776 u77 77),(R Z4808 u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1566 29),Z5809,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2528 49),Z7348,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3639⟩,⟨⟨(R u93 Z1082 93),Z5246,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6152,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2782,Z3873⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),Z4403,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u93 Z1287 93),(R Z5528 u56 56),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2211,(R Z6545 u116 116),Z2211,Z2211⟩,(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩,⟨⟨(R u12 Z519 12),Z4619,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5673 u106 106),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2398 45),Z6979,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3489⟩,⟨⟨(R Z906 u20 20),(R Z4837 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u64 Z1613 64),(R Z5858 u56 56),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u49 Z2587 49),Z7559,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3708⟩,⟨⟨Z1125,(R Z5281 u56 56),Z1125,Z1125⟩,⟨Z1945,Z6216,Z1945,Z1945⟩,Z2822,(R Z4002 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4023 u72 72) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1137,(R Z5296 u106 106),Z1137,Z1137⟩,⟨Z1964,Z6248,Z1964,Z1964⟩,(R u103 Z2830 103)⟩,⟨⟨(R u65 Z221 65),Z4415,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,(R Z5538 u56 56),Z1307,Z1307⟩,⟨Z2223,Z6560,Z2223,Z2223⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z551,(R (R Z4659 u56 56) u106 106),Z551,Z551⟩,⟨(R u29 Z1469 29),(R Z5688 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2420 109),Z7029,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3500⟩,⟨⟨(R u84 Z923 84),(R Z4847 u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u80 Z1640 80),Z5868,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2612 113),(R Z7637 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4203,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1169,Z5432,Z1169,Z1169⟩,⟨(R u103 Z2024 103),Z6408,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u78 Z293 78),Z4466,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1347,(R Z5577 u56 56),Z1347,Z1347⟩,⟨(R u124 Z2274 124),(R Z6632 u116 116),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u12 Z581 12),(R Z4693 u56 56),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1495 93),Z5723,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2496 49),Z7176,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3563⟩,⟨⟨(R u84 Z971 84),(R (R Z4888 u72 72) u106 106),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1736 u36 36),(R Z6008 u116 116),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2713 113),(R Z7835 u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4238 u56 56),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1200,Z5463,Z1200,Z1200⟩,⟨(R u100 Z2067 100),Z6468,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u124 Z2987 124)⟩,⟨⟨Z360,Z4519,Z360,Z360⟩,⟨Z1380,(R Z5604 u56 56),Z1380,Z1380⟩,⟨(R u109 Z2316 109),Z6718,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3335⟩,⟨⟨Z724,Z4730,Z724,Z724⟩,⟨(R u93 Z1533 93),Z5752,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2516 113),(R Z7280 u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3613⟩,⟨⟨(R (R u84 Z1037 84) u116 116),Z5226,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R u103 Z1809 103),Z6088,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2769,Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4364,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1240 84),Z5508,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2158,Z6517,Z2158,Z2158⟩,Z3043⟩,⟨⟨(R u65 Z447 65),Z4550,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,Z5645,Z1411,Z1411⟩,⟨(R u109 Z2358 109),Z6893,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3432⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4815 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),(R (R Z5839 u56 56) u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2554 113),Z7365,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3649⟩,⟨⟨Z1105,Z5256,Z1105,Z1105⟩,⟨(R u45 Z1880 45),Z6172,(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2787,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4030 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1143,Z5301,Z1143,Z1143⟩,⟨Z1972,Z6256,Z1972,Z1972⟩,Z2835⟩,⟨⟨(R Z244 u77 77),Z4420,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1316,Z5554,Z1316,Z1316⟩,⟨Z2235,Z6576,Z2235,Z2235⟩,Z3158⟩,⟨⟨(R Z559 u76 76),(R Z4670 u106 106),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1474 29),Z5696,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2424 109),Z7057,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3527⟩,⟨⟨Z927,(R Z4853 u72 72),Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5964,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2616 113),Z7641,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4210,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1174,Z5441,Z1174,Z1174⟩,⟨(R u103 Z2028 103),Z6424,(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2942⟩,⟨⟨Z340,Z4490,Z340,Z340⟩,⟨Z1354,(R Z5583 u56 56),Z1354,Z1354⟩,⟨(R u45 Z2298 45),Z6648,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3263⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4702,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5734 u56 56) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2502 49),Z7227,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3569⟩,⟨⟨Z981,(R Z4893 u72 72),Z981,Z981⟩,⟨(R Z1763 u106 106),Z6024,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2734,Z3774⟩⟩,⟨⟨⟨Z88,Z4247,Z88,Z88⟩,⟨Z1209,(R Z5489 u106 106),Z1209,Z1209⟩,⟨Z2083,Z6480,Z2083,Z2083⟩,Z3018⟩,⟨⟨Z369,Z4530,Z369,Z369⟩,⟨Z1384,Z5620,Z1384,Z1384⟩,⟨(R u109 Z2322 109),Z6740,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3351⟩,⟨⟨(R Z748 u16 16),(R Z4778 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1553,(R Z5800 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2521 113),Z7323,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3617⟩,⟨⟨(R (R u84 Z1041 84) u116 116),Z5233,(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R u100 Z1849 100),Z6124,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2774,Z3848⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4374,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1254,(R Z5517 u56 56),Z1254,Z1254⟩,⟨Z2162,Z6528,Z2162,Z2162⟩,(R u124 Z3082 124)⟩,⟨⟨(R u78 Z491 78),Z4599,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u12 Z1419 12),Z5652,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6921,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3439⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4824 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5846 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2558 113),Z7378,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3674⟩,⟨⟨Z1114,Z5262,Z1114,Z1114⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6192,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2815,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4042 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1147,Z5306,Z1147,Z1147⟩,⟨(R u103 Z2009 103),(R Z6272 u116 116),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2882⟩,⟨⟨Z259,Z4435,Z259,Z259⟩,⟨Z1327,(R Z5567 u106 106),Z1327,Z1327⟩,⟨Z2239,Z6584,Z2239,Z2239⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z563 u76 76),(R Z4678 u56 56),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1484 93),Z5701,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2457 u16 16),Z7066,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3533⟩,⟨⟨(R Z957 u20 20),(R Z4858 u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5988,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z7735 u116 116),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4227 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1190,(R Z5450 u56 56),Z1190,Z1190⟩,⟨(R (R (R Z2053 u36 36) u39 39) u56 56),Z6440,(R (R (R Z2053 u36 36) u39 39) u56 56),(R (R (R Z2053 u36 36) u39 39) u56 56)⟩,Z2963⟩,⟨⟨(R u103 Z344 103),Z4496,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1359,Z5593,Z1359,Z1359⟩,⟨(R u45 Z2305 45),(R Z6668 u116 116),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4707,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1509 29),(R Z5739 u56 56),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),Z7238,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3575⟩,⟨⟨(R u84 Z1018 84),(R (R Z4899 u56 56) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1788 u36 36) u39 39),Z6057,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,Z2754,Z3797⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4252,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z5495 u56 56),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u109 Z2128 109),Z6496,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z3029 124)⟩,⟨⟨(R Z378 u16 16),Z4535,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1396,(R Z5633 u106 106),Z1396,Z1396⟩,⟨Z2329,Z6809,Z2329,Z2329⟩,Z3361⟩,⟨⟨(R u80 Z757 80),(R Z4783 u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1557 29),Z5805,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2525 49),Z7341,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3632⟩,⟨⟨(R u93 Z1070 93),Z5242,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1859 100),Z6140,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2778,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4398,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1267 29),Z5523,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2199,Z6540,Z2199,Z2199⟩,(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩,⟨⟨(R u12 Z515 12),Z4615,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u124 Z1443 124),(R Z5659 u56 56),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2386 45),Z6960,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3464⟩,⟨⟨Z900,(R Z4833 u72 72),Z900,Z900⟩,⟨(R u93 Z1595 93),(R Z5853 u56 56),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2577 49),Z7507,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3691⟩,⟨⟨Z1119,Z5267,Z1119,Z1119⟩,⟨Z1936,Z6204,Z1936,Z1936⟩,(R u103 Z2819 103),(R Z3983 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4047 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1155,Z5420,Z1155,Z1155⟩,⟨(R u103 Z2016 103),Z6288,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R Z2891 u116 116) u128 128)⟩,⟨⟨(R u78 Z281 78),(R Z4454 u56 56),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1332,Z5572,Z1332,Z1332⟩,⟨Z2243,(R Z6608 u116 116),Z2243,Z2243⟩,Z3209⟩,⟨⟨(R u12 Z574 12),Z4688,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1489 93),(R Z5718 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2490 49),Z7123,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3540⟩,⟨⟨(R u84 Z967 84),(R (R Z4883 u72 72) u106 106),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1712,Z5996,Z1712,Z1712⟩,⟨(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z7789,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4233,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1196,Z5458,Z1196,Z1196⟩,⟨(R u103 Z2059 103),Z6452,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u124 Z2973 124)⟩,⟨⟨Z354,Z4510,Z354,Z354⟩,⟨Z1368,Z5599,Z1368,Z1368⟩,⟨(R u45 Z2312 45),Z6692,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3325⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4716 u56 56),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5745,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2512 113),Z7254,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3591⟩,⟨⟨(R u84 Z1026 84),Z5217,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u103 (R u100 Z1798 100) 103),Z6065,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,Z2762,Z3811⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4351,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1232 84),Z5501,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2151,(R Z6509 u116 116),Z2151,Z2151⟩,(R u124 Z3033 124)⟩,⟨⟨(R u65 Z434 65),(R Z4540 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R Z5639 u56 56),Z1407,Z1407⟩,⟨(R u45 Z2334 45),(R Z6850 u116 116),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3395⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4809 u56 56) u72 72),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u29 Z1567 29),Z5810,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2530 49),Z7349,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3641⟩,⟨⟨(R u93 Z1083 93),Z5249,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6156,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2783,Z3874⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4404,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u93 Z1292 93),Z5530,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2212,(R Z6548 u116 116),Z2212,Z2212⟩,Z3105⟩,⟨⟨(R u12 Z521 12),Z4620,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u84 Z1450 84),Z5675,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2409 109),Z6982,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3491⟩,⟨⟨(R Z907 u20 20),(R Z4838 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u64 Z1615 64),(R Z5859 u56 56),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u49 Z2588 49),Z7567,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3710⟩,⟨⟨Z1128,Z5283,Z1128,Z1128⟩,⟨Z1946,Z6220,Z1946,Z1946⟩,(R u103 Z2823 103),(R Z4004 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27698 ok27698)
