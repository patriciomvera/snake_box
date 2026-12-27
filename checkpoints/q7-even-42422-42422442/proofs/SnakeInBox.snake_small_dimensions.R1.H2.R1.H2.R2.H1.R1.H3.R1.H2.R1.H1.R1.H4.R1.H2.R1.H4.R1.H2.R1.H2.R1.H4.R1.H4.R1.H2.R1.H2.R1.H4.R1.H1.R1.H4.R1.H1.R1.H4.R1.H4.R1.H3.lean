import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
private def s38439 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211569) (lf 57349) (lf 57349)) (node (lf 3825541129) (lf 774711497837576208) (lf 3825541129) (lf 3825541129)) (node (lf 1613893) (lf 7379517383576880857140) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 7969822176946659196936) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261111941) (lf 3178857) (lf 110512261111941) (lf 110512261111941)) (node (lf 855780147877691534) (lf 6420223628153316507676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928551710733) (lf 8265105225299742343240) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906480301) (lf 1153035863212032012) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 819744752848519196) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 6641602578033813061672) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443400389) (lf 1130534358286712852) (lf 16443400389) (lf 16443400389)) (node (lf 8523800679) (lf 1153022669743390742) (lf 8523800679) (lf 8523800679))) (node (node (lf 319523) (lf 1008905283517022260) (lf 319523) (lf 319523)) (node (lf 1007667) (lf 7379517379178834346028) (lf 1007667) (lf 1007667)) (node (lf 1728715) (lf 1130537661385048152) (lf 1728715) (lf 1728715)) (node (lf 1153061709118554302) (lf 8560262128882793775160) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 1044936279962468516) (lf 918828887084204048) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1892553) (lf 9298077846437966217268) (lf 1892553) (lf 1892553)) (node (lf 7047274535) (lf 8560262102494514708488) (lf 7047274535) (lf 7047274535))) (node (node (lf 909820592747806859) (lf 3375481) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1369129474180087848) (lf 8264916049926136627228) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 114912724033677) (lf 1130484879457419272) (lf 114912724033677) (lf 114912724033677)) (node (lf 2089199) (lf 1153012773601722382) (lf 2089199) (lf 2089199))) (node (node (lf 5838659603) (lf 1144000075715338268) (lf 5838659603) (lf 5838659603)) (node (lf 100617327796375) (lf 9371729708147047514152) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098997070428668052) (lf 1130511269615927332) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1144050111280365750) (lf 9002758795676143108132) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 125905692598437) (lf 900825489529700416) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362575901) (lf 9371846803936382615596) (lf 4362575901) (lf 4362575901)) (node (lf 1810589) (lf 140754334679156) (lf 1810589) (lf 1810589)) (node (lf 3350935) (lf 1153035866970128452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3162443) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 1008905279020367888) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 8265042165009354391606) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282128667113555558440) (lf 7674485122781442850828) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 774704907278172292) (lf 3383707) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64324987412517) (lf 8264952078723155656732) (lf 64324987412517) (lf 64324987412517)) (node (lf 1958031) (lf 1130493675819008012) (lf 1958031) (lf 1958031)) (node (lf 17248919761) (lf 7674521155976508391444) (lf 17248919761) (lf 17248919761))) (node (node (lf 5973155863) (lf 864785690951942188) (lf 5973155863) (lf 5973155863)) (node (lf 4362543159) (lf 9298023796645367906344) (lf 4362543159) (lf 4362543159)) (node (lf 14430134423) (lf 1130537658029604902) (lf 14430134423) (lf 14430134423)) (node (lf 1693418338862694456) (lf 9076770951952484466724) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 88859811120685952419553314) (lf 1135017065582231619) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 16980091053) (lf 8264952088618760306734) (lf 16980091053) (lf 16980091053)) (node (lf 17248821469) (lf 8707502788712033533960) (lf 17248821469) (lf 17248821469)) (node (lf 3211535) (lf 8707908152260916215888) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122439) (lf 3391835) (lf 1122439) (lf 1122439)) (node (lf 846771849111306380) (lf 918844280247222288) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119310502109321) (lf 9298059838636526469184) (lf 119310502109321) (lf 119310502109321)) (node (lf 59930564993069) (lf 1153011673955860492) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1433743) (lf 105557613084688) (lf 1433743) (lf 1433743)) (node (lf 103916265447589) (lf 7527172387765978988572) (lf 103916265447589) (lf 103916265447589)) (node (lf 1843409) (lf 1130511268139532302) (lf 1843409) (lf 1843409)) (node (lf 2007157) (lf 1153029266679037972) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020038606868) (lf 918829992434565166) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115288719529) (lf 6715398563727063498796) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709622509769) (lf 1130534361507938372) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224653533) (lf 8781623047872106397734) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1384489) (lf 1144037461594194016) (lf 1384489) (lf 1384489)) (node (lf 17114325175) (lf 7527172397661583638574) (lf 17114325175) (lf 17114325175)) (node (lf 1925351) (lf 7674584199774221926408) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 9076870059731589120088) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 89464347826474012186542088) (lf 864783491727163408) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 11953940559313576148996) (lf 7379562419573154644020) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241477) (lf 7674728314962298044424) (lf 15638241477) (lf 15638241477))) (node (node (lf 900812293645844612) (lf 3342697) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071961176664227982) (lf 7527028272577902870556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928551661581) (lf 9372081006510169096264) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298226494919463764140) (lf 9076770938758344933388) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1946329107) (lf 900809546141335580) (lf 1946329107) (lf 1946329107)) (node (lf 93694038668630720082395158) (lf 7895981175048344272936) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443482329) (lf 1130504671606538262) (lf 16443482329) (lf 16443482329)) (node (lf 69826975260759) (lf 8707800033984021921814) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1368227) (lf 1144013272338382900) (lf 1368227) (lf 1368227)) (node (lf 1548459) (lf 9297978762848117375020) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 1130534363923857512) (lf 1810525) (lf 1810525)) (node (lf 141304359002305) (lf 9003056044246666379320) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962452104) (lf 1144008871808172048) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1761415) (lf 9371909858729212428340) (lf 1761415) (lf 1761415)) (node (lf 16040927463) (lf 1153040260990173192) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957921293) (lf 3506553) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 6715398554930970476572) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 1130504670667014152) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 1153022669206519822) (lf 17114718439) (lf 17114718439))) (node (node (lf 12282159251) (lf 819747502097350696) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322663) (lf 8264952085320225423400) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254295) (lf 1130533259848810532) (lf 65426915254295) (lf 65426915254295)) (node (lf 9372058511608756486326) (lf 8707691955289546227748) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99517413499013) (lf 963875884313002048) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107765) (lf 9371864818334892130348) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 6789032397843495747592) (lf 6510338135) (lf 6510338135)) (node (lf 3514795) (lf 1153040265016705092) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3211601) (lf 13221798021) (lf 13221798021)) (node (lf 3020201997) (lf 900819985864507408) (lf 3020201997) (lf 3020201997)) (node (lf 14564270277) (lf 8265060179407863906358) (lf 14564270277) (lf 14564270277)) (node (lf 15638241449) (lf 6051198665889813790732) (lf 15638241449) (lf 15638241449))) (node (node (lf 7527046286980775231620) (lf 3539327) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325255864341) (lf 7379517370382741323804) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535388905489) (lf 1130517865075179532) (lf 44535388905489) (lf 44535388905489)) (node (lf 130857723298000) (lf 7674584206371291693076) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 5973155849) (lf 963864889196724268) (lf 5973155849) (lf 5973155849)) (node (lf 466999) (lf 9298059825442386935848) (lf 466999) (lf 466999)) (node (lf 1777753) (lf 1130517868027969592) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 9076861023945032040484) (lf 1040507) (lf 1040507))) (node (node (lf 100617059377319) (lf 1008918473160097859) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592311) (lf 7379517380278345973806) (lf 4362592311) (lf 4362592311)) (node (lf 17248821457) (lf 6051198663690790535176) (lf 17248821457) (lf 17248821457)) (node (lf 3457297) (lf 8781713142954398154832) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1237127) (lf 3375457) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 1144024264971190288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035209) (lf 9298077853035035983936) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792233005) (lf 8560117989505461846028) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1140973577) (lf 117653515821072) (lf 1140973577) (lf 1140973577)) (node (lf 134702591025317) (lf 9371846795140289593372) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206729) (lf 1130533258372415502) (lf 15101206729) (lf 15101206729)) (node (lf 8389566517) (lf 1153035863748902932) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684861581) (lf 1135002771931029550) (lf 12684861581) (lf 12684861581)) (node (lf 105565532897448) (lf 7895990184446622285868) (lf 105565532897448) (lf 105565532897448)) (node (lf 761939) (lf 140750642700356) (lf 761939) (lf 761939)) (node (lf 9445872513900345000124) (lf 1153049059096592422) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57727112241189) (lf 756690501989793808) (lf 57727112241189) (lf 57727112241189)) (node (lf 1581121) (lf 9371846805035894243374) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 9002749773083725561864) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 9003074085033454960744) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 1335429) (lf 1335429)) (node (lf 101716168335497) (lf 1008898681950502928) (lf 101716168335497) (lf 101716168335497)) (node (lf 112713432342661) (lf 9298023803242437673012) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 9076680864566774104072) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 3162479) (lf 1006739467) (lf 1006739467)) (node (lf 3154485265) (lf 9371702679952213475356) (lf 3154485265) (lf 3154485265)) (node (lf 100344827939109294114947084) (lf 9371954907919625748556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503584176538450182190) (lf 1153056753933271052) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10537312403) (lf 963859940924637212) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407757334) (lf 6641611585233067819048) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443449493) (lf 1130531059885998102) (lf 16443449493) (lf 16443449493)) (node (lf 140204310421719) (lf 1153049058022850582) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 29140078370853) (lf 864791188510081078) (lf 29140078370853) (lf 29140078370853)) (node (lf 2056383) (lf 7896071249239915102252) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 1130534364192292972) (lf 8389369933) (lf 8389369933)) (node (lf 17249050817) (lf 9076870042139403075640) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 7181033515) (lf 918829986595848208) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874309) (lf 7379562420672666271798) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 9003074032256896827400) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 7895990175650529263644) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 1130531058946473992) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960233) (lf 9076734911060837531662) (lf 16040960233) (lf 16040960233))) (node (node (lf 14429642887) (lf 1008898681950724136) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925142) (lf 7527091329569755938856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104419557713788950) (lf 140754334023716) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986815065) (lf 8560226089090658467876) (lf 7986815065) (lf 7986815065))) (node (node (lf 8412490009117514285188) (lf 1135012670153392192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559221) (lf 9298167914032467279916) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738600517712) (lf 8707493781512778776584) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211529) (lf 1153051260133146692) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543577607) (lf 3277139) (lf 1543577607) (lf 1543577607)) (node (lf 90673421238057828838834188) (lf 1135007169977434128) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027399305) (lf 9298122883533751631926) (lf 14027399305) (lf 14027399305)) (node (lf 16040960235) (lf 7969660049559096819724) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448974183116652550) (lf 92369915805712) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593337364) (lf 9297978754052024352796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1513262256791060496) (lf 1130534357749841932) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 7986913395) (lf 7674674278363839266836) (lf 7986913395) (lf 7986913395))) (node (node (lf 1261056277933637640) (lf 1135001675037114412) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 3825639465) (lf 9371864816135868874792) (lf 3825639465) (lf 3825639465)) (node (lf 5973401673) (lf 1130534360702631992) (lf 5973401673) (lf 5973401673)) (node (lf 2056427) (lf 9076626837863919976486) (lf 2056427) (lf 2056427))) (node (node (lf 127005875314855) (lf 1008923975214694486) (lf 127005875314855) (lf 127005875314855)) (node (lf 8523341879) (lf 9297978763947629002798) (lf 8523341879) (lf 8523341879)) (node (lf 827459) (lf 7969660047360073564168) (lf 827459) (lf 827459)) (node (lf 3424537) (lf 1153052360450097232) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1140924421) (lf 3490145) (lf 1140924421) (lf 1140924421)) (node (lf 7449468971) (lf 1144026463994478608) (lf 7449468971) (lf 7449468971)) (node (lf 7181279307) (lf 9371909865326282195008) (lf 7181279307) (lf 7181279307)) (node (lf 15906726061) (lf 1153022669072302092) (lf 15906726061) (lf 15906726061))) (node (node (lf 44531361882121) (lf 138549404860432) (lf 44531361882121) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 9371864809538799108124) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1990867) (lf 140754333843470) (lf 1990867) (lf 1990867)) (node (lf 16443662517) (lf 9076861015148939018260) (lf 16443662517) (lf 16443662517))) (node (node (lf 1564823) (lf 819754092724666420) (lf 1564823) (lf 1564823)) (node (lf 499739) (lf 7084360466799689891884) (lf 499739) (lf 499739)) (node (lf 778323) (lf 1130533262801600592) (lf 778323) (lf 778323)) (node (lf 14093884496544902529118) (lf 7969876246530466807864) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 31338833174537) (lf 819740897712504848) (lf 31338833174537) (lf 31338833174537)) (node (lf 17248559295) (lf 9371864819434403758126) (lf 17248559295) (lf 17248559295)) (node (lf 7315726437) (lf 7674593206973476683784) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 9076870070726705397868) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204363) (lf 3440955) (lf 1204363) (lf 1204363)) (node (lf 128105521160357) (lf 810742494416699408) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758931077) (lf 9298059832039456702516) (lf 13758931077) (lf 13758931077)) (node (lf 9003074085041038983332) (lf 8707800026287440527368) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624254603) (lf 3342703) (lf 13624254603) (lf 13624254603)) (node (lf 4362444841) (lf 7084324429206577840156) (lf 4362444841) (lf 4362444841)) (node (lf 130305886871749) (lf 9372081014206750490710) (lf 130305886871749) (lf 130305886871749)) (node (lf 1958123) (lf 8559955861018387841038) (lf 1958123) (lf 1958123))) (node (node (lf 12147990677) (lf 1008892084880957468) (lf 12147990677) (lf 12147990677)) (node (lf 105015777091751) (lf 7527055300772736909352) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443285653) (lf 1130538756467507222) (lf 16443285653) (lf 16443285653)) (node (lf 140204310323383) (lf 7674593222366639472676) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88255274414891845003001860) (lf 1135007172595253302) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1126004373065187498) (lf 7527172396562072010796) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15101305037) (lf 1130537662861443182) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 7969930296323065118788) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3424585) (lf 10000343173) (lf 10000343173)) (node (lf 11745452171) (lf 1144009971319816208) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 9298023804341949300790) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 1153052355618258952) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049477) (lf 3473789) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308953267) (lf 7084360458003596869660) (lf 16308953267) (lf 16308953267)) (node (lf 1958097) (lf 1130538755527983112) (lf 1958097) (lf 1958097)) (node (lf 16040927441) (lf 8707908115977032499214) (lf 16040927441) (lf 16040927441))) (node (node (lf 3825393685) (lf 810742501865848876) (lf 3825393685) (lf 3825393685)) (node (lf 1515577) (lf 7379562412976084877352) (lf 1515577) (lf 1515577)) (node (lf 16577667287) (lf 1130522264866586662) (lf 16577667287) (lf 16577667287)) (node (lf 7852597305) (lf 9076734923155465437220) (lf 7852597305) (lf 7852597305))) (node (node (lf 30239724216359) (lf 918844280247222339) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685058221) (lf 7084360467899201519662) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 5534662808028219293704) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457291) (lf 8781623070961850581072) (lf 3457291) (lf 3457291)))) (node (node (node (lf 2617434119) (lf 3473751) (lf 2617434119) (lf 2617434119)) (node (lf 103915460010125) (lf 963875879145439248) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311039013061) (lf 9372080996614564446262) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040943787) (lf 6789140486433576091660) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171595) (lf 98966985670672) (lf 1171595) (lf 1171595)) (node (lf 134702591025331) (lf 7896071240443822080028) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101206733) (lf 1130485979371716622) (lf 15101206733) (lf 15101206733)) (node (lf 16577880275) (lf 7674728321559367811092) (lf 16577880275) (lf 16577880275))) (node (node (lf 221195) (lf 864786790262095907) (lf 221195) (lf 221195)) (node (lf 532537) (lf 9298167911833444024360) (lf 532537) (lf 532537)) (node (lf 794713) (lf 1130517868833275972) (lf 794713) (lf 794713)) (node (lf 14020088513050675216444) (lf 8560226090190170095654) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8486322024707362447522) (lf 1144031964036055126) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1581247) (lf 7896071250339426730030) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 7969669054559328321544) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 9076843038133824847960) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40134926016521) (lf 3195235) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049810471) (lf 1135030259721961488) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 7896125307828606435400) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 7969930265536739541004) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 756694358065217564) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 9298167905236374257692) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309182611) (lf 1130511268542185492) (lf 16309182611) (lf 16309182611)) (node (lf 16443547829) (lf 7674674279463350894614) (lf 16443547829) (lf 16443547829))) (node (node (lf 1843357) (lf 918833285130903604) (lf 1843357) (lf 1843357)) (node (lf 516123) (lf 8264952087519248678956) (lf 516123) (lf 516123)) (node (lf 104576584825608356753915930) (lf 140754334384208) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457101795695841518534718) (lf 8560226100085774745656) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2751766537) (lf 963856087935844368) (lf 2751766537) (lf 2751766537)) (node (lf 1153027620231151800) (lf 9298167915131978907694) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852630117) (lf 9002758780282980319240) (lf 7852630117) (lf 7852630117)) (lf 3522857))))) (node (node (node (node (node (lf 90117) (lf 3244337) (lf 90117) (lf 90117)) (node (lf 7046897705) (lf 783718697226534928) (lf 7046897705) (lf 7046897705)) (node (lf 42336097181701) (lf 7527091336166825705524) (lf 42336097181701) (lf 42336097181701)) (node (lf 6778560549) (lf 8560117987306438590472) (lf 6778560549) (lf 6778560549))) (node (node (lf 92368171745412) (lf 3211625) (lf 92368171745412) (lf 92368171745412)) (node (lf 1071961176664260774) (lf 6715371533333206204444) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928820162629) (lf 9371909869724328706120) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 8560262104693537964044) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161207443) (lf 819740898585133084) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508503) (lf 7084324435803647606824) (lf 65424767508503) (lf 65424767508503)) (node (lf 14161584277) (lf 1130537656821645332) (lf 14161584277) (lf 14161584277)) (node (lf 8523800663) (lf 9076680872263355498518) (lf 8523800663) (lf 8523800663))) (node (node (lf 352291) (lf 1008905279020490804) (lf 352291) (lf 352291)) (node (lf 94905178124558540946620442) (lf 7527091331768779194412) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 1130538760896692312) (lf 2056403) (lf 2056403)) (node (lf 1148555360443678910) (lf 9002983986652628320312) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 872488965) (lf 3408193) (lf 872488965) (lf 872488965)) (node (lf 1044928033423917192) (lf 963864884028997648) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1646727) (lf 9371864822732938641460) (lf 1646727) (lf 1646727)) (node (lf 7986864231) (lf 8707836055084459556872) (lf 7986864231) (lf 7986864231))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 1369119578441187344) (lf 9297933718055750565916) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 130306155323533) (lf 1130485978969063432) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718383) (lf 7674674275065304383502) (lf 17114718383) (lf 17114718383))) (node (node (lf 3691175943) (lf 774711505823563816) (lf 3691175943) (lf 3691175943)) (node (lf 135801968418983) (lf 6715425583125804515368) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269451923604) (lf 1130517866685792292) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1144050111280234678) (lf 1153012775078117412) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 99517145063557) (lf 900825483422752832) (lf 99517145063557) (lf 99517145063557)) (node (lf 8389140541) (lf 7896125292435443646508) (lf 8389140541) (lf 8389140541)) (node (lf 16980353229) (lf 140754334695542) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 8560262135479863541828) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 13221601413) (lf 13221601413)) (node (lf 3020251173) (lf 1135006070465789968) (lf 3020251173) (lf 3020251173)) (node (lf 12101460473106039078920) (lf 9298059833138968330294) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15638257865) (lf 7969633027961332547596) (lf 15638257865) (lf 15638257865))) (node (node (lf 918820095354028164) (lf 3408255) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987412501) (lf 9297969746852769595420) (lf 64324987412501) (lf 64324987412501)) (node (lf 130855844003982) (lf 1130494775330652172) (lf 130855844003982) (lf 130855844003982)) (node (lf 17248886993) (lf 7969669061156398088212) (lf 17248886993) (lf 17248886993))) (node (node (lf 3825377289) (lf 900814494413422636) (lf 3825377289) (lf 3825377289)) (node (lf 4362543159) (lf 9371810772940340330536) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164759) (lf 1130538757541249062) (lf 135804116164759) (lf 135804116164759)) (node (lf 1693418338057388088) (lf 1153040262869221412) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 88859811084653856798556166) (lf 1144024264971190339) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16980091037) (lf 9297969756748374245422) (lf 16980091037) (lf 16980091037)) (node (lf 141302345441489) (lf 9076437670186895654920) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244303) (lf 9003056057440805912656) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674276) (lf 963880277192015888) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595131529) (lf 9371846814931498893376) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792429645) (lf 1153012773467504652) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9346855575561) (lf 109955994902544) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916265447573) (lf 7896107269240841109532) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085556937) (lf 1130517865209397262) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566579) (lf 8560226080294565445652) (lf 8389566579) (lf 8389566579))) (node (node (lf 10478164998020038606860) (lf 1008901984982138926) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115288703145) (lf 7084333445201925619756) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101272265) (lf 1130537660042870852) (lf 15101272265) (lf 15101272265)) (node (lf 141304224653501) (lf 9076770953051996094502) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2751782949) (lf 1144037459110920259) (lf 2751782949) (lf 2751782949)) (node (lf 1564847) (lf 7896107279136445759534) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 7969732104954111623176) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 1153052360986968152) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 1106053) (lf 1106053)) (node (lf 101716168335525) (lf 900812289282998288) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953940561512599404548) (lf 7527136372163099492404) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638241445) (lf 7969876220142187741192) (lf 15638241445) (lf 15638241445))) (node (node (lf 109962438189190) (lf 3178861) (lf 109962438189190) (lf 109962438189190)) (node (lf 8781505959233624260750) (lf 7895963154052764991516) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 9298122895628379537484) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 1153040261258608652) (lf 1957999) (lf 1957999))) (node (node (lf 1946329093) (lf 900805692213452828) (lf 1946329093) (lf 1946329093)) (node (lf 93696104730989123407855654) (lf 8264916056523206393896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832836757) (lf 1130511268676403222) (lf 14832836757) (lf 14832836757)) (node (lf 69826975162455) (lf 1153035863883120662) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1400995) (lf 1144013269854871604) (lf 1400995) (lf 1400995)) (node (lf 2056381) (lf 9371765739143089799212) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 1130537662458789992) (lf 6510321741) (lf 6510321741)) (node (lf 17249067233) (lf 9076843020541638803512) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 810743593928343568) (lf 1400875) (lf 1400875)) (node (lf 126458200129670) (lf 9298167918430513791028) (lf 126458200129670) (lf 126458200129670)) (node (lf 16577798375) (lf 8707908112678497615880) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143965709) (lf 3539321) (lf 42333143965709) (lf 42333143965709)) (node (lf 3691421747) (lf 7084333436405832597532) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 1130511267736879112) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773452463) (lf 1153029266276384782) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429642899) (lf 864783498371137576) (lf 14429642899) (lf 14429642899)) (node (lf 135801968320663) (lf 9371756729744811786280) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856315822162) (lf 1130534359360454692) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 7986913385) (lf 7674728330355460833316) (lf 7986913385) (lf 7986913385))) (node (node (lf 125906229502117) (lf 963875879145463872) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094009373) (lf 8265105209906579554348) (lf 4094009373) (lf 4094009373)) (node (lf 8523620447) (lf 7674476113383164837896) (lf 8523620447) (lf 8523620447)) (node (lf 3547567) (lf 8707908145663846449220) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7231862348606289805445) (lf 3244369) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7315234853) (lf 918834384642424848) (lf 7315234853) (lf 7315234853)) (node (lf 15638012101) (lf 9298077847537477845046) (lf 15638012101) (lf 15638012101)) (node (lf 15638012073) (lf 6789068428839538032652) (lf 15638012073) (lf 15638012073))) (node (node (lf 918828892453707908) (lf 89620666875920) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64324987297813) (lf 7527091322972686172188) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395921) (lf 1130522263121756172) (lf 53331750395921) (lf 53331750395921)) (node (lf 140753462198480) (lf 8560027921910960783380) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1261038683465875464) (lf 1008900880973791267) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362543157) (lf 9371846801737359360040) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 1130522266074546232) (lf 6510288983) (lf 6510288983)) (node (lf 2072827) (lf 1153055656032239652) (lf 2072827) (lf 2072827))) (node (node (lf 96218610196615) (lf 1135019267223158860) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362592303) (lf 7527091332868290822190) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214430691536) (lf 6124985639985762959368) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3277079) (lf 9003074071839315427408) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1368199) (lf 3408225) (lf 1368199) (lf 1368199)) (node (lf 1062952877763625100) (lf 963882476215304208) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107668906121) (lf 9371864829330008408128) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429720636300764741676) (lf 8707691942095406694412) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 44531361898505) (lf 117658683621392) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025301) (lf 7896125283639350624284) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 1130534357884059662) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 1153040261795479572) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832345229) (lf 1144009973803499566) (lf 14832345229) (lf 14832345229)) (node (lf 105565532881064) (lf 8264925065921484406828) (lf 105565532881064) (lf 105565532881064)) (node (lf 761931) (lf 140754334285892) (lf 761931) (lf 761931)) (node (lf 9445872513899808129212) (lf 9076861025044543668262) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3825541159) (lf 774704900767711248) (lf 3825541159) (lf 3825541159)) (node (lf 4362575929) (lf 7896125293534955274286) (lf 4362575929) (lf 4362575929)) (node (lf 1990819) (lf 9076536749378697986056) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 9076861061328427384936) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 1138823) (lf 1138823)) (node (lf 128105521160359) (lf 1134999473395925008) (lf 128105521160359) (lf 128105521160359)) (node (lf 15369576645) (lf 9371810779537410097204) (lf 15369576645) (lf 15369576645)) (node (lf 16443547845) (lf 1153029265873731592) (lf 16443547845) (lf 16443547845))) (node (node (lf 80396297311661228071944203) (lf 3211631) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 4362461225) (lf 6420241642551826022428) (lf 4362461225) (lf 4362461225)) (node (lf 100344827939109294114897932) (lf 9372081008709192351820) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648378493627318318) (lf 6789068429939049660430) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 12147925139) (lf 963856087936163868) (lf 12147925139) (lf 12147925139)) (node (lf 101717107957927) (lf 6715398561528040243240) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443482309) (lf 1130533258909286422) (lf 16443482309) (lf 16443482309)) (node (lf 140204310421687) (lf 9076861016248450646038) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 29140078338053) (lf 918834390481076278) (lf 29140078338053) (lf 29140078338053)) (node (lf 1466539) (lf 8265006130714777223212) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 1130537662727225452) (lf 6241755165) (lf 6241755165)) (node (lf 17248821441) (lf 9076897063737167347768) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 963865983540641808) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 7527136373262611120182) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958119) (lf 9076861008551869251592) (lf 1958119) (lf 1958119))) (node (node (lf 95118293049483) (lf 3391869) (lf 95118293049483) (lf 95118293049483)) (node (lf 12148170899) (lf 8264925057125391384604) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 1130533257969762312) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248936173) (lf 1153035863346249742) (lf 17248936173) (lf 17248936173))) (node (node (lf 14429905047) (lf 1134999476013858856) (lf 14429905047) (lf 14429905047)) (node (lf 9076626847213796245654) (lf 8264961092519480180776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856315822102) (lf 1130504672680280102) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 7986815033) (lf 8707800041680603316260) (lf 7986815033) (lf 7986815033))) (node (node (lf 8412526037914533249156) (lf 1135012667535679552) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559213) (lf 9371954890327439704108) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 9076428662987640897544) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227913) (lf 1153052359644790852) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 2617319431) (lf 2617319431)) (node (lf 95119232770189) (lf 1144014369366392848) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638143177) (lf 9371909859828724056118) (lf 15638143177) (lf 15638143177)) (node (lf 15906726091) (lf 8559955859918876213260) (lf 15906726091) (lf 15906726091))) (node (node (lf 1215997189231337482) (lf 94568939094032) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 93091568025198314593222676) (lf 9371765730346996776988) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1513262256791027728) (lf 1130537656284774412) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16577896691) (lf 7969822183543728963604) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261056277933621256) (lf 1144008874291871788) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 466997) (lf 8265105207707556298792) (lf 466997) (lf 466997)) (node (lf 729175) (lf 1130537659237564472) (lf 729175) (lf 729175)) (node (lf 2072701) (lf 1153022670817132582) (lf 2072701) (lf 2072701))) (node (node (lf 100617059360903) (lf 1008923970718318659) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341871) (lf 9371765740242601426990) (lf 8523341871) (lf 8523341871)) (node (lf 827427) (lf 1153002877594271752) (lf 827427) (lf 827427)) (node (lf 3490073) (lf 1153056758496673872) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40133315338245) (lf 3514795) (lf 40133315338245) (lf 40133315338245)) (node (lf 3154436111) (lf 1008923970718318608) (lf 3154436111) (lf 3154436111)) (node (lf 12175328511995280900106) (lf 9298167925027583557696) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104127639725) (lf 7674728317161321299980) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5435957261) (lf 138546787147792) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759972) (lf 8265105201110486532124) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728659) (lf 1130493676355878932) (lf 1728659) (lf 1728659)) (node (lf 16980549861) (lf 1153055654958497812) (lf 16980549861) (lf 16980549861))) (node (node (lf 1564815) (lf 864790095440904244) (lf 1564815) (lf 1564815)) (node (lf 1007677) (lf 7379508371979579588652) (lf 1007677) (lf 1007677)) (node (lf 778315) (lf 1130534362313244752) (lf 778315) (lf 778315)) (node (lf 14093884496544902529086) (lf 8560172056890246201400) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 57728185999399) (lf 864776894657298448) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953559225) (lf 8265105211006091182126) (lf 12953559225) (lf 12953559225)) (node (lf 7852597349) (lf 7969741112153366380552) (lf 7852597349) (lf 7852597349)) (node (lf 3260711) (lf 9076897092324469669996) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335435) (lf 3506491) (lf 1335435) (lf 1335435)) (node (lf 128104447385737) (lf 819749693805658128) (lf 128104447385737) (lf 128104447385737)) (node (lf 15369543813) (lf 9371846808334429126708) (lf 15369543813) (lf 15369543813)) (node (lf 1892455) (lf 9002947931467330224136) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 3020234769) (lf 7379472334386467536924) (lf 3020234769) (lf 3020234769)) (node (lf 112713566560397) (lf 9372081019704308629600) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 7674584203072756809742) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147925125) (lf 1134996726765027356) (lf 12147925125) (lf 12147925125)) (node (lf 101717107859607) (lf 7895990182247599030312) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269854691524) (lf 140754333909014) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 140204310192311) (lf 7969741127546529169444) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88255274414894044026257412) (lf 1135007169977540662) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548349) (lf 7896107278036934131756) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 1130538762373087342) (lf 16980386013) (lf 16980386013)) (node (lf 3219847) (lf 8560226106682844512324) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3457353) (lf 11074084997) (lf 11074084997)) (node (lf 15772016811) (lf 864790088797028368) (lf 15772016811) (lf 15772016811)) (node (lf 57730333810761) (lf 9371810780636921724982) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892519) (lf 1153055654153191432) (lf 1892519) (lf 1892519))) (node (node (lf 112710479093893) (lf 3506557) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308920467) (lf 7379508363183486566428) (lf 16308920467) (lf 16308920467)) (node (lf 1712271) (lf 140754333794312) (lf 1712271) (lf 1712271)) (node (lf 17248936145) (lf 9076861011850404134926) (lf 17248936145) (lf 17248936145))) (node (node (lf 5972877333) (lf 810742495423397932) (lf 5972877333) (lf 5972877333)) (node (lf 35737953558581) (lf 7527136365566029725736) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564384919) (lf 1130531060959739942) (lf 14564384919) (lf 14564384919)) (node (lf 7852466233) (lf 1153035864822644772) (lf 7852466233) (lf 7852466233))) (node (node (lf 30239724199943) (lf 963880277192015939) (lf 30239724199943) (lf 30239724199943)) (node (lf 12685058205) (lf 7379508373079091216430) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401323098192) (lf 6789041405042750504968) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3178765) (lf 9002983999846767853648) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884133) (lf 1008911876090232848) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035269) (lf 7527172407557188288576) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 7674584201973245181964) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222795) (lf 98960543219728) (lf 11745222795) (lf 11745222795)) (node (lf 99517816152213) (lf 8265006121918684200988) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712333) (lf 1130493675953225742) (lf 1712333) (lf 1712333)) (node (lf 16577880243) (lf 8560172037099036901396) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286173) (lf 864786796906020910) (lf 1286173) (lf 1286173)) (node (lf 466985) (lf 9371954888128416448552) (lf 466985) (lf 466985)) (node (lf 729161) (lf 1130522266879852612) (lf 729161) (lf 729161)) (node (lf 14020088513050138345532) (lf 8707800042780114944038) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8486285992611741450374) (lf 1144031961552699459) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114341567) (lf 8265006131814288850990) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 1153003977105915912) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 1153049062452035672) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4899282953) (lf 3260771) (lf 4899282953) (lf 4899282953)) (node (lf 61026049777679) (lf 1144037459110920208) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925323) (lf 8265060189303468556360) (lf 1925323) (lf 1925323)) (node (lf 15906676909) (lf 8560226075896518934540) (lf 15906676909) (lf 15906676909))) (node (node (lf 3422724115) (lf 774708756574732316) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424645268) (lf 9371954881531346681884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564352197) (lf 1130522263658627092) (lf 14564352197) (lf 14564352197)) (node (lf 1135041812513980596) (lf 7969822184643240591382) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1843393) (lf 963869287243235380) (lf 1843393) (lf 1843393)) (node (lf 1007679) (lf 9297969755648862617644) (lf 1007679) (lf 1007679)) (node (lf 1810643) (lf 1130531064315183192) (lf 1810643) (lf 1810643)) (node (lf 141304358953199) (lf 9002947957855609290808) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 7046766629) (lf 1008892084880637968) (lf 7046766629) (lf 7046766629)) (node (lf 565315) (lf 9371954891426951331886) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 1153012773199069192) (lf 7315693637) (lf 7315693637)) (lf 3375405))))) (node (node (node (node (node (lf 90119) (lf 3277107) (lf 90119) (lf 90119)) (node (lf 7046766601) (lf 810740295393411088) (lf 7046766601) (lf 7046766601)) (node (lf 11953940561512800755778) (lf 8264961099116549947444) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906709733) (lf 9076626821371245559816) (lf 15906709733) (lf 15906709733))) (node (node (lf 109960357789828) (lf 3260777) (lf 109960357789828) (lf 109960357789828)) (node (lf 1071952929991475342) (lf 7084306414808068325404) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535388872717) (lf 9298167929425630068808) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 8707836057283482812428) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 945853788350218387) (lf 864780749122306076) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 30239992635415) (lf 7379472340983537303592) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443400341) (lf 140754333892628) (lf 16443400341) (lf 16443400341)) (node (lf 8523800631) (lf 1153029266813255702) (lf 8523800631) (lf 8523800631))) (node (node (lf 417827) (lf 1135006073083625524) (lf 417827) (lf 417827)) (node (lf 1564861) (lf 7896026213243641315372) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 140754334449752) (lf 2056395) (lf 2056395)) (node (lf 17249067261) (lf 9076770962947600744504) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 1409359877) (lf 1409359877)) (node (lf 8560118005452542083208) (lf 1008900880973791248) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15503909065) (lf 8265105214304626065460) (lf 15503909065) (lf 15503909065)) (node (lf 7449927719) (lf 8781623031379431981064) (lf 7449927719) (lf 7449927719))) (node (node (lf 15944059559947) (lf 3424633) (lf 15944059559947) (lf 15944059559947)) (node (lf 1369129474180055056) (lf 9371720694350722990108) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 130306960629957) (lf 1130493675550572552) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958063) (lf 7969822180245194080270) (lf 1958063) (lf 1958063))) (node (node (lf 5838921751) (lf 783718705078321192) (lf 5838921751) (lf 5838921751)) (node (lf 135801968418967) (lf 7084360464600666636328) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269854576788) (lf 1130522264732368932) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1112522164304265398) (lf 7674674287159932289060) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125906229469349) (lf 918839888039215168) (lf 125906229469349) (lf 125906229469349)) (node (lf 4094074925) (lf 8265060173910305767468) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 5239505895649074839560) (lf 14832738461) (lf 14832738461)) (node (lf 3424517) (lf 8707836088069808390212) (lf 3424517) (lf 3424517)))) (node (node (node (lf 11074183301) (lf 3440973) (lf 11074183301) (lf 11074183301)) (node (lf 7315234859) (lf 1144013269854748688) (lf 7315234859) (lf 7315234859)) (node (lf 12101532535098593320968) (lf 9371846809433940754486) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 15638257833) (lf 9076437672385918910476) (lf 15638257833) (lf 15638257833))) (node (node (lf 918828891447050372) (lf 3441023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638464533) (lf 9371756723147742019612) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712209) (lf 1130504670935449612) (lf 1712209) (lf 1712209)) (node (lf 1153052362330144976) (lf 1153003977911222292) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 5972860937) (lf 900814488306475052) (lf 5972860937) (lf 5972860937)) (node (lf 3825655849) (lf 7527172394363048755240) (lf 3825655849) (lf 3825655849)) (node (lf 16577650839) (lf 140754334040102) (lf 16577650839) (lf 16577650839)) (node (lf 1693417238545760312) (lf 8707908128071660404772) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 88859811120682653817520134) (lf 963882481382768716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9298023808193998979228) (lf 9371756733043346669614) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101272273) (lf 1152999579059339272) (lf 15101272273) (lf 15101272273)) (node (lf 3375377) (lf 9076843033735778336848) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1171591) (lf 3539291) (lf 1171591) (lf 1171591)) (node (lf 1062944631225090188) (lf 1008916274136809488) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668971721) (lf 7896125303430559924288) (lf 128107668971721) (lf 128107668971721)) (node (lf 68726792429613) (lf 7674674273965792755724) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1140973581) (lf 112161125400592) (lf 1140973581) (lf 1140973581)) (node (lf 134702859493557) (lf 8265042150715703230492) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027432137) (lf 1130522263255973902) (lf 14027432137) (lf 14027432137)) (node (lf 7852679221) (lf 8707800032884510294036) (lf 7852679221) (lf 7852679221))) (node (node (lf 85837127663780156267462668) (lf 1008901980485607470) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105565532897460) (lf 7379481350381815316524) (lf 105565532897460) (lf 105565532897460)) (node (lf 123159866687688) (lf 1130538759554515012) (lf 123159866687688) (lf 123159866687688)) (node (lf 9445872513900345131228) (lf 1153040263003439142) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 31338833174565) (lf 1144052854756982908) (lf 31338833174565) (lf 31338833174565)) (node (lf 17114325167) (lf 8265042160611307880494) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 8560027915313891016712) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 9076897081329353392216) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 918826688060915728) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758963909) (lf 7896071253637961613364) (lf 13758963909) (lf 13758963909)) (node (lf 16443613413) (lf 8560172030501967134728) (lf 16443613413) (lf 16443613413))) (node (node (lf 109962438189188) (lf 3244397) (lf 109962438189188) (lf 109962438189188)) (node (lf 3154485289) (lf 8264898035527627112476) (lf 3154485289) (lf 3154485289)) (node (lf 100344237589254090412032012) (lf 9371909871923351961676) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438324271) (lf 9003056020057410568204) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3557007381) (lf 918823944650850332) (lf 3557007381) (lf 3557007381)) (node (lf 93696104730989123407855638) (lf 9297933724652820332584) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443449541) (lf 1130517865746268182) (lf 16443449541) (lf 16443449541)) (node (lf 69826975031351) (lf 9076770944255903072278) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1466531) (lf 864791188308672547) (lf 1466531) (lf 1466531)) (node (lf 1564851) (lf 7379562415175108132908) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 1130538761970434152) (lf 8389402717) (lf 8389402717)) (node (lf 17249067201) (lf 1153049060304551992) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 3154485291) (lf 819750793317302288) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 9371954894725486215220) (lf 1646665) (lf 1646665)) (node (lf 1908967) (lf 9076842994153359736840) (lf 1908967) (lf 1908967))) (node (node (lf 42334217707533) (lf 3187075) (lf 42334217707533) (lf 42334217707533)) (node (lf 3691405331) (lf 7379481341585722294300) (lf 3691405331) (lf 3691405331)) (node (lf 8117504253868195217548) (lf 1130517864806744072) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 7969930266636251168782) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145171) (lf 918826693899681832) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 7084369471799921393704) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12617996333166656897046) (lf 1130537657895387172) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 7986913369) (lf 1153029267752779812) (lf 7986913369) (lf 7986913369))) (node (node (lf 125906229436549) (lf 1008911880586788928) (lf 125906229436549) (lf 125906229436549)) (node (lf 8389107757) (lf 9298122878036193493036) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 7969624018563054534664) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 1153049061109858372) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3293521) (lf 1105927) (lf 1105927)) (node (lf 7315234829) (lf 963870381587218448) (lf 7315234829) (lf 7315234829)) (node (lf 13490495625) (lf 9371864823832450269238) (lf 13490495625) (lf 13490495625)) (node (lf 1049465172316979368) (lf 7231790286609372577804) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1171471) (lf 85766403489808) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 7896026204447548293148) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750363153) (lf 1130531059214909452) (lf 53331750363153) (lf 53331750363153)) (node (lf 140753462165712) (lf 7231871355800711905300) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 1261056275651919880) (lf 1008900885470511148) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4362543157) (lf 8265060171711282511912) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 1130531062167699512) (lf 6510288983) (lf 6510288983)) (node (lf 2089211) (lf 7674674288259443916838) (lf 2089211) (lf 2089211))) (node (node (lf 127005338443943) (lf 1135019264605519939) (lf 127005338443943) (lf 127005338443943)) (node (lf 8523358271) (lf 7896026214343152943150) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 6789068426640514777096) (lf 843877) (lf 843877)) (node (lf 3375385) (lf 9076861048134287851600) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 1008918473160097808) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443753096) (lf 8265105220901695832128) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16980484331) (lf 9002839847275296391180) (lf 16980484331) (lf 16980484331))) (node (node (lf 5435957263) (lf 117653516083216) (lf 5435957263) (lf 5435957263)) (node (lf 103915996881045) (lf 8265060165114212745244) (lf 103915996881045) (lf 103915996881045)) (node (lf 12470512451469747699730) (lf 1130537656418992142) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980549875) (lf 8707908119275567382548) (lf 16980549875) (lf 16980549875))) (node (node (lf 990895282651824268) (lf 1144009971319988270) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 516157) (lf 9297942734051098345516) (lf 516157) (lf 516157)) (node (lf 1007709) (lf 1130522267685158992) (lf 1007709) (lf 1007709)) (node (lf 9335178535360133824700) (lf 1153056755678101542) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2751782921) (lf 783712100156669968) (lf 2751782921) (lf 2751782921)) (node (lf 1441187619047702584) (lf 8265060175009817395246) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1089999768121016482) (lf 1153011673687425032) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3162407) (lf 9076897090125446414440) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 1144006672784883728) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490495621) (lf 7527172400960118521908) (lf 13490495621) (lf 13490495621)) (node (lf 16443547813) (lf 7969930263337716285448) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722763) (lf 3244399) (lf 9597722763) (lf 9597722763)) (node (lf 3154452497) (lf 6641602571436743295004) (lf 3154452497) (lf 3154452497)) (node (lf 114912724082885) (lf 9298167937122211463254) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648386740300070958) (lf 7231790287708884205582) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 99516339626117) (lf 1008892084880695324) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957911) (lf 7084333443002902364200) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832672917) (lf 1130534358420930582) (lf 14832672917) (lf 14832672917)) (node (lf 135805995245751) (lf 1153056754604359702) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88255274414894044227608610) (lf 918834384642531382) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 2056371) (lf 9298023798844391161900) (lf 2056371) (lf 2056371)) (node (lf 8389369885) (lf 1130538762238869612) (lf 8389369885) (lf 8389369885)) (node (lf 1157564759124213952) (lf 1153055657374416952) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 78582687194285503361908741) (lf 3293509) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 11611234443) (lf 1008901980485435408) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 7896071254737473241142) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911015) (lf 1153051256106614792) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093899) (lf 3416479) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308936883) (lf 9297942725255005323292) (lf 16308936883) (lf 16308936883)) (node (lf 1712331) (lf 1130534357481406472) (lf 1712331) (lf 1712331)) (node (lf 16040960209) (lf 8781623034677966864398) (lf 16040960209) (lf 16040960209))) (node (node (lf 963870385950048390) (lf 1144006675268616232) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 9297978760649094119464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672278) (lf 1130511269750145062) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986683961) (lf 8781587017975575740452) (lf 7986683961) (lf 7986683961))) (node (node (lf 8412526040113556504708) (lf 1144019869408149568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559197) (lf 9372080991117006307372) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457348696) (lf 1152998479547695112) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293449) (lf 8560262142076933308496) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543626759) (lf 3408215) (lf 1543626759) (lf 1543626759)) (node (lf 130303739125925) (lf 900825483422728208) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564270217) (lf 9298167919530025418806) (lf 14564270217) (lf 14564270217)) (node (lf 15906726059) (lf 1153002877862707212) (lf 15906726059) (lf 15906726059))) (node (node (lf 1215997189231337478) (lf 95668450738192) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 101716973740197) (lf 7379562406379015110684) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396644407632368042000) (lf 1130538755796418572) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16443662547) (lf 9076626827968315326484) (lf 16443662547) (lf 16443662547))) (node (node (lf 237595) (lf 1144008871808360492) (lf 237595) (lf 237595)) (node (lf 4362543145) (lf 9298122875837170237480) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 1130538758749208632) (lf 6510288969) (lf 6510288969)) (node (lf 14020088513050675347548) (lf 1153029267886997542) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 127005875364007) (lf 1135024764781297750) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575607) (lf 7379562416274619760686) (lf 12953575607) (lf 12953575607)) (node (lf 843843) (lf 6789077433839769534472) (lf 843843) (lf 843843)) (node (lf 3522841) (lf 8707908156658962727000) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2751602697) (lf 3539297) (lf 2751602697) (lf 2751602697)) (node (lf 7449468967) (lf 1135024762163740688) (lf 7449468967) (lf 7449468967)) (node (lf 1679563) (lf 9371954901322555981888) (lf 1679563) (lf 1679563)) (node (lf 130307900154029) (lf 7969876222341210996748) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5435957257) (lf 139648916504592) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424759956) (lf 9298122869240100470812) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 1130494775867523092) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461493) (lf 7674584207470803320854) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12751913102) (lf 864790088998453300) (lf 12751913102) (lf 12751913102)) (node (lf 516147) (lf 7527082324569524437036) (lf 516147) (lf 516147)) (node (lf 778267) (lf 1130537660848177232) (lf 778267) (lf 778267)) (node (lf 14093884496544902398014) (lf 1153029269094957112) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57727112241161) (lf 900805692213133328) (lf 57727112241161) (lf 57727112241161)) (node (lf 17248559293) (lf 9298122879135705120814) (lf 17248559293) (lf 17248559293)) (node (lf 7047258181) (lf 8560036922513145774088) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 1153056760375722092) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 128105521160329) (lf 864785690750451728) (lf 128105521160329) (lf 128105521160329)) (node (lf 1026932878649892996) (lf 7896125296833490157620) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449944167) (lf 9076734907762302648328) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 4362444817) (lf 7527046286976412385308) (lf 4362444817) (lf 4362444817)) (node (lf 130305886871693) (lf 1130480481410842632) (lf 130305886871693) (lf 130305886871693)) (node (lf 1958119) (lf 7674593210272011567118) (lf 1958119) (lf 1958119))) (node (node (lf 810733704834072708) (lf 1134992876326379548) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669479) (lf 8264925063722461151272) (lf 135802102669479) (lf 135802102669479)) (node (lf 990910679371776148) (lf 1130494776941264932) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 135805189939383) (lf 8560036937906308562980) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99517413531813) (lf 1144014371850010678) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575925) (lf 8265042159511796252716) (lf 4362575925) (lf 4362575925)) (node (lf 1810637) (lf 140754334629998) (lf 1810637) (lf 1810637)) (node (lf 3293443) (lf 8707800059272789360708) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3490121) (lf 13221568645) (lf 13221568645)) (node (lf 15771984011) (lf 918833285130780688) (lf 15771984011) (lf 15771984011)) (node (lf 48933703852041) (lf 7527172402059630149686) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 1153056753664835592) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 3539325) (lf 112711552835717) (lf 112711552835717)) (node (lf 8929043885775664726162) (lf 7527082315773431414812) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1958091) (lf 639588121155059724) (lf 1958091) (lf 1958091)) (node (lf 17248919785) (lf 1153056754067488782) (lf 17248919785) (lf 17248919785))) (node (node (lf 3825393673) (lf 819749701120606252) (lf 3825393673) (lf 3825393673)) (node (lf 3825655861) (lf 7896071247040891846696) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 1130533259983028262) (lf 135804250415255) (lf 135804250415255)) (node (lf 7047159865) (lf 8560262117887677497380) (lf 7047159865) (lf 7047159865))) (node (node (lf 56628540203047) (lf 1008916278633300040) (lf 56628540203047) (lf 56628540203047)) (node (lf 16980091061) (lf 7527082325669036064814) (lf 16980091061) (lf 16980091061)) (node (lf 15101305049) (lf 7674485120582419595272) (lf 15101305049) (lf 15101305049)) (node (lf 3244301) (lf 9076770976141740277840) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3539287) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 1135012667535654928) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455598217) (lf 7896107289032050409536) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 7969732107153134878732) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 100060054863888) (lf 11745222791) (lf 11745222791)) (node (lf 134702322573477) (lf 9298023790048298139676) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101206729) (lf 1130494775464869902) (lf 15101206729) (lf 15101206729)) (node (lf 16309182643) (lf 8707745989688981749780) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478020865789331144716) (lf 864786790463569966) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288719541) (lf 9372080988917983051816) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272279) (lf 1130531062973005892) (lf 15101272279) (lf 15101272279)) (node (lf 114852565098911132447113276) (lf 1153035864956862502) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8486322021408760414342) (lf 1135030262339436640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292335) (lf 9298023799943902789678) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 6125057697579801018376) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 9076861052532334362712) (lf 3473693) (lf 3473693)))) (node (node (node (lf 79791760605864921497911300) (lf 3309923) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131403384971407) (lf 1144052852273938448) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663115) (lf 9298077857433082495048) (lf 1663115) (lf 1663115)) (node (lf 16980484301) (lf 8707800028486463782924) (lf 16980484301) (lf 16980484301))) (node (node (lf 10134659219) (lf 810737553593761820) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 9372080982320913285148) (lf 1499191) (lf 1499191)) (node (lf 16443449555) (lf 1130531059751780372) (lf 16443449555) (lf 16443449555)) (node (lf 2023543) (lf 8560117995003019984918) (lf 2023543) (lf 2023543))) (node (node (lf 15033958556) (lf 963869282075697204) (lf 15033958556) (lf 15033958556)) (node (lf 417835) (lf 9371756731943835041836) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 1130533263338471512) (lf 1810635) (lf 1810635)) (node (lf 1153061709118619886) (lf 9076734934150581715000) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 57728185999397) (lf 1134992876326060048) (lf 57728185999397) (lf 57728185999397)) (node (lf 614467) (lf 9372080992216517935150) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 7231952413996934955016) (lf 7315693605) (lf 7315693605)) (lf 3391789))))) (node (node (node (node (node (lf 548875) (lf 3391797) (lf 548875) (lf 548875)) (node (lf 57728185999369) (lf 819747494782369808) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681079912863791333380) (lf 9371765743541136310324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 1153022668803866632) (lf 16443580645) (lf 16443580645))) (node (node (lf 900812293645844612) (lf 3309929) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071961176664260750) (lf 7379454319987958022172) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162573) (lf 9371954905720602493000) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 9002983962463372509196) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 864776894858919964) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 7527046293573482151976) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832836805) (lf 1130494776001740822) (lf 14832836805) (lf 14832836805)) (node (lf 7986667575) (lf 7969930271034297679894) (lf 7986667575) (lf 7986667575))) (node (node (lf 1351843) (lf 1135006070465912884) (lf 1351843) (lf 1351843)) (node (lf 1548467) (lf 8264961094718503436332) (lf 1548467) (lf 1548467)) (node (lf 137453719142602) (lf 1130533264412213352) (lf 137453719142602) (lf 137453719142602)) (node (lf 141304359002337) (lf 1153040264211398712) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962468488) (lf 1135001672419213328) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1892567) (lf 9298122882434240004148) (lf 1892567) (lf 1892567)) (node (lf 7986798631) (lf 9076770936559321677832) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740152582155) (lf 3449251) (lf 24740152582155) (lf 24740152582155)) (node (lf 1369129474045837328) (lf 6641611578635998052380) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 121509793800333) (lf 1130494775062216712) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718443) (lf 9076626824669780443150) (lf 17114718443) (lf 17114718443))) (node (node (lf 10256777044238822162438) (lf 810740302842593320) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015642742935) (lf 7379508369780556333096) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 1130531060825522212) (lf 1761367) (lf 1761367)) (node (lf 1144050110474928310) (lf 8560118002699601379364) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 125905424130181) (lf 918839882200670272) (lf 125905424130181) (lf 125905424130181)) (node (lf 4094074909) (lf 9298077842039919706156) (lf 4094074909) (lf 4094074909)) (node (lf 16980353181) (lf 5460866824533992112136) (lf 16980353181) (lf 16980353181)) (node (lf 3449251) (lf 9076770969544670511172) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 864791188308672528) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027399365) (lf 7896125297933001785398) (lf 14027399365) (lf 14027399365)) (node (lf 15638241481) (lf 1152999579327774732) (lf 15638241481) (lf 15638241481))) (node (node (lf 918828892453707914) (lf 3506559) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64325255864357) (lf 7084369465202851627036) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395977) (lf 1130511268005314572) (lf 53331750395977) (lf 53331750395977)) (node (lf 140753462198504) (lf 7231862348601457147924) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 5973155861) (lf 918828892922937388) (lf 5973155861) (lf 5973155861)) (node (lf 3825655849) (lf 8265042157312772997160) (lf 3825655849) (lf 3825655849)) (node (lf 1108004270019068054) (lf 1130511270958104632) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1024123) (lf 1153049058962374692) (lf 1024123) (lf 1024123))) (node (node (lf 88859811120685952352403462) (lf 963882476215304259) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564735) (lf 7084369475098456277038) (lf 1564735) (lf 1564735)) (node (lf 17248821465) (lf 5534689829625983565832) (lf 17248821465) (lf 17248821465)) (node (lf 3408145) (lf 1153049061915164752) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763674252) (lf 1135017065582231568) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311039013001) (lf 8265060184905422045248) (lf 119311039013001) (lf 119311039013001)) (node (lf 59930162339885) (lf 7969822179145682452492) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 44531361898509) (lf 112155286855696) (lf 44531361898509) (lf 44531361898509)) (node (lf 101716973625493) (lf 9298059818845317169180) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206733) (lf 1130531059349127182) (lf 15101206733) (lf 15101206733)) (node (lf 8389566565) (lf 9076734914359372414996) (lf 8389566565) (lf 8389566565))) (node (node (lf 10537312397) (lf 1135002774548742190) (lf 10537312397) (lf 10537312397)) (node (lf 101717040857256) (lf 7527055302971760164908) (lf 101717040857256) (lf 101717040857256)) (node (lf 778333) (lf 140750642249755) (lf 778333) (lf 778333)) (node (lf 9445872513900345131196) (lf 8707908129171172032550) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 22542605918217) (lf 1144052852273938499) (lf 22542605918217) (lf 22542605918217)) (node (lf 2089151) (lf 9298059828740921819182) (lf 2089151) (lf 2089151)) (node (lf 1990891) (lf 8707601867903835865096) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 8781713156148537688168) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 963862685005709328) (lf 128104447402149) (lf 128104447402149)) (node (lf 125907840344261) (lf 8265006135112823734324) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 8707745983091911983112) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 3309933) (lf 1138699) (lf 1138699)) (node (lf 4362461229) (lf 9297915703657241051164) (lf 4362461229) (lf 4362461229)) (node (lf 100344827885064449117683724) (lf 9298167931624653324364) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826438291503) (lf 9076861010750892507148) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516339626131) (lf 918820090991370268) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104703966975552176150) (lf 9371720700947792756776) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564237461) (lf 1130522263792844822) (lf 14564237461) (lf 14564237461)) (node (lf 113039213249465437307715638) (lf 1153040261929697302) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1351717) (lf 864791194952532022) (lf 1351717) (lf 1351717)) (node (lf 1564843) (lf 7527136367765052981292) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 140754334580840) (lf 6510321693) (lf 6510321693)) (node (lf 17249050849) (lf 9076861034940148318264) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (node (lf 3154468875) (lf 864786790262095888) (lf 3154468875) (lf 3154468875)) (node (lf 48933703852101) (lf 9372080995515052818484) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257831) (lf 1153049057083326472) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 92487031301390908245950482) (lf 7527055294175667142684) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854109071898132620) (lf 1130522262853320712) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718383) (lf 8707800029585975410702) (lf 17114718383) (lf 17114718383))) (node (node (lf 12282159239) (lf 1008898686447255592) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 7379517376979811090472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 1130538757407031332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913337) (lf 7969930278730879074340) (lf 7986913337) (lf 7986913337))) (node (node (lf 8412526040113757855906) (lf 1008911876090257472) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8389107741) (lf 9371909854331165917228) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 8559919828922833928200) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 9076861041537218084932) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3162451) (lf 1006706695) (lf 1006706695)) (node (lf 59926403915789) (lf 1008906378532012048) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564335817) (lf 8265105215404137693238) (lf 14564335817) (lf 14564335817)) (node (lf 7449976939) (lf 7674512144379207122956) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448974183116652550) (lf 92361661374480) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593337380) (lf 8264961085922410414108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1513254010118275088) (lf 1130533258238197772) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 140753327947984) (lf 7674593213570546450452) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 1261056277933637652) (lf 1008900880973979692) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 3825639465) (lf 9298077839840896450600) (lf 3825639465) (lf 3825639465)) (node (lf 5973401673) (lf 1130533261190987832) (lf 5973401673) (lf 5973401673)) (node (lf 2056435) (lf 8560118003799113007142) (lf 2056435) (lf 2056435))) (node (node (lf 100616656707719) (lf 1144026463994478659) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228309039) (lf 8264961095818015064110) (lf 4228309039) (lf 4228309039)) (node (lf 876645) (lf 7674512142180183867400) (lf 876645) (lf 876645)) (node (lf 3408153) (lf 1153051260938453072) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1140924423) (lf 3473761) (lf 1140924423) (lf 1140924423)) (node (lf 3154468903) (lf 1135019264605519888) (lf 3154468903) (lf 3154468903)) (node (lf 1663051) (lf 9298122889031309770816) (lf 1663051) (lf 1663051)) (node (lf 15906726093) (lf 9076626823570268815372) (lf 15906726093) (lf 15906726093))) (node (node (lf 1140957193) (lf 123151745310736) (lf 1140957193) (lf 1140957193)) (node (lf 134702322458773) (lf 9298077833243826683932) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761491) (lf 1130538755930636302) (lf 1761491) (lf 1761491)) (node (lf 139104664576181) (lf 1153049057888632852) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237135) (lf 819754099167117364) (lf 1237135) (lf 1237135)) (node (lf 499763) (lf 9371729710346070769708) (lf 499763) (lf 499763)) (node (lf 761883) (lf 1130531063778312272) (lf 761883) (lf 761883)) (node (lf 2089087) (lf 7674728341350577111096) (lf 2089087) (lf 2089087))) (node (node (lf 7046766631) (lf 810733698323546128) (lf 7046766631) (lf 7046766631)) (node (lf 12953575609) (lf 9298077843139431333934) (lf 12953575609) (lf 12953575609)) (node (lf 1876069) (lf 6789149491433807593480) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 1153056760107286632) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 101716168319113) (lf 783720896249823248) (lf 101716168319113) (lf 101716168319113)) (node (lf 15369609413) (lf 8265042163909842763828) (lf 15369609413) (lf 15369609413)) (node (lf 15369543845) (lf 8560226073697495678984) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 4362461201) (lf 6715389547731715719196) (lf 4362461201) (lf 4362461201)) (node (lf 114912724082829) (lf 9371954913417183887446) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718443) (lf 7674512145478718750734) (lf 17114718443) (lf 17114718443))) (node (node (lf 10537312389) (lf 1008895937198424092) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669491) (lf 7379481348182792060968) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443482261) (lf 1130537656955863062) (lf 16443482261) (lf 16443482261)) (node (lf 140204310323415) (lf 6789149506826970382372) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88255274378863047984037892) (lf 1008906378532118582) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2056363) (lf 9371810775139363586092) (lf 2056363) (lf 2056363)) (node (lf 1843421) (lf 140754334613612) (lf 1843421) (lf 1843421)) (node (lf 3187075) (lf 1153056756886061112) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 1135002771930857488) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 8265006136212335362102) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023655) (lf 9076870015751124008968) (lf 2023655) (lf 2023655))) (node (node (lf 112711552835723) (lf 3441021) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282388627) (lf 9371729701549977747484) (lf 12282388627) (lf 12282388627)) (node (lf 16040730827) (lf 1130537656016338952) (lf 16040730827) (lf 16040730827)) (node (lf 17248936169) (lf 9076770939857856561166) (lf 17248936169) (lf 17248936169))) (node (node (lf 1543675913) (lf 783720904101576748) (lf 1543675913) (lf 1543675913)) (node (lf 9076653868811560468630) (lf 9371765736944066543656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384979) (lf 1130517866820010022) (lf 14564384979) (lf 14564384979)) (node (lf 7852597337) (lf 9002947946860493013028) (lf 7852597337) (lf 7852597337))) (node (node (lf 1368103) (lf 1144019866924638272) (lf 1368103) (lf 1368103)) (node (lf 16980123837) (lf 6715425586424339398702) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348688) (lf 5460875831733246869512) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326217) (lf 8707836094666878156880) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125901) (lf 918839882200645648) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638012041) (lf 9371954895824997842998) (lf 15638012041) (lf 15638012041)) (node (lf 16040943819) (lf 1153003977374351372) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222795) (lf 95662008287248) (lf 11745222795) (lf 11745222795)) (node (lf 101716973740181) (lf 7527136358968959959068) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027432137) (lf 140754333827084) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 1153022669609173012) (lf 16443662515) (lf 16443662515))) (node (node (lf 221203) (lf 819750800632234030) (lf 221203) (lf 221203)) (node (lf 4362543145) (lf 9371909852132142661672) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 140754334187576) (lf 6510288969) (lf 6510288969)) (node (lf 14020088513050675347516) (lf 7969930279830390702118) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6715398561535624495238) (lf 1135024762163740739) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575599) (lf 7527136368864564609070) (lf 12953575599) (lf 12953575599)) (node (lf 942147) (lf 7674521149379438624776) (lf 942147) (lf 942147)) (node (lf 3375389) (lf 9003056061838852423768) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4899086345) (lf 3162467) (lf 4899086345) (lf 4899086345)) (node (lf 7449468943) (lf 1144031961552699408) (lf 7449468943) (lf 7449468943)) (node (lf 15772262603) (lf 9372081002112122585152) (lf 15772262603) (lf 15772262603)) (node (lf 16980484325) (lf 1153029266142167052) (lf 16980484325) (lf 16980484325))) (node (node (lf 10035389073414974177288) (lf 139646432993296) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9002839869819446395028) (lf 9371909845535072895004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 1130504671472320532) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 1153012774138593302) (lf 16980549813) (lf 16980549813))) (node (node (lf 1581213) (lf 918833290969448500) (lf 1581213) (lf 1581213)) (node (lf 516139) (lf 7896017206044386557996) (lf 516139) (lf 516139)) (node (lf 614427) (lf 1130538760359821392) (lf 614427) (lf 614427)) (node (lf 14093884496544365527102) (lf 7969930289725995352120) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3825541157) (lf 918820090991050768) (lf 3825541157) (lf 3825541157)) (node (lf 17248559289) (lf 9371909855430677545006) (lf 17248559289) (lf 17248559289)) (node (lf 7047258149) (lf 8707610875103090622472) (lf 7047258149) (lf 7047258149)) (lf 3326247)))) (node (node (node (node (lf 729663413244969092) (lf 3350935) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 828755251310133384) (lf 900814488306286608) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1761481) (lf 8265060178308352278580) (lf 1761481) (lf 1761481)) (node (lf 7986815079) (lf 1153035862943596552) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624500363) (lf 3277175) (lf 13624500363) (lf 13624500363)) (node (lf 4362412049) (lf 7895981168451274506268) (lf 4362412049) (lf 4362412049)) (node (lf 130306155323589) (lf 1130481580922486792) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911023) (lf 7969741115451901263886) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 1144003926019784732) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 9297942731852075089960) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269854691476) (lf 1130504672546062372) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1144050111280365782) (lf 8707610890496253411364) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 95119098552453) (lf 1144014369366499382) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362575917) (lf 9298059827641410191404) (lf 4362575917) (lf 4362575917)) (node (lf 2072797) (lf 1130538762775740532) (lf 2072797) (lf 2072797)) (node (lf 3326211) (lf 9076734940747651481668) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3539273) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 963869282075574288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 7896107283534492270646) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047028777) (lf 6789041407241773760524) (lf 7047028777) (lf 7047028777))) (node (node (lf 112711552966797) (lf 3359103) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 7896017197248293535772) (lf 1482805) (lf 1482805)) (node (lf 1663119) (lf 1130484879725854732) (lf 1663119) (lf 1663119)) (node (lf 15906709713) (lf 6789077440436839301140) (lf 15906709713) (lf 15906709713))) (node (node (lf 5972877321) (lf 864785697394393132) (lf 5972877321) (lf 5972877321)) (node (lf 3825655861) (lf 8265006128515753967656) (lf 3825655861) (lf 3825655861)) (node (lf 16577650899) (lf 1130534359494672422) (lf 16577650899) (lf 16577650899)) (node (lf 1693418338862825528) (lf 8707836070477622345764) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 88858040197222780681601030) (lf 1008916274136809539) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12684992669) (lf 7896017207143898185774) (lf 12684992669) (lf 12684992669)) (node (lf 15101305041) (lf 7969633025762309292040) (lf 15101305041) (lf 15101305041)) (node (lf 3162383) (lf 1153040265822011472) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884109) (lf 1144019866924613648) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107668906181) (lf 8265042170506912530496) (lf 128107668906181) (lf 128107668906181)) (node (lf 68726792478797) (lf 9076536751577721241612) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1171591) (lf 105564055535632) (lf 1171591) (lf 1171591)) (node (lf 134702322573461) (lf 9371810766343270563868) (lf 134702322573461) (lf 134702322573461)) (node (lf 1712329) (lf 1130504671069667342) (lf 1712329) (lf 1712329)) (node (lf 9224480056519836713138) (lf 8781532965983954173972) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164980977407000588) (lf 900815593925050414) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101717107974313) (lf 6641611587432091074604) (lf 101717107974313) (lf 101717107974313)) (node (lf 14564384969) (lf 1130533261996294212) (lf 14564384969) (lf 14564384969)) (node (lf 141304224719085) (lf 8560262118987189125158) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8486322024707295297670) (lf 1135030259721961539) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564855) (lf 9371810776238875213870) (lf 1564855) (lf 1564855)) (node (lf 1876131) (lf 6789140484234552836104) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 1153051261475323992) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110512261111943) (lf 3342691) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403384938639) (lf 6346436651858344083484) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 9371864833728054919240) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 9076734909961325903884) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013707411) (lf 810733699330375708) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 6420241649148895789096) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564352149) (lf 1130533258775068692) (lf 14564352149) (lf 14564352149)) (node (lf 8523800691) (lf 9076626829067826954262) (lf 8523800691) (lf 8523800691))) (node (node (lf 303139) (lf 1008905279020367907) (lf 303139) (lf 303139)) (node (lf 417819) (lf 7084369473998944649260) (lf 417819) (lf 417819)) (node (lf 2056413) (lf 1130534362850115672) (lf 2056413) (lf 2056413)) (node (lf 1153061709118619838) (lf 1153035866164822072) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 57727112224777) (lf 1144000075715018768) (lf 57727112224777) (lf 57727112224777)) (node (lf 680003) (lf 7084369478396991160372) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 7674674271766769500168) (lf 7852564549) (lf 7852564549)) (lf 3178801))))))
set_option maxRecDepth 524288 in
private def p38439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x130474d50df8c4e437a8aec31d03b944ae798912b229f1af479d512b9e623ccc8a78f2f22563c64029911d0f6a219c3fa805303023cec35b8f350c4a44ba8abc3fb22ad44763168d2300fa05140108029223a3b24795844b0c121074215915b89de14548acc49b0b0d455e0148408a2ab09cc74d5153883e1c7a895cf33229e3cbc316912b22834504792512b9e66453c895515184760e62869d0d31061453e3168453085614ec29c8ef51e7201448a587b70f6a207c43388990fea453c78c81810c4e0c1c0e2514f8c5a114c21585391e7214ec77a8189027a3c9410981db04da1a9479a864f0c461a4a8a6c62f21411a463278690a29300a40129148a29701f409b802922933b248a3c50f1e55451635b8f3aa28709cc0e15141a14204fc77a513f82923c9289ec13b1d9144ee2e38564a26744cc2b25139828a3b2289bc16702f944d6034813d1de944ce2e38f3aa26305c41cc512f84ea070a896c3fb0bfe1022895c1491e5d44a62778546a24f1b4c30985eca24b130479a5123807e44860b390e4a23f0c1c884511d804e008c72d511b90ce1ed288cc05d01110cd631b806108550cce199838d0669445e01b90f4a22b181c326510983024422889c03b00c20222888c18104e6070c067c0cf221f1fc4886c89d0f85442e29d842aa213188402c81c4a20f087417dc46b01150bde17d838705ed414603590508efb1a843be505d87ca4172882c3a3073a0e7c5bd510381fa0472880c617036943fe2818586a1fb025406050fb8da61bea87cc6d30c261bea7e1c12902020be41b241df87be0f8c0ef4f7b87ba0cb2743cf7b21f23f0c7da4e699d0e399c73487371cd943e67bd8f789f871cec7e14fbb815a2bb2746c81f11113a1e7468e870e723a0a746c73d0e763a320cbc17f0056093c0cb4f7b9ef63eec39c8f769ef71cf439b8f7aa1d71b4c87550f782320bd287ac09501891c9e3a6874b0f291c8e39185e30e4d43ce0c490f18c72077a877c3d720c120761c1882d103943b618688c5101f229c40750eb8c621dec39050e989f21684088851ea1cf098c13582350185439604a80c2a1c713c436f50e1831608d400f50df860207127f2c0170bd93e4e7c987390e6e3e127c9cf930e7a3f9286ec2b10731436e397872d1f0143660c486350bd9435e41587aea1ab03cc07a8db28fcb01f43f290d3915e1ec2401c89d1005434632081c3219f20ac440484d90ce2132866c8ad0ffd432e45687aea1931cac6bb50c784660a02681cd53058a340a862c5ed0e9e1b642c348b386920d6461847a391661e8c861c86b0b69229645b87410f4f1e9c452475787461d5a860c58d0ea942fe1fd8406a17b05fc0cb47578e8e1d5a85dc05d010942e61108229039602123aac7470ea91b563a786d4a16f0fec2fa8431080d1ef63de87e6a16b14042c346d58daa161a859c6f70ed1032e1f38780818f031c00680caa163167420684aca15f1d3438d877ea15b1bcc37685eca1571d243818770a1530eb4334875a8ad721c4439882889271944046448f891e15ac249479b87b61e023b5c5a30ed502363a587690ed61b4c30685ec81170234005808a8f3300243cd8798892f026424b80c48a87006404c81350a86161a853c5b70eee429645f88688fa3229c3e850a387ca1e0a850c1890636084c0ee509f8bee065a84ec5390855144e28085130b0d426e15c8398a133167425750978c5a10aa84ac2b1065d424e8498f771ef21cc47be5093a1263ed439a8fc4a1271cf43998fbca1230ef41e081b4a11f03f409a47838e9a1e0a846c1870092007a845c4ef0b0d42262ce8586a10f08cc1304891915a2242842c4b50a82161a841cceb0b0d420630b8049083941fe4338834a0fb22bc3f2507b8da61c923f5c53b089e10aa3d0c7a10fd541e681f8408a0ef161c1c5816ca0eb166423a84d9095941c625d9070a0e716542c78bb0a0e312e4143506f8e9a077c31a86390f0541b631c81dca0d706240ef50698d5e419e0708286a0cb045c088801ea0c70384830c233050d417e2ce851ca0bb1d343578780a0b7062431d81de8f7b22743de488d913a223282cc67d0d022ec282bc599095941563a5876aa0a722bc41850518c760772429c8c110a5413e3ec886a8ffb22d43fe504da00621aa42dc87310b5412e3d38856a093216c4398810a08f20d443387e8a08b168c25850438766409a820c809114e1f6a81fc831115e220a81ec3cd07a62f527fdc5d91ff6222a81dc6e907521d6281cc809114e22da81bc233050540d62ed8720a0671ea445d503181461974813502f8c621c82816c11b08321492815c8bf116140861d39020a053062c0c68398a04f08cc133502588f2161a811c74b07821a1c3b6500b8e8e402a810c7470b2a1ba43ac501fa01e0fb280ec8230fb322d43ec501b833a0ee41304807916a201a80cc1070dc2147a80bc2b12025405645988b50f9d404e11983b9073140460aa859502c1403e80188228f5b1eb4429852ea01b0f2c1e48bc8a01716543ac48778fc620ae45687ec8f571eac41547978f2e21dc2ec500981fa007a803c4ef0a3d40160d18224a00722d445948bf918222fa800c0a304cd3ffe1dc82629ffb17644408ffb915a21da7fcc8bf118220823d4c7a90fbd1f1e3ec88b50f8d3fde0aa858f074205822ddc477095516e62dd85670b71) (ReplayFast.packedGroup 6 0x14e479c861f0c82101e01480070bea0fec1028883110e22bc43388310f6a101c03e847f01de448472d483580d618ec41f842d106a3ce4003851110f31cac79b48358312001c102831d0e4643c43578f350c3a20d241fc007040a10ac29c8f390c3e143c41a84391e5520d6003850f223a3cac32087ff87f600a483c47f98052451a3f6c00708923cac2fa842d0c3e1902313c7b71d1a19022e9ce8d0f6d077635790a2800f174c2169135000e37840308f31043a468c76491671e560fec3168835233e0222003c1dd03da3cc431685d3085a348c0038ef500d210ac88585411e5e10dc79586090ff1001e31381dd060e3ce48b0862705fa077402981811e62427429c80650e463a6c35080071e6a09cc31281c28c4f174c79887ed0c123cac21b8f2f0c4e3bd43e1c0692215189e2e98f310fda182479584371e5e0fec3028f330c0e3cdc2f781dd00a6060469187ff00ca3a6c13981bf0fde22bc43c81371d92142c3e18f390c4e1b442ec864f1e6a12f427fc4ff0b0d1ffe2e98f310fda182479584371e5e0fec3028f330c0e3cdc2f781dd00a60604316842d1a4610ac84e85371e72189c36881c50fde22bc09b88791d921764285864f0b0e12f479a47ed9e6218b42e9842d1a461fb479784371e5604fc77a8069085615043fcd17122711fb60ee818100a61f0c79c8627038a1fbc45788791e621fb40348ef5026e3b24288850f1e6e3cac36885ff07f646ca3f6c1dd0302014c3e18f390c4e07143fb881f1132174c2168f310c5a348c215910b0a6e3bd409b8ec90a16161c25f84bd1d363cd413991968f87174c2168f310c5a082477a916103ba014c0c08f31213a001c0329155037d082603485450855001e3f8889d0f861fb445687ff0fde22bc41881dd00a63cc484e91490026002c03480651dea3a6c074827301a20a8c0038091048204dc72d8ec902ce143c88e80c91e5611fc20541dda26a0ce4798862d0ba610b478c806b0426428477a81dd227a378410487f9105a20fc4678444a27b077403d85d2919f022401c913c83bb233c6f091351e6218b42e9842d0426445479b806b0312077418e8f390e5a46d2467c06b1e6218b489a85d3085a084c88a8f370312077418e8f390da2076c13691670c9a453c79586a50c0a0fec79a8f330c46193c3498893115e21e42ec8077119d463e2ce851ea26b3c9489a8061231e3cbc0a391a700723b228c7cf31226a0184885918ea2e3011c20e8515236144d67928de1226a45c47928de11e62174c8c88f370e5e3ce484e8f2f086e3cac10f9166a323174c2168f310c5a45c4303821f0c99429e2d590a6a2e3174c2168f310c5a01ac8b8915f042a193430391931e62174c2168f25221646428b8cde11e6201ac8b88f24a32f465c34951b5a20e3cba8d9c5d9232f3cec35b86bd232d46c623a8586a35f00f4044519b915a1efa44ac89d1129451612685fb091245ba41ac5d3085a3cc432685ef0c0a3ccc1268489233620d4433888f0cd6193c8a251ada19a0a8a8d5c50f1d9246a609b8ef4a34f174c8d2c42d010945fe0c0917ea34700e404451a18d261fdc40f8898a337182479585ef0062102a8ccc27303861fc444e87c3233603440489198a33f00dc72d518f9e4a174c216918f1de946768c68ec8a33703948ccd17b1cb5452e01e8084902b230440a83828967167425945d38ba6019474d80611bc201a477a806b1e3201348b0818103da03a4139914b0f6a219c3fa9143037e189c31282fd1e723cd429c86a10e45465e79a864f1e65450e0c081ed2285462e0f0808a8ba73cc42e9918b1bc1463e8c78084a32b06248285191a3223bd28c6c0390109462e31684572316442c8c68f25043a44548b39193811200e4290518d8c5a115c215918b0a8a3ce488587351e5d462e22b91871dea3c948c5909d23194646044918f807204e4764518d9dea3c9479c81390e5e3b24292c5111e6d1486290857b0a49462e0a08f2ea3130ecc1305185827646128c3c21d0115461676491838072020a8c0c037010545fe0e182a5219b43343f6517d87120a028bdc037010945168a28f34a2bf18bc10a846322c9174e798915f0ba5453e1099167229d45e617f81c4a2c7010c8b1511d8a1e144488e8f2aa2ef0c7c1b4517585c60b5c1cc517388ea130a86fc18121bd45c609e81491dea442c797516f8c9e19aa8b5c1670185457e8af80ef1cb5457e8b5916f22bd442e316910aa2df18b4691813f026e3cbc7648453224210ac23a85370a16161a885c453221545b600f84f30b0d45ae0748e9aa2c712a420e5159894e45628afc16f1de944ae1fd8408a13b18ac229909ca24300fc07491211d35238e0b3803f0185174e79888e30ba6458c2e981e10bde18bc32682011e4a428477a912b229f3cac2fd914f1e6544ae22f9160a23b17fc79b432386460ca41cc45d3a29e174c2e68f330bf217ec79b8f2b22ce1434797911d00a644ac78c511da23a1ed443387f52256457c78c512b842644fa471cf312256453c4715169915e21e42ec514183120772471d16311c63cbc31681492281459e316844b22cb182432648e38c5a3ccc0f084530856193488a85390bbe182479b8f391e561b441fd88e303b6458a471c26d0d4a3cd432786230d26224c457887911c617628b1c1ed1e31458609f8f2ea2bf070c13a82731e6a)) (q (ReplayFast.packedGroup 6 0x3c9c0f78f16a1531674850c51d0b0212b284fc475095942464208832a0df018484b506d88f2028282dc485217d40ee81f8f3aa05b3cec2fa80311106408e829912aa01711f42614fc380ae09cc31081c29e7717d43204f398c6610aa79bc05704e6070c88780d49e6b443c0df4f31890a42da78ec60f0839230610181eb1e3922d631a81da915b18ec21548a781fa3f0a2a1c0130a85227e02b9110913b00fc8a3489b8c42428244bc5f1221521fe22f91ae90fb0624837487b8ea2161a439c06721fd21c6029914290cf1cac86d486582fe427a430c7472151217e3a590b290a316b4855484f8b3a40b20b0c15502c11d763a3875c832b05fc0ca419b82fe066a0ccc17f0331058e0aa816282cb05540b2415d82aa05720afc15502bd10161fd840488170fec20541c78302071a0dfc181037d070e0c081c2838306040e047738e921dca3bcc7490ef11dd63a487748ee31d243b8482d8e8e40ea3acc7470eb11d6e3a3875a8eef1d243bb4409886a1022409c82d10251f8641687e08fab20b43ea483d90e621c240fc87310791f4e43987d28f3f207c3cf400990ce0022049c89b0125211e44d88469077226c41d47c991361f2201ac8a7006920e645388389013229c4044805916a20123cec8b50f39210e45a8842902f230440b480b9182202a3dcc8970f710abe44b82ae9097225c44f4841913a212a276c8ad09d911ce45684728bb321fc2ec481b90fa176240cc87b0bb115e64328578902f217c2bc480590c215e2276c84f09d91ee642884ec88e72104239438390360e0a3d2c81907051e7640b8382855f201415740938f72024a01ac7a5006900263ce80088f3f1e7c0044f2f80ba46020efc18903bd3cae0c391009e4b1d3c87141978bfa065a3bec74d0ef91dae3a5876a8f371d343cd4f19830e42423f5c0690fd51b7e3a786de847f062c11f477f8e9a1dfa3c0c74d0f01076e0c481da83b306240ec41b5830e06d20d9c187036506be0c381ae8363061c0d841d78312075a32dc7510cb51da63a587688ecf1d2c3b347658e961d9215ec18d05791db63a5876c9deb0ebc8054ec980ce41b2104c63704113a6e033914c91330f8485740cb8e9a032a41fc06b20b51fde2d19022880f128420e412787260e3c1974007880e049c0038f2f08aa3cc234ac2111069001e09380070e7a1cc439b8f251e723cdc135c5450c6e0c7c83d4127880e3bd4093805f0d2a3c9409c8ec9231a1a547928ef502823cbc22a840684cb09941c4826a8fe715f426147cb8d4a1b2234ac4070d2a3cbc093821108aa022a34ac407024e084402f91851de9049e77a8f1900b2049c797813b1d921fcc74d87cb000e1884203842d089a3cac2fa90a10e621cdc79a8f391e6e3cec34a87f68fe70164203803900c2001c3108085085a113479585f50fe51fde369877b22a51fce85091248f97001c0f7840700b20184310818123311a560038637107d049e203805900c2001c22a91351e720c1c0f791090fee1fcc40f889711321f2c34a919d01f2049a34ac007080e44d479c845500c21884293842b0c663cd413a87030d29453e01e844d0111452604880d0881300c4204514782ce047400c80c0a14307bc850513f88aa0184319842b0a6e12f489ec5090b0d44e6108808aa26b115429c8334a2672204320512f8c1e458a80bc3dd202d1f7e3ef838310e6206a87fc0fd21fd448602f82111061447640f87f6a217080c320487983e621e287fc32b026943c623c84aea1a30c4c1cc50cf88ea12ba865c05b0109218e3188862a143060413a90d0a13b433c3204461807a118488c5079826a003c041506d83120cac8365051863a0da2799c189063a18e40ec4831831220c2798c53b226510261fd85f508113a3628a90fe9bc3060413d81c2919f0eec0be4889897a161a0e2c181038921e60c0862122f1218e3bd871e8f7f019c0c4832b21e1000e001807c880f378420387bf000e04fc77a8545107d215e0b3811c8f7f001c6f084070f7e04fc77a8069028a3b24847831f107f1cc479c483583123cc23fcc0db003d1fb62cb85ca8f7f378489f84068f6f060489744079e5e3784003840708723cac3db853b23551ede7978407085a44ca203cf2f1bc2101c76487b70a7646a23dbcde11e5e1efc2038ec902863c9441a8025000e081409b8ef522661fe43f68f390f6e01f241ac0531e66062478c47ed81d205bc74d47b78fda1eda3fcc0690c6e45dc18f83f306ce04d483d810105f11fb640f88890fd91ed60c4831d20a11496295857910ae229c43144079e5e1efc2928f25080e14e479c80070e563cdc79d82eb07ee0daa203cf2f0a4a3c946f08007080e3bd403480fd026a0c7c3da47ed800e08143f64407800e014441a8f19080e18dc3dac51110f23ce2203c007040a1fe43da807d01d23a6c0328e8d107e101c2248f2a8f6b001c31082050f6e1ed440f886711121fd474688ce9e67014c0288f191dea3cc618d90508a4b3cbc00387390a493a360328007085611242608f2b1e6a396e2fa8d238c3a1902467d1431d3522be077807c906318e48ae47bf800e18f411482231bc208144188ef500ce0c6c31d853b20b610ac13680e1085a112474d8f2b009e03a401480d500fa432c3df4831800e18f411482231bc2081402881371d9201ac31d883f085a112479585f5106a) (q (ReplayFast.packedGroup 6 0x38cc0108027004a3d2477891fb8432182c8fcc2e7036547de2038fcc90e3189443851f3858e47ca8afc0311c66052409e915ea3eb180c85f51f38c02066282dc60320b547c623b865aa3df0ac419851c9a3323bc289ec07d21af435c0e14409881244f47f580311c6607b410081f91ed63e3c7a48e9b008a0bee17d8f12a38b12ec75d51c18c5a114c3265199806238cc09b814522bf3c4c3e18fdca27f00c47198e9b0f863e3c0a48fdca27b00c41028e32a157112c20e44618c76076a204c0311c6610240fc8f48881300c471984611f1e10240f68f6a88c300c41008e32881307840188e33040a3fac3058e9b03663c4c17382fb826e3bc2018c4090062018422a917a806311840f080311f1e08447b582fb1e26016410e8feb0c42085c7a48e8f0056092443287e31056450c75d91c1038511ae22a808888c3022c22a840885f73a3c20482fb08c23ebc855842d08ce11ac7e68feb01e64662855ce8f01160bee0188f8f03c2085c10e82111e923fac7b585f7049247ac3f187e71056200c7e18ebb09763f3407991c1054500c6204913d05f600c43e18f128063047c8af8fcd00623a3c079913d0672086c10a8f4904ca3dac199824905fe286a018c409227a11ac01b90bb1e2600c47d7850f239100c689e803705f6086c7a480330c06102423590ab1ed6471489f91e10fde41f485e80310332090477882bf1139471689e8d9503ee07ac7a491c51ed50bee20482fb227947b62e28564a39304e4778515fa39244f68f68f6b00be3fac204915f1f9a119c39c8ff31b2a22b429b84b5227947b60308feb23da3a3c8af8fcd040644fc25d8ebb2223015c88851ed88123fac8af8fcd08ce45ea8afc40908aa080c20487391fe614347d7913f0862142c747915f1ed6017c8bd515f8406102439c8ff30a1a3ebc89f84310a163a3c01b917121963aea89fc4091b2a457c7f587390c3a3fcc89f8ff0a2bf186c204846b23923f348af81e103ee19343058f48a3931b0c7fa515f881247248af8f6b0c4a3fc43e184c11e263aec02c82ff04e606fa8afc40908d6186c2e683391b2a017c8af8215238a3ebc8d191151e9200cc77882f700620b1459387e920fe102c45684c70aba2ca28e4c40908d617346ca87ef0fe241f488691c91ed6017c8af8215238a3ebc8d18f4900623bc28e4c40908d618947f880610f8613047898ebb00b209cc07680d122f647228f5c02b049242f2018c031058a06628f0c05905fe07128eac5f31f5e14347f951118122039488851d38a1e3bc28e8c6150365471e1dc9026a38b086c01d805f23b946fe2ce90cea37b20dc3d08198a31714647f95009806617dc895905323a910267ee8409004200f401d80371f5e3d2474782492012462c124860323ce42f421791c50fce3f3475d8803097203947f8827705454026216845723ce07ec7f54409a38e3f748de8ebb081207848c8440980ba46fc7b590bb085a113422b84511f5e3fac7e685f50c42190428588831d1e414c04a91c308123d247788187201146fe02e80850d2a3e3c22b91eaa37b471c7ee80cd2176115c7f591bf1ed61a548de51c981223a3a8e3d1d11d1e00dc03091c71fd6115c04251c780c2471c8e88e8f006e47247b58085237f10b48df51c980c23c4c8e88e8f006e3f748f08082a38f4744747803700b6020c8e88e8f1e263f748e991c71ed6084410a91c8a3d71cf47f551c7885a471c7a481e1089a115c7d78feb0c42470a8f2c5f70c81474e8e88e8f00b645ea8e0c2752381471e10b91c6a3a33c4c7ee91d11d7647948e951e9807602128e9c05b23a5479e30190bd208e44aa8e2c42f238947968e88ebb00b6028c8f291e7089a115c2288faf1fd63f342598485141a1b240f788b51ed5479e07984511f9947967ee81e1085a3c4c8f08f6b02823e3c10b821d1e923fac01582490bee18848f1c86523bf41f48eac8830c8147467898fdd012203948ea91d100c2460c0f091df1ed6478610891c6a3bf227c31084571fd547468e88f12a3bb18bc30591dba282076c0d990170361476630b81b2a3af0a3c51951d59e263f7403091d3810a00e48e8c13b1de1473e233808aa39b185c0d851bf889a46fa8e5c50f1f5d47268de8feaa38f05047c751c589763f328e1c0330bee1904441905320fa42fc85e847f0482445a8e0c4c11fe146fe7d781ef22e23aea8dec73d1f1d46ee019912aa2e318848b851b98636038441f503b8c4207d40e14f318d021b2213fc27f0c6a41aa45ac27f1169142e81d8f3089ff142c27f51a784ae19548d351b787aa0fe28dac5b5100a21aa2e7c5cf235146ce15882f0a35f18e40ed51ab91861dda8b5c23b0bd903562c084c281a711d423e916a800b035400280d2a35309dc34951a7812e08fa8cccf31090a46628cfc0610105467624190b6a333424426751978b3a464e23a84aaa3230174041518582b605f218ac315026921e602c8878a2f3165c28e51718bea1904440882b1f85458e0b380a0a2c31b64392515d82d6161a8aac5990955454e08981049e6300b4798514d8da6218a81fd03f0809451e1ef8174a28709cc0e15125842a022a887c03d2217182420e4f359e6a035279bc0ed1e6d4406315864ca1ff00f4871c0610109436e018912ca167130c23a8099018542be1598104a157085402f80869e4f0adc08248c19182) (ReplayFast.packedGroup 6 0x48fc8198164a4870724141524185560cfc1674faf8b563eba91fc6690b221d7291ec3c320a948ee2c88860a4730df412182cea46f0dd4167523586ea0b42919c68b0eed206e0e98f7a8013002440d52318e261c64917c67b0ce217b290ac5ad242948b61e68774a457216c29748a9907a22a2901c3c1240548a60ce82f0a44f0ac417a5225839e0cb2824d0490619488e2cd8768a4430aac81cc3a920721d62901c59b2405076631a81d8a43f1a8c1f2828300c60a1a90ec8bf0eed486e15b921989e6041290bc7ab1155480e3c79202a42b1c0c3ba5213875e165432e875aa4231d7c131520f833a0bca906c82d1575482e21385eca4131b8417a5207820e0bda902c063003d480e33f9054a40322ec41e85b0a3ff152c2dc51fb917e1dd28fbc10d02c140e681c82d0a3d7230c801882ca3bf0be48edc39304c546661c78262a317041c28e50aba0561d62837c7411fe71e9c46244fd89fa161a7f5c70d0ee93f76092830c9f9b0f447d7c7050ee93dae7b5848c9f1f3aec0a54f6b908e1f7242dc85b118d3d2630a81ae9de322e442384909d771f643e74e8f8a3e38ce28d8d95808e3c7245ac1c905011ebe30191ea8a2b00ec0d8408f88ae41ba018c08f098200c213fc06304fd102630b8459080d033e03188b4806300c471984091ed63bc406781e71b2a01147a440cf819e00c47198ebb009e14547d780291d1e01f43d7882b08123dac8a180cf006238cc75d804f0a2a3ebc0148e8f00fa1ec482985cd22553a3e75d803101d238ca067c5151f5e023c0188e330866033a28acef10a2a143c7ee4d959de210247b580311c66079c0f881f51e923e3c8fd8fea8a2b14547e68fea8a2b14547478ef1008e365430490ab09363a327e6cef10e6e462a28acef10a2a3fac28c8ff31f9a1cdc7ee4fcd8a1e3bc228ac6091de2011c85584751de2182402385152156023c05184b9095d3c4e02081b09de33bc48cc8feb08123dac0188e3303ea009475d804f011e03a47e187f5223601f409b8145087e3c4c7ee8fcd0c661faa8eac04523f5474e10781b2a3970e647fac6d705793fc630b804923b521c60ed90172281141e022861505de06ca204c0311c663aec074804f08123fc47fa808f1b2a01ac4388fdd089222b425e8507211521c67fa80311c661cdc7f9851910e147162fb91ea9feb07840188e331f5e10e401485f500fa408c3d84ff1811e3fac35b8ff48b9f059c0644409811e1a94047863500d6076a17dc23f0731033e25c8fcc811f3fc4204808f1fd60bec74780cf0b9e3d24313c5f70c3a477c8f545cfa38a3f7431385cea38b173c3d7882b1fe210240188e33238a3dac02987b6a38b173c88d8887019e3fc40478feb0c3a102479d86411f5e17bc2f9873d00923fcc7c782e9041606ca8adc20b1069173e2e78f13006238cc8ad804f02de3aea8adc0cf006238cc17d8e8f0046102445745cf819e00c471982fb1d1e008c2048051115e446c44387af1056173c7a480311c6601440678ff1011e3fac30e84090c4e3f743208f3b0bde17cc39e8faf1fe63e3c02482e90366082c3db8f6a8c4f446c44380cf1fe2023c7f5861d0812190479d91d48b9f023c7f58ff10812033c2fb80311c660bec74780510c4e173c7e6462780461874078862700f9173e0188e3305f63a3c2e7808f1fd617dc0188e3300a2033c17d8e8f0046102403e87b120fa47aa067c0cf238a3c4a067c2fb1d1e023c7f580311c6610fc7e684411fba456c7f887eb0c7612ec7b58ebb00a609ec04880cf239147160478feb006238cc2208fdd08723ebc09b91d28a6f14dc2c3515b806238cc2e7c0e323890bee0478feb006238cc2e7843f088210e47e68fdd1f5e416c2ed850f0fd60bea2e7d15b081200c471991cb1d76013c2e780e900f9173e8e58ebb1fe2023c7f5861d08121ebc88d8891110e173c32051cb811e12ec36451c984f640ea8adc0311c66009c0148f491f5e185c82d808f0d9144fe25f8e8ca0b7111c2034871828a3bc2047c0311c6621c407a8fcd0976023a203c043080d21c60188e3310e201440298f13227e3daa438d1c9011e12ec7e68065006238cc6ca905b10e2009c01480231e923ebc747844b2102456c84b505b806238cc21e843323963f72438cff1011e12ec7e68065081200c4719807d0f621ebc3d990531056200c42087b71ed6062482d8e8f012a00fc438801f01fa3c4a82dd1f7008a011c7a4905b1f5d47de8fb84cea3bb083c8ee51f788fe12147d7919b8c1242aa438c11f1fe210243db8f6b0312023c25d8fcd00ca18b404a803f10e241ac0ed801f041e0adc109816706620e141c78263099e11fc064515f897e161a3dbc6250f6d21c601f808f081209b415182410f77059c87e408f9fe200c47198ebb009e09dc074915f1f1e1eec415919b10e23dac317821301a2023c0488e8f00d646540ed8319050e08cc8fb816723fb00fc06051f79d76457c7c780311c663fc43dd882b10e23dac74d82fa8f77457c7c791fd006238cc074804f08121ebc3dd87e300fa47dc7478091239247dc747842d006238cc6ca91ff1f5e10cc21b8fcd1fba12d427f51ffa3fa182402391fb083a3d2423f8249016147de21691fd006238cc8cc8ef1007e47ec7a491ff1f5e143c7ee843d0c1247da8ffd1991de2180c0cc90bd057e090444e51fd8062)))) (q (q (ReplayFast.packedGroup 6 0x17b29c0c08323224dfe02d92f0a6fb1034255409b813608fa9a7c59d269d4dee131937585aa0e629b9c3e70f054dae08c816ca6cb059c17c4f9393c230ac6078f9326d619741d18681183e16443ad88bd0f564d941f286a3206e4dcc9ba53798e2617b27c9cc0f185627847c99364a6ab16749aa53778aa60542985c4df0d913e4e9b586a307ca0e8c119903726e64dd441187d920063e4c60f84e526c210342598ac101464c2a7c9c233206e26042c892f90eb22b0437083bf0b42409c13180b9240a059c7c984f30d92148c22c851ea6e70d5c1a19372a6eb0fb41e4829f26e730140e48b28a6e308dc8f8536f8792407a9b6c7ab07d94dae14e8b78a6d31a8c9b3c64b0d914d9614b8bc0a6c7135c8585361877e02fc133535f817e46fa4f0c9e118594d761a183eca6b70f7c1cc5357833a4c3c1785343846e196a4f0cc9b18ea0e8c4f0934326ae208c14f8297053a2d6c5fd8bb30ce219ec99283c726b30d641f653578cba31d41d190030eb616446488681053a2eca9a1d34318e94d562069192a6a70ee40ce930f05f14d462c084aaa69f05f49a6c3b9023202fc0b6534b8146433a9a4c1a504514d1e11c88b4a68b16549355343853e0a5c14e8b5b17f62ecc0ce82331ffd4d062078618a67f0e4c134533d8d324cee34e85eca673137c3665309877206ac95fc23304c51a6e34d869f0bd93cd602b8f34a14f1d2485352398c424afa8b8c3a52471142e218850aa13b10c48b846018c02427222fc60908bd47de1d391f6a41f0ee4907462783f6189a069c03f01a5472602991c8a3cf00cc8f3431582020c528a1c057228513b61ff84ec8f730ffc3dc409382b2024a157c185055d11ce1fe8472a5df0eac9484feb87a23faa930c3af261547d62cc9308a3a701849774fc3806647d27c9c60b23a53e0e0f78fc285bf3e4c39587330e623e0a07fc2df01fd473602491cca21f169c930446388c6443a456c06b11593cae0248f2aa523164c94853378b260fb480e9290a66b163c1d385590b6a413c9415333822e05b2904c3af0b2a1f64801816124123bd27bdc1c91ef53fae2d68feaa66311d426c84c2a5f3164c97c532f87c603840ba532d8b0e4cae31b853f08554ca62d585b4a64b4c942f6874f056a404a993c2b324094c960e6869f206d4c8e3c6879aa64316a42c785b49997332c2c3531f8266451a98ec59909b2172a98dc4e12633130c2be85caa62f16d498ad0a50ee922d61ee88b4a62715a42b383cd0e0648ac3ba53118d42032a987c393070e0674131520585060a1c04a9204a61b0ee48ed82f2a61716540b1530988ea1364257530795aa02ac62d530582c64c0e3f088bd0eb54c0627085caa5ff15742e552fd80c643ca97dc4db219d4be60558162a5ef0bc497ac10f21c14bce0ce8228a5e30f9c0ba44a5893212942c343118c1a4aaa187c31106ea0c3a07fc0ff1fe940ee029903aa5df1144961487f80be085443f52ed811e115c88792eb8b3a11d484552e980ba423a973c55b0ab2154c64052e58a721c8a84ec2cb0331408e0199022838742740e152e38bea10d444d51bd8c0600cc8de52e1866220fa8ded12d059646f296fc04101814b76019860321794b6e34080c2a5b304340ae52d78426470296ac1870082007a969c05311354b462fa92cf8c421902966c47f259717d485f52c9888e127c84052c580824b12963c71b066d4b16308825d03614b0e01b80868fcb180c01987e521794b060f3807ca5674acc58380a91511424684890bea57f17c40fa8640a57b16541d7875a88c301ac23052bb866e0da294dd1c525360a8a95cc27315fd46b613a91ad0f6d411e0198603208e1eba953c60f007a11749535047a08e42fa95bc6b307f14ad653089f5015e287a959c9e9141a02bc50052b18d4a0a0a3dec2c7160102c63de80b0a55f011429152ad8bce1a228e2c1fb23894aae32890d8a553183c22c92a7893e1072952c5e10d114a8e3d085d8a52b0c04591445f88be19320cdc19b252a1fa2950ca1f153602ac5cc529f807a00e428e529da17e434c03e488f911e41fc85f529ba0fa200294cc62f03b5433613a862500a60a8c86681c2a52f14e41985295a0fe102a8d0d1a10385420e13a9082a52711342258222a3c707ec8f1485f8b3e0ef442f4ff18c7601ac7f85291815e058a947c66f0cf217b2946c60f0c1a146a945c3c906120fb44078824a5131d44943c6570b0d4a160c5818905014a0e2c791f6a50304ac098801ea4ff13bc2af851ca4fb07441114ffd84720a1a37ac6770cda17b2377c6ef0dea17b2333c5ab1f5e42942da46618cce19847fe527b8b5216ac63852798b1e49aa7d7c3d11f5d49de1e185a70e9619f426d84750eda42d685a84aaa4eb163c935904f0b6949ce2c7926b24e3413c2db526f817605b2936c4db22e549ae1d580a902c549a621984311c5d499e7d08e13087e3eb2932c1c90509498e2ed85e10d121b227fecffd0c8149861e18768a47b169c91e4f1f9bce3d140fa8f1e85131abc142c289071e0a12900c065085521862c5920110c1497e0e48332a4bb1e2c82e525b8e0a30c292cc58d1059495e27b8104a4ab0edc82a525380c6075a928c209115a0cba927c3a503220d44169524d88fa0282925c611036148260839208a4931c0c923c8a51de949163a08ff30ee906be30881aea47f) (q (ReplayFast.packedGroup 6 0x419e1f19066a87702e4130543982660cc2831d063052e2fe29cec0a326d5418e83183cd07464e7445e87ab26b14e7683183cd270a0e8c0be939d06b20fb441088bf052e2f3c7e68567023250e29f6d01b07260bc2831d38502fa418c9cec35f0772067415893eca0c70afc8318359273a4e141d1817d07da208c41290030fa20a5c5f280770ab6054c08385a1269a50e42c88beca8731d6c3ac865d0dc24d4a9b5c5a126d550de02d8174a86b0f8438d9418a8670f84a0254318b22121c3ad542f8016075aa16cded03d238baa15c3dd04660ee40ce835f0392098c81b86b104414d761e4935ca853404477a93b7820e4edaa13c1250e1a0c3aa12c3e704fd508e15980fd05e1508626f808aa83f0e4c17c541d87461d62a0dc71b0f0550663508782a8170734322940b0509505e2ba8774a82b4be49358ba4a0cf1a9483354138cfe4c3aa08c2790ee5503e0ce8264a81b1a04132540ba22e089a9cbc1dd272e18e4141540983460bc2355c3e50d560a0c31c937290fb028c134427f90fa09fc9b95407871e09a2a02c6a10f01500e3c2905ca80319f43b553ff87424be29a5c4db0b3a4d2a9fed36d11914c9e1c68393264d1b6635186d8a7f31a949fc53fb8af6160425853f981c249b29fbc18d22d94fd60519304a77b1abc9de53f38d02448a9f7c751046e0e629e9c68b0d914e6e05f939aa7a30ad417853ab96d64d14559532d81be4f4a851d26d08ea037c9964f938b2a1d6a13cc37d04f20c2a4f0c2b3202521c62ca83af27c605823fcc0dd0ff1150e83182d71f262784438854327564a422a1d06313c23e4c16b88710e9a0f9c94886a32146137c2a15231822a49ba438c8710d4248c49b9487190e22f6c9d283e70c964f429f3c81311794f8e8198ef4a7b72acc97c8bec9e6313947985063a0c627847c982d727c605f49d083e70d424dcc9f793e70e9a0eec1cc902927b54fb608c82f0a7b708dc35084df27da48bc9ed85eca7e302e400f53ef8d424dcc9f793e78c864f9a9f7c2b5083e1c929f6c6d321ed4fae3708758a7d33a3417a53e787ce4f449c253e580ce076a9f1c6a126e64e84918c3e105621d341dc9029073248c411b937927c3191c0d59392a43f043c08a801ea0c73e4c4f0874d07ca1a8c9f0906303b91b6623a85a50db1418e26f90630a87107c070932f24da130c0be857d08460eec08c813502da003c2a148718d464dcc1f2874d077208cc80990372052487c15a863910e248bc98753e193c20b5c7c993ab89be1a8c9d553df8b3a4df29d5c1dd05620f94070932f09860cac097812902fa11f414583bb2756062c00f8115035a0bc29eec40d09654f6e32386c8a1ef0eec87b53d987720e4c16d8260a7af1be42f653d5823205f29e9c0d9003d21f63df887d00c64bc29e8c19d044208a403f887c84ff09fc43e93cf80ce05d29e6c125029d45ae1c9838922d54f2e1c9838905e54f2615a86dea78f0bcc17a804503614f164a685eca7870d045c353c18962116425753bf8b22165457653bd87ca418a9ddc3b9023216840b6825d05ed4c0e23d865aa2db0acc00f42d79f262784453916d05ae4a465c9829117b50c562ce840d26a2146a16bc6a3172626b49dd865d062a19bc33c887315b64dcc9bc82d727660da2439c3ad0b2a4c0c9a242d787ca1d341dd85a505ad0c565c983ad18ce48ec45d87a925222b6c1dd86a326e6038420f932f050a01a4135831522ee21cc10582f8a7772e4c26f9369275b0a6c59f516d93c23e4c45393ad22da4e829cdc5a502d945b68b6939aa7734b1417c516d8d4619e48b6817ca76f1b8417c53b18fa205429bcc71926f145b61f2874d0776169481493b127660b5e16b816d093a02d405d916c85af0eec81482d7022a043c1cc93b58472007a9d9c1cb01ba0a129d8c3692756428a9cdc17d0d460f943a683bb27160d7c08c85a102da428c2a181a327354eb64f08f93114e4eb49d0516188ea108420f874d0b0e0f9c8b08782a75f167425553ad89be4da49c5539785064e5c14353ab87760ac49d5539b80864e6c9d64543818a43d42a18174a75b49fc31b87248db31d3485185870c6e1b6429f8724a7570f943a687190e2645aa9d4c04308d945ae814916b07314e9e1548393061606dc14553a1852e0a745b5539d87964e729ccc11f036e0c3a9cbc06322814e2e14f829d1615229e4539397271548c635083e124621e0a9cbd3a70d7a1a844d683b907ce1e0c9cb923106d206740be939925e2107c211826b062a423c17c539981b2037c0b790f327414e5e35083e70f061d349cc9396a74f1a8426f905d0d9a2f6c32593a5852a2cfa9c5c8a7135a137c35086c90c8e192c321874d07ce4e2a9d1c3692617067411148a7a6161a841dc874d07ce4c443c186bd274605d418f9177083e108c135819d114d4e8e1dc902901b2037c070816f270a0d7c0ce90f302fa4e861118081003e4e7e159810f24314e761e48bcea7370ad4369811905f14e661dc90290cf619c481b80dd264a20c29cbc3e520c1229e4538134a72b0ad41cc539388261be430c53918bba176c392533fa67e0be29c6c88d0fcd4c2e350930b0c8e192c321938ca71f0e6481482370bd94e361dc874d07ce40a49c5d37b0f0608dc2f6871306d14dee1dc937aa7132d3497c8a8ca70f006409a5385853e0a5c58e53838db2) (ReplayFast.packedGroup 6 0x8747c88fe527360be463386e10b2244048c8d1910ee61a2c99c51919186231480187a70eaa1d0432e85490aa609943678c6d02d61174277851c9fcb00e497a4f9187323e446a28da30c6209d46ce48a7833a0c141dc8795114e05f48c182230c8a192435b86bd26e64c3c13293ef02ce3f9436982f8a30701749bf48a7a0c60c140e78795114e06744d683b902fa3e3c9f791830446191432486b70d7a17b49b982650da6059c9a9518387724406042803726d53e3e1c982b327e124be1d79428860b073c7a8892f07ee0d741b18177060a4c141828f8f00ea002ca1b9389077201d465d8399067206ac17393cf04a6119603a8dfb1ba6376c6da81ef02760c1c0798e2f1c5238f470f846522013e3e1dc839305aa3e3a182c00b07722a34a1b8305232201dc07780f524c21f8445e8b47151a16541d782410eb61974873840d09ca3e848f380069cc7028ca304305963a50dc1dc800b23062a341d7815516660f3c19c874705ce4f3c8c880ef24c21f5c9ed83990456094c40a8e63060a395a9edcd1b026e34128c8cb1d01be51ea8c1ca8d0b2a0ebc1dc839305aa4fd2497cf51039e0fdc1ae836302ee51cc497919100ea0a548c193899bf6078c6f65183956616541d783b92306460417c82650dc21974340875d20664f6a8c8c92f28e60ee48c85305852a2f3a8c8c3931f1f098405182630cba0a545598f2f875e1654982492fa8e60ce41dc8b1d16662a347979477232224bc08d82f90dc250145ad87051f1e491c09f92f78276374a7c7c7051d8a376c0a29246925f0ee419c9477125e3e3c0928b5302ea4bdca34839924ae438297bc3b9288a098c9f982609f1f24bc1dc94490b2a0ebc49783b9020e05847c787db00ee1f445a3814f0aa62d4c08990e1084a3e428c8ca8d0b2a0ebc1dc918323020be413286e10cba1d7445d87a90d024e22797ca8d16660ee40b794771e5e4bdc1cc82352322046c17c86e128f603bca3ed3e324c151ee6e282731bf551e645e875ca32324bc19c801f250203f45a982f90e0e154c37092469e5f2a342ca83af0772464479791830116003c01e826505f204d432e86e10eba157c27788bb20be1ea49c454778b2a0ebc1c993f584c64fd4130547386720ee40c381a905aa0b9c04193cf01065126a2494698b064bdc082801f012a32ec0778cd6a8930e6490c90e0a79f061c08f816f279e2c745e7807519760e6411a928117e61c1c2a981510f9a1f5440588ab061e07bc3a153ed84aa0e629e7c295023e061c59992f7073208d4129928116a61c1c2a993cf01de03a472353cf82a21f34405830f04e6371297bccbb01d233c296dd2db04c109be45888bf1fd5073e83183b904de26b4a2493a5033a4f3c15881cf05e205f408a92f6a79f418c1379449274a06749f693cea89309bca24819d043e4fb69f69063135a05f4a1b92f7833a0ee497b5449a0c609bc9d2d3a517b54e4e9968174a5ef512480d839325ed09be1dc9473033a09bc0c4883f0562074490793ef272608a4a34944ca7270ee40c4819d0562483c0e881cf042a4fb404293931f2243840948174a7270ee415893ef02de0cc436985ed0c1a4e4a9e7c2290c5e4f3c835547582264cb2a39c46104dd51b66548203196151a61dc9468a79f018c9e753f58cba4fd2137c26f033a087c9f6822107720fe4a36920f27de181c9bb80170de251c632285eca8db1af498753778c960212137cf5104de0ac4196946d163a047c15883b902ee04cc5598bf300ea48243e7835b26ed51b61378f5105620cb40bb8133052a0ee415883f9151a2d4c90488c328c61e345ad426f9ea251b4137546f8c561e0a137c17707720fe41378b1d179e01d41a28def195207bc0f18e031bbe1b0c0d4878d1bfe2fec07980ed0e0a36a46dd8e0521ca4bac391426f82ee0ee41fc829516662a343c683cf16b60d24382826f1bde03d403b8f4d09be2d1a137c3af02aa1d1c13782750ee6230c90482a90f3951b6a36943780ba50daa36c3b92306460404181a905e251ae1c98260a7db06741dc8039006e4fb2a16d42d1bf551a60d5860705e5519e1cc8585014151963158720a8c70f4c90a4f8f875e3e3c80842db85b60e62a30c7a924c1517e0318174a8bb075c92993cea8b70ee40d4811505e151660dc83451bdd512605c9448a8af01dc62f545580ba04d27a8d43d1ea1513e01b82609ea3418c6398f5106c6513a83cc05d20f1514e0078134a8a307541414f519ea250f4a27cb59052a2fe2a24c3b902ce02cc8b682f0a7e3406c05993f09ea306748318c7313ba0ee41ec8f510562483c9f79449043e08a40e88607289b1bc42f64f519ea20d2462a544b8026030a7a8d06318e60f647a8819d07720ac4178920f289208a43258c850a2201dc2ad8e00a89327741589225033a0ee41788039010a192c11081d11f22511608990e09f23098c1cc874f245d3d4663983d9077206744ee94451ea208cc13193090ce24c927a8cc9b18aa0f641dc83f9033a2fe438294491ea208a4702864b00ee32127a8d44b0d6e08547c882751ea1512e41f8220a8930674a2494478452511c1105449833a191435e87210da64c32a23c05f21e5511663983d90772510e3c683f8a44b04bc912506387d2418a9a6c5a5269951061dc939b017e0b9c130543f87c6404a984c67b2611418e831943d8466))) (q (ReplayFast.packedGroup 6 0x1aec35990eb0062092c1268e5f19aa39fc16e80ed073209f472254098376073c8f881bb217203841d881bb07ae0fe4370878d26820a6ca4994a5250a0a1c142823b039a51342ee860d034a1c84018824b1cbd4d060dd81cf294647c69fc8fbaa1730ec4a2181cf018e0ec40dd83d707f247c49e890fd0182450494282391ffa4e5435b86b30d3606949a090b8a72b1d3c9ca53d1807e010417b51f1876206ec0e786e129424f44a5391f0a7a30e4c11c80c1007e50228f8c0c707620f5c1fc94890452087c35e86450c921adc0c4828723e243f401f93d10bd952261eb83b1030e0b7430a81a321fa0a1ca44869aa94f0f5c01b90fd01821a947fe54a5a94a513c62a870519355296567870515f5528e5d8947d154152861d881bb07ae073c8a0800b007e00dc02082f1072618d40b794a11616524ea498b58a9430a6c1ad8bb117662e1c550949d1b9a3754382813b248d18d631a8286a28343f4060801304723ff431ac2810c6a4502a4fc59d21153eee7dd8aa101562e92a4ec0751615526e1f387830a8a4bc2065c5a7247a023432880ca9f7702a47dd41bb839e06ec0bb9290a9330eeca4b8115006e05b2a4bd183010948c62d283bb2461428e9b9874d214552563259338a6ff1f6493541bb8376073c0be836326fd524ea278a8c9fbb1c1c7ee549189de148c28f855f225d216e42d852aa91f13dc2c3548d87760454a0453c3a7862e4a87bc6f721ed522e3e8814ea417130c23d920a9e27521c78982f0a9131d3c1cc548785e2185417a548587be0cba0ddc1cf03764a42a41c3951d1952060348134a8ff4cb41599218a88b11d426d84c30d325112912c3df24494e8632e92faa6b70ac49ad5291a7424a42a3dc2f30c224f1aa3cc2210452017c835539d87764e72a3bc4db0d9d06ee0bb81baa86f0f641fc53ab8b464eaa0ddc1bb02f94eae33e876ca37f1d2c97541bb837642663c8885e837706ec0e78aa105222aca7fdc1330609258e051865d2131252e1f4817c84f319740dec4db237d06ee13c817c801306f40dd800884f3258c0e7827905222ec213cc9630522258c1d89437039e09e415883d505e60bd40228ffb129540461ad807502a53fee1d7810720221f5c45f81cf129a0f4c90a8bab28ea51a213cc1cf12c60ec4a1b8b8707b209e44a5d443176509e61a483cf039e252c4a78595075e1d1c0aa870504f2404489b9415020e0bd41548395282222c477a875b0dce1b8c9d588c3118a1e744078231061619ac0de8ffaa75748549d55411879e22fc4059411102909e638283cf129a252c4a78595075e1d1c0aa87d70fc222fc40588bd0ee63bd43ad868f0d1a09e437386e30f2e205444582a90cd60bcc17a847f0156011408980c728ee4cb413d8e3ea8ef0f3c4a6880b061e0c2c08f82a9272651ce08982f4a7574bac5d549638762073c5fc8b6b27561f5c3f088bf117a0f64a24878d10e648ec5fd865d17da1674a398bcf286e0ac417a811305e601145f68963039e4dfc912932d003e11e42ce84db263e4e4c255840d24a151ce1e887050ee61a2c23a84db24da433c255946f808643f2a24c3d907620fe2a1bd43702f9403e8078ef4a86f1bdca1b5439856250e2a1bc3d9286e5122a2fc35b02a15126a2481cf28be0a44550545fa8920a44a2f5469826605d2a30c6370e41517e0e78bb120e62ecc1e983af039e25343708ef5116222ec45f87a9242a4984a0a8bab014611d426d859d0de212bc213928ea8bb0f6ca02544fa7c64d12a21c3db2885512637081cf2891512e3f09478a8932fe455993e327550bee1ed9436813b161404e847b05f5511626d84c30d3a17b49478613095551062c1857f0a3950de3c69404a6ff4dfc148829516154dfe58e829b16d5073e1dc81cf26fe169ca1b943b8cfe1db2a1bc6f7039d18a6314946ea6ff4dfc0be5429a7e6503a9fad01d07d94fce01f90e68e7f1a9c39f4ebb9d76054a9f8d181006e512a9d2c12f02524382046c77d019618c40465385a70a4e928ccd19907f14fb61dc82d527d94f6e08f932ea60b0f5c98253cf877206a4a1d5389877206a4a27537f839e1e4442f81cea60b1e441fc473f8d521bba0ebc01303ad057e055815e839f073c1f1873ea32302cc0505137875e4be2831c201040a07b47a7473f839e0f9c0e7873f226e0c6441f4f51875e404239fd063260a31d40e783c7071e0e347a883b907be30dc89b8339274a067480d817d04c61e540b394410cba1c1417c8c670dc216443aa88b70f4e1d0439f855b0c7a317c8c88222a26f4c1483181cf071e0e341dc93a5033a406c89b82f0a60b0f640e751018d02136c36550f3a45e3f9698185ec9f231c0c62741cfa87a073a7c7c067265d3af66fd81ef1c5d0c16158832c839f418c0e783051f223f941af8211042630dca128c750f2a1c140be8ebd28be06241dc906b21e63e3c31a8da31c7a1b1c1cc80ef04ae3a4275ec7bf02de3af40748e3c9fcb4e947c8c36306ba5172453c0770ab60542182d063060a2f6c14a9063060a2f6c0e78339167e0d7c61b88a71f2244041e7819d0e0a50dc7f24f91a0c60c1459f88a7039e2f6c7a88f912203501463a4f91967e0d7c61b83cf033a0ce43828f911fcb088c31e864b18be156c3a187a700ee23146fd82750ee53e4659f835f186e1c144d6817d1f1e0f3c0ce83390772) (q (ReplayFast.packedGroup 6 0x531637094c38b3e1da2a60c65d0b3e4952a5fc8b507263deaa5ec6a524c9522ea4587daa977028c13c54b989e613c415e54b7839240ba093c1c9024e497c0b788b4a96b202c40a822b265e038408f8281036e0c22a59c06d01ed43b61e8870d21da3faaa58c78d20b952be3f088bd10590c8619082808367010430581b2859f063c16754ad89ca4f72a55c59529534f0c81054a78d0206f2a52c59523ed528e1e483eca0630ebc2ca87d9200640c2a4ec2ab11862314403880f0f4e0b44186813b0e8152661159066a92700e408e54898bb61beaa34c8b1105940c693090310eb50b7611983e305b9476602491d8a8a71f6c40482cc802b00e400a811ca897181c37d540b81564d929f3c3d707f14f0e45d87a923ed4d962ca83af289649828a8c26704c6423602091d0a0d3006c00880c29f23010401f82f0992f325c7c88c56992f1c143838c96839f0f8c83441bba7ce514c06241ada11a4d94a3481ad077a1d2c0dd83e32052169c0e7940b27561db433b866d0d664ecc8a8948902da045408793c2a913059ca44515187c60e4c8a8548987320be411c81a301894d0645f922ca11b4d040e7908ca8d34d040be546785ea0114179545781de054aa0ac167258a0bdaa05c6f703594f9e009800b01894f163918f96a6cb217c0d65347877a1bdc2cf876ca68342640d652478b3a12c42c08522a40f15a429747c1a0fa1f028a0c0e1265e11d435781dd1f1f130c26b8208902308e405a906c8db303140b642d78dc2481a13ec60b0c0e0bda0d6c1cf04fa06b41ae835f211906b60e781ad1f1e09f40d682bf0db21e543b782d703761f4e351937304124cba36cc1ad0db206ec0e780e901ea01dc408829d0fa62e72408c0f501d2515c3e9c0e109be3aca36cc1ad039e3e3c0d6827d22821e543b7817d06720afc16b81bb0d464dcc37e81cf0db24cbc817811f036e491c14e8b87173a0c3c2ad88110fa60542923cb93186e319c18793e7247540be070902ea28309f40d6836902fa06ec0e783bb01c24fe483386a5050a0e4c11d82110426082c6e286c701ca1a246da860d26c942369c593ad172506b60bb81aca05f1a9414249dda32a0a12418c5e70bc21c920d6c27d07e60d8c1f783f70359150e206905e835b06ec0e7854313ba06b22a1d415176106b60dd81cf0a8625340d6454385362a349fc8b4d08cb19a443941ad8376073c82e85430dc22e1c5d98b0b293a1c148178239035a1a948a041ad801e002c08d82f9035a423401d80410a4238f439188310a7a11928a0d141248e020c00f8e3d022613cc082812b0e45491e06e828500be36d40728dc4a05f4e541cc8cbb1b46448481782828a874d0414d949284fb09f492393470a854f0e00f87f90472519a40dc12f10354d1e15881bb039e4f0c14e938b129a4d1a9e1c2b1172626b414d8b3f268f3deca46922502de04a49a3801e8a87150c1c99067037522ae40988aa8a87491c0e785431f1f2ec414e8c728a8751a4923827d077606ec7c7874d0d4640a41cc82390a860bd408a810f0ff2007c97880670509150e0dd86a326e60eec3a68399047240a415f876f0a863eec0e786d327864f142ed94870e4a045408792810ff205d29e2c6d3077616848c59499291218a431c8226a7871a8c9b986d30b421be48c59499278a073432282269f1f06ec352946904fa3e3c923879528d209f40dd81cf27860a741dd8c3718ea0d243828d571f2e0a6c39186d30e422cfc2d0936b09de1914a058587093a1b1a9e1d3a70f2a0eec9e18b871766355c382918b07323e5c9d9948d04721c8c00f9281273d52869fe87769f1f0eec179818705ea043c08a81bb0ff23ff41428f8f003d52267dd85ed053a26b2a34c3e30375505614d8b58a81308e492653b5839208829d3c18b03120a0a923c17704f947c623d908aa3170eec9b58f1382323c4a0d8c2f1290e06c28a8c3bb272a0a0c0e685eca1d707341424fbb8ea2454272fc12f0252007a4eec39305bb0384997863500ce0a0213ec17d04fa0ac41d881bb07ae0fe43c682dd0536397c4ee8b591ef63eec912816f02520bd417988b5008a4ed272fc3b103760f5c1fc878d05623eec17a82f3008a061c875868b231648947bd816f116a0e5c72f518b85622d6c54692090226230c3fc885128d22d4a875c11320e71fe41428ffd03a6007a7ddc6e1292607247bd90eb065e04cc8a642dd856206ec1eb83b1039e2ec45d98aa12412230c8c582dd1ef643ac099868b10a22eaa16ec1cf05622ec455092090f9e25340dd8b0b293a0d6c16e86e105ea0bcc08380450226054c3fc855328d22eaa16ecaa120e62ec4a5182dd1f75462e37e8703066204cc5d550eb9ef642e60b792649cbf0f5c1d8902905ea0e6408993b485bb0ebc2ce8ef5248e22ec2a485530ab61ea45d58b9d02c213bc206918a84fb06ec16e86a504f90b760dd81cf23e109f616e829b04fa0ec40dd83d707f21e3485c81cf01c20f5c1d89285050e3ff41c993cb05ea011472f93b3003e03f40ba4e5f96b62ccc9e38705069217742ed87211cdd0b760dd86a5039e06ec5d88aa1075e41cc13e90b905ba1f5c458941504f21d6a16ec3b107ae0fe43c68bb3170e1c141e8894d117e202c7f58bab0692419c070932f274e08e49e582f5008a4a0213ec3b103760f5c1fc878d21721b849a094a52812) (ReplayFast.packedGroup 6 0x55d62c6858f0b162bbaab9c6f11e4955c62c6858b14dd0bbe28e82ef0a3555be089801eaadb4a34344556b88da10342098688aad3182428d44fd8a1213f2959d2b3015602b453f5567823651d2ab2d28f002243f2a39c6f128e54e3e1dc938eaac7062410f516d830e18448b68688a3bf0ee48ef516d877209540d4916ca6eb0ce41f642e185c24dd2ab0c16f0209283626684c714193cf679e956103d207fc6f955619bc607d478d4f3d9e7a38840f38f5eaabf0ee40218047267d55761c9838905f114fe29f915e822b04543c6955b8b5e05f2aacca31051e2882aabc0ab1531555622484530a461b2437c8688aaa71634a0e554185222f62a87d50f2a81554684082e90a41553e2c6858b18d155262668c7caa8f0eec814916da2da0e62aa2c83d0b6d550e07480ed1c293d8613b82731ec151fe340935f89b64d7a9ebd39521e54e7e31f8744a1d34e549174ea5a00648ea2f3c3bb0bce026c9ca427f89962d1208ac3bb0d421d342d783e726e640a413f81150232168438992f10a8a3a9410484210e4a520437890e89d4b159426f842109861c942c084490de2148a38ccea501d23802389c16f28fd045608a83bb0e9a0f9c81486a126e60ac4389871907324fbc1dd811926d6094c9eb82f8a2c320f42dc427f9e9204561dd874d07ce40a43509373022a4504070932f04fe1514aa2954684ff1a8408a932f26e64584158831f2aa5045613f83bb0e9a0f9c81481152a864e7caa2c6a12aaa4dca9cfc0d9265a397c9cf55438562554c1af950faa1e550c50b82991405543e14e8297053e2bfa454c5590e850456350937307ce1d3408a92310b4a49b4454841f2145045613f83590d424dcc1dd811525e25524aa292f0822b0eec08a90f526d522a61dd90291062026c1cc82b3265904561f386a126e60eec3a690290f0a045445487170e22553a802c39f0746289a454c6fd07761a849c888310d12026c9ca87250c521b24262936b27a21b84454411587ce1d34802811485b3155c03b84cd088504561f381150d424dcc1dd874d1062026c9ca83990e4a0b649b585af00861084a87427f87761d341f390290d424dcc13f82b1073255449978239063e554c72f555187761d341f3827f05621a849b990292ab2554419c95532aae5556aaa92f0aab30eec3a683e70d4240a4918926d2aaf05bc9cf932caaa31a849b9827f05620eec3a683e720525544978831f2aa6555672f847d0986137c1045553a91a462aaa8c78d04fe50d43c2855907761d341f382b10d424dcc37e809d02324dac2d090f50082161c17c84eb0dc21d0445088a310a6400caa68c6f172248ec632554d8b5214aaaa5c349148d09fe350827f265e45041dd93732a924586aa2932e91531564454874084ff1a8413f85a522c2428a13fc6a126e60eec3a683e72052552c978936b21ea09fc38b87112a9a553e1dd936b0b424f4484586f908f617b2aa6c3e70e9a401608a83bb26d6168427780432116148c16c809c915322a42dc427faa964bc43c683e704fe1a849b983bb1062026c9ca87250c52553caa690052a8355045178a1d051a2822aa0d54116c60a6c58a554f8d424dcc1dd83e72a964bc4418809b272a1c94314874d07321e3413f836905aa088caa6c3bb222e4daaaa5c6a126e60eecaa295498a8a551e9c380c526d54e1e0099386aa8b1a849b9800f0016151409a5543851e0a4c500554185220a54581553f8986161c278869aa40f481c4165535aa6a05d2a9ec59f215a1da2a9dc1d50d5a0a127c9c3af0fb2400c9308f9301465452189c39906260a02121c2430f3954e60e88226aa6f185437d5535864a0e62065c3e70e9a0f0c81480caa8d30c7c1b24325864a51a2a99cdab1cf20514727552d806e43929c1d3830b0d51a608086db05794e6ea9694689fe73fcc3a15333877e4e6a7a4c5a1077e02e499941af9e9206bc3b354b587c652d2a0bc133265d504645f8749282e5042a98c3a30eb554be02190f4aa5b0ea4a72c8bf29ca15d47e6552b89ea161aa94c5a12115431631b90c4aa4f156c0a953618d024d82a92c33d05a1548e05c816ca9e70d34a79552187820e62a8fc1030b0d54760d08220a8e31924a38551987ce1d34814951920a9546e19e830caa3319cc04655178b3a161c24d8522aa2b197413253cd8aa64f32820d04123ed544e1cc818f0552514e1d3810d28a647daa88c03f02391b7636e84f70579543e2b28520aa1b0ceca51550b83920f7481b54a1879a5282a84c4510109541e27c86dea5170aac9455505aa0203cc07a8db4aa073acc0748e1eaa033a040778e1ea5170cec94554ff8032003c06154fd876619fc3c8859f20a953ee3458770a9f308cca7bc0e1116953d61ce94e2a9cb0aaca7254f3a03e4082a3bc68128ed53c61a593f523ed53be0c38189044153b61ec836707f153a60cf80bd04c941163a585a308ea161c3fb868709e61404a749044a9d718f49e954e9817a02dc72f9392a1db049487654e7856e0cc2a72c7490e0a5042a71c3cd29c30d341f654df9042537645f9214a9b70f241e68c56a9b31a2c14554d791864852369c6d30e4153564059399a65e4e64817541b87c2506aa69c3d506c20fe2a68c62d0bd90b3e37082cea99f168c33e92faa99b1e1498854cb90121e923efc7df02b9532619e810d02ba531e3ed880905a2))))) (q (q (q (ReplayFast.packedGroup 6 0x76484a9480aaab137c93684c30b0215f423d847d08a6108c22495550d92046cabe554587b205d41fb87910762137caa284c3289a11ec35e956aaa8b137c35b86a50d3a1a642368413083e51ec378914d267a436484a801d290151eea3a9563044e17b43df9068a8eb06c49e382b12901513626f86c90842130c323844b0b0215f42c2847b0a3640a4a26528589be1e549a386f70b3e1acc261858127aa147c22485228db3556c1de926d0db2419c142932f07c64a141c9915b00d6487c17c46d9a18208fc9ad836904460b9c0d186d8918f55144635315a62a16da90ed21d10d150561488b96a6d716ac9165337852e43a614e8b6e83b70e341c282f283b307640ed83df025e05d2860c83f263e22b2849d31f2329006600c800f018941a615a8f249cfb061cae64daf995e03d46b6492d8b4e1db204dc4c1013521ee6b78d750e723522232c55908ca281a389c3cd214d19be2c6858b169d179e2c6858f13f9145e1488b1684fb0ebc5ca41b1801e0acc08981b0813b0eec9b5409b897609f42a485af022a02740b7817301be03842f386c90e26197473e8203060a145c340867d0cde1e5404d92e5076205dc9ca957b140e21ec2b295c125d635246b787331aed21ee340847521621084ab2451782e605bc2f380df01c2027408a87131cfa0c1410186c90cba09f42a480d910f609fc2dc886b1086400c83483b10f2205dcaba8a0708ca145c05180c31f224f441ca86e109fa43042378491169d145e6d78517023606a4496850d05ed41a62d78115109d21ee0b9816f0bce037c070809d0b5e04543898e7d060a080c364827d0a92157c3918421109e0ec43c881772aea281c43d909320d2095c87450939b5e145c20a892c9b5f061c0c58260925b046c0d4804a90f7031c43d84658b7221a443588bf0fb2400c232487b81ea36ba427c79502fa0ef437b941526d509f625d809d02de05cc06f80d901c2179c08a85af0d921c4c73e827d04060c1423a859d0d0219f433c866f0f2a026c1d88177272a156442793f721fa06c4a3d85190959213eabd8011109e17b437084272b251c4eab18713045109f604e816f02e6037c07085e7022a39f4101827d04fe1564783427d82e605bc06f80e11cfa0c14236841f082a1c8c28b892d11a2132c849409d81be03842f381150b5e1b0c35e93470f2a0ec443d809d04fa114c8ed95630c8a145c08d81a305e2087c158906a84fb177cab3827ca3b718b4326487b88ea4ebcac084192ac6145a04ec5af022a1af49a3879502ee0ec406c85e7013a21ec13281870352145a43dc0c30352476c7c8409d8b5e045435e93470f2a0ec406f80e10bce4cdc32595630c8a192404e906b043e1c4e0d18517a8ea1c4a04ec16f02e6037c07082b1065a0cc404e820f212e0bcc17884ef0e2a145c43d53378d7a4d1c2d781150f2a05dc0b7817301be036407085e71cfa55bc18286bd268e55d408a86c3083e156439180c72b664cdcacc8a072b1a0a340578a2d068a399aaedc43f0c4d454e2799152abb3163c2c589f6abaf01ec0a8559780ee0542232d5752bae11945838b0d226e29fa232d57508ca565aaebc29b052a2d843338b6eaae70ad4ab955bbabae56ecae455d794d2199c52455d588723e6299bca290cce286a89dc3ab266d179e2d783f70bce44ec0be55d38f2a563e33f9346a2770ee40b983f702323d2438987272051179e1fb81150b5e05f40b983f701c2179cac783bb26d6168408c83f70f2a1c9c9a386f72052524437a84212275563e3ca83bb26d604649a386f72b1e010c290546da8da08041028d4caba3482443555cf8742058aae6c18b04c5572e3088688ab9329c42638a689e0f3854783813d1eed571e14b8b66ab8b571454c82971525571614e82911555565eacb923b15a23ebc57e55c38c764a3aae0c4cd16922a1c4398b049cfb494c8d791ee88cb0a4458f84651631283612582491cf909fe506827f141556cead995bf9c2a03bc73c55bd827a3c1aaddc4c72b73199c52555b78c8a41aaadac6070c160bcaad9c0f52b6303cc6d655af8b465644a3784aeab5b556452b4f5f83da08147af55ab86c61e52ad4cadf18d602ac52f55a7a09a1d62ad2c1250e0e3c32ad1ca2914720a3c52f555f8092557aad0c70515994c5e2d593170b6a0f4c1e8886b17a24824554559f9b5203cc6ff559d8f4e1d0aacdc923053a24aaaccc9ff0cce27c2acbcaf10cce2b2a377c3bd0dde1db2ac9d593140f28543338a06ab27564c2d585b510d221ac45f90032b2a49d477a8b0cab2b2a04a318a8aab272a445ae944f161d418e2d5931696632d443338b308407418cac981ef040637baac9d0631bea07ac7014dafa1aa03cc6d787331b5156462d184aa90f721ec2f652ad8bba4ab2ac7c5a70cfe19f487a816c9e370eec9fb82f505e6061c90f4de39e3637cc0f18de29e3707e40f68f1aab1b29c45258a6b14621c340dc8f62ab171e5439385a70b0d558e0c39562ab13420417b5587844655441135585883a00442f65583ab06235414788d2ab070a7414b8936ab0311d4abfd167275d454e1599152aafb55e4344801f0df2044c291557b8b1a163c54755798bbe17a434445158c221452952c5db254955be31691670c9a177c37c8521023655ba873c26504c6439c1c98f9085df4204177555185ce5542abbc6f905e5) (ReplayFast.packedGroup 6 0x93c33541c38c42070a190c39306413c961e6858d1e49422623a9088ab0f00a42fd912a8337180c0cd52c388ce4b0a846c2e92119560602e91a2aafb00e485d4ef3858a0b1c77948af804607b445752c1804e4b02abdc05303da01f2447c489005a223c8a2556baad61dd2ab7c05f234555ae46195678fb23d42ab2d3fd2459231e2d588c7245915f62c0857d0a354c562d59314a707167428d51998766466299fc5590b71401e2cb855d200d4c9e1dc819d267d42d615590ec9e4b0e8c994906310d621d480187ab283a1cbc1f64f19914a50723b5c2b50d364c9a34cc56d07d9179e1db87912801090e12184db2bb1090eaec85e70cfa179c2c7824313e60edcaec87910ed5090e2f395d90b1e1a644f5828f053227b44f4867d048619143e54699abb211d42f3874b0b121fdc34390b48adb458441444778b7215aca7142438d3257642f3867d0b1e16244658f250486143420689f50aaa3edc9a389eb1e560b06125800684870b042c795d90b12179c465867d1e4a10344fa8419082e4d1c4f7869927561fdc3b2839b076e3c644f595af0f0a27cc00389ff0aaa090c381870513f24c7c4f84243879a0d342b7856d0ace090c91642c18b1e57642c485e7119619f4792840d13ea106420b934713de1a642b7856d0ace160423b90ad0bda4eac3fb8765070e0e6c1db8f1913d61e1436f89f3000e27fc37e834d079a48b42aa8243918623143d387410582090a792d591096616ec2c08479215a148c3fb91fc8d3313142f395d90d323c94316867d0d913c9634c858f098a232c2f395d90b1219f48c984171e4a1fdc37687189e4b11d4ad784c28d3357642c784c50bce232c2c4863308ea1d2c33e8699232642b420b93ab267a0e1c9c18f248d071a0c379876caaab0e74a7055458b52152c2da5543874e058294cc0632531541e8b39192a9071c0c299547b87a6418a9dfc5230a3e1124897412786c2049a0afc59302bd42760f7909c84fb0e8413e46018b1a4efa017c02f0c014a0e1d39282a8eb036ca0442bb8576541a902d3a7240949460349250a89b0eec90f93f705f1105620a9153003d508e1e88bc6a50b0e8494253e9879a0f4c58a521d8b5648742da53d78a762d527b0c3cd07960f245e94eb58312570a705ce0b0862388274fcf611d3e09d475a53c9875a1d629a4c3ab02c509f61d5827ca62f4bbc5bf5285a7ea058a926c869117e3eba8b6c50d05e943ce819923aa1cf1f6493080a30772099c1c99208a0034824930839320013f9691d8a1c9ebf2ed489b8aa49c87558c3264dab81d203940768daa9b5f16142614da581ea03cc6d24b5580d210aa59ac01300160302503c63b0bd907660c681d88db3010c20e423da49a36fc0778e4283b30e4c15a8fe48363155c2a68a628137026c08a85af0362076436c81d9047a1aec35981b1022a16bcac7879507ee05dc1dc8e7d097a11249d78b5503564cf43a782b50de213fc17a41d9847a1a7435286bb0d6e06c404d81150b5e3d7c59a92f303b2080cac7879507b205d40bb957b0ab2082403490951e72281c6d78e3325d609fa849d5431c6603d46df4b35836204542d78b349ebf08f40d883b90d6639f435d86b7013604542d7846d097a3d7c209933d0e9e0ad437893e89ebf0fdc94247198bda08dc879423d813606c408a85af047a1c6436cc6d92ba52cd61fb95d28e33026c936823d036216bc08a958f0f2a0fdc1ec83b902ee51ec3608b550d864bcc73e84c52aea05d487790c10412080c84a8559140e16e4434886b117e2cd47af871896ab0ee48734b3580d20ee40d581a9166a109c09590e127ad2cd69c3959527ee482498b8b350e1a2d527afc349166d38ceaa18eac88cb3d7c71081ef1be508f604d926d03620ee408a85af09be1084261858508f611f421192850f220f641fb9029047a114c364916d245e0ad437882f2847b16bc08a809b036249b426f84c30b0a11ec23e928507b20fdc1dc902902ea1e44211944d0d7a45b42369423082a007a0d8c09b022a16bc0d8823d08ca1acc9a386d90f29119604d823d036216bc23286d987b205d429d856488cb026c11e81b1022a16bc3938795268e1af436084650db1213eac485228db31e549a385650a76109c214817503be089c4274465898611f49a3866d0b3e1bdc36c423d813606c471981150b5e1e541ec83f702ee08f435b86bb0d4a05d4104806921823ce41138203212a55ec2ac8a071b5e56cc97580c6847b026c0d885af022a38cc3ca83b107b20fdc936947b0d8613140bb8175041208f437086f90de2424c98f842708ca419c8b5c39722d51196aba90c12b0e1192926c0e501d236b2849d575115a1564142958704064254ac9423da8f612d411e908105ee520c179423d82ea01a4a3d84c5018e55d4290811b022608f42ef85db2692007c21590931ffa4c7c232c20308c908f62908113023601a4104947509de109c28d93c90afe40a400f85ed047a4932a3ac8ad2b0e51d2a3dc175098616042be858508fa01a417790292846007c08d851d09fa0bc420d86f10562482ca404e33a68e1bdc2cf867d0d821acc26185811c6613f20d8c09b022a16bc0d844fd8b0215f428f41b1a50a0ec43c883d907ee55142af95550d321a7435286b702ea12f40d8947b0de2144427e933d072a061c17841b182ea17749a488630362)) (q (ReplayFast.packedGroup 6 0x20ac44087f52236001431095e3043207840c3905b0b86012430b88af219257bc22c92a906c6420425c81c099a71cac01848af80a617c42f991571b2610fc4578449225e334a864d0c9087e1902864c7510b0a15fc6ba90c52191170eaf1905b19ea20ac440800503c242442e18d07a59e10fc21c8d588b87578c82d8cf50fde414c00290912b321d2c3a68d630e5635ac6b285c325ca0d843ca4cf580a60014af181e119ea10fc22084391a0e416caf881a500a657d4afbcf830f6e54daafac053030e1edc25c87510b0a15fc6cc90c52be71cac6cd55f19f061edca9b95ef09723582af7c4091e5554de6b984c119c510260248397071610228abc5f10be6364c9648d749a0f1edc6834cf5abc61d3c3a5917f22ae014c0f0800519ea1edc7c18d61098233828abc00519ea54dc44190532122455aa9bd09103c24b3a82dc74f0e9645fa67ac053000a1884af181e10f6e416c67a8d7301ea54dc17482e71b3234042f980250ba719042e9957aaa6f014c3db86170ea216142bf81872a6e43146cd553780a61edc3a7874b0e5657ba8bfc2e92a6d416e0f080530f6e579c8bf8887223622bc319861720b633428bfc1e122fe0012af7d5371b3145fe91c80530f6e579c31992c91b21227e1738f2a89a70fdc3934005800a578c10c805d196234ec02981e1000635bc07a889f09a613046c444d38e961d3431282750f6e45fc3f883e91082134c2d787951b1d227eaf1821903c201746588d3b000a000c6b78751072e1d3c1c8857f0e96061c1408ce71b5e09cc31995e70bda35743088615034a361c8c98d8b09062fbc3748bbc8007014c25c84bb1b12339c31287b701d21fd444f911b00050016af1821900ba32c469d805303c257bc6ae84331ade12e46c482750f6e1fc488684bb19ce03a400255ef885a57bc84095e72bc6086469d805d196207842bf85832bd618cc79582e905ce147c29d856502de4cc2af7d5e3043234ec02e8cb103c23444af58f2b05ce04dc67e440988124aa413355eb8482579c30b80530c663624af58ccd20b635bc07a91acabd7579c3198d890482014c07791acabcb10b41045587a0a6561aaf1d5df00ba089aaf0c14319f9577e0c3860b29a31d443a794d0aba717d4accc43922ad51963a885850afe43146b251e18292050c67d4cbf8046009465f50db8e7232da68cc1471941344e39595d32bd1083631995e70419341e6ad8d7f19eb18ccaf34cef897232d2676c7510e9e1d340c385ed0c2a336467787290a7233b2677c7391b3d33b63a7874d0b061c842a34cd9827a3442294c74f0e9a5192202c4051ab610c46b64405886a10ec6ac42179aae1ccc6d1420d897235620e0c4e70e4e1b1a0dfc40704cd0176030805d085a47a202ec217041a086c0f08391072a578c415805d1a9a34ec2028d11037e44d422a8d8d065e14a49eb41bf80ba086c0f095e31056085c6a6820d1a761014688874f0e9a0704673827300ae450c0df90df0c360bf467a8d8c8383086c106821700ba577c0f095e31056353469d87510b0a15fc0c384c11b12189413a81c119b20c048628d8c99b315fc2c195e4880b016417f87b7037e57846c4405dabc620ac10b820d03c25664441905300ba33b43108f83080a01648f087b719be13046a844059a1233646778d190ea216142bf81870c6e4314af386110c2a342c6898d17080a12ec6864cef8602070413a84c11a2933b602e820d1a0e085c699803b19da018422a808499db050469c405d83c2083410b95991106414c02e861b0c42436a02ec1e12bc620ac3a7874d19da01747c181c505fa33bc31b8cf58a8a1ca2677c21719de05bc66f4cef83c2578c41590df02de33ba02ec20d042e0784acc888320a600ec1c883952bd60cbc86d805d19ea40b469a844d2175017602e92e9084a021286dc3950722083410b95eb065e1d443a7857f0b06061caf385ed1a6a18546a090db19ea4ba429d851aabd71d442c2857f030e18dc10490c52bce114430886151a6a34dc69e84051a8133b60f0820d042e578cacc888320a620ac3a885850afe061c00095eb0c6e4314af3861519da34d48968d4099db3e0c0b78ce1225a33b2af6c53d0e3d57ae10682172bc620ac0b795c11f0633bc3998cdeabd31ccc3988d4aabc7220410b820d03c25664af155e78ea21d3c0c386170bd910162fc84830809578e10d820d042e1d442c2857f0b06061caef95e31b1a431489a95e58c2a146aaf1c21b041a085c6a687510e9e0e441ca81870dfa0cbc29485ed0c2a1cbc6c555e184e6130467345299a760c041cb83910c660a0c6c482751792109422a8bcd1af614a40a38d1125d233f2aefcd3b1a9a1d441cb85850e9e0e442bf8395030e185c22690c50bda3634197863306020a0c6c48275179156663a885850afe061c9688617218a5662ae9c50d1aa54b46ae98d3325a2351aae9c7510b0a1d3c2bf81872ba643142f686332bbe1ccc6b255df9cb657763998d9aabb3364472d8d5eaba7184430a95cd0c421ce46a055cd912e570e39c8d92ab8334ccad9c7331a855666acc95af8e7a1cc46aa5599ab32352c6aa850d0e56354aaccc7392b321ccc6c155998a1a56563998d9ea12317d42f98d6289ab120c2fd909109a9021e02f8211010d564e10b808a8387015c0f78273038539761258e5cab1b184c80355898c9e) (q (ReplayFast.packedGroup 6 0x8602680050ea21d3c0c395df004235746c392c50c22333450385ed005a34ec30d86331b1209d486d828b1961436e0f680ef00a644f2010c4b900413e0e3968d7c804300141cb83910042083c28ac00503de0814653828b88a2444a010cf830516013400280211b224b1428a8d1319a232d427280ef1415008602680051cb6220c829802121b600a40168cb323a6333a86dc5f5009a44aa010c04d000a492c689802125993e0e0c38d5f0c2217fe2ff9464851701343a885850afe061c7c195d91cb6184450390c525a2366c82d828a9f072204415818721b636443088a071a7e3e0c25d8ceaa1b7220441590db223b0014886c3970722083a86dc005072e0e2c1c8828321b61b041338d3d23a609d481d8cb2a1b701340028d4504ea40ec58b845119753436aef8d6f1a1a577c6b787510b0a15fc0c38615218a416c68bcd770e663522689c7510e96572a686cd751a171cac39b8d77219235b2684c5ff1ac933e600287510e9e061c9628611199a190c2f64cdf8e9e1d3431c831d0e41225e02291f88b871cac6d044098812160c2bf851a881300142839440838f00142c2857f095a4b1425541bf800a10248e6404d885a01340e381be809b0134aef85c31aba21eeaef81870c2e281c69d8005239a07b4af545c3809a10fc22080050b86473443d87330e56344c82d8d750812360243dc1870afe1d442c28617218a00148e68d83081235da2e1c74f0e9a356c2ff85c31ac917fe399872b1a8e416c6b145cd8ea216142bf81871ac2185c862850d1b360a2e3958d98837f061c0268cab0c2e15fc3a88585218a32e421695df19620a2c0df8cac851710ec657850d0e5632da0dfc005034f473430b839707164b240df404d830e1d3c3a8804d0bda18cc2bf8585218a281c0d38431087210b4002839707221d340e38cad194e32e465a842709760a2c64f827b03de2c6c3818b20860f32d4653839707220a0c0f7884c838f0014889404d834e10c421a8439085a001402691131959013630a86110bea0fec25d85cd009a01a403580611946329c6578cb3196e327c31084b9196a193c13d81c7219232e20e3c1810da20c1c2ec911d038d173630a84010afe160c95785db09760e440f88caf27ae05d20f8c0050111069e00295df034e32c42169112834f10dc219842d000a35bc6bd81a703e217342ff484d84ea2c4a2ffcd11219236348ca8d3b060e0e5c1c884b9097636241458ce704f601ec58945cda19200141cb8391072a0cdc107d07108c107c68648d8d20b6362c36885ff07f6100400280690fd614ec8ad8f390c3612ec69d8d8919ce0604029827b03e20bf40e387ef0fe245a4886864f1b0e4b1466680e3229107c62bf8583211e148a0d3c42d000a0e5c1c883951a9a3424af280690fd614ec6c68f390c76494425d8d891a760a2c67381f1060209ec589405da32a4a5c4564005872e0e441ca805d000a083c10581a7085a18ec45695e7109a21ec6588433086e35bc2e68d7a90f710b4456863b072e0e441ca8439086a10c465785cd1959213621688ad0c760e5c1c883951956357421f84411ab2356c2e6d07127ae14e497041a7830e001450381a70342185431d8897109a173486d820b041e078443d8cf919be0014107820b21b617340c38a070c2a213431d887b1a1333646a64cdf9a1634240288cdf1cb612e46a84d0b8e7204f468b4cf99a9204f4686487b90f615fc2c187eb0a35225e42685cd21b600141058d591a8e18ec09e81491a161fac6ad484d800a061c96545cd830e00142e68615140d173686d80050416083c0f081870b9a4aa431d8a072bce17bc0d381a5109a225c320888320a646746a3813d1a15225e6ae8d1101ea00a424180512539213603581e122c621346a68d47205a33da426c0f519f2213444388972bc133e62678483028633e2a30cd4d259f354c39b8d4aa2c703f400f83970b0a440c06c9162a33b00a48ce52a9800a061c95492cb8c2e281a954d2a90b9a436c002820b259618446a78d5f21225732965c005030e281e3a8874f140d4aa6002820f0ea21d3c0c38d870c764aa22e6d0db000a082c10787510e9e061c30d95e70b9a4b2c9548d86a5970014107820b21b6186caf381870b9a1d443a78729255318442f64729ab86353a2e6c5cd1a8e357430f8d65027a342c2a287288b9b17348bfc029090642fc419884101ea133a86dc0050416083c02e87510e9e061c6588ca90c7617b430a90daa2db143c8b64cdf8052220c443905322364b2c03e847f01de03a466290f519bd070629e81c08e531d3c3a6863906561ca28abc7391a8d07063a7874d0c721c7a002d5e3000a0704683cd071a72416c6a090c90e56350a864c74f0e9a170a683c7510b0a15fc0c387311a86431430a8d06a123220c82995d29b3f061c30b857f0ea216148628d4320b61cac6a04d078e6e350267ac74f0e9a5182457c74d25c90866656843b195d070602e81c1000a086444fccb70feb1cdc657874f0e9a1cac65c85c38c6e14e438f4219a0b6578a0e0ccf5105622043f79053000a1884af181e10e9e1d2c0e082190b8645fc2f9c6170ea216142bf8187219217cc6c090c50e62367a2e1c21920b6424468342198432416c848959908b3358c39b8d5a84331d3c3a5917f2592111c30b8397071615fc2c184070a3e099c44f41c199ea) (ReplayFast.packedGroup 6 0x1cce8b088ba8e531fbc3db419b8066066a349c59d095919561dc819d283e406a22ec45d1ea117fe15883b9245117ce87992ee830b141c89b4183830606143ce45d387620ac41ae92088b9b0aaca8d45158ae616da283c0ab1ed513563ec886b267d134e1e683ec894315642da449f875e1f64801943124c111ae1e9877688bb40cc95e445b8dc2041c43844558e9a4baa228c65d089f028c7974319806e4ea20f8c31921a107163288655050d06fe2429046834f092c0fb90bc804318dc89340059fe200060df8021034e35b400095e7000a47640f88d4905d235d439b872d038907c639a873d038b35dc3158d6e834f07c422781c5000a069c28381bf23c23462227c1c5000a00048ec81a705d2141c67b81f1028a32a2183cd570e7a363a0e2c005000247341838005034e141c0df800123b20ba46a581c521010c1e1cb838b0942127c13341c588ba478465741a7800a00040df81a70c2e225c2bf85830a3d069e0df8001034e116ca308001034e116c22e81bf051606fc0e2428b8e720a2c6c041a7800a069c00041c59af6052465841bf837e001400091d907160e548b641bf854a00846bc81bf000101366be873d1a9d00b6af495af1b0500961d7901f257900860108001060e21ec0c380010c2e281c0e28d9f0002579c319800523b20c1c0c38617040a03d42bf87510b0a43140e282e9005a131430d91cd048210040268053004a01f488d88870be646b42e64307800a00048ec81c505d232dcaef87f51961071600095e70c2e00143a88585072215fc1ca8187038a32a4aef8a07218a18cc6588ca7065e083e65c8301060d071600095e70c76000443d80f5005a001431e946d08a24b1431e80f50002579c30d8005239a090430b804d0ea216142bf8187218a18cc0e2820f08aa35442278d3288ab56cc0298733235a366a228c0050002473412095e71a7a18cc02991ad1b210a962e384d2804b18f40008617000a009410792c5006233fc39988971a9d083e0008617000a008c65f88970389071e10b8d8e805b197401641c5999a33543998cc4805b131400095e72bbe18cc364400380a603d4001402980a6000e0f691ac8003061c0168a070bde0714aef800300020134014917f1ab900a6016800508c209b40e28003000213140e3804d0e961d34107919d1066200c2418029040a03d41528b51169e1354204c5591e49083e0c3802d140e18546b19157005a00148ca831d1a1100b60e295df00060004026802d0be2083c69a81c300a6338444d84c11ac1083e00081c5009a000caef802d233a414c4419239040a341c968402d9aba34ec01485fb090603d401690be838b577c0018001009a07146af8d87005217d41078d3d060707d431080f50ba5083e0e281870e9e1d441818d910c6617b430a8d930006357c01495df1b0e0004026800508c2033c136820f19d203d4027807d0f66200c152872b07d200c4828872886070714aef8001098a4f4a0e2c1c52bbe000c00084c5038e0134002874f030e4b143088d13245e281c3198303090a33346688cc30bea4b4a181c1870c22577c2ff8d5c838b000426281c7000a0e5c1c88187038a357c18186110d16281c10782831a6a09d458c41c58812577c0018001098a071c026874f030e00a40e28d870c22344c9178cf9140e186c3198d3b1b12113e13a90da838b000c014806d2bbe0004262840908da071c02680050e9a17d485b882f20a620ac441820f16a207146918450838b083c001844f1a7a188402981c505fa1c144578030889f061c50386152192334c6c94409800213140e3804d000a2d14107d5df0006000426281c70e9e061c10281ed1b0e34ec68982078c7648ba001d5df000200140c38003040e083c6598cab258a18442288c9d140e18742278ca6841f083c2044451800200143a8874f030e4b143088a070bda186c3198cd11a7e113e0f7850a86071d443a781871abe3584308933a841f018401d800508d5081e0018001098a071c02680050ea20e5c3a783910afe160c0c38d871aba32c49628611199a281c2f684851a7618cc6c4828304ea2f8458c845503d6353482d851a800700140018206841b468c2914207840e1d443a78187196232d431985ed0c2a227a103c0010d16197426286c880430014001c03b233d000668680010006577c0f88cb08007577c0008d0d009a00141cb83910042083c0018d3a8043577c0f6911d1a7500060008021041a3582010c0011a1a00840f88cee804300046868021009a0014103905b097236641818d3f0d2648e2181d195063a57ca103c0011a1a145425c844f0c7a01340028391072a354410384510fd601741968d15165e0c0c67645158002343425c8d7f02923542228c6372bb90a2e39b873d1aa50006686800103e300ec030845103e10006686861d004217c40268005072e0e440008cab040a1904440882b0516083c69a428b84ea40ea000cd0d004217c40268005111e0a2c4488c9d211a32dc00090531106396c28a872b19be32e2000c04d000a44b439580011972226c3da8ca6912301341028e5b0d27561c441428b809a18f4a368e5b11022244686861d0042193c002828b0d2609b413a8461194d0a2e002804d1a1a008472d90d301d22204448861d0c9e0e5c1c88693097641c413a828aa1a7137c505428b88c23372016d0d32af5)))) (q (q (ReplayFast.packedGroup 6 0x3e0a183c001060e34b469782a50e5a3492183c24b160a2e640fc8483091232b488b8cc885fb35946b182a50e5a356a106c06300020bf46908d5f049608340008d211ab232ac0fc80f514010bf62bf858509561d3c3a881890bda17bc66f82fd1ae235d46bb86d11ae60004003817f07f6193c311879711161f8c8a287b5199207e488b8cac85fb10cc2178063041a0a94657420d8afe160c1064217849a33020e3c0510d861adc6d7400380a21adc361862d0afe160c1528307054a00041cb838b0722087435e828304c6000c65a8d7f1ae6071c21e8943042d000e000840b05fa349469c8caf000635f2205c001000e34dc2058d7085fb000417e8ca7194a32cc205c275049624dc10b42fd83c2000421e80f505fa34f469482750c4a014c86b92c085fb085c000894312be092c13a8d1c842f1924a6840038496000a0e3c0011a56092c6c84055807a4462028c0011a62014402a81fb1b1d0156028912b03c215fc2c1862d222a148c2bf858308be147a028c1c705fa361402880551b1e18b43e1850f08be346c682821d026e32ea07cc06122f5015617e8d8500a2085c6d1850d0b85014617e8d85042e368c6b5805501f232ec20580511b1e1ec468d853b23d91ec609b8d050a22170a028c0011a621f0c25d8d1b0d7e33c40288d9701d2092c3f2440b81f232ec02a80011a6235ac301803305fa36146bc80f50816363c3e18d1b00a201f43f287b10496414c6cb90bf08fe0bf46c281c70ea21d2c30292d70d621a246a28d9d048246b2205c0f9197635e407a8055000234c46b5860300660bf46c282171b46187c1818f3b1a8a221c456911b0a7601f40288d1a81f301546b5806110fe363c07c8d79000234c40df917b19ad03e603080011a6212e48bd8d9d0c4e335a02acd6b000234c42058d8f087210c465d8d7900c212e46ce917b19ae015431d8d4504ea26f425d8cf080ab018417e8d85038e45ec66b82171b460004698803307f605fc9eb84bb1a3633c402a918d1a0a03e404887990fde447c89c8d44937b0394869440b800234c46b5860300660bf46c2839707161f0c68d887f197610cc6bc86bf1b2e098c3da87e920fe04dc682840b08fe122466b8167018d21fe31681c70afe160c030821d2346445429142fd90fe35ac10b8da3038e1cc46c782fd086e461c65d42fd842e368c43f87311b1e18b42a487510e9e15fc4de85ed26020bf24dec5490afe160c303851a90ff085c43f862d137a368a43fc2171b4621fc4dec7311b1d21fe2a481c70ea21d3c30485ed2b0a4c7417e916709b608746bc843d19750bf62ac89bc842f071c86486370412361468d82171b1e0bf443f916685fb36140e382fd10ff087409f8cba85fb15fc2c182fc860f459c17ed1150a35085e1048d1b038e43246c280011a62085c65d91211a8a07a4310805905fa10ec21a8d791ad612e495384bb1b3a365c678864f04f6468217ec0011a62071c10b8cbb224235140f485f70412346c8648d850e6e33d46d082fd221204ec3f78d0520a614648dd8d6a842f082468d90c9027e36120e3c1c71aae085c2948da30e5e1cd46d08ff11b09085e6ab80010e9e0e2c3a5874d072a363c1838739042e36146d0913d0e41071e43f863b038e32ec6ab813d0292346c9eb8d8490ff0e441ca832f04120cb20e3c061225a071c8ab857f0b063fc48b0887f042a08328b0c74f07221d341ca832f065a18acaf64ff180021d3c1c5874b072a3fc28abc1c7225a00041c5874f0e960e548ab8ff19fe2512a8abc5291b46355c3978da0a27b176c7f890fa838f44b489a81c6a25b36146ab912d2279452601b90baa27b050468d512d9b0a355c10487351b4544ae0f080011a6207e40f18cbb2ade3512893c4ef0aba146a851c6a121454476746909ea2270ebc057923ea1e70e4c1c482f0a1a707ec124929aa1a30d4c1ac8b249d0b3a148688e79090639d2868c48709123e62742cfb71d0a12147d250c787424d7285bc703245915b644884cb0ad915ae1ac858f265215ac269c3a109a5411e1ea9046a14b0d7484a508d8b564cd282dc3d7206d20ce2d588328feb1fd47d750518f121e6a823c35d23dd40eea1681e703fe3da281cc3f704513d3e9bf886a918323040fb81fb03c63d3a819c54b24e91e8e3d1875a858300041604e49872e3922815d02b247537d60fc81e303f637d278bc00104c1377e78b81ed1bbd407e055901d879a0d649424ff18a220bc25f0c3b117c13dae1258e609e433d1c0f78f22910322049414ec3836a08a2724c00104c537a693492669b3f0eac12681629b3700041cb838b04c5348e0a18ec299df163c6774d198b663456423886e9a270d3437486fd1e3134362b583ec9a130454a024d078f0a50ca67fc3e92ab533e633e923c99df16cc82792828ecf0f0433f876699db18f43a24ce982a61f4441283ec86eb0d3437483a3105a40e445e837526d933563c8867f24a90b36a6582cc8ebb392c72482c704961d72669c67f257d2c661e68b18997f0f0c0b64be186ba46da44bc3b1112d2d3e1de82f496330e74a6f94e2915f3c840f68de8913740740b0489785620d7417a489187464d72447d2ef1103413c2dc487b879a418a419c4cb0b6d20be08f813702ea033407b47f5a14a16c23f5c3d7218d1f0623f840a8f6b092c96e40d18f8203423d9c2491d09) (q (ReplayFast.packedGroup 6 0x2246ae8433221a35ba044c0011a4e0224580824b0492085a151ccb10002349c6a681f71a76014c86f82a31b190a9600082291962349c6a681f7054e35bc07a82a514150a9e000822919620e441ca82a7221a0a8c19742a7800208a46588d4d232a0a8c69d8d8d060200041148d271a9a07dc1cb8391036e1aec6c4828310990a9621e84331af614346ae42a39a9a082466c4217999a44bc6c340038006085c0284219800207ec0f78d1c842f0fdc2e48726841b086421f84411ad9071e7528822810f42448f2407d84ee008c66e404f83f6078c69d400380060184043914b0005008e2c2857f0b0609cc8414003810e000c02880010046013c0e1807d1a4e092c6c341c3800232941258cb280fb014400180870046013c0df8001087e070c69485f7004e0c0c69e863b115a01ac2c1807d0d91070e0df843f000217c412581c71a3a070c36484c119b5071e0008189140e184c696872b19be34ba0dfc2c11ae1013e000804f038e001c65681fb004e06fc43241c78046071c26086c8838f013c00080890046071c65281fb041a327c00083970722088c14092b9194d08366d787510e9e4364309889e838f00042c1843f040a2c1411186c900d622b431d807d8d4a41ac152831d0636151a027c1c7004600046938d6f1b0e32c42fe80f503f2009c85e87e70fd2200c420911b054e0a8c1f4804f08fe13442d78726809f010c044804f21ea339a027c0011a4e009c0fc80f5009e09cc03e8d3b087a22b46bd855d0e4d071e01180890b0a15fc2578207038e35bc6c38cb1199a121c07a8a20838f008c103857f0b0a12bc0448001038e08340fd82fd196632742438217160e251c3098a0704450bf621f80f5143d085e10380f3143e10fc44f420d800234a46528cc1090e10fc5cc42078002081c10b8d28840f092c1248cce838f00040038cad199207ec8e281bf8fc620ac0e38d370312281c30981be838f014cafb4023811200043a8874f0e96183c89786890d663ad411181c70046001c6568cc91ae634dc077827521a5008e1cb83910506081c0f78022840f00046538d1d1a7e576c661402380021884103820d194a34ac660843f04ea008c86d420d8bee092422c8c9c840f2c1457f843f04ea32d20e3c0011a4e35bc6588ccd1b1234ec6fa80f504924332044c001072e0e2c130912f1c91021e00180010e9e02240438d271ade35740e38241041a32c421980f503f21f9402982071a7508361cb838b00020c1a0e3c003010e35746b7805105fa000c0438051038e0a940008d2703f232c40f081e31a7655bca2041c78006021c6ae80011a4e180c019808900a21d443a7857f0e96160c15281c70d1211fc7e188370f42066415f86fb0a35071e2bf85832519021e04480510002021c0038d590c0607ec3598d73038e000400386b31ae608346ac8439195a018420591c522f63322205c001000e180c01987510e961fa483f8d0b1aea18343e08688841b000400381fb1ab200cc1cb838b04820984432907d1106396c21c80f9195906fe6ba872b0b85021e0448051041a102c35984310002142c69581fb037e00dc04380851a7e016c84e8cea8a17000428585f503de34748908d2f0e620a9469245f58c3a10c42bf85830bea0a9428d45f580021d3c3a5860d0df60bac8168cf28a17187421881fb2011102e0288089041a10c42fa800108161acc2fd8205037e187472d850b1106408c66041bf800234ac0df8cd08bf717ec65a440b80a202241068431081617ec3598cb48bf7000465281fb0bf5102e0288089041a10c42fa8001040a102c3598d2b0ffe396a205c0510006102c10284310bea1acc0e381890b0a1d3c5038eb5098618346cc91bd224634022fdc5f5038f071c72d440b88620004111840b1a3a329c0fd85ef81ea282a205c4310bea00041cb839103de1acc1418b1704ea34ac65a8033060508360008d210bee08341248cc7081634d407c8cab08b310fc013830288170624503860d054a1162106c0011a4217dc3a7820d081632ac21f8027060634d4103c189040d102e1cb838b00020834183c0f904c108360008d2103f608346558307072e0e4458286b30422358469a828304ea2d92106c0011a4210fc01388650d6641f46b088830c3a4792044c00300a200041cb8585071615fc3a5874d04c612ac0448d591a4235746af817f0bfa092c0fd840b173e2e845cc8945160a197c2438cc7041a088c6558cdf004e3594432861f0dfe4a8a106c2110419102e6ae8307854a1012106d1171a6a070c6704089800608342bf8585095600041cb838b04c60c1c044861f0c42102c2e184831732092c6978cdf1a39170e6bb8cdf1a6d102e2188405219235da183c05100020e5c1c582630006349c6b7824b09062e6417ec42f054a35ea044c5fb0afe16142558001072e0e2c13182fd086210e400382c1195a00cc0fd886500c21f8c3f3882b111a0c1c2448cc9222e00dc67180892286084469b430785822c1c8b782112a6e450c69b42fd8bf60004109800709062e6417e829b14c10bf681f8640842717ec019824b23c508360008d711a52361c30181fb0862083430f86210062337c69e420d9e76071e8118882800701440008751072e16143a7838b0afe000c0c4862f0426337c2f686bd222a182435b86c304c612ac0e3820d05fa0c1c6c98031054a) (ReplayFast.packedGroup 6 0x431e8221072a0e44197820f1951014e69b843f0116329a028c4bb00470174019802700be18f4001805100020e5c3a7839104420a0402980890046337413b81e51a7d008e3a7802303cb14e443140898dfa000c02f803303e6009c2a4805100020e2c3a5874d072a2c8458f808905160bcc58886e903c90226001805f006607cc3a58b1f0e9a2c8437e805d004e152402880890e7207960e185c71639070e2c685ab20c616d41b695a68113351c21c808b1951014e1cb83910502000431e822103e615243a5874d072a0cbc029850d2b82171c0448b1d16422c7c589858d0ccd0226139802319c21aec2188ce280bb00cc02f863d00060004110800300be00cc0f9802700a2070c3a6800300be00cc0f98b4b0e962d24013854907220e542c6805d0dfa0cbc3338b2e80bb1d34001805f006607cc5a585ab004e15243a58b490b1a16d443488bf00ba0e5c1c8947b0ee2536458b405d8e9a000c02f803303e618f4000805d044a2d2c3a58b49004e15240288397071602241308b05040e0eb432e81bf0387171c5a341bf8b1a16ac3d140898112000c02f803303e618f4000805d044a1d345a5874b1692009c2a480510b8e059c0cc8b47150e3e4c2c681a78b56430a0ccc03f0f75022602f863d0066000c000805d044a07cc02883970e9e0e2c1c8874b072a0bc459382a30df618341318b0501121aec141851714150226001805f0c7a00cc000805d044a07cc1ca838b05e22c9c151802700a21d2c3a786fb0c1a0e5c1318b050a1a16142bf84ab037e171c13f8b4680bb000c02f803303e6009c31e8001072e16143a7838b0afe1d2c1ca805b0442468c1788b270546143437d860d04c62c1410392c30956445a02ad17b02d9014e02987392b29014e6a9872b1aa900ce001805f004e00cc31d88ad00d60e541c893d700ba14e4198883f0c7a01540c48a0700a6183c000857f0b0608a48c6852280ab0e544568539072218ec9eb8331107e0624503860d0066014e1cb839120e21b22019c395115a14e41c8863b27ae0cc4352883e804f017c0018751004e0624019802d0042014a026c0fd10ad00ce02680270312017c001800100aa34946a58d5b03fa281c01988491106396c6bf84b9098235b467280ed099e014c241860d1af900ce0008d250066352c0fe85f720fa4b740cc81e50c1a092c6be405580be000c00080550e7a347a02ac027009a017c001805100aa07ec0448d47038635440d386271989070e6a38001072e16141c5857f0d761acc6a48d4f04c612ac12584831731069e0fd8d51034e187436082131a9d069e6a88daf0c3a470a044c63d000232a4114910d0bde352202ac73d00bd0136001805f004e01343708052809b06240268d4b1aa610d450386131a8d013639e8189000234946c085f7009a10146ad8a07097200cc25d860d1afe33946be861d0c9e46a4449907d034d01360c487510e9e184c2f686390059009e02f863d00060144000839707160e540f98055044a013410680890386009c1528ca5195e32dc21a8cab0c261464360840705e232846598c9d04d2093a152c001072e16141c5857f072a160c22084391a4a36046ad86130a321b0420382f119f635f41348ccb049f0b141278b008387352c2208ca88113329c2208d38804f00041ca838b0dc20bcc31e822503e60e440138ca5058e070c104832d19460bfc591402780020e541c586e105e607cc2208d25004e07948f980890fc6082441588791a1d013602f8003000201543a5805107160e540168053009a0a2e28c82f121f1014e14592ce809b0004029873d195e349469c8d5b0bee009c3108213060601343608d6c80a700046a58d1f195234cc6a3862100a64b8c1098d510d6601320f9c00103e60a9468f41f3800207f40f98d1c80ab017c0018391072a01541968cf500590156000863d044215fc2c1958100aa1472153d0f90a390a960fe81e91a6507966a582c71b0102261ca8391065e352c69c80891b05070e65c8001194a32a41c88395194e0cbc044c1e52529017e02f800300a200043a883970b0a1d3c1c5857f0e960224153944b054a1b0c35e826305fa0b040e183070546143c255831d000e35241638d74863b0c7420584331a8e0b1c6b1440b8e962d2458286e90496364a18ec0011a4234a4219848316890c1e00083970716098c5938b01037e10cc183824b22ce3482183d1671abd0bf6ab1947083870b040008ca9194a070c3de8cb6858300041608ca903ee3292160c00103f2080468f42a58e961d3c00182a7289615fc2c1956905490a9e1c583952b6a0a96a6885e51c850a8e00082a31a3e34b41648cf28547340c16382cb19ed022602f80510112161435b86c302de130a044c051000603e42c2857f0b0602243618ff10d7a12bc2318523042f01848c6408980060e441ca80890a52449419641c183ee078c69940898b06151c047405f80060144000838b072a353404482170442017c15182a505e245ec67e80011a4e0e5c2c2838b0afe1d2c3a68583199a098483b824916f62df454a8147027216546bd8d110b8e07045bc8d8d0b5616d443590030e5e3bd2152c0890002085c110805f23190a8e0448001042e088402f8d271a9a0b148c68cfc842f022c044c0011a4e35340fb838b072a32c41148027054a0bcc6c582c723e62c9c3f1882b0546))) (q (ReplayFast.packedGroup 6 0xf241d0870507da0a9441085672681030601693d4803715fc0c6818700360ef437b82f88037161400d829d12a1006e2c2852900360a7449e401b8b0a0e8c9ae8823200615fc0c6818700360eec17c86e1283a16340bc81ac803716141e484e5067200b40be829d0022006c06088fb004a102c32e91f5128d18be3c793008c43000c97546118e9a0f9c814458589ca15fc294802d0022006c49f898f0c4226b42c285490aa6156c4d489a109de184480385430dc21bdc06289a513620274056866926ca2412308c4ef0b2e06240c382eb2526146a2c2c02d131e18844d6893f0022062c00d858502f2030448280a90c2218ba2c2c02d131e18844d6893f0022006c0bc80c1120a02a4317874d0b0918be4c785e50022005c2f58721136a1c1474485c50ac639fc04290d48b0b17940c58017003a17ac0c683e707320b948038725026a1dfc2e385848c4300440c58017031a061c00d85af0ab205f41dd862105f21bdc4d8858d0cce26d43a683e72a8d18862d793d48c231d341f391748b0b263c2f285eb0e4a56944d4457f8a52139401683648a5314a4016893f0b0a0f742bf4585805a24fc28b857f8522256a29ec18b20ce560a294d58307ba145e0c4818b25611396ab1862129dd122629e8564876b169c65f421987da485c3a1402d87b200b2103c27704ea3a820e0c6e912ed03262b1824e810713949be402d810600b400181770e961614008801b0182081c9b19578805b00b42ef85eb01061d2c37d85291b421e4c0c3802d0bbe17ac041874b0df614a469681891a82078c49189510e9a254c0018939129a16342d5864b105a53bc4588361117e3f3449e402d805a020c1c5874b031a061c064836307f20bcc17886bd0dc2041c08c8517040e254443888fa819300b40418585071615fc3a58189031a061c00d821907f20bcc17886bd0d86146408c8611019212ac0e082071982251c69484891a410866016808306ba0ed410c46278e0a26621dac083076a1d344a9829b11e90ed62f5874d0bca1c840c48187076a35140f18d30876b06240c581870d6e1af414183b51a56347469782750e0a255a1dac18903c6350c69e8705049624f210cc35d043100b6041838b0e96013c1da861106ba00b2308c933031a061c17982f10dc2041c08c887111f10ed61b194ee805b1d3449a838b0bca17ac0c681870e4224a438282191b1a0bcc17885110059086649485eb0e9a179439089350e0a0fdc6d1404f8312061c10c804f1a4d020e3088083031606341f98398810740a404183b112a2177c2f586fb0a520ec449c83b511f6061c1fa88711f2a3d2c0838ef2810740a41fa83b50106145c0c3824d1ed5145e008801b0181020e81480830a2d17ee2fd88ae8c473ca41248e6a8a2f0ed41d888cb11e22364268c59527864af2041d029076a0ec41cd8011003a061c00d80c10106047428b862309a223e44938933124649842ca810d0fc222f41f9875c8c47020c0c4818707e6087a28bc01d002204740c481870536145c03a8dc903c6372a041c011002e020c31083f329dd1886008801726ed187e9bb94ee8c270f64308c3b7205117ee0fc81e31bf117d61d980110316061c00d92db1cf917c60c48017003a0634a4281348bdf1c342e645c3874e53c229cc0772a4d14a649c86e912a1145e49c810d11f5142e38d81dc89a3248c05488f8899f072484a43979b5636946de80ef1c810c4605680ab1549036e53d8705149d032601f80c9095614648e682f280c70c441eb8233076240a48098063072e036a249c4931bae3be40a18ec08927124c6e7813d1da1124e09c81371bfd0e5e1eb83b1072e018c12e82f704664e5430680e109070a1c955828081b73ffc0d580410ed5018e188901707ae404c11983b1203609840d4806327ee036c31a4463835a2992031c3b1046609841eb8311238e18449ca90290d3643bc031905a872f08cc18883b107ae0e5c9ec8398872f0f5c11983971ffe0ec418882da872f0f5c1888233076200fc4f092b724090c461d8839500020bc41eb8397062209847c883f90226118a188c3b1072a000417882f30ea20e5c2c2874f0afe0f5c1fc848302ce066406382870502436418886130d7612aa241c3b1072a0004178811b07620e5400082f102260f5c1d883f9072e124c25686b3040e120a256c287274e1fe2249c3b1072a0004abb448380021d443a790d90d361adc11088c11245118e00083971c92098435992048027004c00580c288b3522c7a8440b8b2602ac94244078dee4eec9a34405899a16e202fc05f0efd0c7638b87110bd90c1e2a6932086070f341ac82ffa42a3fe426942c58b461a0c3a5908909e211d426182c500ba14043b642c78786169c08b926e858b11d4261805d275d0b0623a8f8e854b0e8444d84d28547041cab3428b879a096e1ce94f2849f13742e542138672134a107c7d920063d4480c8758841b1ba41a68f1883fb1aa435385ec83e7095412d839883cb18ac36d85ec81131bdca48934680bf18c4249905480bb194499d40518fae22c402840338b2a4a14019802480a7104405d84ac80a3498495e8033814619748fa40278d164cc2011c03d00c2113421592eb0839000e1ca874d0722000c01380330046082419692e48047008c02e800300be00cc31e800104420144029808b0982022421f8d168113) (q (ReplayFast.packedGroup 6 0x1eac1f683390c3e087a03ec1890022005c0c38297052623c447288d1074616443ad807d117a1eac1f68339010a087a12fc74b2a41007632e867f0d0200744b0829711c900760c5818d04be0e641df801c84c302ac797425f8e9a000c151807d12ce23541d18591053e1d6c49288bd0c961eac9ba94ee80fb0a5c14988f111a20e8c2c8864b0eb653bc45e833926d9006e32e8517016206240088017030e256c13080a304be006c4d88f2f0bbe24144d288df052a24ac2bf8085085a192c26890290e9a26d42f4868b04ea1a3c03e8d1d1a76470c9498d348bd306242f48d450d6634fa2f4c95b04e617a467884c11b3917a646f86b30d8235cc26585e889a3237c0b98611078e256c2c88189136a13442f4c1791359134626590a704ea09dc10386c11d39006e00d88de84c31974058818b030e09841e083bf077226c448284d112e5177e05180bf1e5e24122bfc189030e088c32586bf0d7a268403b84c91c3d007600e817c8a2f0f8c28b452987ca0e62058c02d01820bfc469402b805602c485e41fb83c607ec7b443c59bbe078c0fc8dee86af0f04669401b80360f0433f8e7c86871c14a08432f813606b2196c3a725f1006e00d802d05ff566c14f829b127d0bae3818e9085af02a496c42a3879a0f2c4b542698d6a0a12109c74b0c25009e013897283834ec4436404f8fb221ac1834027803a26044c287a10b1e0e84013804f068625bc1e490c7250a20844118829117e400c41e8faf2a8a2624318874d0ab216e4a1892eb0381013e3d0801d130226141f481870ab23c944c4868312f6184499083c51f2621aa013c58f0742554c45d88bd107a1eacaa2935d12f625bc0c4818d0d060f7c099898904260cb200ec2690aba09a43d08027009e00743f48189031a061c1ac82d70f760a8c1c2832f0e360d5a151c18705ae0a8c49e899d0be61dac4c942a387420f24a5182a30e790b961ef8ffa803b09a42ef8011003a17ac2f4804f004e1f943d0404f804e09a43d0818d030e14a41ac87e7009e0bcc1788519020e0e841f688230fb21f3c0ae80a320e9013e13487e7077225441c5835904d214a43d0913b25d6272a013c2690bbe004400e85eb0bd21e841348339004e1bf40c582eb009e1d341f3861122ea0b92175c33905d61bf431382e3826644a2027c18b030e279447a8595053a254c1dc91290e42009417f9284804f09a42ef8011003a17ac2f487a104d2009c2bf804f09de151c39082e30c211c861e483cd026626722f2c78b0ef915fe19c83a107da1cf441186e10fb215fa013c04f04d21e840138529879a0f244f28683133113963708528804f0ce4277854707420fb441088bf11e2102c4e5876b13ca05bc013877285ff197443e42eb85fe0b8e17182e585ca401a027c2690bca17ac17587210fd2013c172818b0f7a4d6a027c3390fd20d7c13487a10b2e449c803810705c6459c02789e5079a134c15288210ace47ea027c3a1031a0bfc7a889350fb21394411895307da0f2c027943f12d51fa613487e78bbe004400e85eb0bd31bec08e900685d709a41f4871b0ed61e2c1b282eb0bd217942ef85eb0b2e449c3f392fe85d74c742f485e50bbe17ac175859709de4bfc28e87e789d256121a1c34d068625ba3f2c3b90f7509a63da8268888b01dc22247cf93964ffc47844cf86be133a151c6e110460a8c17b47bb831a061c2f8c2f308b60bc21abc4e512a50b5e1e683a10b2a0b5a17fc3cd074206340c385950e7a4edc15242d78e7a0b5c15242698f420d5c2f585e50e3e062413483390be20cca134c269079a1eec17f89d48f7709a41e683a1031a061c2ca87bb0e7a0a9437086e9020e25ec17c83b912920a7447547bb879a0bfa134c5eb0bca1c7c4f289d906b216540c5818709ca254c3dd87d92006498495e882d0146197413489888f770e840c4818d0f9e208c1f683c7065e0cdc08f94ab0aa6054447a898900ea0d7c49a44e5853a23d21abc7a1074206340c3835713ca26743dd83c9218e1cf441186e10dd21f644c48f51020e0be41dc8953268a23d21abc3a1031a061c1e6835709a6208441188bf0fb2400c90a89d5004a1cf47a89261204219743708107014625ec17c91f507722714057894886af0ce41a1835709ca24a23ddc34313391e8648d83a306b21eec48f83cd0f4224443d8d3fd24291e863d8859709de1e8498f87c1a2be1ef620f80028f431ec43dd891f12360e8c1e6835907da208446588250fa222fc4808fcd0ace107c3d08909020e14e23ddc7b10f6b1e2c98847b1923617942ef85eb031a245c2c685591e4a247c3a687b11222551443583e7200620b447e938f11f60a7446547b19236245c2ac8f25123e1ec434189008f63246c48b87b111fa1564792891f0e9a224441190030c220ee447d923b25d624323d8c5591e4a247c2c6882d117a1eac3418891120109a61dc826886770cec3d1c3a326de1d623d0c91b07464d74411900720064faa3b5c78b26391d7682695448e7b403c1f647318ab2199a397c5530e0e1d0229ece291e1e04dc77540c18a7a0302341c3df0312063409992c68c9f156431cc58d0b6918c64e8897b13aa1634374941c8b0b1e3c42f457f9ea214a608390068183006c01688de80371394294857f0b0a006c060833905c6041c3088179053a18c231ac0a902b918c649e88fb12a6) (ReplayFast.packedGroup 6 0x270a4a9c9531381207e1e680510b220e8c80f890b06b21324221881f07d9255e47b88f3119a25462c88359127a2542283c5071241254e4798507123917f64ab89530bfa254c4ab80511386141c47b49578b8e4c42283c4c90a0d110e1fd807708852556306866d063a1df24a9c55d02f225461e6894506b2244c20588ec929b01dc6744845907221124a4c65d0dc21dfa4a3c1791215207e40f8828928b154c47845fd82f22482028c4dd0bfa158c028893702f22472028c56300a2250e2cd893f8f1e172a3f6c3cd06b2102a028c5630fda17f4028878b13ce0c0c20f89d691e30f343b14199a13e06648c9485b86de13423b1c3ff0b5a1c0c42d92148bfb158c02885fd0ec6165c2e5829d052e1e2c3d8c96d287a2552227c40d11e21b8418a857d0cba113c85847638ec601441e683a306b21ec23b1c051079a1d8c0bc83591226102c0128595203a271c32e80a327b91d8e02883cd074624fc2b3859506b20fb441088bf1f9a48b437e912902f21d8a49fc051127e05e42bc493f86b224f61e683a3054a139439e45fd80a20e8c2fe88f7079a158c0bc88cd0b2a165c181835911da0a9439e84ef203101460bd88e109ba01442fec5630b2e17f2028c17b00a11d8e099890280a326dc49e89b3083e26ac2d68179120e1d1c1ff83fd02aa01420ccc75f0ec61a1c2908199058924f63c780c88a0f0fec1fe93ff0b26141a49bc59b126d24e61ac84d2926f1e3c127453587fe1c3429a4935912e267a495c65d27bd15e620f891280a316542bc88170fc2014489b89a6869f01d41a78152924f0ec486e492583421924114425384a60b8248dc3df013a05dc48d8925124e24aca8749338ff205d2496c1ad14b524ae05c8922924b24949974929835a29e2492c3df02de02744928893056204641dd804105f21be437889271f7654ec0fb4927813a249444980b9123605dca874925924a0c6c0b7891b013a05dc1ef80b3012e0a04a8749259236027415883bb23163e4405988929237027408c82b107760d7ca4682f100024d6c04b891b1126454a491d15310f9247e9a386f72771246e158835f291a489400f491784660e1c15b826325aa409a488c5a103fe148a486d549191d24261ad90d0920b0ac45a7490191a6413c19648fd8cfe1e1491e48338b2220ca47dc5690ace1c0c29548f9873a04349fa815c91eb21e426192f10d522d52478c59d10e23bd408388bb1cc64282475c065212d23962c691eb1f5d237e1ea8f7b24be07241c986fd29f60a0a46cc3cd07463c942c683ed0e6a1cec855936a91ab1a0482148d38b1620ca468c67f013648f2231c463182d017e306865303ed0046008805e831300440c442c580220b1202ec01100b907f600881fc863b004418e402180220082465c01129a11056008841491830044a26457f802215fa377c0110ddd22be008953c914b004490f489f802254fa44dc0112189224e0088e5e8bd700442f5473f80221cfa446c0112889221e008920a90ff004499e487d80224e4a43cc01126591fe600887f890cb00449bc45f5802217d237ac011245d1a6e008869a8bdb004494042ff80221bd2109c011251d07fe008906483f3004485641f7802217b200fc011003d07a632e93d2831707e46fd40c183da37b2008c865002100b60f581f71bb90046016801105320a6c46f402d805a0bfc0604187822a4c42016c02d05fe07fa016c187005a0ecc0c582630cba084c49981e901463cbc0bb88f890cb00b417fc241002107fe17f88d083d3062c0c391890059079e78f81e91ece079c71541e983fe07a46fb402b812200aa431d2671bd23f1c21c8e1e90af40eca168f2303ea3d1a426d34b24c12126350926c908301eca2c454789de15742a3483787c6097a401d2f924f22e9a3ffcc9325f22bf220dc41b0af91fbe38192150aa63fca3f4c227007608823f3c2b724ad19be035866e8fcb176c20e47cfa5d622b2225c0490896425c975919a8f7717dc89947a189e242223c4c58d0dd22294416477f878624b22fec78b0b95096612c82530645003e007800b0269065e24385fd032e4e34ac4472196562a445ad8b57009f013c94147199da604dc70046df87ba0e4c15c84828c2316b4a4145df87ba177a046c6110119020e2ce808283e700040f940538b4a014a044c59f01111ad62c991128d0716ac85b4321871a0c8233ac33d216919be00091dc83cb165c97f40c98b2e03220c6c18d03c918c61ea90a48c4f165c893404d807e013230fc38f22d5184e33a937083030cfca4e4009830200222fad30926490c4e1ee83128bd70f7c82245e987763c4a2efd3a720e506ee9c381ba8aff4cf438c4517873a4a2a268c3491fb910b61a493cc87b700049f642b5856a51ca170c00105c10a8e1e0951883130c743bf405f876e0f6c02f40b185721b7a02fc78900be414203ec7852801009e20f8620803b1634509858d0b1e2a3c0bb8b410b1a19bc2c78a8f052e0a7458f8b0d04664d8200bcd0d0b69004605880170021006e2ac81be802f05dc2fa40118a2e02c40c58187002239f41328fff07820efc0518027003626c400b89048037009c051801b052e0f2c3d088f10b2a0d34942401b8f42259c00bc595295e4982008c5170162006c00e83c7030e19740c48011002e19fc340807d12ce258446a83a30b221d6c14f88bd124a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x273c2b6899e8a4b1e0c2c685d507ce05dc47094191a1214922eac7830baa16341fd884b105a22dc41c8177110b0b6420f89a2909705dc1f38d0912e91c3e1f3871b287117563c185d106b21d342c685d51046209441490030f4e20f4a9885b90cba1314265870f0bae1a8408a86fd0d8a18f43a1470fa5d625e22ebc6a126e517561d1935d07da0f1ca0c871b1a1225c22e8c58d0bae17542e886e9041a0d3441687a30e1e22dc45d884b0f4e20f444287450b720a7c26686408f0701444f1874d0332014417d88ef07ce01444d781ad1306083437e87830d4624f20ccd2eb0331216691888cd10b223da466c4f70256043c857485980a2278c1fd8859104e20ec16c841f1385216614b889112da267c3fc931e8af301f44898051123215e42c5858d121e46fc48e4579919a014448c88590b5601f41fd85b510de20ec16c85791215216649082fb103f01440be47638b160fec1fe881f0769149668988da833301442c68591139101f646b807d023e04943b1890310b2241c0cc891d0b1a16a41ff85b50eba21a447f88530a4a411a0ccc59f03320044490419991ea066242cc76300a2252a3b1c8d700fa05dc092811f10b223c44c8891b12ea1d8c4d9875d8b1a1d744164763934e1d2c1638763128e26da3b1c76307a64fe44ae48f1823e049442c89410b121634092811f00a224ec47889cd0e4e1e54978805388ea428c26d8053128923c647892770f0a273a4a3d2f1128b2544844493b927623c40658cf9139d24ee49d83ff130e273447889e70efa1bf4aa6885d0f5655541e5914112d125062d483789277246c42f899a86f316d443a87ab07fe0ff449d91b506f20dc49ac493b86f60dcc9ac48dd87f60ffc1fe8d691ace46d242cc5a90b162114051809d11ba15444b883df11b6162c2a880a3013a168405688591275237605185a1132223841ef80ad128221667a483bf02da044443e48458b1614b447088dd1236236c2a8c39d06960ffc1fe801706f20dec8da452d87f60ff42c584cb0aa101f646b894507fe16a4296904b10da16d42c6807d108a0ffc2d4852d209621b42da858d10b20f0c2d483ff0a5a412c43685b50b16214c45088c502ee269c4db8feb1322246c4ba93ab0dc21dae381876a90b321143eac785019501f646b83ff0b5214b4825886d0b7213142da858d0b16251442e87d510b220ec1fd89470e9a01f44e688f305b227043508475211245cc029895189e621e203ec35902a203d447383c300f9251e46b85a907fe14b4825886d0b6a16e442e87d506b2054407a931311ed25162d483ff0a5a412c4368945120e21743ea91ff06b2054407a88cc928b0ffc2d4852d209621b447a85b49263167c00848f58b16163448785e71239235e028891911ae278c0288177088626bc4778983262223d4410882310a6400c49885670f0a20b44ef493f820e045c088814f023e21f2498c3e707fe14ac37e941891eb014414f8931053a253c47a878513bd23d60288891132e23d449ec29712c923d6351950a91af014447885068a6b16b41e8870d024a14d419e82ab209121160bb89b2903f028c2a8cd190919149637e954c8a0f05dc4d744e59306110e02881ad11dd0b5e0dc830e833314941bc876280a306640bd88e10b2e0b5c4db80511346110c26490a3134d110e0cc805102f6268c27289ab0aa2238403b82d7136e1d341fd8443134e136423a90890a0e13cc27d88f520ea00dc704476b86a61d0216bc2d7033205ec0bc890685af05540cc805107fe207c42285ad0e0605ec4d1876b134e153c2ca852b136621543ec81990f1e5004901885f11c20e6c4a082d712e92116272819902f626aa40fc1550b2605ec3b5c4e5033201444d189ab0a9e14963a483ff07fa16b438185248c430fec1fe80ab0b261232272c55d09c917f621480848a0f066402889a312be2382272c4e50332141c4d385fd033201442ad89a28bfb066402889a30bfa132447045fd833223840cc8051134601dc2fe4443833201444d183fb07fa05e448385930156110c422848c8a0f014431044e58f2613840f2418587f60ff40c2423da0061f647a884e51de906660288507033226e42cc823d0a9215744dd88f12146270a11ec19900a2141c4dc876b13860d644a289bb263a1e3c4e0893d128d06660cc823d02f211d42e385c50b7a014400185870f4213ec83a91930d02084c59a862d22f6218a11ec1990b8e1524283855d138e23c498889ce833306642cb93008333141c0cc8179121e0d643c5878f139e27341e6881f127a271a0ccc19900a2000c0bc86ad119a235c1e5855b06b200cc97588f311da1e1c47888f683331704028800325d624fc4a8815b08ea17240cc90890ab6106428984f310f21fdc9988f3921fe2cd411e493f80a205e4489855b11e224fc490495180a2000c1ac86ad25d6254401989d70ed625144f3495180a20f2c1e6893f12d917f62fe85c907f625424afc0770ab617f61fd85fc8d5b11d42cc932f01c24cc43568b550a82256e0018586927b165449e45fd9c2a43fc7cc45078a0e1e2c27081e50bf9255e20e86268bfb141c2fe8051127f1e2c350877d09c24c6431b92008a0f138428385970bfa24fa4a9c5930b85254671490ff1f51207e2a787628a0f0144283817912a601442ad89c312a2242a283c05102f2255c4a9881f0a0e) (ReplayFast.packedGroup 6 0x16346849419147e1bf4374834d0ab23c620f4c58d037e07a490e42c394ea069c2048a58834f05dc0c2c1a7030a1e141618a76820304043f5832100ce04d2161c1a7030a27e43c88a5906e6167c12185b7098a0e841618a23078219fc1648a6b2b1e131c51f8a63069a52843b6868b0dda1bcc2bf86430d910dce43a87ab12710b2633f874b0fee11d426d85132b210b0e1388a6b015e4072138d3f923ad069e0d382c3144629d40c289f90f1a29641f383af287a34245198a3f079653ca0d3ca77030a16bc1388a6b0f2a29d412189f9094221a443588bf0fb2400c7d794a5257a29340d38a3e84e329dc4fc8a75030a16bc29688bf04e21e52161ca75058627e42f98a6b030a1e3452c914123ad0b0e53b8a7513f217cc535852d27f222fc519857904e30fec7d7837283631b5c34d8286830b18842f589f90abe090c0c28a59036216dc138886b10ea28cc3ec90030f5640c47a88ef509a60ee41648a3e8363061452c89f9036229ac24f882311b109c61e689f9075e1d1c0aa82430e2616dc149827110d221ac50788150fb2400c7c9819d1ea23bd41618a3e830b157c0c2943d146506162d789f9030a197412183d308861314365868b0ab24872221c3d30b5e157c4fc81b1030a19741d99437048616dc853886b0d161f647c986cb2506137c51f85652aa106c60d88a59079a157c4fc852d117e1ddc34591008363090c0d88a3f17c21564221455f9446157c310ca7513f2217c99a8a3e8abf157c2f5d31114ed17561d882b106ba57422afc9f90be629ac29693f9117e28cc2af8579851e29622afc5f314d60fec7e6837390d629343ec90031ea23bd43708372836327e412192830fb221ac2db85b5098a152422781b08aab208443488b107da18e439d95528aa322ec41e84a08a6b49748eb44b18b4e1a1c3fb8475017e4ccc28c84b08a5b1f5c4588525a4c252ec95e44d787463f347fc935c88ef19f49a344438cce29321ffc5950fae22c46cf92bc87fb05e44fc43fb8b2a16ac2da85b70a921554262844f14c5069e32e934714ea164c158835d07622f84a21879314ee48245398559034d0e060bd8a7286e7041c0868897147d06161d78a7305f6006c53b407d86b2005a028c07d00a2056c40f405188ee014403e858f07fe0ff41b985250e8e05548da844305f60fec47b8185139e4bac001855f06f7135c227418580fa01442c784cb03090dce498847708861d2c028807d06e64bac47b89cf099616e468a862086e7110c03e80510b1e05541ff83fd07f6276c2da91b5266a21a4435837b06e60e044c5880b0fb2058437b84d1020e24d2292c44305f6279a272c3850f024a240c4448b89de167c3a5876520aa1bcc1c28189250e1e0223bc55900a1110e02885ab00fa163c1ff83fd0e9205542ac91b487f701442d485ab13b50dfe1db88ae83330d74031405180a223bc1bf807d00a206b44c1810d074e16544ef874b0b2627242c4819913c611d484589d30a6a154c4cb88fb10aa17ac3ec8635129d0dfe02883fd07fe06644f1874900fa05541fd88170fae01f402881ad06fd0fee028819913c601f42d689d3035a260c8fb810d0fb61f441a985390f610b0623a9362833301440cc89df1262461403e41fd882e10640fe894510fa0b049b9437fa3ee260a1bcc72d0eb1066602881990dd213920ccc07d27c6014403e859523ee139203ec19900a201f42ad89bf0aa6107c4e942d98bda05d205ac0b50176007a168c421042506662ac807d80fa15e4292819905a205dc16c43718b4213bc2ea42d985b216ac792858d11c216d4437883b07f6221216cc58d0b560b644be81770aa226aa16cc76f0b560b644e3858d0b6a21d43d5809d02ee028c422889113550b662c6875307f623b42da886f10760b644dd8051081a05dc3ca88dc85a301f41b889d7033214942bc88ed05a2271c1fd85e70cfa26ac9a383cd12fa55541ce882708ee20ec26282d926aa26ea168c5ab0e920de43b1810702320b444be4379899623b21b8c57902ee14940cc85ab06e226cc01389cd0b160de21b8c5790a5a169c3a5844285a30d4c2c583fb07fe0ff42d8886910d6205c403884306e20dfc245894905a114b62bc8525033214b48df80891096162c4bc839d29ea11dc41088bf26d63ebc37e899511ce04cc26691290abe26e2425c525033216ac1bc452d876a028c3a585ab0a5a4bac4d3452d8a5a23820ccc5250af201f402889d303320d4c2724839884e07e2283c42703ed110e845847d085207fa0ccc0510a0e066408380510886260c477839d079a01444a687b1883e26fa0ccc0510a0e0f341f4876f00a21ec44ef879507460fb44119003033236142af8002833301444778051035a260c0cc882c8f630f3427785a100a21d2c3c184430dc2260caaa88250f4e1d0438289970adb457c98f45258af201f402885250ada277c4e985d113c51e0e1da85a729221dfa044c11901120ed22e8c785247a2554887456d8ada01f42bc852507f617444f38177136623cca1a9311022a266c4c383c9073a5384413883b05b2107c4e045d18af205dc2bc85d10faa26da2eac55f0a3d17462e888f7053a0a5c3d845d18faa15e22b6c07d0af214944ed87d513ad1496292856d02ee26aa2b6c8ed13b601444e983e70ba234244be45258f0614940bb88f7136e17444c588591236)) (q (ReplayFast.packedGroup 6 0x2922a8c7c701ed0dce09a8ad90aa20dca2bcc3e30d020ee41199309238e4e546cd80bd0d362784256455189ce166423a855f172221cc32e81bd23264f7c02185508abf11d427385990d0206f48c993df017a154620b8003128a1e8443f933086e72b6463285f3172250f409a8ad918ca2f642f98b9101563cbc32e91370fc222f477a86e106e60ee409a8295167a4d4c0ce94288a6b03cc72343e187c2110e3c59404818b0c6406290f5201505360bc80a5826a02940a6844318da14b6a1e829d1755110e0a680a518da072e09a829717e5053622884430396053228ac29d1745072e09a829d0395014e02988488397072c28a451784660f8c3a681dd0d461aac1cc90370db60c8c39241cb87c604d42c680e1265e50f4352811f053e40bc7fe8b09036e072c0e48b85001e0d043d185170dc22ddc460915b1e35145609a85150a5a0a5c5b4452d826a51fc14b8beb17ee20cc43a87ab11b1134e1ef84d302e914561f394191a121bf414b8bbf0ab20d643c4414d826a11442c680a5029a4fe4a1e8c651722132c91d8669015a22e445d8847107a145424842b3879e17320a6c0a508a20acc1f394191a12156437e814d18190ace0528bd908a2110c09a83fb18e216345c8947f18ca20cc4359003056620b460642b398e20f4c5c8947f18ca20cc2c684cb214e21bc3e4868b052a09dc59e82b3273a03da159c06d00ee0cbca4a8c5c821f08cc1df83e326124e549e7869b050e12b408789e10566160cab044eda5e64c2c1af942488a304d4052845089a7224c9d284a188fa4642240c0bf05811146637829d052e2eb4a1e8bf4888702940be43fd8796170a1b9d4ab181902960528c9502ee04d45798595035a52a461240a5814a52c405283fd02ee04d42c693f9287a0dcc2ac84430fb221ac2dc85b5099616ac6464443a68a44dc5d1437395ee2bac54f85ab0ab2132c43042798b5611ca052c2fb014907a6206856509f905361a98788814b0ff409a81770b1a02945fb8af70ab205342dc84c5099613346468c830b3a103484f845123250536a558c29075e21ac3ec9003268a49843ad8baf01461974a07829516ad02962d580a5098a132c2668279029a07a41b994ab18390dce340884d0fb221ac32741e98b1a15441b9414d8b1a05340f48beb17c611d4340808283d30ebc2c683d3088631e42ac866728f607a462386fd0c86192c82393e50c61110e2ac868107a60ebc2d5858d0b6a07a443587d91f2649840ce80a322ce12ca0a6c5ab15621564a3d85b50dfa21b43e8814c84f316ac221827908e62e8a13cc5ab04f211ce2ac927484f30ebc2ac82791735110e54f8aeb15c615641d6827988ea24ac0df40a58b5616342db886b0fb2400c0528373226e498494192bd014609e460e40a58b1a16ac2db886b20061f6422180a515623d4477a85590cce041c370889717990296120858d0b5616dc43687d110d6400c3ec8869117e1d1c1e990a70eea1a3437e814d02aa44dc9308f511dea4af405281090bf21b44335888b08e613b440b414d876215643338acd06ba0ac48238be1023e026c036814d02a2041c1ad82f1033a2a2a221c5ab08862ac49398b68888716342d585b710d6400c3ec844324e644dc93092bd29762e8a221c291153d0ff617d813507fa110c0bb8af48887120464c85ab0b1e110c61392712505120626593f91915110e2c785ab0ab2199c93a8c5103322eb21fecc990b5605dc57a83fd266a309a1fec13517ea05dc57a858f07a616ac1ec83b10ab2199ca3d921d0b6a314437e868b10de0d7482387c902de0fe4936809b191601b405584cb04ee03da1fdc29d2a810e065b4829717210dce4168abe86ab0ac4904434d9f0e381c8e78f7e86431bd448b42c5a46e1dd20c2c5a719a904d609a87b5030909c62d187f708ea1a1c2c3851327f5061609a94cd0309069e4a282c4830b29cc09a818514b20c8453a4135834e29d453b81350b5629cc3c7813514ee16ac53981a714ea05e44fc818514b20f342b385c310be28fa0d3ca7704e227e409a818514b2069c51183a3079a159c145834d147e1cf401282a5250a1b8432e810701464d4c8e38a0f052628ca1a6c339030a29640d38a2305160d541a08a3f141e2934161c3b9033a0ac42f84271826a29dc2d5817914e506160bd813514e616ac17d8a76826b04d4539818502f629641388a770b361e1c1518535144509c609a8a7307fa061409a8a732406288c3c7817b14b20e841e6859b12720d64412913b29421e9c535868b09ce19f498e87650d8a15243708cec830b04d453983fd14ea04d4539818514b2069c511827114ee0ebc2ca878b24ba179451986fd0796170c51f8359004a4a1432e80a30192503c5318a0f0ab618fc10c427180a2069c511943d14660f341d7859502aa1d1c474827114d624e41ac901d10461cf401282a529421b9c371865f0902042434788190f722012138c13514e600ce1e683590065069e2f9827114d506161c08135830a069c3ea8a77026a05dc52c83cd287a0b0c519807d0ab20d641ce932910f6199c51f886d0dfa293446887d107be0ac403681510526047c507835f066101f62ac807c826b288c0c281a702ee296414782991466283c9fc80fd8d4a4cbc07093b324ca04d40dd80fd07690b0e2c5927714d5069e1618a7714ea069c52c832187ce) (q (ReplayFast.packedGroup 6 0x19140828107267e21ac43787d9107611144738f5115922aec4728ae8888b155c22242bb89de24f48af84270a120aec2bf495f89de4a7c8714613871a253c49086129293324c1968c2e92432524040892092930fc4871819f006e099435e893a8fcf3c7428c876c8c270e344a487e70c25252698f841f129e2524361883f044d25261c68949071a253c10f8925083a16bc1cb832f12d61fcc41f895e92d70134277853b0a39087e005819f207256dc10f4969956a20b45534967872608dc198871503ed1f9e05e87e692cb21ac4b0c9470fb2239a4a3d0030fb2498490647e7816e251a36ec2b90afd04b609687e6820b0994133819d03420e4c87086dd0209257e35b822692bb068411148ed899613342ac87f70cce30f246dd04311da098a0f5c8db040207aa4aac8451d6514b62968f0092a3505c16e4789833e088215ec3b307b205d409582bd0f11253e1fb838c929b2a1c5a28b4b0da22d224a4c3f102e9251e1f882d8928306749e5901a927b05bc894493b82ea04c486082270442067c042493587a6081c8534933926637140778e46926703a40728db483d707ac6f841ef9be207bc70b492b8b1a162c5f74921883e17f236ec4f50dba24769f781f692331924a8e491387520e9c56e490f85560434a92490b888210d4704490795be31dcad492608af715ec9a84903852628e247fc3b9033a0d7ca0793f311ed23ee1e483cb145923de1dc93568a87044c2a148f580d244a2479c5af09961fdc792890c91e3199c54148ef883202f42594837846620da476c04121c923a66358c13065a2b7a473cc7d15ce0cb460c48e1807a3c7246ec4bd0a6d0e4643c8390871b0e34aad4391872202dc00f45298e9a08cc294488d911a4cca46dcdff03da3d3246bc6c30405234632586cf0ef61b22460c3592a9522ee09c8f86911b169405f84752239038e73f8e1d01c63ac2445c35910cb0d244324885833a3ffa432c35317fd21661f386710cf60c740c486b326e521561a48b2c909b4f6c0a7484baaaa290a3e0c4ef0b421f021b8d27f21f20dc2424c2b1066d211e43d947b145d0e461c8801e908b03b40728e8090670a7c14a8bde85b7000416d4827879a0f4ca11481f826217b487080a08f8f02cc3e348198da60be240bcc1324b231da402c13f1eed13de43c84f722bd1fde26684cb18fd1fb61f189328c274bac160800289434a243094391a1c241b21c6cf49071a04ac250438d9e92168427787ed02ea0e341c8858708fa10a400f81ff02091fb67a485a109de036406f887903fe04141ca915e8f8f02e42f647b980720ed23d8c67f0172067c13247a1873a54323cfc67f204d1e6603095088f2f19fc3bf4789a1c20e62250c879026217b487084a08317062c7914781806653f40e5477786c650da396c1cb0f2200ca17bd0f324220bda141c19d203609943af93ca83e307c4355869b05051b6e5a9829b175518861f78363239514b609b8ed68a2b01d458444739cf20394756438182ee072e0e580330b361e3c27085cb240604d41c0902f0d4a1b3422988ac839711cc63681350a5a072a267c4750daa2232239c4cf08e604d49fc8380899f00cc16484738c4211cc36d8135099e234c28a44cf879a21a443a88bf0f564dac37e8381053a0a7c2718b092aaa0f742678b768c4318840be47258ab215aa310c0330db611cc09a943d0e4a132c3104725a67e50f41e0874b10d221d445f87ab1f5e53d414b872d179a1d8c5df46db82fa1c942398033026a1f5436d4725806604d40be88fd287a1c92239c1350eee49ec3c08b910f1211cc56c4789806649dc09a878117220a6c59e803301fa04d41c087818eee49ec019878115b24cd4ac78c0c8f0300cc25880330ab219fc3bf83c10eee31c43a58c650b16199c61a878106ae08cc81383dd202e010430a91d10d561e1634d950a8f0304d43bb8c7118ca234c43687d10ab2162c3338c3507be1e0460683531e9224fc269816f243621e23c0c03307821d2c09a87630e591dde0be87d50065069e1e1874b034d1d962c7858b15d519ce342867303ed1d8e1af819d05624d6c879922528b64bd21fdcc710e0a30d21c0c3fb07011cb63968b3d052e2c6a396c29f052a2f62392cc71052e2fda389c4e3175d1b4689b904f106517e618c90e48013002418541fd8e9a422427987a107ce07f22f8c58d0b6e413491d455f8fb24002271c70517090dcead08af6862b0c5405680ab153d0c565d180a915d500ce09a80a500660c541b993f917e90dce14b817b18dd0c56019813506e631bc64580a5052e2fd492e817919321fb457a414d89c6158c18a4033814a17e42f8855f029a04d48a0829d175e05e40198a9e8bf305342f880a50abe04d436885f88db70a745d746d181c20a7414f94bd161117e692e81350da205e42fc829d17462e141a0840a8da30f341e48c528d571d3c84d46318e9e1e822f8d43d0abf053409a86310be2157c052405190ca1df2004c0510011198602886608d0f01443cf467d80a245a22ecc0510bb119ae02888188c9f01443cb463980a21e622f8c0a50be20532318c297053a2da22fcc29d153d17c62f881350f6a17e4310c29717d517e69ff87d910460a5c49c8bf68be317c414b81348be305e4558414d86e605322f5c4fb2111179609d8fda8b07000c8af437382f602920a6c14d06e6) (ReplayFast.packedGroup 6 0x6d40228041076904562d7812b022a1e54044817c840f00dc3dc412b8256081c25f8738840f04ac2d787270f2a0f9ca0c85af02fa168429f412b825616bc978817502fa1e541c782070d6e1af43bf93031071081e00e883f0852081a095c16f026216bc095811501361e54042957d006e0ed40be412b844204ac2d78541096a562c0be412b8b5e08843ca813102561c9c00e883f040e1adc35e84c308fa11ec11f817d07861dfc7fa913084431a84a4d420786ca074ca8741d784fa058a0e9c22123d2089a0e0c23303a500a62ac95ba803b50f420f801d071a0ecc01483d907f20704a2e8be1096e075c19c81770486156400192eb2b76081c260842709761b2c366867b0c9909fe53e8f9313fd081e2ac85b910da1f440ba811f040e181c49a93150e0a28b2103ca692bae28520e0c41f071a00a4a2e801d02ee090c1d994fd040e534c98f88450ab216ac2da886b200607ac1e9921d0d1612ec0e04207871a00a4a2e801d02ee090ca7e88450ab2000c2d586070b6a4bac90e886b2b76400c0f58207107e12ec13a8f5c840f20fc103402980520e3404d841f011606741b186bf0bf9087e801827e83d728dc92c8a2a80530e341ec817700520fdc0f58133003a53f43c688450486156423083330dfa51ec3cd8a370dd228aa0f5c41f263e04cc28486dc8053107c1c683d90052075c1b3801d29fa1e340bb88450b56090c2ac8003011616d4435900303d64bacadd41eb843e235c0f5421f83662812014c94f0ab200741c694fd0f1a05dc42286070486487483186fd083e0e3400e817704861e3400192eb2b7600a441f800307b2246436180df01b21e2415d821f003d1b0e29d817480530f64120893d1276248486086c31c2a00a47ab484594fa2914a5589fe8c0f0f4430341d7a4a6075a41dc2df1fad1e6ea3d81c3146d1afe01c90f32711157e5168731147109fe909855e83af4c7c0eb827e8c0f0f4c51645dd8ea247c225bc3b30eed0c5e3f98522857b08140f68f68803b50f4013801c843738a40778e8a83831b34365860523b5007600e821b057a070426f84570d9907062ee81c1071a007410d816f057a0c5c1ec83b309be1b3436586430dea4e5412b9504862f0ecc1ec83f929da137c36686cb25321814321831710761bd215ec38d29fa00741c681770bba022c0e0816f04361e6caba84b717c223b415e44b7871a05dc00e85dd011612da2eec1c1003a0e341d983d907f2086c2ee821d09761b322eec01d043652541c6801d02ee0ecc3bb84b7838205bc10d879b0c0e0af625d888c846f55d45488b5d108a49820e0c38d07b205d498f81c107660074a76811f07f20ce40bb821b0f3612dc26284df10be4cfc43687d10ab20544acb8075129907061c6801d02ee0ecc1ec8175023e0fe425b84c5046e01b419c8559038216e211bc01d071a05dc25b84df00060ecc3bb83d902ea04c4095931f07f224cc0268237057a43842ee8621083a14ec29042379266028c26283d902ea047c1d983f9033e236c35f864504c608dc1bf9575067223942dc886b10da25843e8959691cb55d499f855712c9236e0cf90c104450c5e38a871d062d2236a8091230dad12de25b83ee908b2cc405588f1152120ee15c83368437130410d46d79dd23c2c09b8e1e8d73366c1d9937b07f1086e25c801d04361ae425bc4b70a691ae600e83ee896f004c01b841f01090c861ea86aa8437086c422801d10760fba10dc01d071a0c8435c86b107de087410d919887df1b5ca814321911a1a7400e8321000209740d086cf0afe12dc27a915c864322341c683b3003a534c34e947906421bd412b83ee8daf03d40768dc487df1d3c0b5816707de0e6436b94908643366c19086ce911b007429a884589be12dc00195288a6b211429a89549077107c0454321896e54a20e9c1d306420e6240fc2330766236a190c2b903aa0c823f5c1d30fd50076a1e801c8e731d2c39c4317862e247239cc59f211517ee3a68586888b05d409582d908fa207a197cea301ca399200ec41f003904165ae92091521007600e84bb071a1e44222838d020a022c2fd85af065e000c0bb92eb0c0f133426587f715c2423460a4445871a041400e808b0bf60fdc0bb816f12d6000c2ac85b910de20ec303863d25d611144a646078ab2000c78392eb129a01dc2498e171bfe144439c8e1a8bf71e341c643f18bba40d213fd31f285e0b620d9d25911022a3a00ec105011604141c685af07ee0fc43c68791065e007426284db0366118446b41b382ee05d498f8559129a047c2dc886d0fa22394453401d8b5e0cbc1c687910f1a04141cb80a311ce132c266801d04fe1adc31681b324da1184326890d182a181c37485fa84ff0fdc2308202803b000c13f801d162e2d245a5888d24da0f4c4a385ab0d1646aa4b5c46103d5239e1c683f102ea156429d8e328c27184c75148e586920d4c591461381d237fa082c613020a0e341f8894f02de239420f850980b602140cf803704ca19ec28448e58c26041402d894f083e1e26042819f006e099435e883f0f111b76492816f0a11160e2778582820b107c00192eb0c2605bc1c6894f124a0fc408285098a121c5438e857e8a130cc421386dc820b184c1c68177129e16bc10f90e50f2255d43c688ed000605bc49283f10766037c197887d05764bf4113863d0d7a)))) (q (q (ReplayFast.packedGroup 6 0x46924aac6bf148d1b0e00e89550d8605dc63b8a5f015a1e22361c01d0d8525563618177172d1b0e2c585ab0b6e21ac80181770d7e12da2fec5fd003a253c00c858b0d860edc3c88367a86e167c2ee8367205d17f64a785fc8c0f27ac8fb8a188bfb007430385ab06224cfc43587d9200617f439c923b15f9181e2c585b710d61f642fe85f125de2b4435f8afc8bfb181c7af85fc8c0f25542ac860692ab162c480c6bf14351e6e3ec858b0f3623cc552479b92021e6c51394ab13d5253ea0b801891bf0d8446f479b92022862361c6c30ab21e6a4a6c5ab079a01f24a3cb970d7e2dfa34fc69f21d524f67f28a5c86ff0f7486e43678f2242641bf81d5039a0d9a49dc9f1015a2a5a49ac001038122364468ade923b1a944ee48f3a3ee4bbc5be488f82ee2bc239cd26125de2ed2263c59f0e72177448e401b90fe223a00cc01b098e006447982fb17e123ce2d5801b003a131c5b38a310032156493a8177155d00462c785892aea004457844c78036131c4798019003600742638935052216343c18ba6926b1624aba83b70f224154336842706fd23ce2c795710f0627da263c01902ee006400d84c68f8347dc5ba44c7803a0bec26387f70f820a445d447c185f6131c3fb82910b56007454e85590cce4cd43e047f794de29c44fb85ab266a426451e44c7803a0bec2ea87f717522bc42ac926b0fb221ac26385b88fef16ac3fb82790ab2199ca3d85b515961bf443581332006411c440d25915791fde54e85590cce52ac3e0d47b17062dd437e8133208d17562ac8a7113ee16acadc94ab0b6a175451e473386c6089a283c7910f1a324a00dc7330032006c17d84c7883e1fda00dc7c10e66132c26385070036107c53347c18e66132c263801d083e287a3c4c58b0f811cce440801d0a0e00643c482fb0ab21ccc47947898ab2141c00e88810ede1e242d58019126a49cc4308177156924d60bb86d195261b445b647898f1228da499c5b910d61f6449949279436218452848818ab2006417d850702ee16e443587d9003a220449382911ebd249e2dc886b0b1651ec37e89270522181a493c133208e0a44480c927154624045bd4927a0061f6489b92591529181e2c586070da2199c5c446078c0e2a5a440c5b910d61f6400e858b0bfa16aca3d86fd0c0e249c0999047110224ce977886113f922064f588811431249e50d8a510be627c2489ca7d247628a2479cbfd24762dba46bc5b910d62adc46b888107622f1246bd00317fa2adc91d925916de087c5e2412d826604b443e450780321e441db859f0ed21bb482a86770cda141a3c1c74b2a5211f42cf85dd084e10a40fc8782911f190c36642bb857627b22fec9ff145215644474311862227fc0578a2888f73ee413b8eac8033235c48985fd003211ec20f87f70ab223cc7928a6e92430e7c1d18ba6923f2bbc2048af08fcf011c3f347f78fee57223b1c3bf0ec523e61a588f892330ef448f425980020962489c47f1231243e33d93e085db0e9c48742db85da0b6a3cfc3d5124d112e000844a895b0f442564781873a244a39ec3c10f3d1cbe3a980328bdf00743c0444d889a43fa2b5c23311690d0e1e78342899b0e8439e44ad824a17ba1c6c3490e5d08fe1f184ac822b0f04a1d401988f6235c48c841f0e9613142ac8359099a169c1e1838d011254a42ee847d047e20e408a8365221e22bc7c386ed0de6144434e8887076a05cc00c91ca899b53342ac8921099a57242b589f692432b843928c7e923b027c11f491988f6132c46b89190bfa162c00e890d200a568c2d5807c9233162c23d84cb098e235ca66841f003a29a450f8559121a16ac1ac839f002d24361e583cd1471239e2c688e691e30e8c1d08aee91cf0e8c03e48e587960f345f846698b1e0e8400b401b875a19a400d48d791ae2f5c00e8a5705222e3a46bc47b098e132c20f8a54911b4bbc5cb478383fe1e0a36ec8af03f21acc3bf44b7987248ec5bf447b88f61b7400e888d11b60e8c25b878921d20f3434c4789942e28c43c48a38896f50d4446801d0dba12dc47d88d691b728dc14e8b6c911b1b741e5888d07461a62446c6dd003a11ec14b8845851e289a3e0c5f1247619a42b98ef08f732e5c56f85f318d51b7623d954f0b5e17f436e931f0f8205f236ec4b7148e1afc52f45fda86a17f223dc6dd0f7211ec2d7801d111a0f3446b8845096d235e50b839f0d3122368748a388dbb11ec2d786dd108a007425b888d0b1656b2446c5ab0b6e21a414788bf1f5e286a36ec01d0f7211ec14786dc88f71ee423d8bd717be162c2d585b710d61f641c68b6325de2aac51784b7107320e498f447b8f7216bc23d8845a63e05f441cc5a70e9613bc8af447b896e291c52b8a5f079e11ea3fac0af14391e6e2c785b910d221ac45f87d90f3631ac3338c328f374bbc3cd8faf172d1ee6aad80cb286a04523cdd317158d1e262d585f08e4f0ee410f46998ab20d6434c46dd852e28a2361cadf158e1afe2ac86078b561fd225bc115003a12dc30386bf0b160a445e385590cce4c4413e46bf896e04546198559262231ac92685b88c0f2dfc5c785590b16199c9888b96896f007425b85fd822a4c42284cb63015a2f5a25bcf61053a0a5c5b78b6716c211ee382858b26290aee9778a1684fb50545ef4221853a2df2095c8a50769045620f8114808b) (q (ReplayFast.packedGroup 6 0x2bf454887910eed09fe26a90990e7108de26585af046e2bdc5628aa50eba0a6c57e8721076e1e44a698ad30e461c1c74842378b1613544794105a9fa162c10f85ef0a9a132c2d485b310da1f4443587d910d2202c008827f020a1c8c1758ad3024a1c1c2168349020e0c541fa8236862b0ecc3bb83631efa1b0447b42eba5f244dc1b6836f09a23162082c21f0bde162c2a684cb0b5216cc43587d904fe400c1d9835d03320ac446b8295020a23fc0ce920f0cba0bc437081070eaa057c57e427f84fe2bf43ae8ac484ff44dc4a4421f8b1600444ff8135060e21ac3ec92ef145227fc183886b0fb247dc5228869101653f41d989ff14fa09fc818821f033a28e419c835d142a1f04529410182ee040215dc4871b5906ce386922a820306cc1db8101062a15342d5858b0b6a21a443588bf0fb23fac17584cb0f22119c4f8855505764cbc9f3831b205d119e3ec858b25de426430342eb862a162c2d5854d0b6a21a445f8feb0202031c008846709c6127c49d87910e460baa24fc467018e15341db879129a6127c056829b1d023a2c8e78db500ee137c543449f8b160edc3c894d314fe16ac2a685b510da1e9c381835b092753143a044678b1616ac2a685b510d60044249858b0b5615342da8869117e3fac4f889eb10da1e9c43587d9076e16bc3c894d313d2155415d93e717c20ce44f781af03223d0c38180070aca119c45482051bd9124e3ec854d0b5633bc9779099143106ce08083150a9a16ac2c585b510d6400c0d984cb092627ac91d89fc89271f6424f92ef144d06ce18a858b0b5615342da8869117e3fac080849309c61d1418a81010a2a16ac2a6858b0b6a21a445f8feb09260f640d983b106ba15ac551829b10a22a3c34590b911bd15ae158881b0b1616ac2da8869117e1c0c42881c30d161b84913946702261fe47fe801e836716ac2a6858b0b6a21a445f8feb092621ac80188530f36218414d8ac30366237c08f86108a2b16ac2a6858b0b6a21a445f8feb0926518c2d586d110c22ad2271c58b0b5615343fb85b48927162c2da886b0fb2249c499860713d6174c5134101a9fa040418a854d099616ac2c585b510d221ac45f943d0a2a127c4174101a9fa0c540088101287a16ac2a6858b0b6221a445f849310d222fc2c587f70d85124e7f59463145904061d9801109c608cc19081010cf61bd434d81d520b504060cc823307660f648218d9b103e098c00994ff073243bc2b58313008246040809437023a1aec24947f790d61f6443488bf0fed138e2d583150a9a162c2d8886b200621a445f886f09c62f84a31896889c716ac2a685b110d621a445f84e310da1f4480183b307ee1c0ca318969156a0ac40e188818dc2489c907810720222a02437c5ab0a9a162c2d8886b10d222fc27187d90fef1fdc97c44e3a0060ecc271835d0a2a087c417d46313d91456a318a3689c7518c0f54315802204d42f780c7062a04d4469886b0fb217bc265872d0a2a16ac3918e9106e649cc2714515826a132c3968e810bde00cc1db94d30a2a50846da45158a2a01d49778a8a8fef0db490a47c1824a1c1c16b474595a217c454b46c38cce2aa4a318acc8aab154c237c70328f50de61d183cd0b563c9446c8555104622fc801837926d50fae1e683c9189900a6525829d1705004600887830d8500462378029003a004420f892107d629c4380c29d17510fae2ac83cd1e4a1a64aa48a6e80330e7c1ce8b748023004401486c30032505c61983eb0faa31ac7d783d10e0a2314044880f18164f6c2e643eb802200a400c94172a9e16dc1f58c6a8dff496448d8c0a8d870044aad46bfa3ee302a330c39f07422a722eac3c911cd16de3988c3287eb01d41a28150802305dc008436781c214d2008c011098a00641b3932f0d4a419c81786cd07123a6c9f3436780220064a5880290f2255d42ea9417083e23b21aac9f723ee28f2008c019296205dc1aa801d00522ea4538855900222bc47a785b886ab00641aa83f5076e0d9a1fac5ab00320d540bb801d296200a4aba85d50b6e2f841fa45b7a67e21ac80187d92aea141c939888115dd141e3e08a9c86ab007400c94b100520d545d48a710a0e15642c685b910d61f64935888e86ab05dc3c895750b56007400c94b1005217541aa83f587ea49cc35f8aca87eb1afc5c143558b5655d42db8869117e21ac09983f507ee237c1aa927305362a221aad003174e2a7492c835516e917562ea87f68bfb038448e45458b3e4a342454029805211be00c83eb83ba15149974029805211bc2fe829d08de253c00e83eb17160d042fe80190ab216e443687d1265e107c08f959717410fae4a7858b08de17f414e88d310da1f44434880b079a007400c894d06de0fac997841f205e047c2ac81b72b2e0c245c045fd88de00742c5894f0bfa28a4529839f07921a622fec901073e2532237c46f0053132c2c58019282e107c014446f8bfa253c00e80190b1605dc4a3846f1876297c2ac83490b7221b43e8884d18760d242ac85b910da1f4443787c9015a0f8c4179597083e318a237c58b003a253c2fe80190d8605dc4a385ab0b6e21ac43688430f4e255414d858b02ee255405685a70e96007427780890b0e222c1b2846f092219743bf86e10de61bb4022869b0ab21afc3a28741165a263431e87010dfe4ecc1148661040e) (ReplayFast.packedGroup 6 0x4e6425b40cb85222e52006c0dd01fa162c03785ef0a9a132c2d485b3002e0f9c008821f031a169c065800d0d521a9c3bd817f0e7e1bbc834867282ff21b43e8886b1086222c2d381f9127e1dfc1da865d0ce6028c27882af091d00369de85af099617bc2a6858b0b5216cc43687a70fa221ac42183e70e9a4dcc12f800d277a0f041f38407268e4f54491833906d20f6c08f815102fe01b4276425f8dfa17bc2a6888b0e821b843bf865d078224fc1da80a30166469c247825f2a6a1004a5c80df1221087e07e821e825703640be400d801a002c05c812a843f0364aad40dd81fa01bc00b80110b1617bc2a684cb0b5216cc43687a70fa221ac801886910160f9caad83bf0a2e061ca0c86fd01b250941b2888b01ba17bc2a688a90c7a087c92c82811871087e5ff8125043e0544592806d044d0a0609282b284fb01d4a2f406f80de005c00880fd026a153414087d50b1604d42d4827c8503162c2d4854d0b6a21ac3ec8280855f1004291427f8562046404e90f706be246213ec5b510d6400c49e406f802e061c037418d81fa556a0bfc3e70c524dcc83d88312722063417c406f80de005c2c5801101fa04d42d4854d0b6a21a44058a47147605fc1e793bd145d05fe15584d080df01bc48d817f2ab508ee80187d9125d05fe03783b9002e0d74a21410586a628ea07ec2fb002d01be06c806e81bb0c545dc406f802e162c00881350b5215342da886b0fb20bec4f991f71475005e008806f07d203f406e84cb039647fc434887510161eac00b810506b20a745c583c910b6528a0b8c23906fd041603780fd01ba005c082829f053a52dc5874105802e01bc06e80fd266d005e03780dd002203f4082943d07d2072c26591ff10d2202c2c5801706820a5c5e940179ec215342d48017052e0dbc2688bd2820b036408240dd81fa01bc00880dd0b1605c41f481cb14a616a42a683410b6a005c434836f0203202c26840dd820a03f4037858b0022037408083bb047604d42d4854d0b6a21ac8018a2912261d2c9ad823902fe0a6450a423b81ba28a41478a388203004403780fd020a03742c581350b5215342da88750f56040451c8a29053252dc50a41a183920f0c45a82850d3e08ec36e410187960a3caaa8b7c81bb246c09a858b0b5215342da886b20060684522839d020229f433f80dc820304043ad41a1826a162c2d4854d0b6a21d43d58a45121a55520b8c3c914a504861dc82331e2e50fa087c2af0cd503f603783e90b16004407e84cb03961c0c46341018cba037207ec06f0b16004409a80a78a9a1c0c43d406f820201bc0878b9714be132c2c580110396153493d85b305362d0c43587d9111a029c07e827c821f029c0088101039601bc52f958f0cfe162c2a6927b099616cc43687a710d61f64474877f0dc20e3406c8c3a814f162c00881010396153493d806f14be132c2d9886b0fb2241c0e58a5f014e49ec2a684cb18ee21845cb83bf0b1616cc43687a710d2202c2d787950232027448d810f18761c8c5ef81250e0e0d241e784d1071a3c547cb82a90dc205c412982f8814f49ec2a684cb0b1616cc4359003102d01be0d08011020249ec0e5858b020a0fd426588d310d222fc7f5806f014e04841f1891b0e06251c3b8829b0d162cb49d980e1265e3ff40dd812a82ff0ac41af948d11263dea090c101020a01bc00881cb0a9a162c13f40a780de04141fa80110202072c0d088d310d222fc7f5886b2006246c25b4071899614245ee878916c501be008810103960fd44698869117e3fac08281a105d60d340378bff16e20a6ca5b8b2480df0f0c2d388d310da1e9c3e8886b108621a445f84cb0a9a162c381885106a61d0445486e10dd61b9430e877f0ed219dc3608045000e05fc165834f0a72054c0a7864100e201bc090888320a641f433e86392ba642f423880a709190d364698869117e10b4469886d0f4e1f4443588430ffa21a445f84cb0a9a162c381946310a248541a9850916c625641bb836d0e8222a414d86e10dd61b9430e877f0cba094424882cb08e214e432787ba85d7234c43488bf1fd621ac80184cb0a9a49ec2d78795096e0bac1a68467093f2dc44308c1088cf1d74a5b8b4087eb04140d080110202072c93d858b0a9a16d443488bf1fd6291c48d8a3b0b1615342da8869117e3fac52383df10d6400c49e83c30b4e21b43d387d10e0621441a988470d161d04370877f0ed21b04070893f01aa4efc1da4281943a4bbc4f941c181ba1aac33d86f50d36514206ec23307be0efc8138d9b016607041cc828101ba245a06ccf4901b10d36a31834d1771068608280110202072c2a6858b0342043c13fc91b0e06209c83141a1802204040e5827f11a621b43d381050a9a0fd43cb86e103421c0c432874083431b8433f8011077e072c1ef846704660d5c355915103421e12233c8d310da1e9c43488bf0a9a1c0ca31874106a62ee206cc4d302de037c06c887903fe486a1fac10104fe234c43488bf287a00440e583f5085b518c5dc43f58022072c1a6d463062b1d745ee42eb83c20d6c03a836b069909fe082858b002204040e5927b0e0615342da884710d621b408790030f4e28ec416835314ba1d0411bc6e10f2d0416aad8101820205dc082421f824a0fd2082c011043e04140638311099608dc1d8827f15ee2a942d485f10536))) (q (ReplayFast.packedGroup 6 0x3743ea8028801b0034090801101ba0e0405385a903ea068460185d5184106860f5810185560402090c17701bb029c006801101ba048400680a7002216bc05295752a8a21ac3ec83552aea551443687d110d61f642a685a9055e4cd46018c21024a0d2493080ef02a1037644581a10b52153406e8c03157a302c1e4866881bb16a406e82ab03e204061e487a1020220820f8d33515ad06860d08aea81bb4cd456540a781ba246c0f880a681670adc05940a7814e03740068011039607d411b81f5017208ec537829d174d08ee3ae8a3d053a2dd211bc237105220f4aa2892b052e55c211bc237184201bc5f742378b521d7447383cb177907d6605875d18d107c668380288343163c6328c1d06b2170c941810d0ab20f2c3ed8beb0fa22132090c93100510376aad80a785f600a2022c54d0b560f4438681b30ad2418a014c00d005204840538011191a15342b4856702ee31ac0228c4d024a1c1c297885d0f56204c06e4045801a00a4090817718d629c406c8700805304840fa8177001a004405383810a9a01140d081f12b1e4c4c092802883e32c649898125180506862b48567036630ca022c12103ea003400880a70702153448d80450e060d643418b19118a28f43d3829d0e8208dc5ba4045923605dc2a6800d18161c0c1a980d903421d043708045221d068638185690ace228445f885328c6097c297404582ee2e3c48d81f10efe19dc35986bd008a0a440d08bd683eb004400680a70b1a322c2a68121047607d463441b39fd604940d941f596324c4c61081251236312a053c011001a029c64681212a8a21a443a880b0f5608ec63581f5184603746268a71053e0a7414b8b51175250ac5f841f5aaaa239416283ea83e305dc52b40a7824207d40f880a703ea048413f81f1001a00444a6839f2b1e2e8a13fc1f1001a00440538c1d073a25320f8c00d002207c41c0954510d222fc7f5817704fe30ca12fd3db17ad07c6006801107025514434886d117e1e9c7f581f102ee30ca0f8c00d00220e042a681771816295c381835328c62144454874117ae1a2c31e86e101721dfc5c78677008a06860d0829b276a2cea0d0c0b9008a05dc1ef83c30e960dac0f881a103924ecc11c822303fe445c1da41f58242003400881f504be32346499545074621d43d5935d05663132162ca7101721c02159c75d1236308a12fc1f5001a00440538379191507d600681f518d608ee0bb812083eb0484006801107025514434886b117e400c7f5817718d21bfc61941eb8eba312a090c00d002207ac090858f0eca55d457883cd03ea563c330835927fa1a0a0facb19157904860f5800d0022048457580a715e10486008800d03d604841d081f52a8a21ac43a87d90f563fdc8fb935d020e1c946118c4d2b1e1bdc5d4890506be0a645a84121923e23c40fa85a92a8a21ac43a87d920061eacae791f70e4a324c611953126ba313415880a300fa23941268121175107d63928c8c83d7003400881eb0b12159c2c787652aea2b5c578854d076e4264a7e87910ed22af454e86e10e0619d41a983a515961d04a6988a111462a2445f880703220b12087c74907a651ec40e87090e16043a0f5c00d047607ac0fa874b2a8a21a443588bf0fb242646358ad70b6e518c1588bd7287e2e3c9358a5683eb07acaa2886910d622fc3ec900303ea31ac56b8c6928c6498495e8bd7014619748e38b8f268a295a0fad54510d222fc2a683d9076207d45788aef1fd61c0ca3181c315962abc37082b106ba225c179881b28ce044c16d8239003d07d6aa2886d0f4e1f4443590030fb221a440588bf0a9a097c6498f511dea041c3708897189a0494383834902a20c3c3a1806d036e07d431e87331661097e80187d91fd64854a31836d02c2058c08380a304be312c5f78199100629ba12fc1bf1dea197437088971796471c5c19345149507ae12f954510d61f6416582b303d50b2e35f8ad68567551443488bf242a0db4a31870310da1e9c43587d90a9a16a43c883b706aa0acc55e835309250ace8fb816324ea2ef4051873d16e9097eaa2886910d622fc3ec9003055e47dc6118c2128c60ebc12f8c0a855f2bbc3ae8abc84bf47dc0b18c21177a028c95e865d2086141c9a28354847700340088c8d18ca00440068aeb0b56156433393350b6a311c60e886b05620d741d892092132322a0f5caf123ee308a0e0c10d2915063635285de82ff0734817401b876e167c92a87690cee19b4376801b03f102e61ef83bf04660702059c0b90166005e44987ec801b005ca66818d001a0fa400b83e728321bf42c58011039615342d485b510da1e9c3e8886b2006061c88283590e8601f431e83cb02fe4cbc817811f06563b240a8939106ca003c0368ec282ff00441f481cb07ce07ac14e88db0eba05fa0c6c00d002e162c0c693bd07d200440e5854d0b5216d443a87ab10d2202c0c3823b01ba03645e8875d176d08ee2a685a90b6a21d43d5886910160f2c11d807d11ce0dbc14b84d114a108ee1e582930e9a239c14b884b0ec6284a10fc35f244d05fe6848b5e81fb098c167876c81bb0f2442d935c81970ac411d407187724d6a037c3cb2aa90036006801700de004407e81cb0ab2556c3ea83e728321bf426585b910d6400c434880b0b52061c350849f06a649645ca829b1682032c03880e124ca) (q (ReplayFast.packedGroup 6 0x1292246c027070111de279854288e31c0c59b41fb83f63c8222dc0e91d2510262ce93830afa12ac278821286ef08cc44286710be90db62f480c6857b0af475e4143828611c21a3d5b5278d0b061608564860f1c0c06742d99d361b3213cd2612692289a10dc113003d070e11c906c830f0f8c46692310ff2204416c410f9a46376207dc74d2361029610992fa80fb0ec403e409b8fb2400c292408389b6464a03ec363288501161d994d2801b011417d8045001a01f40c38bb8808b00342d78083008a00a42f38bc30b1a05dc5538027177e09e4aa24045805216bc2f38027014a16a407d8a3717fa15340228bd106ba05dc55a858f060e49d404d886b10da2db41b687d90fa21a040b181611b36028c083879f295a503c1bb8565011609f41ad871881f716342d785e7004e02940bb954510d61f6407d8681021e439c1ae83630abe0fdc10d410f8b1a551443687d10a9a0ec44f68ab7008a1c0c55481c305620d7444040fb8b1a551443590030fb215342d4810f1ea23bd408386e1112e157c93a80fa821f1634aa2886b200621a445f83b115262adc9e4804510a21b84554868b05620d74065946708dd03ee5b7873116c1020e006807d145e2ee45ef802901062d8c01485af269d020e2ac85ab24ea2aac041927717b9020e2c6873112362f1a029c5e32911007623a8082801b0074006801185f6556a006c011003a00342d2874d00a50076008807d01f6043c2f7801d0b5e00a422d8c13158a179c1838c2f04f321ac26d8346821f51fc01440fb802201f423b80fb0052043c2f38a3a821f00a42f38c1316e209e455c40fb8b5e00a40878a45143227bc52180fb0811043e01485af091a2df46178ac50ab221cc93a865d0b52043c052448d8ab20f4c2d585af091a16342da8869117e4854204448d958649d45bd447788ee120693b802888ef004403e8177182630441e980290b1a026c0138c0c828714b40a1813d1d8911c66ed8e070272374a1a3c59d0fb2400c7a892611dea4af408380a30dc2197425781e98b0207a216bc707068e0b5c455874288cf0a4455141a5834a55da0f4c59d03d2148a008c18700210fee38183fa880f1c1c529409b8a96119a008c09b00fa00421d6c5e7014d00460088477014d004620383ad0022556a237c87924d9004600880330ab20114237858d123630e21d6c40715be029c2d78795002231dc2c680332a8a21ac801858d08ea51fc26d8b97075a1d6c32e82710d8a020c475926c880f101c008803308b71534381946328f623142b4904b2a99102601380a4880f029c203801d0591101e0bb89ff05222a92202c70718b1086e2a685af24c2028ca5685650116086a1bcc08b1081043e26d847525d609c40de93af28de36ba04dc02902b6026c2c78027021e00cc1bc8405075e1534990886b0fb2400c93094bb0eb510165da82c98d02060e26d847504e2020c93688eb0d91026e164809a821f056c120809b0066101408783ab0b1e16742a6932110d61f6480193490eb6028c9d0410f8b5240cc53e40fb8a9a0f4c3a4822d0756163c0aa9321243a51ec0df886910d621d4346870d0cca20543ec8183021e03ec0b0440582b6090404d8379806615342c7846e84e31a7423a863110fe084c20b93ae819f1c4c3838b8a819704a48a9409d87ce4c7ca0d870f0e3604cc424835f019d01f603e809d06f210145e280cb16be09c447e8aa684e301f404e8a2b01962d7c2f7854b06f21d2c2c783a1264221ac3ec92f92b9e2ef40518270880b0de403e809d14560a745af85ef0a961c0c43d858f0b162a9c2588bbc86f301f404e8bc30b1a28ac0658b5f0bde551443687d10b5e029c1ac894b2666120408385391775032e04e807d053a28aa04ec09d019601f451b8409030e28e2065c09d00fa032a1bbc39307724824879819d163d032e0c383770bde032c20383788197152c1dc932110d221ac43a88bf0f561a0c14f90c717fa2c845e9819d01950dde14e8b6d0b1a0dda1bccab508122ada1bbcb6d06f22dba03ec29708b601f41e580a70b4649dc1ac824313de0e8439292850d32291405184c506ed01f622d829714860f2c2c68379148a1d341d183e9014e01f42d4840488cf1c0c831409b8b460ef4a0094cf2756026c267803721f9116e22d809d814e33fc9189347013a128c0d3445b99fe101c14b83e9108a16341bc81872b4510b63ca93c4880f4d340534011804e0042202d2eb03950fd62ab840487d71ba43a088a11146214c8019206859b0aac1e782cc862f0c5c1ebc3d7121607d21ebc42f087610f470643179c16385217ec047083908ee06a8316829f07dc17e95388243167c11d40dd821a053c06e8120830306043ba43c38aa60d5206ec0dd0f990dfe25984af083211e400f437783fa427a07ec8070f3a08ac07e43558e0641bca3140fd878203f21a6c4ef0a890cae19f939a862b40ac90a42eb86862082167c8eb09850b2e2cb851e841f0ebc10742c5833a406c4a0845b21e50ace0c88e60830b08cc1eb83b30e9606143c8867f0e7a1d9c9f3881f0d7253fc8a883130c410abe15583d1296909fea5a87d684bf0ac417c423b87821db49a39150846f12f444f41f59f363ed421b8e1683e3038436f41eb9eea39c42428f7e83830efc29441a1867a04860e091f681bb15a43d640a7801a061c014400d801a) (ReplayFast.packedGroup 6 0x166c2ae84ef09160d342fd84e501191cee1ac87398e061cd61e695648e67224ca73801e8bbf19942a586990cea187a1fdc3fb0a4631c21b3c179067f0d9c2ef833f0f1e2a8a19fc7351532177c1ac89eb0e662a941e683a307da20844118825117e400c3e8833f153e009c54e8591283a1b8480381070a72107c54d436786ce27aa171c55d05c50d9e39a836727f257121b3c5df09c21cd406383672b891cd60bd85de8e671ed42ef47318aba4c02392c1770b5d1c86a5581ad0a0d043e390810f0292051c6e347219baa3bec0a28ebe8dd70c440548af08d9f139c3674395872a000417846078c0e0a6c375471b852a17d2387c6fb0cb619d42aa42c18dd20b0215bc35906a60adc31a470d835a0b4422e85b0870f0e1ca3546db847a208a006c00d0db5118e006846281b7003406d470b801a536a384c00d27091c0600690588dff003462746fb801a293a377c00d14691bae0068b6a8dcb00345fc46df801a323a36ec00d15f11b460068a5a8d87003453646c1801a2f3a35fc00d159d1aee0068c048d5f003462446ab801a3102354c00d186d1a9e0068c548d3b003462b4699801a2eaa346c00d19011a0e0068af28cfb00346364673801a31ca335c00d18cd19a60068c5e8ccf00344bf4665801a2de2330c00d183d196e0068a408c8300346124635801a303a314c00d1855188e0068c2c8c430034512461f801a2e1a30ec00d1761184e0068ba48c2300345944607801a2c722fac00d161517c60068b328bdf003459f45e9801a2d622efc00d154117560068ada8ba7003457d45b9801a2b922dbc00d122916d60068aec8b67003456045b1801a27ea2d7c00d151916ae0068b4c8b53003450845a5801a2d1a2d1c00d14f1163e0068bec8b1b0034559458b801a2fca2b5c00d17b515a60068c848abf003463a4559801a32422abc00d193515560068a7a8a9b00345fd454b801a2eca2a2c00d190d150e0068c7a8a6f003453244cb801a305a255c00d17c912360068b9c89030eac31a408d8ca60232233c5630a4102d633d80b481bb0d4c06e44558d36187c143432b8e9e1d440fb424d801a2acc5678afb15f20cac560424b8c46092c1268e58880f1f3c84043d7897e14da16fc3d710760b7c7c487351fd90f5e370886705be3f6439d8f8a862f00349c541f5862e0f5c20381f508663e8a203c43f2ba90f0e1e183fd801a4a421fac00d17264eb452d43dd8c2603b407a8dba8787003452d8a25051e28d219dc00d14820cec53c43ada68607da19fc3cd24290cee19d8a4e84df09bc3ac42d1801a24a20d6c00d03590ade006892c84870cfca7241fd8e06101a0dfc00d192d03fe006920311fa31d2014c5a7022a02e407f883680231dac45088a3117e201c91a8774801b003400893f9005102f66cd83dd04660ecc8218399017a02dc15b87f90fd6007a0d3c0d7102102ee1b094be816b08cc1ee86ab0d3608cc1ee86ab206e075449a86f504c5013e1a98538801b0044014800d034e0eb42a5400d802200a426d80bb016a0034027854d03fa069c1d68ab50b3a09c41d481bf24da197412141a78176556a07dc59d04e2090c8b940bb802200a426d85a504e218c405d40b581f6004401481a7001a02d40bb84db075a16740138271006649b4027854d048619743408467075206fa05ac5af02fa004401485a5016a18c401381cb0a9a16e426282710175029621480a4816b004401481a710d222fc05a40bba4da090c10984210006251405d8419213d090e8c9801d0832090a05ac02728c6072a052c5a508ea1ef4a4784270b0e02d427a80a485830d4c1e140fb802200a407d82c1075a151400642c1aab60044014848d002200a493b81a7001a0b042c68b1914b90b062aa81a68487000c4a241a7801a069c3a980110052009c2a141a7802200a400681a702ee179c57e804f004e32620d3c2c10486069c008800d009e0a5c56f4243802200a412184ca85830044265802884870044014859d034e00341218c7700de20a441e83f523fe3224262840d05a2464a121c0110901069e0d38011005200344ff804f01f5069e0bb800d034e090c16041a7802200a453e8a5f01f600340378829107a004401491ff098a069a160c01113fe0ff452f41fd801a00440278ab681f7009c09a40118022155c00640a78d5e0f949cb4069831e5452008c0a708aa0f9c1a9801105f6072ca0c86fd014e169407d84eb07ce12ac0fe82c123fe131484f80bb016a01a443e42c18b52156405385af10d221b442987d10f4e14bc49f8741023e1b8443e852101760b022abd141014d15163ae85448a97009c0194545809e05dc4fe45438eba00ca296d557171d006e26f801a8a4b1a9499c43738a3e0dca291c7030e0e30ea0d0c1250341147e381870715a50d561a98354879f209c5ef83cf1875145e2cf851f0fce146a28ac67f024109c626d827087f71dbc1fd437f8b3a0dfa0d9c5ad03650f5e2a483d6825b0f7c09644ab8b3a12aa284c3b7260906162f381848a0f00345e04009879e00221b8c5a106e10bde1c78966858f0f0417b41a7858e069a276ca0d000d0d461a8939e89c7138c1268e5c89c71ecc79f44d58c1a1bea265c027039512de2ce851f0a4213cc20c87ec85a318c416844b1862229c2257c61f0cb512ae27980fa893f02d40b64493853e0a7453f448f89f6))))) (q (q (q (ReplayFast.packedGroup 6 0x165c845412d9e1e22ec77540a5a4b6318a04eced702763c02049c0930ad60f4c2af4093879a0f2c2a64055877e548a01ac0350f060152039c297073a55543608823100e490202ac0350b4213bc0bb809d083e256c23e8429097e12d425e81ff263e01cca4d836502ea1e540a1838500a901ce01a817709de1684052841f12b611f42ee809d026604c41b281ff0bda01cc1f39419063a1224153841a80e70adc3ca8f7f02de3aa407580e71c0e45ec7384035814a02740a58035263e0334039841f004e0ebca5584630cc201dc97c80ab09921542039c073004e16d2039c073083e16e2039c14b014a00d498f80cd282e16342648291067e01dc2c8809d0b6604cc0be83d906a61ba4416855b116e22e43e887a70f9214e41a8874101ee041c39286fd014604b41b0819f070e0cc201ac027012616d401a8073067a052c05281a90b1a4cbca1e841f023e0cfc2dc923b202a229a0d4c17d05f6024c013814b0c021d4c04e826d0499024e01a8073029652943ed88090dd20bb2039c14b006a52ac35f4035814a027435d80350cc24fe428382910cca1a046cd92ea806b052c04e85b3075e029497c87e1117a1f5c40588bf0fb61f74055866702fa17cc7978ef50cca198c32f82fb287a188c28383d1052a0d247e686e30e0a0d0c2b9877306fa0ab413b868f04ea024c32785d9061e1f8c0918195083e1a1c23180730806042c01a414b83521b740a591bf0b6906a60a581a902fa009ca7e86de836f141c14b86348353052c05281a9015206da0d4c14b035206de30e91bf0c2506a60d480a527f206dc14886e4836f179c0be41a9875605540a5809d0dbe1984086815d0fae53342ac8749013a1984052829d052219ac2c794170a121abc19c82ae833302ac056833e829702740a5862903520274052866503321aeca0b81a58522141a0ccc09d014a19940cc829d0c6906661db879107b20274a66862307a216cc33292ef0fae202c1d587490e960554a1b8339033220541548399098e1c149cc4199845608b48338506829702940b283a725f21f6c3e88199036e069423f80a5018e0e9c97c87db0fa21f743e485930156071ca66810d014a0e9c10c932f01c205f4284841f023e0ce40a5807701d215143558cbd07a209fa10cc0a502fa0f643c883b7286e0ce410c811f02de052c0368077072e137c0fd4219814a05d406680f700ee08620e3c0a5098a13240e38219883e07ee24682910955071e997817d0a121a94817879105b106de0528199282e05f40db8791076e534c30382910e3506de37282910c3906660528165074e4be43ed87d1021a06a41a98198835353f40be41a58d4e0cf408681998a72107c2b441659296175436e94fd0f220edc052833f02ca534c14d872482cb029419f80ad074a0bec2e987490f220edc1ec86bf05560cf41e882910b1a50dc99780e1083e1a948178287023e16e40db8e9b0456132418486c7101a1974421879d0aee15bc24840a5851e02942d18591014a05942d1809d0cb620b445e87ab0dd21b441d4874f0676505c3774165814a168c0bb85b1013a037ea55865a814b02943c880de814b02940be40df813a196c05285b1021a0e9c1db85e70d86164ca7e859f0c421da405786e102ca1f6c40482ed249e1beca6985a8814b05dc36894cd0aaa0f3404e865b0696029408f81330df6036c155830d101e2094aaa40a582ee1b44a668555013a196c1ce932f0dde20e437d8243104201ba04ec19901be0274a6682fb014a06b437d85a30c42009c36181c71121066606f809d277a5094a6685d710b20bec37e87110e2e02940d682b70afe23ec2d181ab07461be448785370ab6086431e863f0c3216a4aaf94970e8904663a487470aad037e0d68027023205dc1ec82eb01be1bec0cc8951107e16a43778345037206947a981a904a64fc40c541a985d6069408c83d902ee06644a880df107e1bec2d483450dde06e47a9828301b60ec47b681a90cba0f6c386838703f6041c315881883530f6435c8265046a06a42f6892285071d9c33f82e904c90696175811902ee06644a886ef01be1bec2d4883f07ee107c1bc8536833316c41d88363033a50dc0cc80a329fe004c0d2865d1e5e168c3a582c70ec2034c84541a5833a098c9878f9121c1066616282830b45037e1d883d906ba066498f8133056247bc17280df27de1c5438e91af034a07da175c6c30c4204640bb85b125de1f8445e923b030f42642d14119823206b40be86d1030e1b0ca0b86fb06821c2c997813105d60bc43e386210ea20e7c0e383ec85e306b436183bb02da0ed42c482d107460fb441190030eb648ec32e90270c410bae0b3947511490a3e01386c2823305f408c828f123605f2147c8cf056e06b436886ef0aaa1bec14782a905d6168c1e194130ba10bae44883a305d50a3e15b86ef0df6009c36182f106d21b441478621033a563c17c85a30dc216443d147518112168a178c2f1078606742e8474f8da20f2c15b83ec8e8b25742bf45d18e121b4437782930b5102960be86d1035a18d42e885d7286a19cc15b86fd0d521ba4052866b0b2220b491088b7020e1e9c1b887410ab619a22ffc35f0bfd09fe0aa833d055609fc8fb473f9e2238bc09b8eee8e7b3be44028dfe89cb0d6442a425f8772097a245c2f905620da2238c385280d0d363838470811b) (ReplayFast.packedGroup 6 0x7dc10985130b75029e34f845481270bec377854d0e4216340bb856b163200d42c5407d8466029a031c1ad0011014600481ad00a21a7435f86bb00c60f4c36080350dfe06fc2d680fc80c700d40d686bb021a0d4c1d3869d0dfe154c90a88c3118a1f643e8945702b90146004805100c606b43118029006a06b41d7859506920f443209215024a154c13788c3118a11640d986e10fb2400c3e8810709d64be493092bd114e1984051865d08c616748c781e92781018e0048051295600a2028c1ad0b6600d42e986750d0500260be83d90b62002432d805100c618841d983f90f2203fa031c5b10012037c12080510012168c01483b70f22179ca6980ad018e062c73840518012196c2d883f707e652ac2d180290bce0d842d494fd0c42031c0d780ad056500261ec80c1001252c4991878d00fa1bbc34b8051284a16a437d81b9051a18840318189026a154c09282d71dee18f483c82bc80c719ec0d586f923bd01461d882b106ba521c028400981820ec41ec800900c60ac41ae88972366206ca438fbb072a05c406586f1003e07dc0d1803b03aa16a4101862b2129018e004855501261d2406083b10b62055437d802907a23f343a98595075e230c46487d920061d6495e86e101b6018c17a8621055209e4123881c81b716c4014855501261bec7e688c320064af432e83af0b2a1d6437088c907a200243a480c10762055406d82f923be0aa431082451039036e1b185b1257a19741d785950eb21b8406083d900020b8408082390c42473491d86c325be491a004c5550dde0664462880f00120ce41ae83630df616a40dc942702fd002637785550332231440788c320061f6446483d30e920ec42d88155030e16541d78f5124121d64085810905520ac437386e3103a1bec06d822f04620d2400440c1876216c408380c10aaa04640d293e70dde066446187d91ea2061a0d2c11901821554049810707620f642d887910b463d44438811b02261f5c37088bf1f9a1bec15882f305b6066437782391036007a0ccd46302fd046606085550126041c2d8835d0df6036c01483d12ad50306a58878d00fa1df42d4811905ce3ccc060811b270104663c69448820350fc16a806281ff52ac2d140fd8aa64cbc08f80dc81d300d401940738b5e0a542c6402982320404014807302f90226368855501b6024c39a40738da21bec1a080730dc21f5437d83c90682036c3ea85550112024e2d6817e811348b492288c90aa61eac09a80892aaa196a039c7d50b4e1b4437d811501b618841e1839f26ba5354410402981d2040408c817d005206641fe81ad00e6500c049829d04a6157a049c0350bbd01ce31a829d0cc900a6014943d035a06da014d43d00520afc1b285a7022a1b8447e82b7006a072c0df87231d4e3b540b78eff024a04ec34e83550d8100a62d381150dc223f433f802902ce024c132818f00e60692074c10102320334074867f02fa1dfc0d681cd0cfe23f415b877f0b4e03340d880930ba21ec407f9555073a0a5c41088230d82153445f82ab0e921c14916857501f907360db81b186ae08cc1f188370c2a06c207fc0cd051e03fa0d2c6a904a603fa074c101023203a43ea817c81d300d40be81cb0e96169c0d680ed01d2039415b81bf0e460d947378f7d1c0a081c24b8199024a3bfca8f945483331aa414e861e83270c5c1fa4123833202b4309410182321a9c33982d10c5204040fd411982321e343c885570d4e0b44314867503f5046609186a72622168c1688629055605dc36e83a7021a05542ab811907a2064c37281a507061ea40ae815f014602a436f88d50c39069616886290b46064ca4c86e48327155c1e88119067a0aac0bb86dd074e04340c9861d0766069411581cd02ba1f5c40584ad03f700d422841cd8c3a028c05582670e021b7a0d2c3a7055604642ab83d1032618740aa8383059a1ea40c7815d02be028ca0686de83270554054822d0fbd048e84c812282ff00d409a4165a0820bb2091d4fd02fe055c09181770d7d055e0bb833e824705fc0ac85e702ae048a0acc1770b65055e0bb80ac824705fc1568177024608ac11690670b19048ea6081770b6e0e941db815705360a4412887250b1a063c0c994030ba61c1409187c50b3e49543b4866d0cee1bb4457869b0c8a1a7c0e686cd019a088c26294b282af179c0bb85b50ff6202c0bb82fb02ca174c256868282470f443a4833d055622fc40588150b9a0c2c2ba815702b2048c3bc86390e5105fe15681a50d76179c357832d0fb620243e8810d0c3e0abc370924f0be2167c37986ed24aa0bfc43f804f02fe52540fd42af876e530a0d2c2ad0bce06943328613065a1f5c40582fb006a152c2568698834b0ab415781a5053618420d2c3b70b3e49543b4866d03f205fc0d242af8756179c0ad80ad076e0aaca6442ad8bce0edc37d86c302ee196c2d882ab067a04341d38593298e550a153c1ad220605bc22d428f806a134c33e86750d510a0e381840483c70c1c389418b86a60d6c30840c18316078c060427f8f261e342ab42778c5219942d985f30cc102e605c817c84a719d401a81ca815b02b436180af0b6102b605680a90b69093612086eb0961050e1208143256a02a457042438c5a498a10cc14b12ad071e3128de08353066429680a915ad052e3138047200d050e0cc92b48263)) (q (ReplayFast.packedGroup 6 0x18c2aa8035014e04d2031c06307ca188401286d10cb600241a582990b52500c35181dd0b464ecc37e86e90b42027c09a85531e32026c2b385910df60fac3619243023e069c1c9838903fe486424f409f8012018c31080250da2500c2d1865b0696077437e85a1053216a435193b30a1613bc37d85fb0136156c0088371022e04440ff809f047d026e1e482ab0dd21d1c1ce87411e32228c3d3856f100e45c43d24063878600960bb8008804306442f440178b3a16541d787d92006083c0b192bd0b02258a008c06301fe004463187b50cd1004600b80ff00c619a42cb930100c603fc33485c9004a03fc031866900060084604858518c2005c00886e10b2e295408080fd0136316c89b85f30fae2e34a1e88bf17aa518c62e84ef200e052c09882ef0226034c23888790889026e01280ff00c619a4001802118121614630801700221b842cb810101fa026c05192610fae22fc42980dd293e161c9d78e8d18ba13ac2d687030aa64854297903d023e12da06ec49b0af9026e0de802580c603fc3348021181216146308a55020203f432e887304c22e343408c5a802f03fc0318021181219a400b858518c1005e03180ff01362e34334855d18ba16b4080802118120044370859714aa03f42f98873268a000c62d865d0fae139c45f92151f9a40f401280cb014a161c23c80dd0966143c00b40dda3fa545a052c4fb0af5005e92390f10832005a04dc06301fe19a42ae8c5d0b5a00846048003014a018c07f8669020203f49018c61075e295446187d925f2026c62d40a5a42a3f340d2903c8043004437080ff00c619a452a810101fa00842a4855d18ba1ba42d6870301ba318408f85c724460f045c682910285008603180ff0042318433485970c5d0086374801180c603fc0108c610e9619a42cb876f002213bc2c3810b02c202940aa8c0882c313bc2ae86f7077a4d1c31384990a2d055600880ff00c619a40108c610e96165c27785870216009408080fd074e05942b383d10301042e25f931e802303fc031802118c2040407e8c5d0216217c60483a7021a0d4c2a987030b5a0042085c06301fe0084630878f0cd100860b0815501fe018c334859714aa040407e800302163174277944f10e22e3408381a3200e147425080208217040407e80631dea22c445f80030b2a0ebc07f8a5504de518c0128bd5289e52ac0858b8c82c3018c07f8a550cd2040407e85490aba31749248871289e52ac459835b020e2e3460485ff1671055607f810100c62954983947d01f9050e9978bd480c705ec08080630286040407e84cb2956040407e84cb021a15a401483b70bce534c29b85430b4a022c05580751b6a374ca7f95108287040407e87910ad252ac231410182f20402085d0171811040607f81770cd103fe07f87b502fd03fe08080ff17d20a5c534410182fe497407f8101053a29a2080c0ff02fe040492e8a688203062408093bd01fe05fc07e92031912042c2bc94ab1835042e07f8c7f27fe1f64411829f218e2d2ca7c8024820303fc3e98ba081ff05fc0b081ab02160a7407f829716c903fe08580ff03560f3414e93f917320a2c2058155020103fe07f8a6702160a745cf410b81fe050c0858c1903560a5c14f8be716920f8c1bb414382fe05841e6817f07d2050c49c41b18d021b3a0a1c821104622fc0a141af86be0b0a085c17f02c20f34aaa8821069605fc1ce83e902b6170c47c89530b12159c08580a30e6a139c34086fd21e223bc05381cb0bda151a0d5c1ab01fe299c0bf818901fa1b6c49c41ab81fe299c1d183e9035503fe07f83a1031203f207fc3e901fe06ae05381ca81ff03fc0bf41a5a02e00920d1d49f09de15742a3847920be066620c85ec831305e40bf4187a82e072a0bfc46302fe009415583c9073a4d74410880b09a200d4346417f8a6e252c14e80d9091905c63c1838082c305e407e4155852e000c14f8155202e52dc582415597762c9ca7c8b72828708f490a81ca8217150c45f83e90ace042c63f922d0dfa1c0c38281cb05c60092085c0fd0b2a31f42c485430f0e217c60a82a3021623e208ccb55265d042e0a192a08213166c3a5855d09de1bdc9a392eb1d1d03fe2cd878f0e6103f607e8ad502f616e207ec0fd13ea50f414b8aac81fb27d4060c29d067d029e2d6873a804b0094618817b0d55009635580a7004a1ab4806402581fe310c1d183e901fa2b24459802507da154c41180c1187d009607f8c4307460fa445983ed104a1f4441187d914921aac2ca825b053a1334942802502c230045c086e1014619740839327165e022c1b4827d00ea1c642e38e06818303fc62186ab047a0422053c3e9149230f405380c111661aac2058108814f029c524410982f22b2207fc6ab01fe480c5c0410187d222ca07fc29d149103f60bc86aa814f1aac14b925d1791019e053841f00cd037eac6841c80cf18ec05380350636019c83586ad01c2077c05385411d36250c35286c9287a1fcc06dc1c52ad903061e483cd1889029e18d915b107e029c0ee826b20ba0774033831b211e073c1fb955d28d1029e06086951d3622b423688ad063620fc74d85250f961e3c307831b107e20d48dc93f9287a4ab405340c18d2a22b418d883f106a030401487530e5a56ac38780e127f250f40dd839681833a6c29240a787c6029a056c59d0656) (q (ReplayFast.packedGroup 6 0xca420a81f30369007615c8617009202c4ab98519036a3c9c19381f2800b185c00e80a1009a002402485970002101c2248023000a082c33784bd099e226c16f401d8142000420386510039028602680090c2e01242cb8001080e112402e883f00460014105863b00d619bc08a86590cae4a2428984f3003e028416f800104b20c8c0b480c6822b07dc278888880bb008c0268001080e111c30b805d0286002202ec0010c2e01242038447009a008c08a805d089219bc0a4825d018905260119409009a002430b80490b2e00040118115000a082c31d806b003e13cc2c3865303ee077c83082871e560e2415a405d80d612a40e18009003e129427c805d2661045602680090002185c024866f080e008c08a84470287165c11b4115888e1b22081cefd1f0204fc70140238002040c08a8001080e1124002820b0c2e18ec011810f82de03ba081c04d0b2e0022077c10f028501360008407088e001410586170c76008c02680ef02de0f72077c04d01de028c0008407088e1124002820b0c2e18ec011873d01ea0602026c0ef0002012420384470892001410586170c76008c3378153020604448498147029201346e7415381de00040248407088e1124002820b0c2e18ec011866f0206424c0a381410292054c02680ed1b7101360b3804d081a4bcc0634103820603be0008407088e1124002820b0c2e18ec0118397227e03ba08ac50322bd03be077809f813e567a077c11501ea03bca994115822a051c0b641159b9e03cc6d34103800201242038449000a082c30b863b004601ac0bf8095003e43940b581ff0205043e08a810e82ff01ac0248095003e00042038449000a082c30b863b0046129c0bf8103822a040c0874181800201242038447000a082c30b863b004601ac1ee8da9012a007c20681808207040c8af4181a1ca13cc0b5915e82ff025420688e282e309345d4416dab6256fa0b2c5bd07ad058e26086cc82c30f5c2154155853a571a0a9cdcf01da36da082c359020905461ac8a56829f053c583829d1675053e14d829f171d052e2a9835902a1050e0878719027604fc6e6411182220524ade411d83ea11b40084117890a3e9a08ac139028204f46e8411390c60042088ce150282375a074c061096a04c4215408781fa04340ad8123018e044404380e906a6392a088c0fd074e04340ad812302ba1f8445e87db1012031c92790210203003430e40e9810e03a207fc79129a503a607e815b0246031c1a98e6d0a2200340748e66810f056c063812301fa04341b085f50b561ad400685e8809f03f400686e90bd1003607e810d076e1e44a698041074e05743ed87d1009e00442cf92550ed219b40fc86431caa186c07e8353074e04340ae87db10121b8416987d1009e00442888519010e154c212800c810f0d3c0a98e83010e39d206bc29b0c39010606b80408127024c37240d78d0202f601a818280830ecc07e810d01fe550c3ed87d100821974338867f0cf602f419086f506a6013c008810102a60d3c03680d706c2053a080c553084a00ca05ec04104aa19fc32e80fd076602f4036807700ea004406b94d30c9640e206bc5ab01ae502c2f440bd808219fc07e810d01fe550c3ed87d1017a054c074c55301d1010607e810d01fe550c3ed87d1008202f40a98553006a53f401940ff8b1216542c98cd50dbd02f61a980fc808303f41a980ff00ee0044325806d06c2089c0e883b329a640e40cf8791124a010407e810d02b60a9c1d983d501fa52ac36f827f0dca164c19680bd0fae0bdc45f94630e5903fe03b801100ea0ecc12083d501fa0e9c08681ad02b6062c2d58593065a1f6c40480bd046a035c169818f04ca030c021803f23ce03d426f8ed881af1ba4a7e85e8817b366ca89826280830ecc1ea80fd021a06b40ad8233030a53dc190818b017a02d46cd826300820e640c780750552514c2ca85e8816b08cc33d80b501ae120a020c2330766410c6cd8263103e4fc4a7f8041062604746e640fd835a03fc07e943d0a0d02f634080bc81fb06b48c280fd07a60bec31140ff835a03f48c2815b05f6188c1e883d30d76141c9fc902f265e0c6c284827681fb46140d680fd0c520edc3c8802929a61844a7e829b0cc903f60d680ff0cca03f431180350c820404a6e87d682030ebc0d6926125f2028ca53866081ff06b407e8623268a1f5c45f8035242a190207ec2fb2309005600a918c81bb07f409a40d98dd216ca05fc679017e084a044c72301120fec14e81e2817f0caca9540b39cde03cc7be409f81ea03bc73240899efa03d4702407b837e10b2037c35b09c901a619780ed01e638fa031c07b002100960d680098012018c48d80690b461bec01286d1056e0f241d183ed1042214c01a81350e0e04942a985330ae214c2034c7530051018e00480631e920efc04f85a3016616443619333022202243a683e700d21bbc11987f92a6a0772034c063013e168c00480b30b221b0c9998107004a1b4405f865b0dd20d2c1ce806f1046201c80182d300d21d5a044c00900c60094368865b06960e7406c80888167027c00485a10b46196c37480250da2507445e87ab0012018c1df94f506ea0cec0378555020e1bbc0b680b30a51027e00485a100c60094368865b069623f408a85550dc20f340b8809b8b5a1c0c2a9924480c70094368865b073a) (ReplayFast.packedGroup 6 0x22742f384a301263b4407080ed1d2503ee26d80fa80eb01d4004812b296e0ff20dcc4eb0a5506c62cb85630a1e13ec286884e832705dc0bc807580ea00220c3c4951d1901f64818a5e80e701f403941639ede3ddc0088dfe82af12f427f4153976a53e462c414f80ba063c71a85c71c45006600c8b8e824f122c1b541218232381c7bf817f22ce3e3208fc121023e063c0c48e0282433dbc6ff81a51ef1047e6fe817f1ee504667038f75031e3dfa08ac44f18d503f62f98bd681ef03dc7d281811f5503de0d280111fa9037e0c781851f490366224850f01be10aa06bc3a1073e0cfa066cfb727ae3c2205cce150576388a05acfdb02fe3efa059c0b31f523efc0c78e28816702cc7d081851c2502ce02e80111c3d026e2cb802480fb043407e407382fa0024039804529620142039c045005216340d685b3008a1afc37480730e0e0a04455838c80e700d40a9404580120114039943d03bd011601a868300120d84022858d01c24cbc0e48127035a22d4097812905120a1437e85b30472007c2e9868b0fd216b431e8771118a154c1a9959c808b09b402282fb01350116004804500f9026e2e983d3006a1a0c3c886dd0166009406c809a81670d4c01285b2815b0e148be409580521b742f4804101ad022637a83ac80fb05dc2c6829102ad01d600b807d015a005ca1e807501120a6c14f801700fa07345cb8179067e505c0e580950ac613a422780c70a5a0d6c2a987031d12399c18f932e812b40bc0ea811880eb022414d829f01662e5408a878f00ea05e45b8890906d6032419f810d011606446e68e01113a171404f4089802e01f40448095016a2d040bc8a85017208cc41b81210d0a07c205ccb03022a1e3c48481cf0192043400e81911d76120205ac0950112005c14e925d01662c3c58683cd02f204543c784931212073c06483a1021a00740c88ce8816750f400b40958112005c0c985e904661452044c01700fa061c04a85ef011205e4542408980fa005c0448b030bde49745a187030ea6154c1ef80a910e61654a5581d7289e17cc1ff865d164a1f6c370814f117e0ac406587a709ce214434586c90c7a1d0c19c881b068e0dfc1c493d1240902262f783df046605e454294ab01122c9204ac01700fa0254056c0b90325025614e801700fa0e8c053925d07be2c3c1198179152252ac5958089a02e0ee49ca80b51b35005e03e870902f2005c14b829f15020e8404481cb014e0f8459040898e12543c044807c802f1c2403e950f002e072c044c133263e165c2a386370e2a1bd46cd853e802f1c24a87920301122d0458a817903a2005c59d91370fae22fc3da94631685005e384807d2a1e05e40e8920301122d0458a84e7012a171c3c58b4328c6005c4614095a40606c431e83e116822c545a193e928c61fbc46183390e4e4342044c70900fa543c0bc81d124060f7c14a807517ba02245eb80ab226e1f743ed87c90fa202540e580ad01ee03340ba811f037102b689b87db0f4e1f5c45f80ab0e1213140cf80c90f163cbc419865d0aa60d6c428870329d61d0a04ad31f019a03dc20f819e811301f4a8786811b3602240e5810b293d0226a878527059101f603e808909ba07e203ec0950f6a174403e8192812b0254044841f0166108c8c0409580de0da40448095083e072c39180ad1ef902ce037836903961c8c05680b2821f03cc74440ad869a0a7c2914095898a07d408784c503ea058c04480ad012a165c2b188e3126e032421084c1097e076423382cb082654bc278857e83b31b540ec80c50dea1b220ecc6470d7a512c0ec857f06d902b62b1840d08420474204864708ea18c40564163898a01bc04f410f81c21742044c1f9011607ec0fa808900de0da404f809511c6043c2e3855d11d6058a087c369021d07ee1b481fb01161714037801d032238020fdc5d1287a064a044c08903f3174416e81928113022c27381f503f607342cc806f06d207e4044809f093a109c05f41fb8116139c34081f50b3207e626095070d9107d61b4806f07b907a6843838520c1078e7398e7b034639e20efc33f053616ba0eec6230dd2155a0e8ca85052a2aaa0e7cb25053a480c58041cda4ba543a0e3c03700760e1a0e2cf392165024e04985068047060c01141c3a6621adc98e41bf82f200220d9c0612301054e397802881d300f420e85db01d100663098019175249740a940199442184c2cb81bf0f1e045400c80a7174615740d98191003a257c71441bf92422e9c30983cd06b2069c1f68ba3037b208c11e8366836713a40d94047823a011c07741bba39a455496290568373154c13e415981fa05620dbc05d1c0106ce2b08942835718cc5aa41a78b5a1ce2008c4370021069621c8010834710d4008407980f200420cfc4c9002106462ad8010831f10cc0084189886200420c2c43d0021060e2a7801083031104008417f887e00420b8c43b002105ae31f801082d30c440b84109821200920aac3df0e65006e3c8801a82a70554aac414980ae071a0a1cf61079d04562c2802482230e2c1ca40b180ae071c3f8889504f6189434840a18b2a083a03bc60905f901762178010809b044439e40238e5a072c92a8032803b01dc0084005a7460d92000c05d107e008c0008049080e111c31d806b0cde185c00286c90986160432981f7057211f400f801d0f7e)))) (q (q (ReplayFast.packedGroup 6 0x3667ed8fa903123efa055cfa5029e3eda038c06d0dae05fc39f405592120dac08f40538fca0362028c0c704ae09749eb853b290249f4038836a804f29740138a3a805b27a450a83031411006e0328160800b02bc05d807500061af4077875f01560014456801b00c2238419a817908563ce4952812300a6070406a90cb0e5a00dc9c481d7071e05bc0798849006607f408b401b800a22b4077875f0c1a1af405780bb00ea000c08e9081225e1404289915f097a05cc1cb81e904461cb40c18e9f00350016077875f0c1a1af405780bb00ea000c0cd811d2102365478e912f0a02144c2ee842722be12f402f810102461a241cb81e90de20154019810b218200140288143005a27a450489531409066e057807512bd02ae0c880aa82f3060c39640ab81de1d7c35e80af017601d400181230d660764456817900c20cd421582430156014a0bcc11d0a0205e2055c2bf04823ef47dc8f5704ea3ed44708f990382141406a90cb007600dc0e380552712001c0f1838f0336434c0b7833701560dca0e0c587253e070423e821a83b313bc4af81799f6a0474840912f000e457c73c8ead08f626f2077c6bd017601d407785db0c1e04740308179085500ae242802a83af39d40c48e8282e71a2432984c281df03bc0df88ac81df01d405d80af0d7a040409486b301de23840df80bb00ea01840948101015e10ac19a824302e6035428d417382de02148bd81c702e6022c8c681d3066e19541b240ef823a42046ca8f1d225e3a3c0df800b26560354456842b0446090c1c3817302de4aec077401989c6099400c41d58256257a0e8c1f70d3612ba027c265009d073e7428032839b025481241c989de07020dbc6bd02f9000611380010451058e0b181c9031e06da0e4cdfd030a3dc204bc0c7012e3ffa004c943001105360a6800881b3036400441b1836200220a7c14f001106ee0dd80088387070c00440e981d200220e0d179001105960b28008837f08640044131826200220dec467001106d69808008835b1ed400441958a8e00220c5d25d001105f60f2800881930324004417b849e00220bcc627001105de98d800882b34c7400441518ac60022095c597001104a63c7800882471e2c004410982f20022080c793001103fe0bd800881db138400440bf89b2002205ec5cb001102ee2e48008815f170400440ad8b7e0022054c5bd001102562cc8008812706147ea408d8012432c01b844d20e9021e26e800880f714f403d92f71bb501ee0a2813f1d8901d62e3800880e7157400440698b8a0022006d07500130034004402d878a08040164051907e088a01ac475017d00a684b800b2215003601482fb001a05dc0284029856e00340148753035a0d9401a807b00d24b9c2b2801d1c02525c8c1918d007a1484029907b0bad01a60be82b7001a00a43a981ad06ca00d403d80690bae064c00680290ea60c949c890fb00ea07040394075864a05bc00781930c96137c1f3942500ea06d411286a109864ba489a84fc80eb192c26f88d103e6511a034c2b7001a00a43a981ad06ca00d403d92f1035a00341b282b700521d4c01a807b0bae05f40068035272220c42d0806880e700349c8883109be00a43a9936927f21a22034c4bf1135013e2718e85003100ce019804f14e100ce004817b02a2295c1e68069149605e44fb83a1006628f42e185670e6a1bf41718b19039500ce004817913ee05ec52b8073001205ec52b817913ee05445378595079a0e8400482a5099a041c3709007034e00ca034c00902f227dc0bd8a57009e29c40348a6f1122135c41185ad047a04d2034c069147a00240bd8a57009e29c40bc89f700e70c0c09a841f021101a6004817b14ae013c538817913ee0d041e483a10b86159c3828734809f0f9c2218008808b1c0c50a4027801252ac0bc89f2804b009c0128a290f160022012c027001200943c78a26804b009450e83cd06b2002402081350746013a013c025143a010409a8009004e289c8028359008a28a41e6804f837a0fb2022c0091132286c0de935c804f00940208135037e287442f8a1900120cfc0468a29079a254c0138a2080830024020817b1439010600487b5145200240bc8303067d00960bd80088043280405789e88037280c0c88de2802b17dc0ca400d801a0bec03a400d80ea00841b0800d01c20724a7b9265017602b411c812f0252534c00f86b70fd100360348075004200340128177008a002402080870246031c0ac8073006a0e9c0ae87d7117e005426f864b0d921a2c00d809303ba00cc2d6846a802b00240398565003a4b9c72880151b59010600680bc804301d40bb8045001201040128075031605dc022800902b201cc1d3804f0bce008404a94a50fb6202437482d2809f009403a800902b205dc02280870246031c027829b29560402006c07502ee0114004865d001a01a405483b70b3e179c3c887690dc2021a054c09500e61172010c1592956008430e400d80ea05dc022800900820024006807502ee01140128159074e02a409194ab0e0102a60068075004a05dc022800902b201cc0ae87e1117a01a4810861d076e03fa034c07502ee01140208008801b002403a802502b20d4c03a8177008a0024054829100e6009412080ed00ea05dc022800900d20034049406986c203840e4826900d103b61b08009018e) (q (ReplayFast.packedGroup 6 0x3b4014c0b3005200bc0288fc7030a38ba028c18102e2387a017c0b3005202d4714402982fa0564014401180a23c2c05f80511e16021c0288f0b00d6004478880511e16346c0d181811e0a03a46ed401180a23c2c0088469005e01440348f0a80230144785806900a23c2c0438ddb1a363c3c0088f0501a200a2028c09300aa014c0288f051a364bb46ed81851e1e02b43588084815b01540288f0500a6346c9768ddb030a3c3c2628079891e1b2a02ac05300a23c14788817f21fe376a029c15102b1014603c8053012a014420084c5031e376c316810b00a901e602884530159014e03c805108ae01e402e80531e1d014626280c900a102b678780c900b901e603c8ddb031e04ac0bd409380f213140774079898a032403c8ddb02fe063c7888f0500f705f401440798192014e26280531e0a014489a8f1500c2022c8bd9107042a395c78083331dee03cc2428301149501ae0348f0e805f3c3c017808b0f32113401c8f051d8a068c788821d028e3c02017cd1b1e1e376c00881811e0a3c44017807a80cb038c0498e4501d636ca024c04900ca49b4318887f082e01e2024c1e100f2459c20681e10042000c05f908900d6078403c80ad08ea11946fa80f1023606146f28049037613cc1c8411b9eb207b40f740f188ca05c410281ee815b01848a74079817e02540f0909f036602b403c80bf00ea0472056c0230d7a01e60f080f080d718ec03580790656103c001407980d6078423091950c7611d484487cf081e104403c84f9031901ae0f08095017e01ac31d80ad213e046c8c0811c8237078401040ad815a470422f8605004504461ac8c1081ef042456140f180420562073c12b004202f2072d081044502460b483590121037e03981d481af010c8cd40cda54a4ab438f40cb8246032205dc5950b222bc2055c7f513e501e610981d0806f01e40b58e208027004c21590970bb61b6408e952d006e0712052c319012e030a049c0e301ce03c46e1409181ae069a046ce1302fe3eb2041c475059d01560308f39011a49b2028cf0b03123c42022c08b00c2023c45681d28083011409a402181fe01041b4802100e605443e188eb228d01060a8802100ea01a404580730f8623ac31691150c9a020c30581db02e90086034802102a2022c03980550082047c03783df00970ac44569251060901060a8800302a201a4045802100aa0da41ef810900e622b4020884902de06ac065815124da130c23e8893023608ec174804b00a21b22020c36907be054409591770c6e006c0ba402180ea0082016c063003a00b2010c0ff00d20544010836b1212022c09040218042143c27d804106d2044484440418042459c28784fb0a1a0ac402082f928ee4732020c38b211100868b380730396143c286815101164204048836b06d2049c42f825f0776031c02080211b6a024c959402183960104063808b00660084049c8ad10ad00860108db48083018c00e8a13006601042f989e88123054404581b101072424090407780c2237479c40578086442c0529158805f061c03b4007805e001c05d8e34800f001c05d802e800f001c017801100d23f7a017c007005e01d471a8007005e063c03a8fce805f10040a780ab00223862011c0950105001e003802300ae00bc04a80bf08ea0214048908b11d6070a042c0bf0bd6465a017c007005e015e6c38d5f0c12232a017c00700ae024c06880cd210212ec25c88ad0052079c042802e81a312d4098409380ae02ec7d840578046015c7ce80df00ea3ec202bc023000e015c098802902563f042c3818509f63f5202bd0810046001c25f84bd00ae22b40148fc103ce06147ea850d0a1e00be7a28eb91fce3d9c7f48eed029221dc0174057897e008c003807300ae02460498fc080af4204885804304ca0e5c01284e3030a13b2011c0071c1e38ac65986090046420420e8de70256002c02190971b62422c277915f096a370470c80e704ca092401240239966025423a908909f6527c0118e22800f001c7078cb300ae388c0b88e19012238c4066c4b50a25024602b87371c45021625a8e8c80af01d471a400782fe015c031809100e622b404290810a1e04ac28684fb00d23b9409b817f030235c47ad80071f9603348af802f0c663abc3f18fc910564722048c17f03023edc05d8fde810b01a46b885ea80af05fc31e80f700d23e72029c061007a014a015c08b03c21134030808522f600ec015808f042a00340a28e971d9e3b64727800701220394139805701a21eba0a2c1451c9a01740398e50828b03cc0198487090a3b747668ec71d2a1ac402b8249235a3b7a015cecb1dc63a6476d8e5301ce00aa09fc13f1f8a060470e413f82e2061471640ad817e056423a86bd2afd00c60188e27028a04fa018c01d006602b40b98fbd031e3e9c8858043025606d47448005090e00c2056c145015905ce25a81731b0604c20b9c4bb00c600743168135115a2d5425c81831ec63c347f08eb704f6049479a413f9c4e384402e8e1d017638f2056c183003a0614008813f026a3e7c6b28f03015a42120a2d10b0c1201dc840800b0086232c0959097032a05cc0a28185210a3b9a0b9c19502561824465862d1bd636cc8459085097a193470e8e37036e07840cb803082c30dac4248368822f04ac2c1402b8c060924015410b806a465a077c12b0179) (ReplayFast.packedGroup 6 0x3e1200cd4f9000d0046000801700321a9401593f90002000c12081290202032c0088c7702121ee2008c003001a1cb438180750252000400b80cb01da03140668553021e004200cc00300ea04a4080800117ba0424555837b01f9003e0008017000601d473480ed01e63a1a006c41f0001002e1818a7c800b0004065802080070324000c0ff00060064000833911820f7c006804b020900060018001001a001403a800b0f8606ac02940058002003c2c080ed025602f4001800d07be457c84484bd02ea0014097909700a9003e076812b017a000c006800f00720072007c0ed01f21134030808f0d2600c2006c12b09de15b2000c1ad00021c8c1f88637022e1b4c01e81be800303b40958019035a003c05e8003001a037c47a819502de000402486bd0d6e221c07d957306ca058c06b844b04ca00d2000c0df000e03b408e80510002019c01b400d81da04ac00c81ad001e02f406e802f01f21134030808f001a00c679c800500a900be076802f027e389c7de817f1fb100be0178030803b22b4076811d008200da007c07500e61c8c06e800e80330074034804301f2037c0e5818300ea03b401d8473033e00f400280192b26011201ec27124d900ee06f81cb030601d4076805b2196463401e803b21520014027404380d201d40768043072e045c0e5818302d9010e084806900ea02bc00180ed008e424c0c181cb09de161c04c804301a60132021c04322b2030a023c0030212011c021894521c9011e08480af0006019402480470d7a1adc475802322be12fc06384f5011101a6076800b02de14d48a483ee80430244010406581da047403a8112809f12cc027405189de0142031c0171e61017e1bb800680bb054423b4059a856001a02bd40f000d015607686c880a703b4366404d80e60722024c649000d011e3228006807f1a04a74800680731adc1674037800e03b4072811c805f03b435b8082805b0fa41a58110804306a4055803280231c0c00840178c96001a004c12b010e03841f180070d4a50f4004936701aa036a009c51b037a13cca49400f80d23f4c005800f217638f40bf87c31fdd001e010801301da005c080819327f250f407080c7000e00b48b385fd282e072c0478553072e073a016c0ed00261a94364800781da004c35280e1098650f49fc932f002e001c004818b000a1af4956841f0bfa40bc02f871f06360b7a015c0ed0f95005e07680e6800f17842ed85e301da002400986a50316064c07f93f9287a038434480c71b5e05dc21088870c7618b431b808b0322001c0e5804900ca00dc01687030055004e07f8017002500a6076844f295a1a045ca401f822a31da009c013007e064c0768021001200bc00f89e9142a280c0148a12805f03b400489f314be28bc52e802987a604ac20f81cb0aa616b490a870311862314050904b0371007e0c9801f052627b200fc013005e00fc1818038802700fc001802900ea007c045819301da011c35b804d0396060c01680830025013604580ed009a4c7c1b48054809b022c0769299009a014c02ac06f22ce058a029c33305ca1c74484916502c501361b4836b07be026c29f8848808f007c04580ed08c20124026931f07be02bc27b853f02c2011a026c08b01da0da40378103009a06440bf8e00809303b4045811d0326072c0c1802d0082004e0768033000a004c05c4041a11213cc20c827108dd007e045819301da01d402981cb030600b42308b55041218b4713811d0082012400f4053815e15044ad84bd011601d4099836901da01bc0b191670a82014400286c880a307340cc4029811603b4014403f81da032c091808b005300840144039906601f201ac24b013e0092017c41f039500ae6df8df30162389200fd08103063cf200dc08100fe007a008c5531f79002e017802b0036002c008808b03c200d4ac98211007201a425c806122f6014401f8e8b02763952028c5e51ddd00fe01f91c50fc620ac0288fb303463f8a028c1911eca01643db403f9e5a068c7a140358056002c01a803980721e6201ac02b002201a40968141013900be01580690016022c10e802f032204b2017c00b00721e64015c00b042e002c0458035043a006c008802f025a022c10e863d00060184047917b001a059429a802b006604e40f54035803600440058061231a00bc06c80a9000601dc366402f82763b8402e8ee880371134005c02f00d200bc001801b0c7a00d401f8e1f0312384c02880a902fa13ec2158587001612f478e86c480a3387c0c480511c2500fe31e803e80a3000c2f54035803618f40178035007f06940bf80511f4100d631b8e1f1c7a0624709850d0e5638ea00dc01b1c5e387c017800302fa008447588ad03c237146fd8035097a38e43128f36806b0084324812b059e015c2c3401b805e014c7e3801b0a1e1b5a00dc02f0c5a000c008803500c6007409e86d7023202a400d81571d66130c7e8847d0d96181496b8f5d0c4a43348888241007e3a02029c02f0022014c02a801d0c5a063c001803500c604dc09e8ee1023247540548f2d0036055c2618eab1f6611f40358007032e034c73b406b8c0a4b5c7aa90cd0c4a44441208e77007f00fc2e740358c5a02548cb84750d6200d4167405580aa00ba02bc4f110fd015603d800300f202543588057219d014e0c7802f011a01462878070805f))) (q (ReplayFast.packedGroup 5 0x1a0401f8505229a366c0e68154801f000c094800f021227f2007c00900320f34001800d0e5a16b400383590aa6029c381829d248a0dbc1cd86e121da007c1af82b1043e483c0078167067d007e001812902122b4200cc00302520004065810915f9004600480030252000406580070742002c00887d910464d7414b801917fa3164a7c801d853a2ed200cc009002b000c00680a70e59002e0048003001a1cb409480010196002a008c0090742056c001800d0e5a04a400080cb014e1ffa004c003001a1cb409481010002032c00380090022005452e8c7728c60f4c46188c50fb2203c0848add0032304400e8c6925f2057c1b7810709a217fc61c401d802a000c080812900323044000801100ea005c00380ed0d02015c05b840d00ba006c08e40198006040400a8129001a1cb400080cb18ee042456e800928c6230c3ec8a5d0022090403a8781065a0434634815d014600a200ac011002a1a049af801100020054031868b08fe00241368003001a01d409481010196001c0768019033a00740d78f9302860fec4618773003d007600c8011002a1a04000801d0dc2053200ec003001a1cb400481010002032c56f9463118a1e9c2a9870300221a0402b80b7000e4c3c0ce803f00c61d041c68339158e4c34912914d02a900660048003001a1cb408080010196006456f82c11571006600a800300ea0dec00040158012000c006872d0202042400e83d30582006451d8c0b002a2ae200cc0030212004403a8001002e001c076819d004217e400c8099012e1acc26140218212000c0808011001a1cb4004801d28c6230c003819d1f262b5c2c883b9118a203c80183d304ca0e1c32e875b0eaa0dbc37084d105e60d7c5634019800601d4000801701da006200ec1090022000c03a81010002005c065800701da297c56f8c6b29560984609865d033a029402b40198632030a00ac003001a1cb42d68001002e0ebc97c82610fae197445f923300a900460048003001a1cb403a8129020200040658011172e2e54a3188c30fb2042419f926106f60012008c01105220022008c0090006003439680750252040400080cb14be29741e98315021200cc1bd89f28013000c0808075025200040048a2f14ba009c08483e313e6017c1bd80250be600ca004c003001a1cb409481010002032c003801100122f7c5b18bdd02122aaca558bb9033a06bc7c9814329ad00260088003001a1cb403a8129020200042a98015172a042419f837b00110056006800300ea040400080170196001c0f080190e460fec7ec82a1100241f400e82bf033a00547a0401d8002032c0068723000601d4080888b06ca) (q (ReplayFast.packedGroup 4 0x49407a814a8027000c080800101960f1c02f8142800b000c006872d0202031c0028011001e002c0048003001a1cb403a8001002e032c00383590aa6399c741835f0e463a2428f80cf01ba1caca2740118012002c1d18014801f002400583a30006003439680a700220424007401186b20022007c00300ea02bc0948001002e03b4007840d023a008c31884d50025003e001800d0e5a00640088553001d00660058001019602ec00483a307960fb44119003105a002400080cb052e2912008c00b0002032c55b94ab1789003e00780090002032c0038c23158a29142058221079253e4603400f8016000406580bb00060024006872d000e52ac10689ff0a3e0a74a7c833e80170024001800d0e5a04a400080cb000e002c0078a7d185e154c0848afd0022324c2c98297053a06840a98bfc8023000c09480010196003c006872d001630bc004810915fa04341ce855301da00b403a8017081a04740368ce907964fe45fe400f80160024001800d0e5a04a458c830301ed002e004800302520004065800f0016004400f801b0032007200dc003001a1cb400080cb0252007c2a9800f0022002c03a800701da1c8c62c8283024a3c340b7938700ba006c849401f8012003c001800d06061cb200cc00705620d7c912800d0006000490785ff00c6) (ReplayFast.packedGroup 2 0x424008800b000601d40008007000a0dec0048001019603044ff40078022003c00580090002032c003800d035e01644ff8297156d0036001800d0e5a154c0048359001e001c0ce801100160e8c03a8001019603b4391801307da208c4128f930fa227fc1b98ad31f7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38439 : (runProg 6 (evenMask 217) (s38439,get4 s38439 0) p38439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h72 h76 h79 h80 h99 h103 h106 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s38439 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3546,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1006 24),(R Z4784 u72 72),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1712,Z5588,Z1712,Z1712⟩,⟨(R u49 Z2531 49),Z6832,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z183,Z3793,Z183,Z183⟩,⟨(R Z1195 u88 88),Z5074,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1934,Z5774,Z1934,Z1934⟩,⟨(R u120 Z2776 120),(R Z7015 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4142,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,Z5314,Z1369,Z1369⟩,⟨(R u106 Z2170 106),Z6220,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z3004 60),(R Z7352 u64 64),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4450,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1479 29),Z5444,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2322 109),Z6644,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3261 u111 111),Z7712,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨(R Z1037 u88 88),(R Z4804 u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5623,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u49 Z2579 49),Z6863,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3858,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5097,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z1963,Z5964,Z1963,Z1963⟩,⟨(R u120 (R u103 Z2821 103) 120),(R Z7106 u64 64),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R u12 Z516 12),Z4187,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1400,Z5339,Z1400,Z1400⟩,⟨(R u106 Z2186 106),Z6364,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z3047 u124 124),Z7498,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z922,Z4514,Z922,Z922⟩,⟨(R u29 Z1503 29),Z5472,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6708 u64 64),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3328,(R Z7747 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,(R Z4833 u72 72),Z1095,Z1095⟩,⟨Z1838,Z5667,Z1838,Z1838⟩,⟨(R Z2651 u56 56),Z6893,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z294 u72 72),Z3881,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1316,Z5122,Z1316,Z1316⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6048,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u120 Z2880 120),Z7180,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u12 Z575 12),Z4327,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u12 Z1419 12),Z5371,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u99 Z2230 99),Z6440,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7550,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z958,Z4583,Z958,Z958⟩,⟨(R u93 Z1535 93),Z5516,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2477 80),Z6743,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3384,Z7803,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3735,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1142 u88 88),(R Z4859 u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1859,Z5715,Z1859,Z1859⟩,⟨Z2744,(R Z6958 u64 64),Z2744,Z2744⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z4007 u72 72),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1344,Z5148,Z1344,Z1344⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6132,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨Z2946,(R Z7256 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z694 u16 16),Z4386,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1444,Z5419,Z1444,Z1444⟩,⟨Z2273,Z6556,Z2273,Z2273⟩,⟨Z3198,Z7614,Z3198,Z3198⟩⟩,⟨⟨Z989,Z4706,Z989,Z989⟩,⟨(R u93 Z1592 93),Z5542,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2511 113),Z6798,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3458,Z7828,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1013,(R Z4788 u72 72),Z1013,Z1013⟩,⟨(R Z1736 u42 42),Z5598,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2551 113),Z6840,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3800,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1199 u88 88),Z5079,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1943,Z5788,Z1943,Z1943⟩,⟨Z2785,Z7020,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z460 12),Z4150,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1381,Z5321,Z1381,Z1381⟩,⟨(R u106 Z2174 106),Z6252,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3011,Z7372,Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4466,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1486 93),Z5452,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,Z6660,Z2329,Z2329⟩,⟨Z3294,Z7720,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1041 u88 88),(R Z4812 u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5642,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2602 113),(R Z6868 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z261,Z3863,Z261,Z261⟩,⟨Z1254,Z5103,Z1254,Z1254⟩,⟨Z1969,Z5988,Z1969,Z1969⟩,⟨(R u103 Z2830 103),(R Z7127 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u79 Z550 79),Z4266,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1404,Z5347,Z1404,Z1404⟩,⟨Z2199,Z6384,Z2199,Z2199⟩,⟨Z3051,Z7517,Z3051,Z3051⟩⟩,⟨⟨Z926,Z4530,Z926,Z926⟩,⟨(R u29 Z1507 29),Z5480,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),Z6720,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3337,(R Z7753 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1107 24),(R Z4839 u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u99 Z1846 99),Z5675,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u120 Z2667 120),Z6903,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z298,Z3886,Z298,Z298⟩,⟨Z1323,Z5128,Z1323,Z1323⟩,⟨Z2043,Z6072,Z2043,Z2043⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7207,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u12 Z585 12),Z4346,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5380,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2242,Z6504,Z2242,Z2242⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7559,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z967,Z4603,Z967,Z967⟩,⟨(R u29 Z1554 29),Z5522,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2481 80),Z6750,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3395,Z7808,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3758,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1146,(R Z4867 u72 72),Z1146,Z1146⟩,⟨Z1863,Z5723,Z1863,Z1863⟩,⟨Z2754,Z6986,Z2754,Z2754⟩⟩,⟨⟨(R u24 Z359 24),(R Z4025 u72 72),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1348,Z5156,Z1348,Z1348⟩,⟨(R u120 Z2073 120),Z6152,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u60 Z2959 60),(R Z7271 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 Z711 80),Z4415,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5425,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2298 45),(R Z6567 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3207,(R Z7622 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z993,(R Z4752 u72 72),Z993,Z993⟩,⟨Z1606,Z5550,Z1606,Z1606⟩,⟨(R u113 Z2517 113),Z6803,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3495,Z7834,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z4794 u72 72),Z1023,Z1023⟩,⟨Z1751,Z5606,Z1751,Z1751⟩,⟨(R u113 Z2555 113),Z6846,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3818,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1204 24),Z5087,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1948,Z5810,Z1948,Z1948⟩,⟨(R Z2809 u56 56),(R Z7036 u64 64),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u106 Z492 106),Z4166,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1385,Z5327,Z1385,Z1385⟩,⟨(R u106 Z2178 106),Z6272,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3037,(R Z7387 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z894,Z4471,Z894,Z894⟩,⟨(R u93 Z1492 93),Z5458,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),Z6676,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u120 Z3305 120),Z7728,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1057 29),(R Z4817 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1830,Z5653,Z1830,Z1830⟩,⟨(R u113 Z2612 113),Z6875,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z270,Z3873,Z270,Z270⟩,⟨(R u93 Z1281 93),Z5109,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,Z6008,Z1975,Z1975⟩,⟨(R u120 Z2867 120),Z7150,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u79 Z556 79),Z4295,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1409,Z5354,Z1409,Z1409⟩,⟨(R Z2213 u35 35),(R Z6400 u64 64),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u60 Z3060 60),Z7540,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z932,Z4546,Z932,Z932⟩,⟨(R u93 Z1527 93),Z5501,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2456 u64 64),Z6726,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3352,(R Z7762 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3703,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1120,(R Z4847 u72 72),Z1120,Z1120⟩,⟨(R u99 Z1851 99),Z5696,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2708 113),Z6910,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z323 u39 39),(R Z3986 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1330,Z5136,Z1330,Z1330⟩,⟨(R (R Z2054 u39 39) u56 56),Z6088,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u49 Z2895 49),Z7240,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4362,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u60 Z1428 60),Z5389,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u12 Z2251 12),Z6520,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7586,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z971,Z4674,Z971,Z971⟩,⟨(R u29 Z1566 29),Z5530,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2493 49),Z6757,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3434,(R Z7814 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3762,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u24 Z1152 24),(R Z4875 u72 72),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u45 Z1879 45),Z5742,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u120 Z2764 120),(R Z6991 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z366,(R Z4042 u72 72),Z366,Z366⟩,⟨Z1354,Z5164,Z1354,Z1354⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6168 u64 64),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u106 Z2982 106),Z7285,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4423,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u29 Z1471 29),Z5432,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2302 45),Z6612,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3232 u64 64),Z7690,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z997,(R Z4756 u72 72),Z997,Z997⟩,⟨(R u80 Z1642 80),Z5558,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2523 49),Z6810,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3501,Z7844,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3593,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1030,(R Z4800 u72 72),Z1030,Z1030⟩,⟨(R u106 Z1756 106),Z5615,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2574,Z6858,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z227 65),Z3825,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1212 24),Z5091,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1956,Z5862,Z1956,Z1956⟩,⟨(R u120 (R u103 Z2816 103) 120),Z7047,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u106 Z504 106),Z4171,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1391,Z5331,Z1391,Z1391⟩,⟨(R u106 Z2182 106),Z6288,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3043,Z7493,Z3043,Z3043⟩⟩,⟨⟨Z907,Z4506,Z907,Z907⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5464,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2357 109),Z6692,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3319,Z7741,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),(R Z4825 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z5661,Z1834,Z1834⟩,⟨(R u113 Z2616 113),(R Z6880 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z290,Z3877,Z290,Z290⟩,⟨(R u93 Z1293 93),Z5116,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6024,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u120 Z2872 120),Z7158,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u12 Z568 12),Z4318,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1413,Z5363,Z1413,Z1413⟩,⟨(R u99 Z2223 99),Z6424,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u60 Z3067 60),Z7544,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z941,Z4555,Z941,Z941⟩,⟨(R u93 Z1531 93),Z5510,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6732,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3366,Z7799,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3721,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1138,(R Z4853 u72 72),Z1138,Z1138⟩,⟨Z1855,Z5707,Z1855,Z1855⟩,⟨(R u113 Z2720 113),Z6948,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z3998 u72 72),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1337,Z5142,Z1337,Z1337⟩,⟨(R u103 Z2058 103),Z6108,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u113 Z2933 113),Z7249,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4377,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5410,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6540,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R Z3181 u64 64),Z7606,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z984,Z4690,Z984,Z984⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5536,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2505 49),Z6772,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3452,Z7821,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z160,Z3767,Z160,Z160⟩,⟨Z1161,(R Z4896 u72 72),Z1161,Z1161⟩,⟨(R u109 Z1906 109),Z5755,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2772 120),Z7009,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4126,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,Z5185,Z1358,Z1358⟩,⟨(R u109 Z2128 109),Z6196,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u106 Z2992 106),Z7345,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z4435,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u29 Z1475 29),Z5438,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2312 45),(R Z6628 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,Z7706,Z3237,Z3237⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4762 u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1654 u88 88),Z5579,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2527 49),Z6815,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1007 24),(R Z4785 u72 72),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1725,Z5589,Z1725,Z1725⟩,⟨(R u49 Z2532 49),Z6833,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3794,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1196 u88 88),Z5076,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1936,Z5778,Z1936,Z1936⟩,⟨Z2777,Z7016,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z447 65),Z4143,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,Z5316,Z1370,Z1370⟩,⟨(R u106 Z2171 106),Z6224,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u60 Z3005 60),Z7360,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4451,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1483 29),Z5445,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),Z6648,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3263 u111 111),Z7715,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1038 u88 88),(R Z4807 u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5624,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u49 Z2586 49),Z6864,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z247,Z3859,Z247,Z247⟩,⟨(R (R u24 Z1224 24) u56 56),Z5100,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z1966,Z5968,Z1966,Z1966⟩,⟨(R u120 Z2822 120),Z7120,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u12 Z520 12),Z4254,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1401,Z5340,Z1401,Z1401⟩,⟨(R u106 Z2187 106),Z6372,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3048 u124 124),(R Z7500 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z923,Z4515,Z923,Z923⟩,⟨(R u29 Z1504 29),Z5475,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2363 109),(R Z6712 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3331,Z7748,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1096 24),(R Z4836 u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1840 u35 35),Z5670,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u120 Z2660 120),Z6894,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z295 u72 72),Z3882,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1317,Z5125,Z1317,Z1317⟩,⟨(R (R u103 Z2027 103) u111 111),Z6052,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u120 Z2883 120),Z7181,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u12 Z579 12),Z4330,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u60 Z1420 60),Z5372,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2231,Z6444,Z2231,Z2231⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7551 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z959,Z4587,Z959,Z959⟩,⟨(R u93 Z1536 93),Z5519,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2478,Z6746,Z2478,Z2478⟩,⟨Z3385,Z7805,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),(R Z4862 u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1860,Z5716,Z1860,Z1860⟩,⟨Z2751,(R Z6970 u64 64),Z2751,Z2751⟩⟩,⟨⟨Z354,(R Z4009 u72 72),Z354,Z354⟩,⟨Z1345,Z5151,Z1345,Z1345⟩,⟨Z2067,Z6140,Z2067,Z2067⟩,⟨(R u60 Z2947 60),Z7266,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4402,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1450,Z5420,Z1450,Z1450⟩,⟨(R u106 Z2279 106),Z6560,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3199,Z7616,Z3199,Z3199⟩⟩,⟨⟨(R u24 Z990 24),Z4707,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5545,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2512 113),Z6799,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3488,(R Z7829 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1017,(R Z4789 u72 72),Z1017,Z1017⟩,⟨(R Z1737 u42 42),Z5599,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2552 113),Z6841,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3810,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1200,Z5082,Z1200,Z1200⟩,⟨Z1945,Z5805,Z1945,Z1945⟩,⟨Z2787,(R Z7021 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z470 12),Z4151,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1382,Z5322,Z1382,Z1382⟩,⟨(R u106 Z2175 106),Z6256,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3016,(R Z7376 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4467,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1488 93),Z5453,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),Z6664,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u120 Z3298 120),Z7721,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1042,(R Z4813 u72 72),Z1042,Z1042⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5645,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2603 113),Z6869,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z262,Z3864,Z262,Z262⟩,⟨(R u29 Z1255 29),Z5104,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,Z5992,Z1971,Z1971⟩,⟨Z2831,(R Z7136 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u79 Z551 79),Z4270,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1406,Z5351,Z1406,Z1406⟩,⟨(R Z2210 u35 35),Z6388,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u60 Z3054 60),Z7523,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z927,Z4531,Z927,Z927⟩,⟨(R u29 Z1508 29),Z5494,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2385 45),Z6723,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3339,Z7754,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z87,Z3691,Z87,Z87⟩,⟨(R u24 Z1108 24),(R Z4840 u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u99 Z1847 99),Z5678,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u120 Z2673 120),Z6906,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z299 u72 72),(R Z3978 u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1327,Z5129,Z1327,Z1327⟩,⟨Z2045,Z6076,Z2045,Z2045⟩,⟨(R u120 (R Z2890 u88 88) 120),Z7209,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4349,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u12 Z1425 12),Z5381,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u60 Z2248 60),Z6508,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7565 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z968,Z4614,Z968,Z968⟩,⟨(R u29 Z1555 29),Z5523,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2482 u111 111),Z6751,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3427,Z7809,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3759,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1147 u88 88),(R Z4870 u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1864,Z5724,Z1864,Z1864⟩,⟨(R Z2757 u56 56),Z6987,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z360,(R Z4026 u72 72),Z360,Z360⟩,⟨Z1349,Z5159,Z1349,Z1349⟩,⟨Z2083,Z6156,Z2083,Z2083⟩,⟨(R u60 Z2961 60),(R Z7277 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u80 Z712 80),Z4418,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5426,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2299 45),(R Z6568 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3208,Z7625,Z3208,Z3208⟩⟩,⟨⟨(R u24 Z994 24),(R Z4753 u72 72),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u24 Z1617 24),Z5553,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2519 113),Z6804,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3496,Z7835,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1024,(R Z4797 u72 72),Z1024,Z1024⟩,⟨(R u106 Z1752 106),Z5607,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2556 113),(R Z6847 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z218,Z3820,Z218,Z218⟩,⟨(R u24 Z1206 24),Z5088,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1950,Z5816,Z1950,Z1950⟩,⟨(R (R Z2810 u39 39) u56 56),Z7042,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u106 Z495 106),Z4167,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1388,Z5328,Z1388,Z1388⟩,⟨(R u106 Z2179 106),Z6276,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3038,Z7390,Z3038,Z3038⟩⟩,⟨⟨Z900,Z4478,Z900,Z900⟩,⟨(R u93 Z1493 93),Z5459,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z6680,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u120 Z3310 120),Z7730,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),(R Z4820 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,Z5654,Z1831,Z1831⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6876,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z281,Z3874,Z281,Z281⟩,⟨(R u93 Z1286 93),Z5110,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,Z6012,Z1976,Z1976⟩,⟨(R u120 Z2868 120),(R Z7151 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u79 Z557 79),Z4306,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1410,Z5358,Z1410,Z1410⟩,⟨(R Z2214 u35 35),Z6408,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u60 Z3061 60),Z7541,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z933,Z4547,Z933,Z933⟩,⟨(R u93 Z1528 93),Z5502,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2457 u16 16),Z6729,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3353,(R Z7765 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1127,(R Z4848 u72 72),Z1127,Z1127⟩,⟨(R u99 Z1852 99),Z5697,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u113 Z2713 113),Z6911,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),(R Z3990 u72 72),(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1333,Z5137,Z1333,Z1333⟩,⟨(R (R Z2055 u39 39) u56 56),Z6092,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u113 Z2921 113),Z7241,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4366,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5403,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6524,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3158,(R Z7587 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z979,Z4675,Z979,Z979⟩,⟨(R u29 Z1568 29),Z5531,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2494 49),(R Z6763 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3437,(R Z7817 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z154,Z3763,Z154,Z154⟩,⟨(R u24 Z1154 24),(R Z4889 u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1894 u39 39),Z5745,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2769,Z6993,Z2769,Z2769⟩⟩,⟨⟨(R u24 Z369 24),(R Z4043 u72 72),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1355,Z5178,Z1355,Z1355⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6180,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u106 Z2989 106),(R Z7291 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4426,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u29 Z1472 29),Z5433,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2303 45),Z6616,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3233 u64 64),Z7691,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z998,(R Z4757 u72 72),Z998,Z998⟩,⟨(R u80 Z1644 80),Z5572,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2524 49),Z6811,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3503,Z7846,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3595,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1031,(R Z4801 u72 72),Z1031,Z1031⟩,⟨(R u106 Z1758 106),Z5616,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2575,Z6860,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1213 24),Z5092,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1957,Z5868,Z1957,Z1957⟩,⟨(R u120 Z2817 120),Z7087,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u106 Z505 106),Z4182,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1394,Z5334,Z1394,Z1394⟩,⟨(R u106 Z2183 106),(R Z6292 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3044,Z7494,Z3044,Z3044⟩⟩,⟨⟨Z908,Z4507,Z908,Z908⟩,⟨Z1500,Z5467,Z1500,Z1500⟩,⟨(R u109 Z2358 109),Z6696,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3320,Z7742,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),(R Z4827 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1835,Z5662,Z1835,Z1835⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z6882 u64 64),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z291,Z3878,Z291,Z291⟩,⟨(R u93 Z1299 93),Z5117,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 (R u99 Z2010 99) 103),(R Z6028 u64 64),(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u120 Z2874 120),Z7165,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u12 Z569 12),Z4319,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1414,Z5364,Z1414,Z1414⟩,⟨(R u99 Z2224 99),Z6428,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u60 Z3068 60),(R Z7545 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z953,Z4567,Z953,Z953⟩,⟨(R u93 Z1532 93),Z5511,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6737,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3372,Z7800,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1139,(R Z4854 u72 72),Z1139,Z1139⟩,⟨Z1856,Z5708,Z1856,Z1856⟩,⟨Z2731,Z6951,Z2731,Z2731⟩⟩,⟨⟨(R u103 Z342 103),(R Z3999 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1341,Z5143,Z1341,Z1341⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6116,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u113 Z2934 113),Z7251,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z671,Z4378,Z671,Z671⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5411,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6544,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R Z3182 u64 64),Z7607,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z985,Z4691,Z985,Z985⟩,⟨(R u93 Z1583 93),Z5537,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2506 113),(R Z6778 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3454,(R Z7822 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3771,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1167,(R Z4897 u72 72),Z1167,Z1167⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5756,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2773 120),Z7010,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4130,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1359,Z5186,Z1359,Z1359⟩,⟨(R u106 Z2164 106),Z6208,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2994 u124 124),Z7346,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z4446,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u29 Z1476 29),Z5441,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2314 109),Z6632,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3242,Z7709,Z3242,Z3242⟩⟩,⟨⟨(R u24 Z1002 24),(R Z4763 u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5580,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6817 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3559,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1008 24),(R Z4786 u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1733 u42 42),Z5593,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2549 113),Z6837,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3797,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1197 u88 88),Z5077,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1937,Z5781,Z1937,Z1937⟩,⟨Z2778,Z7017,Z2778,Z2778⟩⟩,⟨⟨(R Z455 u77 77),Z4146,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1374,Z5317,Z1374,Z1374⟩,⟨(R u106 Z2172 106),(R Z6232 u64 64),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u60 Z3006 60),(R Z7361 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4462,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1484 93),Z5448,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),(R Z6652 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u120 Z3292 120),Z7716,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1039,(R Z4808 u72 72),Z1039,Z1039⟩,⟨(R u99 Z1799 99),Z5638,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u49 Z2588 49),Z6865,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z249,Z3860,Z249,Z249⟩,⟨(R (R u24 Z1226 24) u56 56),Z5101,(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨Z1967,Z5976,Z1967,Z1967⟩,⟨(R u120 (R u103 Z2823 103) 120),Z7121,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u12 Z522 12),Z4258,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1402,Z5341,Z1402,Z1402⟩,⟨(R u106 Z2188 106),Z6376,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R Z3049 u124 124),Z7514,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z924,Z4518,Z924,Z924⟩,⟨(R u29 Z1505 29),Z5476,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),Z6713,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3332,Z7749,Z3332,Z3332⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3674,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1099 24),(R Z4837 u72 72),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z1843 u35 35),Z5671,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u120 Z2661 120),Z6899,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z296 u72 72),Z3883,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1321,Z5126,Z1321,Z1321⟩,⟨Z2030,Z6060,Z2030,Z2030⟩,⟨(R u120 Z2887 120),(R Z7187 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u12 Z580 12),Z4331,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u12 Z1421 12),Z5373,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u99 Z2235 99),(R Z6448 u64 64),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7552,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z960,Z4598,Z960,Z960⟩,⟨Z1552,Z5520,Z1552,Z1552⟩,⟨(R u80 Z2479 80),(R Z6747 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3392,Z7806,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3741,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z1144 u88 88),(R Z4863 u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1861,Z5719,Z1861,Z1861⟩,⟨Z2752,Z6984,Z2752,Z2752⟩⟩,⟨⟨(R u24 Z356 24),(R Z4014 u72 72),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1346,Z5152,Z1346,Z1346⟩,⟨(R u120 Z2068 120),Z6144,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u60 Z2950 60),Z7267,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z696,Z4403,Z696,Z696⟩,⟨(R (R Z1462 u76 76) u124 124),Z5421,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6564,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3205,(R Z7617 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z991,Z4730,Z991,Z991⟩,⟨(R u93 Z1594 93),Z5546,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),Z6800,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3489,Z7830,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1018,(R Z4790 u72 72),Z1018,Z1018⟩,⟨(R u106 Z1749 106),Z5602,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2553 113),Z6842,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3813,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u24 Z1202 24),Z5083,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1946,Z5806,Z1946,Z1946⟩,⟨Z2802,Z7024,Z2802,Z2802⟩⟩,⟨⟨(R u12 Z471 12),Z4154,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1383,Z5325,Z1383,Z1383⟩,⟨(R u106 Z2176 106),Z6264,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3018,Z7381,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4469,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1489 93),Z5454,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),Z6668,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u120 Z3299 120),(R Z7722 u64 64),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),(R Z4814 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,Z5646,Z1818,Z1818⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6872,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z263,Z3866,Z263,Z263⟩,⟨(R u29 Z1266 29),Z5105,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1972,Z6000,Z1972,Z1972⟩,⟨(R u103 Z2832 103),Z7145,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z554,Z4278,Z554,Z554⟩,⟨Z1407,Z5352,Z1407,Z1407⟩,⟨(R Z2211 u35 35),Z6392,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u60 Z3055 60),(R Z7530 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z929,Z4534,Z929,Z929⟩,⟨(R u29 Z1509 29),Z5497,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),Z6724,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3341,(R Z7758 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3694,Z88,Z88⟩,⟨(R u24 Z1111 24),(R Z4843 u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u99 Z1848 99),Z5679,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2678 u124 124),Z6907,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z300,(R Z3979 u72 72),Z300,Z300⟩,⟨Z1328,Z5132,Z1328,Z1328⟩,⟨Z2048,Z6080,Z2048,Z2048⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7217,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4350,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u60 Z1426 60),Z5385,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u12 Z2249 12),Z6512,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7580,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z969,Z4615,Z969,Z969⟩,⟨(R u29 Z1557 29),Z5526,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),Z6753,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3432,Z7810,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,⟨Z1148,(R Z4871 u72 72),Z1148,Z1148⟩,⟨Z1870,Z5738,Z1870,Z1870⟩,⟨(R u120 Z2762 120),Z6989,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4027 u72 72),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1350,Z5160,Z1350,Z1350⟩,⟨(R Z2107 u42 42),Z6160,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z2978 106),Z7278,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z722 u77 77),Z4419,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1468 29),Z5429,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2300 45),Z6604,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3209,(R Z7632 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u24 Z995 24),(R Z4754 u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5554,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6805 u64 64),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3498,Z7840,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,(R Z4798 u72 72),Z1025,Z1025⟩,⟨(R u106 Z1753 106),Z5608,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2557 113),Z6856,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3821,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1207 24),Z5089,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1951,Z5855,Z1951,Z1951⟩,⟨(R (R Z2812 u39 39) u56 56),Z7043,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z502,Z4169,Z502,Z502⟩,⟨Z1389,Z5329,Z1389,Z1389⟩,⟨(R u106 Z2180 106),Z6280,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3041,(R Z7397 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z905,Z4479,Z905,Z905⟩,⟨(R u93 Z1495 93),Z5462,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2339 45),Z6684,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3313 u124 124),(R Z7731 u64 64),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨Z61,Z3639,Z61,Z61⟩,⟨(R u93 Z1076 93),(R Z4821 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,Z5657,Z1832,Z1832⟩,⟨(R u113 Z2614 113),(R Z6877 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z282,Z3875,Z282,Z282⟩,⟨(R u93 Z1287 93),Z5113,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6016,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R u120 Z2869 120),Z7154,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z562 u76 76),Z4310,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1411,Z5361,Z1411,Z1411⟩,⟨(R Z2215 u35 35),Z6412,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u60 Z3062 60),Z7542,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z934,Z4550,Z934,Z934⟩,⟨(R u93 Z1529 93),Z5508,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6730 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3357,Z7797,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1128,(R Z4849 u72 72),Z1128,Z1128⟩,⟨(R u99 Z1853 99),Z5700,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u113 Z2714 113),(R Z6916 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R Z3994 u72 72),(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1335,Z5138,Z1335,Z1335⟩,⟨(R Z2056 u56 56),Z6096,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u113 Z2927 113),Z7246,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4367,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u12 Z1430 12),Z5406,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u60 Z2259 60),Z6528,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3179 u64 64),(R Z7596 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z980,Z4686,Z980,Z980⟩,⟨(R u93 Z1580 93),Z5532,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2497 49),Z6768,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3439,Z7818,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3764,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u24 Z1155 24),(R Z4892 u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5746,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2770,Z6994,Z2770,Z2770⟩⟩,⟨⟨(R u24 Z372 24),(R Z4046 u72 72),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1356,Z5181,Z1356,Z1356⟩,⟨(R u109 Z2121 109),Z6184,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2990,Z7312,Z2990,Z2990⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4427,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u29 Z1473 29),Z5434,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2305 45),Z6620,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3234 u64 64),(R Z7696 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z999,(R Z4758 u72 72),Z999,Z999⟩,⟨(R u80 Z1648 80),Z5575,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2525 49),Z6812,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3505,(R Z7848 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1035,(R Z4802 u72 72),Z1035,Z1035⟩,⟨(R Z1761 u97 97),Z5619,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2576 49),Z6861,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1215 24),Z5093,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1960,Z5956,Z1960,Z1960⟩,⟨(R u120 (R u103 Z2819 103) 120),Z7099,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R Z506 u76 76),Z4183,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1395,Z5335,Z1395,Z1395⟩,⟨(R u106 Z2184 106),Z6352,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3045,Z7495,Z3045,Z3045⟩⟩,⟨⟨Z920,Z4510,Z920,Z920⟩,⟨(R u29 Z1501 29),Z5468,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6700 u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3325,Z7743,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3658,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1088 93),(R Z4829 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1836,Z5663,Z1836,Z1836⟩,⟨Z2628,(R Z6883 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z292,Z3879,Z292,Z292⟩,⟨Z1304,Z5118,Z1304,Z1304⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6031,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u120 Z2877 120),(R Z7172 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u12 Z573 12),Z4322,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1416 12),Z5367,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2225,Z6432,Z2225,Z2225⟩,⟨(R u60 Z3072 60),Z7546,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z954,Z4570,Z954,Z954⟩,⟨(R u93 Z1533 93),Z5512,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2474 80),Z6740,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3375,Z7801,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,(R Z4857 u72 72),Z1140,Z1140⟩,⟨Z1857,Z5711,Z1857,Z1857⟩,⟨Z2734,Z6952,Z2734,Z2734⟩⟩,⟨⟨(R u79 Z343 79),(R Z4003 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1342,Z5146,Z1342,Z1342⟩,⟨(R u103 Z2061 103),Z6120,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u113 Z2939 113),Z7252,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z692 u16 16),Z4379,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1440,Z5417,Z1440,Z1440⟩,⟨(R u106 Z2269 106),Z6548,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3183,(R Z7611 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z986,Z4702,Z986,Z986⟩,⟨(R u93 Z1590 93),Z5540,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),Z6793,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3455,Z7825,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z164,Z3773,Z164,Z164⟩,⟨Z1190,(R Z4903 u72 72),Z1190,Z1190⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5759,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2774 120),Z7011,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4138,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z5192,Z1360,Z1360⟩,⟨(R u106 Z2165 106),Z6212,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2999,Z7347,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4447,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1477 29),Z5442,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),Z6636,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3258 u111 111),Z7710,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z1004,(R Z4766 u72 72),Z1004,Z1004⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5586,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),Z6829,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3564,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1009,(R Z4787 u72 72),Z1009,Z1009⟩,⟨Z1735,Z5597,Z1735,Z1735⟩,⟨(R u113 Z2550 113),(R Z6838 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3799,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1198 u88 88),Z5078,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1940,Z5782,Z1940,Z1940⟩,⟨Z2780,Z7019,Z2780,Z2780⟩⟩,⟨⟨Z459,Z4147,Z459,Z459⟩,⟨Z1380,Z5318,Z1380,Z1380⟩,⟨(R u106 Z2173 106),Z6244,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u60 Z3009 60),Z7370,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4463,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1485 93),Z5449,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6656,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3293,(R Z7717 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1040 u88 88),(R Z4811 u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5641,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u49 Z2590 49),Z6867,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z250,Z3861,Z250,Z250⟩,⟨(R (R u24 Z1227 24) u56 56),Z5102,(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨Z1968,Z5980,Z1968,Z1968⟩,⟨(R u103 Z2827 103),Z7126,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z538 u15 15),Z4262,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1403,Z5342,Z1403,Z1403⟩,⟨Z2189,Z6380,Z2189,Z2189⟩,⟨(R Z3050 u124 124),Z7516,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z925,Z4519,Z925,Z925⟩,⟨(R u29 Z1506 29),Z5479,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2365 109),Z6714,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3333,Z7752,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R Z4838 u72 72),Z1105,Z1105⟩,⟨(R u99 Z1845 99),Z5674,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u120 Z2666 120),(R Z6900 u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z297 u72 72),Z3885,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1322,Z5127,Z1322,Z1322⟩,⟨Z2041,Z6064,Z2041,Z2041⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7205,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u12 Z581 12),Z4334,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u60 Z1422 60),Z5377,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2238 u111 111),Z6496,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7556 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z962,Z4599,Z962,Z962⟩,⟨Z1553,Z5521,Z1553,Z1553⟩,⟨(R u80 Z2480 80),Z6748,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3393,(R Z7807 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1145 u88 88),(R Z4866 u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1862,Z5720,Z1862,Z1862⟩,⟨Z2753,Z6985,Z2753,Z2753⟩⟩,⟨⟨Z357,(R Z4015 u72 72),Z357,Z357⟩,⟨Z1347,Z5155,Z1347,Z1347⟩,⟨(R u120 Z2070 120),Z6148,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u60 Z2957 60),Z7270,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u80 Z708 80),Z4414,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5422,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2297 45),(R Z6565 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3206,Z7618,Z3206,Z3206⟩⟩,⟨⟨Z992,Z4731,Z992,Z992⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5549,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2515 113),Z6801,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3491,Z7833,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,(R Z4793 u72 72),Z1019,Z1019⟩,⟨Z1750,Z5603,Z1750,Z1750⟩,⟨(R u113 Z2554 113),Z6843,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z194,Z3816,Z194,Z194⟩,⟨(R u24 Z1203 24),Z5086,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1947,Z5809,Z1947,Z1947⟩,⟨Z2805,Z7029,Z2805,Z2805⟩⟩,⟨⟨Z491,Z4155,Z491,Z491⟩,⟨Z1384,Z5326,Z1384,Z1384⟩,⟨(R u106 Z2177 106),Z6268,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3025,(R Z7382 u64 64),Z3025,Z3025⟩⟩,⟨⟨Z883,Z4470,Z883,Z883⟩,⟨(R u93 Z1490 93),Z5455,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),(R Z6672 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u120 Z3304 120),Z7725,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1056 29),(R Z4815 u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1829,Z5652,Z1829,Z1829⟩,⟨(R u113 Z2605 113),(R Z6873 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,Z3868,Z267,Z267⟩,⟨Z1278,Z5106,Z1278,Z1278⟩,⟨Z1974,Z6004,Z1974,Z1974⟩,⟨(R u103 Z2833 103),Z7147,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u79 Z555 79),Z4294,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1408,Z5353,Z1408,Z1408⟩,⟨Z2212,Z6396,Z2212,Z2212⟩,⟨(R u60 Z3056 60),Z7539,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z931,Z4535,Z931,Z931⟩,⟨(R u29 Z1510 29),Z5498,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2435,Z6725,Z2435,Z2435⟩,⟨Z3351,Z7761,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3697,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1114,(R Z4844 u72 72),Z1114,Z1114⟩,⟨(R u99 Z1849 99),Z5693,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u49 Z2682 49),Z6909,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z321 u15 15),(R Z3985 u72 72),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1329,Z5133,Z1329,Z1329⟩,⟨(R (R Z2053 u39 39) u56 56),Z6084,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7219,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4351,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u12 Z1427 12),Z5388,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u60 Z2250 60),Z6516,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7582,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z970,Z4619,Z970,Z970⟩,⟨(R u29 Z1564 29),Z5527,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2491 49),Z6756,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3433,(R Z7811 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3761,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u24 Z1149 24),(R Z4874 u72 72),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1871,Z5741,Z1871,Z1871⟩,⟨(R u120 Z2763 120),Z6990,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4031 u72 72),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1353,Z5163,Z1353,Z1353⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6164,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2979,(R Z7282 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4422,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u29 Z1469 29),Z5430,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2301 45),Z6608,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3211,Z7689,Z3211,Z3211⟩⟩,⟨⟨(R u24 Z996 24),(R Z4755 u72 72),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u80 Z1638 80),Z5557,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2522,Z6807,Z2522,Z2522⟩,⟨Z3500,(R Z7842 u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1029,(R Z4799 u72 72),Z1029,Z1029⟩,⟨(R u106 Z1755 106),Z5612,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2558 113),Z6857,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3823,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1209 24),Z5090,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1954,Z5856,Z1954,Z1954⟩,⟨(R u120 Z2815 120),Z7045,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u106 Z503 106),Z4170,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1390,Z5330,Z1390,Z1390⟩,⟨(R u106 Z2181 106),Z6284,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3042,Z7490,Z3042,Z3042⟩⟩,⟨⟨Z906,Z4495,Z906,Z906⟩,⟨(R u93 Z1497 93),Z5463,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6688 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3318,(R Z7732 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),(R Z4824 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,Z5658,Z1833,Z1833⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6879,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z283,Z3876,Z283,Z283⟩,⟨(R u93 Z1292 93),Z5114,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2006 103),Z6020,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u120 Z2871 120),Z7156,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u12 Z567 12),Z4314,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1412,Z5362,Z1412,Z1412⟩,⟨(R u99 Z2217 99),Z6420,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u60 Z3066 60),Z7543,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z936,Z4551,Z936,Z936⟩,⟨(R u93 Z1530 93),Z5509,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6731,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3359,Z7798,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1131,(R Z4850 u72 72),Z1131,Z1131⟩,⟨(R u99 Z1854 99),Z5701,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 Z2719 113),(R Z6931 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3995 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1336,Z5139,Z1336,Z1336⟩,⟨(R u103 Z2057 103),(R Z6100 u64 64),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u113 Z2928 113),(R Z7247 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4374,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u60 Z1431 60),Z5407,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u12 Z2260 12),(R Z6532 u64 64),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3180 u64 64),Z7605,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z983,Z4687,Z983,Z983⟩,⟨(R u93 Z1581 93),Z5533,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2502 49),Z6771,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3451,Z7820,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3765,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u24 Z1158 24),(R Z4893 u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z1905 109),Z5752,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2771 120),(R Z7000 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4047 u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1357,Z5182,Z1357,Z1357⟩,⟨(R u109 Z2122 109),Z6192,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u106 Z2991 106),(R Z7331 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z4434,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u29 Z1474 29),Z5437,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2310 45),Z6624,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3235 u64 64),Z7705,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u24 Z1000 24),(R Z4759 u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u80 Z1651 80),Z5576,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2526 49),Z6813,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3613,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1036 u88 88),(R Z4803 u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5620,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u49 Z2577 49),(R Z6862 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3855,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1218 24),Z5096,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z1962,Z5960,Z1962,Z1962⟩,⟨(R u120 Z2820 120),Z7100,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z512,Z4186,Z512,Z512⟩,⟨Z1396,Z5338,Z1396,Z1396⟩,⟨(R u106 Z2185 106),Z6360,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z3046 u124 124),Z7496,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z921,Z4511,Z921,Z921⟩,⟨(R u29 Z1502 29),Z5471,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6704,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3327,Z7746,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3660,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1091,(R Z4832 u72 72),Z1091,Z1091⟩,⟨Z1837,Z5666,Z1837,Z1837⟩,⟨(R u60 Z2648 60),Z6890,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z293,Z3880,Z293,Z293⟩,⟨Z1307,Z5121,Z1307,Z1307⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6036,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u120 Z2878 120),Z7177,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u12 Z574 12),Z4326,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u60 Z1417 60),Z5368,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u99 Z2229 99),Z6436,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7547,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z957,Z4571,Z957,Z957⟩,⟨(R u93 Z1534 93),Z5515,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u80 Z2476 80),Z6741,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3382,(R Z7802 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,(R Z4858 u72 72),Z1141,Z1141⟩,⟨Z1858,Z5712,Z1858,Z1858⟩,⟨Z2742,Z6957,Z2742,Z2742⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z4006 u72 72),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1343,Z5147,Z1343,Z1343⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6128,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨Z2942,Z7253,Z2942,Z2942⟩⟩,⟨⟨(R Z693 u16 16),Z4382,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1441,Z5418,Z1441,Z1441⟩,⟨(R u106 Z2270 106),Z6552,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3195,Z7612,Z3195,Z3195⟩⟩,⟨⟨Z988,Z4703,Z988,Z988⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5541,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2510 113),Z6795,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3456,(R Z7826 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z177,Z3774,Z177,Z177⟩,⟨Z1193,Z5073,Z1193,Z1193⟩,⟨Z1924,Z5760,Z1924,Z1924⟩,⟨(R u120 Z2775 120),Z7014,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4139,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,Z5313,Z1368,Z1368⟩,⟨(R u106 Z2166 106),Z6216,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u60 Z3000 60),Z7351,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4449,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1478 29),Z5443,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2316 109),Z6640,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3260 u111 111),(R Z7711 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z1005,(R Z4767 u72 72),Z1005,Z1005⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5587,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),Z6831,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3545⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38439 ok38439)
