import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s28835 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 6051207674188580175886) (lf 57349)) (node (lf 1417261) (lf 112163272900684) (lf 1417261) (lf 1417261)) (node (lf 61028331806735) (lf 954857690277511212) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726059) (lf 131955757547606) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 3178857) (lf 7969822192339821985828) (lf 9597722763)) (node (lf 31339638579237) (lf 783720902826508332) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215052822) (lf 7895990184446622285868) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129856716849) (lf 85222083821588) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182981059645083369476) (lf 1597584) (lf 1044936275599589432) (lf 10182981059645083369476)) (node (lf 1564843) (lf 1144046256412147824) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 8855355985369596788782) (lf 6241820749) (lf 6241820749)) (node (lf 2072827) (lf 108862053597232) (lf 2072827) (lf 2072827))) (node (node (lf 2080563215) (lf 94563235029036) (lf 1044953867785797712) (lf 2080563215)) (node (lf 47834058006599) (lf 1134992876326354972) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925315) (lf 138546787237952) (lf 1925315) (lf 1925315)) (node (lf 3449251) (lf 1153059506604736582) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 9002902898769591320590) (lf 4630618117)) (node (lf 130303739125901) (lf 139646433083459) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418185) (lf 12080971828) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091627) (lf 738675560435449868) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 95118293049483) (lf 3309941) (lf 1071946878650286116) (lf 95118293049483)) (node (lf 9002839869819446395028) (lf 11678122030) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 954857684640202796) (lf 1777753) (lf 1777753)) (node (lf 1153054011731837160) (lf 137998776270870) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 47832447049751) (lf 1080949679992627228) (lf 1153022668267192376) (lf 47832447049751)) (node (lf 4094074909) (lf 963862689703706652) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 98961281515572) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345000124) (lf 140747891277872) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 417827) (lf 107214061289518) (lf 1153056753127964752) (lf 417827)) (node (lf 44535120453701) (lf 8855392004271011168284) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 17046683712) (lf 15638241445) (lf 15638241445)) (node (lf 3277079) (lf 140754333728848) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4765048839) (lf 3539279) (lf 1044916484390387732) (lf 4765048839)) (node (lf 91277957943850287122169894) (lf 17046683715) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8929188018558074372242) (lf 918844286421270600) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8855504637150434525356) (lf 1044920335097200652) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7527046286980775231620) (lf 3539325) (lf 9076861025044543668262) (lf 7527046286980775231620)) (node (lf 135801968418983) (lf 116557896908864) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564368585) (lf 954857684640317484) (lf 14564368585) (lf 14564368585)) (node (lf 68727329169461) (lf 90165322481691) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782210711) (lf 1008893184392585246) (lf 134148203872324) (lf 118209782210711)) (node (lf 8523358271) (lf 6715398554930970476572) (lf 8523358271) (lf 8523358271)) (node (lf 1144037465621446814) (lf 138550545711156) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445881521099197104318) (lf 10402529348) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1368103) (lf 1144013269854871604) (lf 1368103) (lf 1368103)) (node (lf 7181295691) (lf 92369580458014) (lf 7181295691) (lf 7181295691)) (node (lf 16040927463) (lf 1080976068271784012) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 1130537662727225452) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13490266247) (lf 3277145) (lf 8707754997987748134934) (lf 13490266247)) (node (lf 1369129474381430828) (lf 810734804009386014) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 990910679573217428) (lf 1376334) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140203773485231) (lf 1130512367651176462) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 783705509597364358) (lf 98965710725172) (lf 118753162035248) (lf 783705509597364358)) (node (lf 12416622761) (lf 13691387980) (lf 12416622761) (lf 12416622761)) (node (lf 1810587) (lf 100067235512366) (lf 1810587) (lf 1810587)) (node (lf 69826975031351) (lf 1130512369261789222) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1286299) (lf 116561320149076) (lf 1098987168514834502) (lf 1286299)) (node (lf 8657575993) (lf 9371756723147742019612) (lf 8657575993) (lf 8657575993)) (node (lf 140752589652184) (lf 117659958689846) (lf 140752589652184) (lf 140752589652184)) (node (lf 141304224686305) (lf 138005219033156) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 11342766245) (lf 548928) (lf 11342766245) (lf 11342766245)) (node (lf 100344237589254090412032012) (lf 900806792127774750) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1621357445551800392) (lf 1144030862041055310) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3211569) (lf 7305649320498383061004) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 738668408778031118) (lf 286739)) (node (lf 59926403964941) (lf 1008918473160097859) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465414) (lf 95668786429998) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 9372081014206750490710) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 3309929) (lf 90165322743844) (lf 13624270987)) (node (lf 64325255864357) (lf 918828891647868972) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441649815) (lf 7822230229749414133804) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129722499121) (lf 137998642053140) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 99516339626131) (lf 107213659275292) (lf 1153022668267094072) (lf 99516339626131)) (node (lf 1466523) (lf 6641539521041959993372) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 116559910174766) (lf 6241755165) (lf 6241755165)) (node (lf 2072701) (lf 118757658394672) (lf 2072701) (lf 2072701))) (node (node (lf 999903581552459926) (lf 1008913530458210348) (lf 1108004263508508752) (lf 999903581552459926)) (node (lf 47834057990151) (lf 7822338307344378200092) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315726437) (lf 14227767360) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 138004279394384) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1155205) (lf 3293511) (lf 6051207677487115059220) (lf 1155205)) (node (lf 1062952877763674276) (lf 14227767363) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12396716465226540220488) (lf 1008906383364194358) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 139104127639725) (lf 85221546786828) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95117487743109) (lf 3277175) (lf 8560262117887677497380) (lf 95117487743109)) (node (lf 31339772796967) (lf 98965710815284) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287332425) (lf 1135001672419377196) (lf 53332287332425) (lf 53332287332425)) (node (lf 140753663525096) (lf 1130534358420930582) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10256777044239291965446) (lf 107213659291678) (lf 9445840952411284226104) (lf 10256777044239291965446)) (node (lf 8389107741) (lf 1144006674798854172) (lf 8389107741) (lf 8389107741)) (node (lf 6376054863) (lf 109963242962996) (lf 6376054863) (lf 6376054863)) (node (lf 70927023792239) (lf 1130512370469748792) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1466531) (lf 11677491246) (lf 9445840970003470270552) (lf 1466531)) (node (lf 57729796874311) (lf 8855401011470265925660) (lf 57729796874311) (lf 57729796874311)) (node (lf 1099008067021611172) (lf 8855355999663247949896) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3391773) (lf 1130537661385048152) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1630343) (lf 3375445) (lf 7305649325995941199894) (lf 1630343)) (node (lf 131403384971407) (lf 783712106733486108) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972254741) (lf 13423149128) (lf 48933972254741) (lf 48933972254741)) (node (lf 1957999) (lf 1071941932861472780) (lf 1957999) (lf 1957999))) (node (node (lf 9961448981879698046982) (lf 3441023) (lf 101160438923312) (lf 9961448981879698046982)) (node (lf 9076653869361651925158) (lf 1179712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 9371900847131911159852) (lf 761939) (lf 761939)) (node (lf 139104664461525) (lf 1130531060825522212) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1515671) (lf 94569274638371) (lf 1062968266563715140) (lf 1515671)) (node (lf 8523341871) (lf 783712102304301084) (lf 8523341871) (lf 8523341871)) (node (lf 70925010280529) (lf 918834384642506806) (lf 70925010280529) (lf 70925010280529)) (node (lf 70927023841377) (lf 118755510911044) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10847144912192639614982) (lf 954863182198366262) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1053954476615417994) (lf 774706001621647390) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577847527) (lf 8855392030659290234956) (lf 16577847527) (lf 16577847527)) (node (lf 3309863) (lf 1130537662861443182) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384581) (lf 3440987) (lf 1107967979624726550) (lf 1384581)) (node (lf 1466419) (lf 86871082909726) (lf 1466419) (lf 1466419)) (node (lf 1098999269854716052) (lf 1080981569588297814) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1080995317913796782) (lf 1062934733740933134) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9731956877) (lf 112159850332227) (lf 134148203872304) (lf 9731956877)) (node (lf 1007677) (lf 117657408553038) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 95662746632238) (lf 1826971) (lf 1826971)) (node (lf 140204310421687) (lf 1044926383417786406) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1286173) (lf 783720904101576748) (lf 8707836089169320017990) (lf 1286173)) (node (lf 581699) (lf 7822239228152575868956) (lf 581699) (lf 581699)) (node (lf 942183) (lf 918844280247222336) (lf 942183) (lf 942183)) (node (lf 141304291786976) (lf 138001997496390) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 12416524453) (lf 918844288233209928) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114897932) (lf 116558836432926) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789388457) (lf 1144031961552699470) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424565) (lf 1152998479011119116) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 8560027918612425900046) (lf 1597573)) (node (lf 59926403915789) (lf 1135019264605519939) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929432590) (lf 963865989043896366) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792478765) (lf 138554572243056) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 42333143932933) (lf 3309933) (lf 891802891542118436) (lf 42333143932933)) (node (lf 134702322573461) (lf 11543904300) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804653068487) (lf 819749694476828716) (lf 135804653068487) (lf 135804653068487)) (node (lf 111225898279995991999184976) (lf 1130533258775068692) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14295474325) (lf 85766403784732) (lf 9076689898154307928120) (lf 14295474325)) (node (lf 2056347) (lf 86871887822876) (lf 2056347) (lf 2056347)) (node (lf 16980386013) (lf 123156980039726) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658288700) (lf 129752774836272) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6509813789) (lf 95668450885678) (lf 1108013059601662032) (lf 6509813789)) (node (lf 98531217821735768159698950) (lf 9371864809538799108124) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852630117) (lf 14362001472) (lf 7852630117) (lf 7852630117)) (node (lf 3162383) (lf 130852286480464) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3440973) (lf 738671708118220820) (lf 11074117765)) (node (lf 1433647) (lf 1135024762163740739) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 112161460944960) (lf 5839167571) (lf 5839167571)) (node (lf 132507057823917) (lf 85221546950668) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112711552868493) (lf 3187075) (lf 91264834207782) (lf 112711552868493)) (node (lf 30239992635415) (lf 900819990696493110) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509781) (lf 109962706092076) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443662515) (lf 1130494776941264932) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546503) (lf 86865915412510) (lf 1062958370958917700) (lf 10671546503)) (node (lf 12684992669) (lf 7527046286976412385308) (lf 12684992669) (lf 12684992669)) (node (lf 6375989279) (lf 9371864822732938641460) (lf 6375989279) (lf 6375989279)) (node (lf 115457138711704186634747966) (lf 1130531062167699512) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10773348927598900822020) (lf 900818892459933748) (lf 9076897092324469669996) (lf 10773348927598900822020)) (node (lf 57730333745221) (lf 123155772080156) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 1008916274136858696) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 1130533264412213352) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3539285) (lf 891795194289455126) (lf 11208417415)) (node (lf 1071952929991475342) (lf 900805697045331996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762089264516544363790356) (lf 954875282463555660) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826438291535) (lf 1153059502712422412) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 96216999387275) (lf 85771571191836) (lf 127550328700976) (lf 96216999387275)) (node (lf 9076653868811560468630) (lf 109960827093064) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 138550008840236) (lf 680011) (lf 680011)) (node (lf 1135041812513980596) (lf 1130534359360454692) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1777813) (lf 107214062026798) (lf 1108013059601662020) (lf 1777813)) (node (lf 17114325175) (lf 95667980976156) (lf 17114325175) (lf 17114325175)) (node (lf 106390194929471084095537232) (lf 12214337590) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 70927023611969) (lf 129752774836292) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 100616656707719) (lf 109955995164736) (lf 100616656707719) (lf 100616656707719)) (node (lf 42336231399437) (lf 95668115193886) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 117661435084876) (lf 16577781927) (lf 16577781927)) (node (lf 3457325) (lf 1153055653616320539) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646737) (lf 3318163) (lf 7305658340891777351716) (lf 1646737)) (node (lf 12282405043) (lf 1144001176435408926) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254343) (lf 15033761888) (lf 65426915254343) (lf 65426915254343)) (node (lf 1974385) (lf 1153059502846640142) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 13087408206) (lf 1099008059235991600) (lf 12013707411)) (node (lf 1007659) (lf 139647641436238) (lf 1007659) (lf 1007659)) (node (lf 2056395) (lf 11677466670) (lf 2056395) (lf 2056395)) (node (lf 1144050111280365750) (lf 1071947981182058534) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 85837127663780156267462668) (lf 810742495423397932) (lf 8781695123058330501190) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 9371765730346996776988) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 112155421147200) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 1130531063107223622) (lf 3195139) (lf 3195139))) (node (node (lf 1044936279962468516) (lf 109964249645128) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 129756131049612) (lf 138549069316126) (lf 129756131049612) (lf 129756131049612)) (node (lf 1080992019110461608) (lf 17046683726) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3424567) (lf 1044912086343778316) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 1044913185855406094) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 117653516173379) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750412361) (lf 900818892795478068) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722466349) (lf 129752774959212) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9887797121270128132100) (lf 3408241) (lf 9002902910864219226148) (lf 9887797121270128132100)) (node (lf 134702322458773) (lf 918829991159496750) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571222) (lf 9371765739143089799212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419363565) (lf 137998776008726) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 99516339626117) (lf 107212853329948) (lf 1062950674377605176) (lf 99516339626117)) (node (lf 4362575917) (lf 92369446240284) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 9372080992216517935150) (lf 14832803997) (lf 14832803997)) (node (lf 141304224653501) (lf 134150821412912) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 158336117375006) (lf 918829986596020270) (lf 1153051255569743952) (lf 158336117375006)) (node (lf 1035937878814244998) (lf 10469621788) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564517) (lf 16107044928) (lf 7852564517) (lf 7852564517)) (node (lf 3195157) (lf 138005084799056) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617368583) (lf 3408207) (lf 1044916484390289428) (lf 2617368583)) (node (lf 61026184060967) (lf 1144037459110920259) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309199059) (lf 131952670539840) (lf 16309199059) (lf 16309199059)) (node (lf 139104127590573) (lf 85221547048972) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6346382602072256233604) (lf 3416479) (lf 9076689888258703278118) (lf 6346382602072256233604)) (node (lf 93696104730989123407855654) (lf 12214992950) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272279) (lf 8855355984270085161004) (lf 15101272279) (lf 15101272279)) (node (lf 9224480056519836713138) (lf 90170355908644) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615985488019) (lf 86866653634590) (lf 118753162035268) (lf 100615985488019)) (node (lf 1564735) (lf 8855211860285916020764) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 117659824472116) (lf 15101321375) (lf 15101321375)) (node (lf 141304358953199) (lf 1153059505665212472) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125906229502117) (lf 963869282075697204) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638143177) (lf 139648446742556) (lf 15638143177) (lf 15638143177)) (node (lf 7449927719) (lf 123158724870216) (lf 7449927719) (lf 7449927719)) (node (lf 3178789) (lf 1130538761970434152) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11342585991) (lf 3473751) (lf 82468741349398) (lf 11342585991)) (node (lf 35737416622125) (lf 10470162460) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400518164) (lf 1135019267558703180) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192090799) (lf 85221681168398) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96217938911371) (lf 107213927612460) (lf 972886377069330480) (lf 96217938911371)) (node (lf 171528109367350) (lf 13422952520) (lf 171528109367350) (lf 171528109367350)) (node (lf 1827037) (lf 819750793988456494) (lf 1827037) (lf 1827037)) (node (lf 2023543) (lf 91269867372582) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 112161460944931) (lf 972886377069412422) (lf 1269787)) (node (lf 1144019320927797406) (lf 7527082315773431414812) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123709958095064) (lf 112162400469046) (lf 123709958095064) (lf 123709958095064)) (node (lf 70926084087873) (lf 134148203773979) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 8486285992611741450374) (lf 116553870237760) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928820162573) (lf 86866653610014) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960349040712) (lf 138552156323916) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457327) (lf 1153059509825962102) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1138699) (lf 3514795) (lf 90165322580004) (lf 1138699)) (node (lf 16308953267) (lf 11275468864) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 1144052855092527228) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129856946225) (lf 85222083657748) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7748434236364146507923) (lf 131951059927107) (lf 1153056753127964720) (lf 7748434236364146507923)) (node (lf 1548459) (lf 14362476630) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 7896107279136445759534) (lf 6510321749) (lf 6510321749)) (node (lf 9372058511608756486326) (lf 1153059504457252902) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 990895282651873428) (lf 900827139401121836) (lf 9076861042636729712710) (lf 990895282651873428)) (node (lf 97926681079912863791333380) (lf 954848888547180572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 116553870327872) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 1071965571220619334) (lf 3285391) (lf 3285391))) (node (node (lf 11611234443) (lf 1135017065582231619) (lf 11611234443) (lf 11611234443)) (node (lf 44535523139655) (lf 94569274802220) (lf 44535523139655) (lf 44535523139655)) (node (lf 1080992018976014504) (lf 138552693194836) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3211577) (lf 1062926485121794060) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 286725) (lf 3473723) (lf 6125057700878335901710) (lf 286725)) (node (lf 26941055131661) (lf 954875276826345539) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028197556295) (lf 963864889532268588) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943819) (lf 9372026971011221946454) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 3211625) (lf 8560118002699601379364) (lf 11476770955)) (node (lf 64325255864371) (lf 810742500590780460) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441748167) (lf 95669054717996) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129722695761) (lf 137998641954836) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537312403) (lf 138548129792067) (lf 1071957873766465592) (lf 10537312403)) (node (lf 1564827) (lf 16912613500) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 112161863598126) (lf 8389369941) (lf 8389369941)) (node (lf 2089211) (lf 138001997414448) (lf 2089211) (lf 2089211))) (node (node (lf 86441664369572064459407374) (lf 107213927071788) (lf 1062968266563715152) (lf 86441664369572064459407374)) (node (lf 56630151028807) (lf 1144000075715313692) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925283) (lf 139646433083456) (lf 1925283) (lf 1925283)) (node (lf 3482023) (lf 118757658394704) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 1098956382189256718) (lf 2483200005)) (node (lf 130304812884133) (lf 963886874261880899) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192781) (lf 100066832941110) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873101) (lf 1130493675819008012) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112710479093899) (lf 3162487) (lf 1098968476817162276) (lf 112710479093899)) (node (lf 9002857884217955877012) (lf 1135002773273673774) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 963864884029161516) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507124990184) (lf 1130522263792844822) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10256632915856606773254) (lf 10469269532) (lf 9076861034940148318264) (lf 10256632915856606773254)) (node (lf 8389107765) (lf 1080956280015552540) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 963869282075672628) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513899808129212) (lf 140754333728816) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1351843) (lf 954858784151855150) (lf 8781695132953935151192) (lf 1351843)) (node (lf 48933166964805) (lf 116558702215196) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 1144052852273938496) (lf 16443613413) (lf 16443613413)) (node (lf 3293463) (lf 1130531064315183192) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1171591) (lf 3178833) (lf 1098959680724140052) (lf 1171591)) (node (lf 91277957943850287122169870) (lf 1144052852273938499) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1744981) (lf 109962437705800) (lf 1744981) (lf 1744981)) (node (lf 9298240007368015970476) (lf 1130531059214909452) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7527046286980976582788) (lf 3359103) (lf 9076897053841562697766) (lf 7527046286980976582788)) (node (lf 135801968418967) (lf 117657408553024) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101272265) (lf 11543363628) (lf 15101272265) (lf 15101272265)) (node (lf 13724904574675183108148) (lf 90170356006948) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1237141) (lf 1080950779504255006) (lf 135247849717828) (lf 1237141)) (node (lf 4228309039) (lf 783712101364776988) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 139650057355316) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 16844980292) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10846928735012479320070) (lf 100066497396790) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5302214667) (lf 918826693564137502) (lf 5302214667) (lf 5302214667)) (node (lf 16577798375) (lf 13690847308) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 1108015261108060268) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1187973) (lf 3293529) (lf 972859988790345750) (lf 1187973)) (node (lf 1369155862660497452) (lf 86871082795038) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 9003002018649834406036) (lf 1080980470076670036) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203773452463) (lf 85221681266702) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 783713206245908618) (lf 9664225344) (lf 127550328799280) (lf 783713206245908618)) (node (lf 499763) (lf 1135019265948090444) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 9371765740242601426990) (lf 1827027) (lf 1827027)) (node (lf 13798732086116386390070) (lf 91269867634726) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1302683) (lf 131952670539811) (lf 1107994367903793222) (lf 1302683)) (node (lf 8657575985) (lf 819740898383806492) (lf 8657575985) (lf 8657575985)) (node (lf 843877) (lf 131953610063926) (lf 843877) (lf 843877)) (node (lf 141304291885296) (lf 140746078847003) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 12416524455) (lf 138546787147840) (lf 12416524455) (lf 12416524455)) (node (lf 100344827885064449117683724) (lf 109961766567966) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1621357445551784008) (lf 1080981565829988430) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3244337) (lf 738667310071709708) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 7305649321597894688782) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 1008918479804039244) (lf 26941055082509) (lf 26941055082509)) (node (lf 100948774286038799349235726) (lf 900815594260594734) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930667) (lf 131956428636256) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 972867685371641892) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 94567664304172) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415255) (lf 98967589650476) (lf 135804250415255) (lf 135804250415255)) (node (lf 70926084153393) (lf 1130522263658627092) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 117108525670547) (lf 878296495806578716) (lf 891813886658396216) (lf 117108525670547)) (node (lf 2056371) (lf 711654507326717980) (lf 2056371) (lf 2056371)) (node (lf 8389369885) (lf 117659421818926) (lf 8389369885) (lf 8389369885)) (node (lf 70926889558125) (lf 138003205521456) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 999903581552459918) (lf 11543273516) (lf 1062977062656868432) (lf 999903581552459918)) (node (lf 98531217821735768226848834) (lf 7896125283639350624284) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852597349) (lf 1135023662652096576) (lf 7852597349) (lf 7852597349)) (node (lf 3195149) (lf 129752774836304) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1220741) (lf 3342663) (lf 6789140490831622602772) (lf 1220741)) (node (lf 1062944631225090188) (lf 1135023662652096579) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716473473078771784) (lf 12215189558) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 130307900154029) (lf 137998104920076) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112709673787525) (lf 3309943) (lf 9076770951952484466724) (lf 112709673787525)) (node (lf 31339772698647) (lf 12080775220) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691792317210438565960) (lf 1144008871808335916) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 7986913395) (lf 1107970730551590934) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671546515) (lf 774706001822973982) (lf 108857020432452) (lf 10671546515)) (node (lf 12685058221) (lf 6420241642551826022428) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 9371846808334429126708) (lf 8523604055) (lf 8523604055)) (node (lf 69826975227999) (lf 101165472284728) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1351717) (lf 1135002771931029550) (lf 9076861061328427384936) (lf 1351717)) (node (lf 57730333745223) (lf 117658213859356) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 112163608428616) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 1130538760896692312) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134610055) (lf 3391829) (lf 738672807629848598) (lf 10134610055)) (node (lf 131403384938639) (lf 810733704497758236) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610133) (lf 1135017068535447624) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826572574799) (lf 1130534357749841932) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9961593097067773902854) (lf 3473791) (lf 108856349327408) (lf 9961593097067773902854)) (node (lf 9076653869361651925142) (lf 138548129792064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 117659287601196) (lf 761931) (lf 761931)) (node (lf 139104664461493) (lf 1062939682415673380) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1777815) (lf 94569275613228) (lf 1098997064119550020) (lf 1777815)) (node (lf 8523341855) (lf 7822203199355556839452) (lf 8523341855) (lf 8523341855)) (node (lf 6510288977) (lf 100060793143350) (lf 6510288977) (lf 6510288977)) (node (lf 70927023841345) (lf 138003205521476) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 88859811120685952352403462) (lf 1008906378532118582) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 8855211861385427648542) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 116561923440716) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 1130538762373087342) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1646725) (lf 3473755) (lf 9076861016248450646038) (lf 1646725)) (node (lf 3691421747) (lf 954849992085504030) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 14362673238) (lf 1761367) (lf 1761367)) (node (lf 1144046262788374702) (lf 1130533258372415502) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 9731948684) (lf 112163273441356) (lf 135247849717808) (lf 9731948684)) (node (lf 516139) (lf 131951059927118) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 954858784151830574) (lf 1728715) (lf 1728715)) (node (lf 140204310323415) (lf 1130531060959739942) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1946329101) (lf 783720897659125804) (lf 8781623065464292442182) (lf 1946329101)) (node (lf 614467) (lf 7896026204447548293148) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 109956397858880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304157569248) (lf 972886381565771846) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 128105521160357) (lf 109956397858851) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886871693) (lf 117658348077086) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108474212521) (lf 15033172046) (lf 128108474212521) (lf 128108474212521)) (node (lf 3473717) (lf 9445561705045130936332) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 8781388847497343172622) (lf 1138823)) (node (lf 90671650296583557193433100) (lf 1144026466477916236) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523156041) (lf 1144009974139043886) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722662989) (lf 139654083887216) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 42334217805837) (lf 3162479) (lf 7969885242734605287460) (lf 42334217805837)) (node (lf 101716973625493) (lf 1135001673762045996) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 7527091331768779194412) (lf 135804116066455) (lf 135804116066455)) (node (lf 111225898279995991998988336) (lf 1130537656821645332) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12147925125) (lf 918820090991370268) (lf 9445624779629170049080) (lf 12147925125)) (node (lf 9224227824150015983770) (lf 774711505353801756) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101304989) (lf 131953073193006) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672121417788) (lf 138004547862576) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6510092319) (lf 107214061174830) (lf 1071986461069115472) (lf 6510092319)) (node (lf 127008023060679) (lf 954848888547295260) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693637) (lf 1135024762163740736) (lf 7315693637) (lf 7315693637)) (node (lf 3211535) (lf 130850138996816) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 828743700665794580) (lf 11074183301)) (node (lf 26941189349415) (lf 1144031961552699459) (lf 26941189349415) (lf 26941189349415)) (node (lf 7718215763) (lf 11274928192) (lf 7718215763) (lf 7718215763)) (node (lf 139104396091597) (lf 137998105083916) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 95118293049477) (lf 3219847) (lf 7305739406784581795878) (lf 95118293049477)) (node (lf 65424633258023) (lf 918834389206007862) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441764553) (lf 918828887218683948) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577880275) (lf 90170355744804) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282224791) (lf 900806791725080606) (lf 1098987168514752580) (lf 12282224791)) (node (lf 16980091053) (lf 774704903049543708) (lf 16980091053) (lf 16980091053)) (node (lf 8523603999) (lf 12080234548) (lf 8523603999) (lf 8523603999)) (node (lf 115457138711704186634616894) (lf 1130533261190987832) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 99517413531813) (lf 918833290969448500) (lf 9445840982098098176110) (lf 99517413531813)) (node (lf 57730333810761) (lf 131951865233436) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274535) (lf 116561655005256) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 1071984265065775208) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 82468741185558) (lf 13355901063)) (node (lf 1071961176664260750) (lf 918820095554846748) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632852) (lf 1008918477992099916) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826438094895) (lf 738675560569667598) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 87420906365063) (lf 86871082819614) (lf 135247849619504) (lf 87420906365063)) (node (lf 1515577) (lf 963880281084444744) (lf 1515577) (lf 1515577)) (node (lf 1007691) (lf 139649520484396) (lf 1007691) (lf 1007691)) (node (lf 1135041812513849524) (lf 1130537657895387172) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14564139157) (lf 13087604800) (lf 1108015258624950340) (lf 14564139157)) (node (lf 12819226783) (lf 9371729701549977747484) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490649) (lf 1144014369366474806) (lf 141302345490649) (lf 141302345490649)) (node (lf 70926889525345) (lf 138004547862596) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 100617059360903) (lf 112155286855744) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710733) (lf 810734798640676894) (lf 59928551710733) (lf 59928551710733)) (node (lf 15503777959) (lf 123158993305676) (lf 15503777959) (lf 15503777959)) (node (lf 3506477) (lf 1153055653616377972) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13490266257) (lf 3375457) (lf 747687703466000420) (lf 13490266257)) (node (lf 12148170899) (lf 94569275457580) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 16107503728) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856946281) (lf 738675560972320788) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 116557896908867) (lf 1108015258624950320) (lf 12013723795)) (node (lf 94905178124558540946620442) (lf 1080980468466057300) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 1144009971319963694) (lf 1663131) (lf 1663131)) (node (lf 1144050111280234678) (lf 1130534359494672422) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 121506572181645) (lf 94562496806956) (lf 9003056051943247773766) (lf 121506572181645)) (node (lf 1728707) (lf 900805692213428252) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 954875276826345536) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 1062958374113345606) (lf 3219847) (lf 3219847))) (node (node (lf 1400875) (lf 954873077803057219) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 139648580960286) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8855486620552901755048) (lf 1144052852273938510) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473719) (lf 891789697402585100) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1089541) (lf 3260741) (lf 1107963581578117134) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 123151745400899) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843434569) (lf 98967321428020) (lf 62127843434569) (lf 62127843434569)) (node (lf 68726792233005) (lf 698136016963354636) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86321394720907) (lf 3457393) (lf 972867685371740196) (lf 86321394720907)) (node (lf 6936804533563976614036) (lf 95667175931950) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 900814488306450476) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303419363561) (lf 1130504671606538262) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 117108525670533) (lf 954848888547205148) (lf 1071957873766563896) (lf 117108525670533)) (node (lf 4362575901) (lf 900812294920405020) (lf 4362575901) (lf 4362575901)) (node (lf 16980353229) (lf 819754092523339828) (lf 16980353229) (lf 16980353229)) (node (lf 139104664395965) (lf 138005084799024) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 303139) (lf 918841538044854318) (lf 1108016358136594512) (lf 303139)) (node (lf 8486466154191170060422) (lf 1134992876326469660) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 1135039055815114816) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 135247849717787) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764852231) (lf 3440975) (lf 1098959680724041748) (lf 4764852231)) (node (lf 61026184060943) (lf 16107044931) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 1376320) (lf 14295916691) (lf 14295916691)) (node (lf 139104127393965) (lf 137998105182220) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7526974222789667537028) (lf 3441021) (lf 1062940778772955174) (lf 7526974222789667537028)) (node (lf 93696104730989123407855638) (lf 109960827043904) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384969) (lf 112161729380396) (lf 14564384969) (lf 14564384969)) (node (lf 2007157) (lf 137999715696676) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532435) (lf 107212987547678) (lf 127550328799300) (lf 118208171532435)) (node (lf 4362592311) (lf 94568469331996) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 9371909858729212428340) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106334) (lf 108862053597252) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6641602578041397330052) (lf 1008905279020490804) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127557845983430) (lf 9372080982320913285148) (lf 127557845983430) (lf 127557845983430)) (node (lf 7986798663) (lf 131954818023496) (lf 7986798663) (lf 7986798663)) (node (lf 3195173) (lf 1153059508886437992) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13490069639) (lf 3490135) (lf 1044917583901917206) (lf 13490069639)) (node (lf 62125695688749) (lf 1144000076923781148) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704738771155) (lf 1144026466813460556) (lf 134704738771155) (lf 134704738771155)) (node (lf 140203907735783) (lf 78073580519438) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 96217938911367) (lf 95668451541038) (lf 1044943972181000240) (lf 96217938911367)) (node (lf 171528109367348) (lf 112159850348620) (lf 171528109367348) (lf 171528109367348)) (node (lf 1810643) (lf 7379517380278345973806) (lf 1810643) (lf 1810643)) (node (lf 69826975260759) (lf 137999849750566) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 237595) (lf 112163273637964) (lf 1044943972181082182) (lf 237595)) (node (lf 8657575999) (lf 810733700068573212) (lf 8657575999) (lf 8657575999)) (node (lf 1153045214564942040) (lf 12214452278) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304359002353) (lf 134148673929284) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8486322021408760414342) (lf 117653516083264) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59929625468997) (lf 954849988058808350) (lf 59929625468997) (lf 59929625468997)) (node (lf 1621357445551800420) (lf 139651667968076) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3506479) (lf 6051171644292049518604) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1006739467) (lf 3162467) (lf 828752495953510436) (lf 1006739467)) (node (lf 16308920467) (lf 112161461502028) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151174) (lf 783720897457799212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856913489) (lf 137998641790996) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 131954482741360) (lf 891813885987291192) (lf 1220629)) (node (lf 1548443) (lf 15033565280) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 8855337970971087274030) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 101165472088112) (lf 2056315) (lf 2056315))) (node (node (lf 990895282651873420) (lf 918828892922937388) (lf 9076870049835984470086) (lf 990895282651873420)) (node (lf 97926681115941660810297348) (lf 963856087936139292) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 117653516173376) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 1130534361642156102) (lf 3293443) (lf 3293443))) (node (node (lf 11745452171) (lf 1144024264971190339) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806795) (lf 900814494748966956) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449976939) (lf 139652204838996) (lf 7449976939) (lf 7449976939)) (node (lf 3277113) (lf 1098955282677628940) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 548871) (lf 3506491) (lf 738668407435853838) (lf 548871)) (node (lf 59926672416811) (lf 954875284275494988) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028197556239) (lf 1080958479844114476) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943787) (lf 138552827412566) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 3228009) (lf 8781478931584518651940) (lf 13624254603)) (node (lf 29140480991253) (lf 94567664189484) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610110881991) (lf 810742495222071340) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129722695729) (lf 891797948303196180) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12147925139) (lf 139647641436227) (lf 1098979471933341752) (lf 12147925139)) (node (lf 2056383) (lf 17046831230) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 963865983540903982) (lf 6241820701) (lf 6241820701)) (node (lf 2056435) (lf 10402529328) (lf 2056435) (lf 2056435))) (node (node (lf 855771350710796430) (lf 954857684640227372) (lf 1071975465952673872) (lf 855771350710796430)) (node (lf 43435608825863) (lf 109961632350236) (lf 43435608825863) (lf 43435608825863)) (node (lf 8929278100447367282850) (lf 963886874261880896) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3514795) (lf 138003205521488) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 1107963581578215438) (lf 4630683653)) (node (lf 130303739076749) (lf 1008922871206674499) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 900819992307105846) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057873069) (lf 747682759690207244) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112711552835723) (lf 3211639) (lf 1107975676206120996) (lf 112711552835723)) (node (lf 9002857885867424645268) (lf 98965710700596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106603593) (lf 1080958476085624876) (lf 48934106603593) (lf 48934106603593)) (node (lf 140753663541484) (lf 1130531059885998102) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10256777031044682629126) (lf 10469531676) (lf 9076897063737167347768) (lf 10256777031044682629126)) (node (lf 4094009373) (lf 11275567132) (lf 4094009373) (lf 4094009373)) (node (lf 6510338127) (lf 12080119860) (lf 6510338127) (lf 6510338127)) (node (lf 9335178535360133824700) (lf 101165472186424) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1368227) (lf 963865983540813870) (lf 9076861052532334362712) (lf 1368227)) (node (lf 57729259987013) (lf 9298113862040845713436) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 918844280381472840) (lf 15906676901) (lf 15906676901)) (node (lf 3326231) (lf 1130533263338471512) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1237127) (lf 3211601) (lf 9076861015148939018260) (lf 1237127)) (node (lf 91277957943849737030778894) (lf 711654512695427100) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48933972369477) (lf 954873083440300104) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298226494919463764140) (lf 1062934733606715404) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171471) (lf 3383707) (lf 101159633616944) (lf 1171471)) (node (lf 135801968320663) (lf 123154966773824) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627905638600) (lf 1144008871808450604) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 139104664576213) (lf 90168208523300) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416376981) (lf 10603749406) (lf 140746078945348) (lf 12416376981)) (node (lf 8523341879) (lf 7379481341585722294300) (lf 8523341879) (lf 8523341879)) (node (lf 6510338137) (lf 9372080995515052818484) (lf 6510338137) (lf 6510338137)) (node (lf 2105473) (lf 118753161936923) (lf 2105473) (lf 2105473))) (node (node (lf 10847144912193109418018) (lf 918834384642531382) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15772262603) (lf 11275583518) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 7896161338824648720460) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 1130538762238869612) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11342585989) (lf 3359067) (lf 1044917583902015510) (lf 11342585989)) (node (lf 1369155863667154990) (lf 900806796556959774) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1098997070630109332) (lf 14228455508) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1144046262788374758) (lf 1044920335231418382) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 783713206245908614) (lf 109960827043907) (lf 129749620490288) (lf 783713206245908614)) (node (lf 499755) (lf 1144026465202847820) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 900815587818078254) (lf 1827019) (lf 1827019)) (node (lf 13798700558169410289718) (lf 137999850012710) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1269907) (lf 1376419) (lf 1153030364848586822) (lf 1269907)) (node (lf 96718788228421268288241712) (lf 7527091322972686172188) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 942181) (lf 138550679928886) (lf 942181) (lf 942181)) (node (lf 141304291885280) (lf 140754333728836) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 128105521160359) (lf 139646432993344) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939109294114947084) (lf 112160789856286) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404873) (lf 14362001486) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375413) (lf 7969732107153134878732) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 738668409583337486) (lf 1106053)) (node (lf 59926672416805) (lf 13690830915) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364581849158054887438) (lf 918829992770109486) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129722712141) (lf 138553498501216) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1155085) (lf 3195245) (lf 1044925280483311652) (lf 1155085)) (node (lf 64324987297813) (lf 954857688666898476) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 9297969755648862617644) (lf 135804116164807) (lf 135804116164807)) (node (lf 62129454063665) (lf 1130531059751780372) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10537312389) (lf 783715955829489692) (lf 7969885253729721565240) (lf 10537312389)) (node (lf 1400987) (lf 711654508266242076) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 9298122879135705120814) (lf 15101305045) (lf 15101305045)) (node (lf 68727329366077) (lf 127553751547952) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8191210140077751713934) (lf 13087637548) (lf 1071984262045827152) (lf 8191210140077751713934)) (node (lf 98531217785703672605851654) (lf 112160655638556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 1144030862041055296) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 138004547862608) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1351813) (lf 3375437) (lf 738671707312914452) (lf 1351813)) (node (lf 1062952877763674252) (lf 1144030862041055299) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12396716473473078755400) (lf 1135007172930797622) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091621) (lf 828747552983023628) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95118293082253) (lf 3342711) (lf 8781695104366632828964) (lf 95118293082253)) (node (lf 65424767508519) (lf 1135006071808557108) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549287205854937160) (lf 7527172396562072010796) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16577896691) (lf 1153059503383511062) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 878296495940796446) (lf 972886377069330500) (lf 12282159251)) (node (lf 12685058205) (lf 6715389547731715719196) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 112162266251316) (lf 6376054815) (lf 6376054815)) (node (lf 69826975227967) (lf 138001057972280) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10773348927599370608674) (lf 1144009971319988270) (lf 9076897090125446414440) (lf 10773348927599370608674)) (node (lf 48933703852101) (lf 9298122869240100470812) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449944167) (lf 9371864833728054919240) (lf 7449944167) (lf 7449944167)) (node (lf 3473693) (lf 1153059507812696152) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 7969732112650693017622) (lf 11208351879)) (node (lf 855780147877691534) (lf 819740903752515612) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 1144024267790205000) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826572574767) (lf 1130537656284774412) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9961593105863866925062) (lf 3506559) (lf 5369266224) (lf 9961593105863866925062)) (node (lf 9076626847213796245654) (lf 139647641436224) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761883) (lf 123156845821996) (lf 761883) (lf 761883)) (node (lf 139104664330421) (lf 1130533259848810532) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14564139159) (lf 107213927809068) (lf 1062977062656868420) (lf 14564139159)) (node (lf 12819292335) (lf 7895990175650529263644) (lf 12819292335) (lf 12819292335)) (node (lf 8657838169) (lf 954863182198341686) (lf 8657838169) (lf 8657838169)) (node (lf 70927023743073) (lf 127553751547972) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 100617059377319) (lf 12214362166) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388921925) (lf 94568603549726) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911015) (lf 9298113888429124780108) (lf 16040911015) (lf 16040911015)) (node (lf 3375405) (lf 1153059509289091182) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13490266245) (lf 3490139) (lf 9076897045045469675542) (lf 13490266245)) (node (lf 3691405331) (lf 1008893187614048286) (lf 3691405331) (lf 3691405331)) (node (lf 48934106587159) (lf 1135024765116842070) (lf 48934106587159) (lf 48934106587159)) (node (lf 1144046262788341934) (lf 1071941932995690510) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1543675923) (lf 10939924558) (lf 140746078945328) (lf 1543675923)) (node (lf 516123) (lf 1179726) (lf 516123) (lf 516123)) (node (lf 2056403) (lf 963865983540789294) (lf 2056403) (lf 2056403)) (node (lf 140204310192311) (lf 1062940781927301158) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 4093878293) (lf 878297596391964716) (lf 9002983994349209714758) (lf 4093878293)) (node (lf 680003) (lf 100066027552796) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 954873077803057216) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 1130522267014070342) (lf 3162371) (lf 3162371))) (node (node (lf 15637749925) (lf 109962102161480) (lf 15637749925) (lf 15637749925)) (node (lf 129757137707210) (lf 123155906297886) (lf 129757137707210) (lf 129757137707210)) (node (lf 132506789159081) (lf 16107044942) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522869) (lf 891789696731480076) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 9076536752677232869390) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 1144026463994478659) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750412365) (lf 819754099502661684) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930637) (lf 139654889193596) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887652997285959254020) (lf 3285391) (lf 8560181053094384680996) (lf 9887652997285959254020)) (node (lf 134702591025317) (lf 95667175817262) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 819749695416352812) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 111225898279995991730552880) (lf 1153059503249293332) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14295408773) (lf 918841536836894748) (lf 972878680488017976) (lf 14295408773)) (node (lf 1548349) (lf 783718704608559132) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 138550143057966) (lf 14832804045) (lf 14832804045)) (node (lf 114852565098911132447113276) (lf 130852286480432) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6510092317) (lf 900815593925050414) (lf 1099008059235991632) (lf 6510092317)) (node (lf 1035945575462789314) (lf 963856087936253980) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693605) (lf 1144031961552699456) (lf 7315693605) (lf 7315693605)) (node (lf 3244303) (lf 138004682096720) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3490125) (lf 891794094777991188) (lf 1105927)) (node (lf 61026184060971) (lf 15033172035) (lf 61026184060971) (lf 61026184060971)) (node (lf 5704933395) (lf 116559507521600) (lf 5704933395) (lf 5704933395)) (node (lf 139104396091565) (lf 891797947766325260) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112710479093893) (lf 3375485) (lf 828753596270444582) (lf 112710479093893)) (node (lf 34638307581975) (lf 100065222443062) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384981) (lf 7822338316140471222316) (lf 14564384981) (lf 14564384981)) (node (lf 16577880243) (lf 137999715532836) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429708439) (lf 918821190502998046) (lf 1107994367903711300) (lf 14429708439)) (node (lf 16980091037) (lf 7822194192156302082076) (lf 16980091037) (lf 16980091037)) (node (lf 15101321431) (lf 1135006070466002996) (lf 15101321431) (lf 15101321431)) (node (lf 115457138711704186097745982) (lf 1130537659237564472) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 99517145063557) (lf 918833285130903604) (lf 99517145063557) (lf 99517145063557)) (node (lf 14564270279) (lf 9372026939125384740892) (lf 14564270279) (lf 14564270279)) (node (lf 7986864231) (lf 8265105225299742343240) (lf 7986864231) (lf 7986864231)) (node (lf 3178785) (lf 1130534363923857512) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13356032135) (lf 3408215) (lf 7305739397988488773654) (lf 13356032135)) (node (lf 1071961176664227982) (lf 85771571281948) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974708232082422267924) (lf 1080976072030158924) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 110621361578709332567834702) (lf 747682759824424974) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 96216999387271) (lf 13087604880) (lf 140746078847024) (lf 96216999387271)) (node (lf 35737953558581) (lf 1008916277358231624) (lf 35737953558581) (lf 35737953558581)) (node (lf 614427) (lf 9372080991117006307372) (lf 614427) (lf 614427)) (node (lf 1103514964915290292) (lf 1130538757407031332) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1777849) (lf 109962438402120) (lf 1108016358136594500) (lf 1777849)) (node (lf 17114325167) (lf 6715425576528734748700) (lf 17114325167) (lf 17114325167)) (node (lf 141302345474265) (lf 7896107283534492270646) (lf 141302345474265) (lf 141302345474265)) (node (lf 70926889525313) (lf 130852286480452) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 127005875364007) (lf 112163272884288) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162629) (lf 98966650126366) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 131955086458956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522861) (lf 1153059509691744372) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646761) (lf 3408225) (lf 828752495148138532) (lf 1646761)) (node (lf 16308936883) (lf 95668787085358) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254295) (lf 16912810108) (lf 65426915254295) (lf 65426915254295)) (node (lf 70926084202605) (lf 1130493676355878932) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14161207443) (lf 117657408552995) (lf 1153051255569743920) (lf 14161207443)) (node (lf 1564861) (lf 14228258900) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 7527172397661583638574) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1112522164304265398) (lf 1130537658029604902) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 846763051944411276) (lf 107213926957100) (lf 9076843028238220197958) (lf 846763051944411276)) (node (lf 46734412161093) (lf 918820090991345692) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 963882476215304256) (lf 1876131) (lf 1876131)) (node (lf 3227907) (lf 1130533262130511942) (lf 3227907) (lf 3227907))) (node (node (lf 3154485291) (lf 13423108168) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472097464460) (lf 783720904437121068) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1049465172316979368) (lf 117661971955796) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3506487) (lf 8707754992490189996044) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1409392645) (lf 3293509) (lf 891790796914212878) (lf 1409392645)) (node (lf 90673421238059478307602444) (lf 639043) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62128917192783) (lf 954862088324022324) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016824881924623630630956) (lf 698139315498287116) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 95117487743115) (lf 3482023) (lf 1044925280483409956) (lf 95117487743115)) (node (lf 9002857885867424759972) (lf 954858788178526254) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061472918) (lf 918828887084367916) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303419347177) (lf 137998776172566) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7822230220957683957892) (lf 963856087936163868) (lf 1098979471933440056) (lf 7822230220957683957892)) (node (lf 8389140541) (lf 918826693429919772) (lf 8389140541) (lf 8389140541)) (node (lf 14832738461) (lf 100067638165556) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345131228) (lf 135250333057072) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 319523) (lf 95668451000366) (lf 1153052355081388112) (lf 319523)) (node (lf 1035945575395639430) (lf 1144000075715428380) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709733) (lf 1144046255204073536) (lf 15906709733) (lf 15906709733)) (node (lf 3162391) (lf 138005219033168) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617434119) (lf 3457359) (lf 891794095449096212) (lf 2617434119)) (node (lf 25841409253391) (lf 1135039055815114819) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 138549740404800) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007368016167116) (lf 972862741059141644) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7527046280383705464964) (lf 3473789) (lf 1071947978161913894) (lf 7527046280383705464964)) (node (lf 101717107859607) (lf 112159850332224) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622493385) (lf 9298077842039919706156) (lf 123709622493385) (lf 123709622493385)) (node (lf 68727329415253) (lf 891802896575283236) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 100615985488007) (lf 954849988058832926) (lf 129749620490308) (lf 100615985488007)) (node (lf 4362592303) (lf 9297933718055750565916) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 123157382692916) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099734106302) (lf 108859906113604) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8412490009117514285188) (lf 1080962874132160564) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 783718704742776862) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 138551887888456) (lf 7986798631) (lf 7986798631)) (node (lf 3227941) (lf 1071986464089030764) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384583) (lf 3178841) (lf 891795194960723990) (lf 1384583)) (node (lf 62126769446959) (lf 92369581113374) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704738771093) (lf 117659019165774) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192058031) (lf 137998239301646) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6420178585566483398790) (lf 95667175841838) (lf 1098987168514752560) (lf 6420178585566483398790)) (node (lf 12416639157) (lf 954875280852942924) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 7896026214343152943150) (lf 1810635) (lf 1810635)) (node (lf 69826975260727) (lf 91269867536422) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 253979) (lf 11274928163) (lf 1062958370958999622) (lf 253979)) (node (lf 4362543153) (lf 7896017197248293535772) (lf 4362543153) (lf 4362543153)) (node (lf 140752589668572) (lf 116560447045686) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304359002337) (lf 138005084799044) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8486322024707295297670) (lf 123151745310784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551661581) (lf 1080950779504230430) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282160193960349040712) (lf 9372081008709192351820) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522863) (lf 6051207673089068548108) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2885804043) (lf 3195235) (lf 7305739405685070168100) (lf 2885804043)) (node (lf 8929043885775664726162) (lf 131952670802032) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103366625961301253300994070) (lf 7379481350381815316524) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129856913457) (lf 1130504671472320532) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801187861) (lf 1335440) (lf 101160439021624) (lf 46732801187861)) (node (lf 2056381) (lf 16107307120) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 109962840309806) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 10402431024) (lf 1024123) (lf 1024123))) (node (node (lf 8117414155484147122316) (lf 918828887084392492) (lf 9076897071433748742214) (lf 8117414155484147122316)) (node (lf 97926681115943859833552900) (lf 1080949679992602652) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 131948912164928) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 1130537660177088582) (lf 3318163) (lf 3318163))) (node (node (lf 15772016811) (lf 112161125417036) (lf 15772016811) (lf 15772016811)) (node (lf 61028331806791) (lf 918828893258481708) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040960235) (lf 9372081013107238862932) (lf 16040960235) (lf 16040960235)) (node (lf 3309881) (lf 9076861010750892507148) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 155659) (lf 3522875) (lf 6789140487533087719438) (lf 155659)) (node (lf 24741897609229) (lf 963882476215304259) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197523471) (lf 819750800967778350) (lf 61028197523471) (lf 61028197523471)) (node (lf 9224444023324234301610) (lf 139652339056726) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 3260777) (lf 891802890871013412) (lf 11476787339)) (node (lf 31339638464533) (lf 900814493138354220) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 7527082324569524437036) (lf 135804250415303) (lf 135804250415303)) (node (lf 70926084186161) (lf 85222083919892) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14295408787) (lf 92369916755996) (lf 1107986671322300472) (lf 14295408787)) (node (lf 1466539) (lf 1144052853481914492) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 11677581358) (lf 8389369933) (lf 8389369933)) (node (lf 2056427) (lf 16844980272) (lf 2056427) (lf 2056427))) (node (node (lf 999886538786652302) (lf 1008900880973979692) (lf 1098997064119550032) (lf 999886538786652302)) (node (lf 56630687948871) (lf 918820091125661724) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 1080980466318344256) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 127553751547984) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 9076861011850404134926) (lf 4630814725)) (node (lf 846771849111306380) (lf 1080980466318344259) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396644407632502292552) (lf 963870387090407478) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 139104127639757) (lf 1130494775330652172) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 86321394720901) (lf 3252619) (lf 1153011673150914596) (lf 86321394720901)) (node (lf 1499191) (lf 918833289694380084) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 11543248940) (lf 53332287348809) (lf 53332287348809)) (node (lf 140753663541480) (lf 1130533258909286422) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10256777044238822162438) (lf 1144000075715338268) (lf 9445831945212029468728) (lf 10256777044238822162438)) (node (lf 8389107757) (lf 1134999475544096796) (lf 8389107757) (lf 8389107757)) (node (lf 8523620447) (lf 1135006070465888308) (lf 8523620447) (lf 8523620447)) (node (lf 2089087) (lf 138001057873976) (lf 2089087) (lf 2089087))) (node (node (lf 1400995) (lf 1008901980485607470) (lf 9076897081329353392216) (lf 1400995)) (node (lf 48933703852103) (lf 9371900838335818137628) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547813) (lf 7822338331533634011208) (lf 16443547813) (lf 16443547813)) (node (lf 3375389) (lf 1130534362850115672) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1368199) (lf 3244369) (lf 738672806824542230) (lf 1368199)) (node (lf 96218744414351) (lf 92369446895644) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610181) (lf 963880282695057480) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298240007367613317292) (lf 1130533258238197772) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 43433863667727) (lf 3408255) (lf 891813885987192880) (lf 43433863667727)) (node (lf 7010591510958326464662) (lf 131951059927104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 116559775957036) (lf 778333) (lf 778333)) (node (lf 139104664576181) (lf 1044925283906158628) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14563860629) (lf 1134993975838007326) (lf 1044953867785797700) (lf 14563860629)) (node (lf 4228243487) (lf 7527055294175667142684) (lf 4228243487) (lf 4228243487)) (node (lf 8657838173) (lf 900819985864589366) (lf 8657838173) (lf 8657838173)) (node (lf 70927023841393) (lf 118757658394692) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10847144907794593103878) (lf 100060793167926) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980235) (lf 6420241643651337650206) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 8265096220299510841420) (lf 15638257831) (lf 15638257831)) (node (lf 3260711) (lf 1153059509154873452) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13490069637) (lf 3391835) (lf 1071939182068891670) (lf 13490069637)) (node (lf 1369155863667154988) (lf 918821195066474526) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1098999269653364884) (lf 1135023665605214292) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372026984762366017710) (lf 1130531059349127182) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 783713206178758790) (lf 112161125957708) (lf 130849266335792) (lf 783713206178758790)) (node (lf 499739) (lf 116557896908878) (lf 499739) (lf 499739)) (node (lf 2056415) (lf 918829986595995694) (lf 2056415) (lf 2056415)) (node (lf 140204310421719) (lf 1130522264866586662) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1269899) (lf 1597608) (lf 8560262136579375169606) (lf 1269899)) (node (lf 565315) (lf 819740899323330588) (lf 565315) (lf 565315)) (node (lf 827427) (lf 139650191573046) (lf 827427) (lf 827427)) (node (lf 1157564759124345056) (lf 108862053679174) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 15637749927) (lf 918844286085726280) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939107644646129676) (lf 10603839518) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789404841) (lf 1135024762163740750) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391797) (lf 76971183046668) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 7969732108252646506510) (lf 1138821)) (node (lf 59926672416781) (lf 13691805772) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929465358) (lf 95668786544686) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792478797) (lf 139653010145376) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 42333143932939) (lf 3244397) (lf 1098968476817063972) (lf 42333143932939)) (node (lf 93091568025198314593337364) (lf 1080958478233501740) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164759) (lf 9371756731943835041836) (lf 135804116164759) (lf 135804116164759)) (node (lf 70926083956785) (lf 1062934734143586324) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 12147990677) (lf 878297595318222876) (lf 8560181064089500958776) (lf 12147990677)) (node (lf 2056363) (lf 8855148809891132719132) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 9371909855430677545006) (lf 15101305037) (lf 15101305037)) (node (lf 114852675792889672658419772) (lf 138004279394352) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4362330141) (lf 1144008871808360492) (lf 1099005860212703312) (lf 4362330141)) (node (lf 98531217821732469624815622) (lf 9298077833243826683932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 1080981565829988416) (lf 7047258149) (lf 7047258149)) (node (lf 3260685) (lf 130849266335771) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000375941) (lf 3391821) (lf 7305649324896429572116) (lf 10000375941)) (node (lf 1062952877763625100) (lf 14362001475) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 109962437656640) (lf 1728595) (lf 1728595)) (node (lf 132507057823949) (lf 1130504670935449612) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112710479126669) (lf 3449251) (lf 9076861023945032040484) (lf 112710479126669)) (node (lf 65424767508503) (lf 100065222328374) (lf 65424767508503) (lf 65424767508503)) (node (lf 1549291054346977352) (lf 8855337969871575646252) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16443662547) (lf 747687708499165220) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642899) (lf 810734798842003486) (lf 1044943972181000260) (lf 14429642899)) (node (lf 16980091061) (lf 774704902110019612) (lf 16980091061) (lf 16980091061)) (node (lf 8523604047) (lf 9298077846437966217268) (lf 8523604047) (lf 8523604047)) (node (lf 115457138711704186634747998) (lf 1130522266074546232) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10773348923200854310916) (lf 98960543318068) (lf 9076870070726705397868) (lf 10773348923200854310916)) (node (lf 57729796874309) (lf 9371909845535072895004) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 963880277192065096) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 1062977065811017832) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3473749) (lf 8560027923010472411158) (lf 13355835527)) (node (lf 1071961176664260774) (lf 85771571167260) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974726248130400632900) (lf 112161460961356) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856700463) (lf 1107970729880502284) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 87420906365067) (lf 3539327) (lf 118753161936944) (lf 87420906365067)) (node (lf 9076653869361651826838) (lf 918844284810657864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778267) (lf 131952938975276) (lf 778267) (lf 778267)) (node (lf 1135041812513980628) (lf 1071946881670430756) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1515669) (lf 95668787241006) (lf 1099005860212703300) (lf 1515669)) (node (lf 12819292319) (lf 8855220867485170778140) (lf 12819292319) (lf 12819292319)) (node (lf 8657838161) (lf 1080963973643763766) (lf 8657838161) (lf 8657838161)) (node (lf 70927023743041) (lf 138004279394372) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 127005338443943) (lf 1135007169977540662) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928551710789) (lf 8855220868584682405918) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781959) (lf 9371900864724097204300) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 1108019656671526939) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1384593) (lf 3539291) (lf 6789149506826970382372) (lf 1384593)) (node (lf 7717969971) (lf 10604380190) (lf 7717969971) (lf 7717969971)) (node (lf 52232775720983) (lf 1144031964371599446) (lf 52232775720983) (lf 52232775720983)) (node (lf 1144045712696983726) (lf 1130534357884059662) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10134659219) (lf 9664315459) (lf 1044953867785797680) (lf 10134659219)) (node (lf 417835) (lf 138548129792078) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 1080959575597252654) (lf 1728667) (lf 1728667)) (node (lf 1144050111280365782) (lf 1130533259983028262) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 6241361941) (lf 810742501865848876) (lf 8707908146763358076998) (lf 6241361941)) (node (lf 1630403) (lf 9297978754052024352796) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 13422362688) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 1044943975603830854) (lf 3187075) (lf 3187075))) (node (node (lf 15637881001) (lf 109956397858883) (lf 15637881001) (lf 15637881001)) (node (lf 120960038027404) (lf 131951999451166) (lf 120960038027404) (lf 120960038027404)) (node (lf 1080992019110461640) (lf 16912449614) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3359031) (lf 76971183210508) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 891790796243107854) (lf 1204363)) (node (lf 90673421184014633310388236) (lf 116553870327875) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 62127843434573) (lf 98967321313332) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930605) (lf 16844980251) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887797112474035109892) (lf 3375473) (lf 8781541981979301953572) (lf 9887797112474035109892)) (node (lf 134702591025301) (lf 900815592649981998) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 100067101294636) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507192107241) (lf 85222217875478) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295670933) (lf 85767142006812) (lf 1044936275599687736) (lf 14295670933)) (node (lf 4362575925) (lf 819747501627588636) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 139649654702126) (lf 16980353237) (lf 16980353237)) (node (lf 141304224719085) (lf 138004682096688) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 158336117096476) (lf 918829992434565166) (lf 1108015258624950352) (lf 158336117096476)) (node (lf 963880284776317062) (lf 1080949679992717340) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564549) (lf 15033172032) (lf 7852564549) (lf 7852564549)) (node (lf 3260687) (lf 134148673929296) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1543626759) (lf 3359055) (lf 81369229721620) (lf 1543626759)) (node (lf 26941189316623) (lf 1135030259721961539) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150867) (lf 117659019165760) (lf 14430150867) (lf 14430150867)) (node (lf 132507057627309) (lf 1130512367516958732) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552966797) (lf 3391869) (lf 1107976775717650470) (lf 112711552966797)) (node (lf 65424633159703) (lf 954863186225037366) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509769) (lf 7896125292435443646508) (lf 123709622509769) (lf 123709622509769)) (node (lf 16309182643) (lf 1130504672546062372) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159239) (lf 918841536971112478) (lf 1153030364848504900) (lf 12282159239)) (node (lf 1135011022027194524) (lf 7895981168451274506268) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 17114603743) (lf 116560312827956) (lf 17114603743) (lf 17114603743)) (node (lf 115457101795695841518534718) (lf 1153022670079524920) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99517413499013) (lf 98966985883700) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638012103) (lf 138548935098396) (lf 15638012103) (lf 15638012103)) (node (lf 7449927751) (lf 117661166649416) (lf 7449927751) (lf 7449927751)) (node (lf 3277089) (lf 1130537662458789992) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1187975) (lf 3424599) (lf 891795194289618966) (lf 1187975)) (node (lf 8781505959233624260750) (lf 1008892088102420508) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726246480931749908) (lf 13691584588) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140203907735787) (lf 85221681004558) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 96217938927759) (lf 94567664214060) (lf 108857020432432) (lf 96217938927759)) (node (lf 171527639580724) (lf 1080973871396290632) (lf 171527639580724) (lf 171527639580724)) (node (lf 104576584825608356753915930) (lf 98967723868206) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135041811574325428) (lf 1153059504323035172) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118759605059732) (lf 109964250382408) (lf 1108019656671526980) (lf 118759605059732)) (node (lf 17114325151) (lf 810733699129049116) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564942040) (lf 109963377180726) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70926889394241) (lf 138004682096708) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 6715398561535624495238) (lf 13086867520) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388872717) (lf 100066161770526) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 9372026965513663807564) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 1153056753127964699) (lf 3359023) (lf 3359023)))) (node (node (node (lf 900812294115606660) (lf 3490145) (lf 891802890870849572) (lf 900812294115606660)) (node (lf 12282388627) (lf 98967321968692) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003847) (lf 17047027838) (lf 65426781003847) (lf 65426781003847)) (node (lf 62129856946257) (lf 1130494775867523092) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161436819) (lf 117657408553027) (lf 1153052355081388080) (lf 14161436819)) (node (lf 1548467) (lf 1144030863249358932) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 900815588220796974) (lf 1810525) (lf 1810525)) (node (lf 1144050110474928310) (lf 1130538757541249062) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 990878240020267148) (lf 900814488306475052) (lf 9445777909713082318918) (lf 990878240020267148)) (node (lf 97926681115943860034904130) (lf 85767141982236) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 13690830912) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 1071965573368102982) (lf 3260675) (lf 3260675))) (node (node (lf 11745468587) (lf 13422362691) (lf 11745468587) (lf 11745468587)) (node (lf 129757137707148) (lf 819749701456150572) (lf 129757137707148) (lf 129757137707148)) (node (lf 1080992019110232232) (lf 131955623329876) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3178809) (lf 1044912086343876620) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 2483134469) (lf 3342661) (lf 8707754993589701623822) (lf 2483134469)) (node (lf 130303739125925) (lf 138546787237955) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395977) (lf 1080962877890625588) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016382146554406048989228) (lf 1130484879725854732) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112709673787531) (lf 3506545) (lf 1062939679261327396) (lf 112709673787531)) (node (lf 9002857885867424759956) (lf 1080959577745129518) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 94563235004460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153054011731837160) (lf 1130512368188047382) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1237015) (lf 963877533110681628) (lf 1107986671322398776) (lf 1237015)) (node (lf 4094074925) (lf 92369446354972) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 918833285130879028) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345131196) (lf 138005219033136) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 352291) (lf 95662746656814) (lf 1108019656671526992) (lf 352291)) (node (lf 1646665) (lf 7896161312436369653788) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 16912449600) (lf 16443580645) (lf 16443580645)) (node (lf 3211543) (lf 140747891277904) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4764917767) (lf 3490127) (lf 8560181044298291658772) (lf 4764917767)) (node (lf 61026049777679) (lf 16912449603) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309182611) (lf 139649252048960) (lf 16309182611) (lf 16309182611)) (node (lf 9298240007368016167084) (lf 1130522263121756172) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7527046286980976582794) (lf 3506557) (lf 1153012772662542374) (lf 7527046286980976582794)) (node (lf 135802102669479) (lf 9664315456) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272277) (lf 9371864818334892130348) (lf 15101272277) (lf 15101272277)) (node (lf 68727329415221) (lf 1130512369127571492) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118208171532423) (lf 963857187447791646) (lf 130849266335812) (lf 118208171532423)) (node (lf 4362592287) (lf 9371720694350722990108) (lf 4362592287) (lf 4362592287)) (node (lf 17114587295) (lf 131953475846196) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099733975230) (lf 138001997414468) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8412526037914533249156) (lf 12080144436) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302231115) (lf 819747501761806366) (lf 5302231115) (lf 5302231115)) (node (lf 6912794663) (lf 139651399532616) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 1130534364192292972) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646727) (lf 3211609) (lf 8560181045397803286550) (lf 1646727)) (node (lf 62126769446957) (lf 783713206245113886) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098999269854716114) (lf 123156577386574) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140203907735727) (lf 891797947900542990) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 711647915559436422) (lf 107214061830190) (lf 1153030364848504880) (lf 711647915559436422)) (node (lf 12416639145) (lf 1080976070419546188) (lf 12416639145) (lf 12416639145)) (node (lf 2056413) (lf 8855256906177794457646) (lf 2056413) (lf 2056413)) (node (lf 65428660084791) (lf 137999849914406) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 221195) (lf 13087604814) (lf 1071965570347958342) (lf 221195)) (node (lf 70922862534705) (lf 98966515908636) (lf 70922862534705) (lf 70922862534705)) (node (lf 140752589668568) (lf 9371900852629469298742) (lf 140752589668568) (lf 140752589668568)) (node (lf 141304358904033) (lf 135247849619483) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 101716168335525) (lf 123158389325888) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939109294114947140) (lf 10603724830) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1621353597059760200) (lf 14227767374) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3178801) (lf 738667309266403340) (lf 3178801) (lf 3178801)))) (node (node (node (lf 5033287691) (lf 3309923) (lf 828752496758816804) (lf 5033287691)) (node (lf 1482805) (lf 1376400) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 783720898397323308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926084202545) (lf 81368424079380) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10182981046450943836164) (lf 1179715) (lf 972878680487919672) (lf 10182981046450943836164)) (node (lf 1564851) (lf 1135039057157390448) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 9371846805035894243374) (lf 6510321693) (lf 6510321693)) (node (lf 1040507) (lf 16844881968) (lf 1040507) (lf 1040507))) (node (node (lf 1302559) (lf 918841537910636588) (lf 9445840960107865620550) (lf 1302559)) (node (lf 1630279) (lf 10469507100) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 639040) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 1130538759688732742) (lf 3350935) (lf 3350935))) (node (node (lf 8633859947400709554314) (lf 112155421147203) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523106831) (lf 94569274916908) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726091) (lf 123159664394326) (lf 15906726091) (lf 15906726091)) (node (lf 3359035) (lf 6051198666989325418510) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p28835 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x228a93fc5bd24fd4bf615f81daa5f717f433452f98d2e170433452f786ba0b6297ad2cf0c794bce35687170d9d4bc60ce85bf039148e62e39238a5df0b641ae9078a5db08dc0e352eb8462039a974c82925b6071a973c24b21414b961b485bb08e20e3a971c35725c314fc0c452c5a58a1f2a96fd20d10454b760ce82ab02464abc0e452db90e21f2296cc155029e426c818847301da4b0296bc4e507d94b562ef92d3a4b62202968c239038d18fe31f92cf8afe1b3a966c3670b2e111c1bd449d95da2bf43258b048937126c271849ca59701548e752c9896a10dc24c52c788920dea962c8091116176a961c58d21114b061b4838f024a1e8441352bf8b7611e41c742cf8b9e01241cd42cd859a0bfc16752bd805203a494852bb806e060409252b98b3e17d2011c19b00454ade36782750c8d4ad60ce92b28f2b229c3ca52b38b6600f40e4439586de0e52958c19d01da0aac0e48127255f1f1c3d0c8950f410a96027839885430a9417b82a0a55b14d42ac520b80aa482a955c1350a7a1262231c1110a32118a693c487072932169558d27064e3212955c31d062e0c6464646d78b5e162c35585d9110222c445186e28da7143425e85588c8f1b5c2b886d28c87191c2b78642a55314443b0855ca54f22f43e8c89d0fa14a962ac85370ec6157a3eac8130fa94a8e2d885dea54307d4121529f8bfa199a94ec08101714a6e35686d083bb0d3c1a981dca5330d3416352978e0603928e6c2430dfe473294ac08101c14a4e04080dca523020405e40ef81de020400c46f78e061c043b246f38de615e437b528fa1ca439c33990e2a4bf0bcc92f88b4a3d3058c8f484f48ac306942e881dc8abf158426c855ea51b233c403c2f31026201a457c2bb11921fc645787f0858b1bc437782c5092d05ee0b0817aa51714e42ac5289810202ea943c16702c202ea942c4390d714a0e39c8664a503069c0fc8018a4ff0ab40e4527d846e2a5293dc2310cd149e62df838d86d20e3293bc36900820e3a93ac2fb061a089a939c1a50b9a1612938c04301d549be44287e3914e1f8a936c5dd038e49ae33588808fbf22c43ef5269a4b6210a933c3ff15a13a4e79a82871d254996227926391762136457884ca4c3161438286b309e9497e46287fea4bb0cf41b2437986ce0de292dc8b11041496627084f307dd06be0cd81ae8e1f1bf43874a5d8302297292bc24d0cd1495637e83230e1d494e2e085ee8d5f1c14357525186ce16341d783788d5f1abc27a4023850e163c01181b0a49f16341d885dea49b1b34390524b877e13ec1f05249826a14f40c640c38a7e0d5c3a040bf817e003c061466d869e19b2376c7030a761bb439f52478d921b142c25245864e186c38943e990ee21e4407418982c606221f1c3e309960fa2921c4f90952154244cc5070c2a2262391c51b0e45490638087210e461ab42d185848ee7068c01685a7052a07a40df477180161dcc3b8523f8c060f2291ed1c510e548ee2e7839ca473069415e81e503b548de33e85ad0bc11de62c781ae8edf1fdc3fd876f0ef2228c44386e50aca177a91ac27906251fe63dd87f88e871c0c3a15233912a1fea918c43709e939be0fb8226914322cc3cc48939162224a3bec77d114139b67378e6d09e948be438881c8f7722cc3dd522d8d5a1bd23e0c5c5244d1dfe3bf87c0a4570064045c1670115218644a8860a4530dbc1cb522786de0e628e7c36f244d20f68e7883ca44f174c1cc5225834a07728dec5132379046e19881788217046c0858018822b041c08a801882f314640bc52238a2a1182910c36f0739487e1b785d30739487631a822ca43720643c6c8a70f19486628c811108d1485e3e68837918a20da90ac81b242722543cd488f914e223a908c6ad0d9d1fb628783ee8f0f1e1c3f6520f8e021c8a906c8b3102d482e2e981da90a7231442951fba3f6214a3c1c78310791f3e45c87ce90b7214c46288b490af21e442d47818f02215a8ffc16123fd482640e88710f7d481e28d83f4816f147405b51ff8a3e47fa39ec7030e79481600280010b1a0de42ef9203902e22cc441520182c6059c06f51ff866a05ea8fec5fd0c7d230e46186928fd31fa445788baa3f723143f251f983ee093a2fcc5c30bdd17de2fb856d0bf147de2bc857f0cc947d62b6856f0cc9230e46188c5112d226e3c1889aa3c70c948f151f3a38a22d28f8c6ff0a5e192c39751ef834e06a418951ed818a095a8e9c33b23a51ea645c87a8a3d747741b2418b81b6062a8f4c0f503111f9e45c87e6a3cf0dc41b984f4a3cb10c423f51e38a16185c38951e184e2477e0fb832b0625477645b880ca3b70cb48ecc10f236d475e195822ca3ab090c17782baa3a709ac15d466d82c604cc0c4466b91621f0a072c66b0aee19b2071c0e3002603928e8c8cf06ca20463c388108fbb1e1c3ee487b8ede21ec2b551cda39a1cd28e7c89d1195473646587d9913a1f628e5cd5705aa34a23ebc8c50fad47260778018a38f058c0c548998d261c4c44c88b7917222da3d9c8c50f65471646288c2a387132c20751c18ad62204458887aa37f230c462880a816f058405b91bd866205ea3c2c7850f5d46ee2bf856f066a147c8db81790e4a043c36a417982c204440bc51b98afe15dc0b18189026a04cc37a51b782c205e234ac25d0c9e1a528dac3c507d9) (ReplayFast.packedGroup 6 0x1148188449258e205c459885f073907262d9819d0d1607220b7d089076a426c1cf8079801216cc00281430ff640c2002c079008e412c0b7803f2122174c91381cb209605bc01f9091073e01e401b900d0ba641e4002907f008e069403a84ad25ce07620e5d04b02de00fc8488079054e01d4234416f800a01e402381db0956174c249416d83020d7409482d905821e8a092c22b05f208ba03ec0fb02ad00160928005213601e4023904b007e01f48484125800a426c03c804703b601f62e983b5244d001603c81e3034a412c03e803f2122482c15380470ba6001499c90a508ea053c8189227001216bc1cf8565211101f603c81e3034a076c90582a72672429482584750012053c8188809211101e682590730f86002401e81db214242241b3839f0f96426c024836f0b6606747628ec1029e01c481880ed08924b1c012881d102a206c43888b1112a1f243b6879d0f36002c99680ff00f23f8c0b7816d00fa403409281cb056e48ec85241cb807a06740e5931102450496235812502fe037a03fc6730bb101f601e8181257601fc03e812308de11b415882b5100b135c179880510d942863e5909b007a076c0248009246e053c81890a1007a067498792af2565428615b90a51117173c913480986ce16341d893188f9700f40ed80090b664cf485282b720f24ad43e5880911164b0c00485db0cfa4d14850523786de4d1a3e1d04b20e641fc1558009256a1f0c45887f725dd12ae99f909b2096002483f923720e606742d982ab25661f2c404888b09554d1e2358475059e429291bd2372596076a91bc075263512b691b8008873b0e7425652c7804a4b1a99fc1db00124b0c99e90a50b5e4d14850933f20e649b483c5345876a4d0e02493418b96489a99fc3b525954cf61da8d2786de349a8f0c34d23c11ebe3d782f3100b21e4402533b8302032a961d2c300114ce602381e3213d322640487ca8957493c84441db8012424464483ab03b616c40a4904b0956422299ac16b012d3226644909aa6131724984526d833a08e433e926ca66749ac2ee4c8982aa076e84881db19111ffe04480e08ff700949279203258d076e004909103b60e9484441db83b61ffa3b7d27f0d1749ac2ef41dba0fe424499a9073008e4ccc83f800920f24cd483981a506ba1dbc85285d103b60a9c844858d0d1622543fd82d88edf16c415784790ede0b620eec1a503ba061299bd2d30bb94cd600493150f96202444590890b1a4a8a345c0090b62221c34585dca66701d4037907f20f24cc61ae8abaa52b073494a509f834a427a693c5cf1a4d212e45c884aa58f0d9c2c692c6a65f11c46db437b86ce0dea991c58b0bbd4c760ce81c8a62b06742d99314a5d30674431823f25d14c2639c86eea5e7168c97952fd834a4bf291bd237110e22543fd92f6a5a3067496852fd857a482a941c5b325d9429e2c685ad0cfa177284fc5d125f91a2e00486710d0a1a2c33e909f214e42842fe9282a13b1c2c7084491a4064a8a1ccc6850bb9002684e80090b8a0dbc98e839f07311236248848ca5631714249c39f244d014e1b7805309260e6a851c03d256121f62e287fd86de0e660248398858321c43fe400980124c741609090801341fc83c8009008e41cc022904b10fa4242446c8b311191b0e2cb844d0d850026848931d00120b060aa82c08f2322c43c84ec3841e164c1ee93128fbf1f7c1314009a1220024644d31d05830b0484d4c87833a4c8a43ec04110f90026848814b001122b63af88a58a6e1572004c00920e641fc83c8041209621f615587990f4b1f0c45887f725ed001e003812280131e9484d8009007e1ffe0a5904a8f4b4c74160c3a3211100260a58009213a171c0d2931d073e079c0ec81db25720d34851904b201a41e483f8ec302a2061481882a103020d741458bd28013052c0044127918a1ffc1794009a13a171c0d2907f06d24c741cf904b058242942dd8479055e079c2fa81d92572161c2ce824b2146427c85086ab0bf61b9445288ad1166202443e87a50ad6002409342c1a0f242742e381a520fe4c741cf81e70bea07640ed92b92112167412382c12146427c997802b005240c41508fe304564c2414583dd041e321c644851507ed4cbe84e859d213e428c2b9907920fe4c741cf8ec300ee03a406881511fc608ac00c90310542083c07c9309051610ec64452ed833a4bb2995c6ad0ddd4c262cf9309211120862398820a5b316742fe86970c8122ae145844d0201218e2db8407071921762bf866890430da42df932b0f330aac9784469834a482a232c46509b611a22b2c449004a12b442f8863116621c440b88ab06f6159437244ab88e60da401f838f104222c442e882311661e640a792d9206203b4012844901fe0644255532d804203b4224816b01fd4cae96d838ea6530e34066c0cd0f2b1e5441253278a3205da992c56f0cd14c76990931ca647071c13287df8fbe1f0a990c075263f01bc56c531d98924c6e0388a7ea633009422480ed06f6049c40a931791621e7298ac2ab03911b8e35586e2a4ff067493f53138bf6187a988c23102fe4a4a987c0ed024d4c362bd857d00314c2e11880e0a5b74b6c414448d891a13d2984c44d21454c1e3588312a60b1c5c3b1439d88d60e72981c8b310fa15aa980c64f1c254bfe0d281da8efb1df440e48a39162)) (q (ReplayFast.packedGroup 6 0x25e002882502de05443c5908501960d9c2f0803700f600841eb85e307fe40bc84d80ed012e1e243c6873b1032159c1bc45e393da2b444f8806300ae178c3c7c18117c11dc62268da68197178401b8fdf205a421c03d80ed003a06041b483ff01961e4c4f587708bc33f7482490470bc201ec01083d707fe00ec04b87890f1a496c40c90748f171e2c801908320251e2e8428827006e1e3c1d083ff1fbe40b403d801d02d6060406587930f2e1e2c3d18097083e065a3c7c037210e3f8484d802107ae01ec0c080970f121e3c3c887a3019610640cb4827a0920e84823416f904a0014430816f1fb64024800900f1b6e402c01f847310de40440028861104d21be01085b11d864b7c1c7442d88c213ac1f7416f82de420c0028861104a10b4849904d07fe06046d78be108f206140c3853f21560d3c379442d800a05bc8418861104a10b4437908d030221c484490970abe428445c806f14c921c66d890a117c110b60028fdd2092411c2a583ff07ae36c46d2850f07de109e272855882df42140028861104a109c01b842d07fe21bc0b7442da10e42547f0908d1166008476188190f3a21c4216486f87fe11cc6d744279fba41348279049208e152c1ff83d700423b0c213886d8f3a20620b7d08b21523f94848802102de3b0a430c86f009221a4436908b075e42a2413d00f104a4004841900b08e603ac56944afa01600fc23985b1071e209c430854b095d36de80082cf202a11d46db45e3830e138c84045e1a0523f722b1c5e30ac61782850c539030d426e7f0816b205d425e0758ad4a05305ac81450919fca413403d933a95ab2b54933908d8a96424a844c40107fe425a43fc87f15a142160249228a10701244345081830a061c17f830109ca03e4915507f878e022a83dcebd1d7e13d283ac3790ac60e32837c59d0d2e17ca809d00b07424022760d20320192316935900c913b3b0484a83af210d21b61d983ad211920960228005113a48a443688c502960524840900720fa152c1d383ff1b62157c45c90850e3a17dc4128671202523160f381ef20ea41bc803907d00720ffc462902b874241ea436c04524522274002814b0292050c4369081200e420c83e902b007616c41ff838d10464834409907aa0f340342c68025110648341bd5073a12a402c838907710e216cc818866b11024034843504b8b620e32818c0392505404e3ce842aa01b16342ee42d98b960b62801d011075e40227f1d26908553b16346868121593b0e1eb92509d830ea41d0908c918b16fc11b887990f2181a459c3d7210d22760229229113a052c4598c4891731a6c2fb48b390de0012458c09b00312276037889c915347dc377489d913a0014022922915a222a41ff9331200922a69989076913b001402292291139229e29c91c6913b052c43748998a2605da43fc87f112b0ffc1fe901290ff402c84b840115a121b64369093075242a2391c03b0e4616fc11b8879905632240e348778b9a0762437c87710de424a43bc3ad074e421a438d0770d1a4252005d213001521be1d0908a90db0ecc1d3909490d7174c16c48698b8a0b620b6c03702d90b162e882c490cf00fc96048658b664b72431c6fd1131217e2d9926c873316241cc476f8b661dba0eec16303b9211e2db92e890430104410483f8e0e46ea41ac6791d8520ce1b492be8f3301043cc477983361de2417c6fd248920a6380924c903b105492547158dfa1c520d6c19b035906c60cd81b082e3056c0b8437786ce0dda1bec36706f9206e16a91d2830705740c141c3833a070a1c7c369071d071e0ce81c6838b06740e2418b86a6062a398c6ff0e611cde37f87368e671bfc399472f8dfe1cba40bc6fd23c51c4637e871087230da41c847138dfa1c4a39ac6ff0e69204e1d892c68f63204c3d8477590f21dd2404c87910ed200e43c883e900321e441a472590e21c923fdc87110511fbe44e88328edb22e43b6474191721d023e5c8b9105d1dde46287768f8723143f747b7912a22a23d1c8950f6d1e7645388468f1722cc3c5473b91621cea2b5c87f0ad5135e43784d68f3721a426b477b90d6135a3bbc86509ad1dd643684d68edb219c26b42f390060bca3a0c80105e5002e3bb800a8e7f1dd4005473b8eda002a392c77b001518fe38b85a30c7d1c8e2df804107fe0e32390c161264d1c7e2e583948e3b00ec43146ed8a264a2a35cc04125e10b3e1b782ce854b0dbc152468b8e0a4a12303c04124f115960b1924886e30dc491f44ad8e021c8a255c161237903e60b280f889271c1435c41ff834e07fa237c7030e7511b6381873e88831c0c3a041d9834a07621e4c371079105d60b0817482ef05840bb417d82c205f20dfc1a3037d06f60d181bc83af06940eb439d8e0e181a1cdc7010e410e5e380871e87171c0438e42d986de0e6a13ec1a904f90b061b984408377068c0dd418782c6061a0c6c163031906160b18184856b1c0439240538b9e014a158c051247108be1a886ec81871c0c061422b80760104801407982d62962004c5b106d24b541c54005801201e48488005028640c40a5909b0b620eac3fd908883b704ac00c416f8f22205203cc16f000a01148e7907302de0dbc0028045072e002424480792135072e1d887fa80f342241d8807882df00140a183b5213605bc83985d3001242241cf836f000a) (ReplayFast.packedGroup 6 0x454c8d58861232d03fe021800b1ffa00a406e80770102469487981a5108646bc07f917906de0edc2e984690032454c8d586a303b20d3413b867d0596053c82280f9089210ec57940ff8086037442191af00163ff40148077073e020483591a51f8a3f0c1bf803f08e616dc1c7849b1046483407f91ab003a171c8a990af03b2166c0138379048e0f2c05e9289066208a207fd1af21e6175c33e86a318d103760058ffd20d6469407f90af0e7e0e7c41390c103c6079c8d5858f01ba45e401f84730b6215f41c740dd834a0e7c040804300520dbc6d391531b6216b48d7884504960372413c39f01fe42bc4139179076e454c8d58da70b6636c2413c03d0102010c23985bf071e20ac6448ad48e7f4694835800b1ffa03fc857804321e61cfc89181e303de43048d5803d0b1e209c8bc849b075611cc5694827904e217c7ed48278766465a3fbd22722f1178e2e085e28e7f010c014906b01fe42bc040873f0fee48cc33588871492209c8d581e7218200f498581c2904f0b4c857804321e6175c2c781f1252a211441391ae9493010c87982a7055643042f08845235646bc2c788278cfa16b42ed473f904e0a9c39f82ab2356079c860473f85a642bc02190f30bae07c442291af0cfa16b48a9873f1b61209e97b90f281ff07a40f081ed224643048d5803d0b664c543358881249e454a005d06b234a43cc005902701fe209c52481e903c207b489190c123561e9601e931505561e92524c08d21e642bc092820b152123d62cd81af24120dea413c043011a43cc03b802d22a642bc092820b150e1cfe1d6919681ff023403a9153232e0fc41eb8a7a8017002c07f873f00ea1dce06290f300be053c413818522460d74860835324f91cfe03a904521e60314046805f104e06140b590c105ea0d4c11b8175149103fe005906b00ea297200ec5c70b424bfc0ec81bf23c206f2005d0f3018a41ac8d2800b208a053c891835d030200745314095860208b203ed28d0e6100760c390a10a7a2aec56284a71585002e879807b20d600dc04680ed003a01f40b5800b215e04940cd820b11ae02543c6873e801741ac07691a503d200b43b98077236201242259179093603fc1b4847311ea002a7edd341235d3b0e43e91789d831eec0d84db7a43e4302574c11f09420dfc1ff847309362ba2613c2d3059a0aac6134db5821e0cb428e91b69b63009c2c785dd110648343dd8379035e0f2c10092bc9b4f369c8cb48618b6636d46d8808101d201dc4308da7201921864418881241a19ac5f09179076a46944099045029e050c891886120d536d60148db19ffa18046d3c68d21e51e4e8cb9153204e43cc1fbc5b30f250fc61f884dd07ed317e2df804104720ff443c4be18b7e01043358ad5a616071a567caf915f6128c57a48778c6e1a8a248c58d0922159a422c24b0b9a4892421c24b10ed1806760856681bb006406e8277069e0b2a110c43f0d6a03e2041c31304421804041471d80420f5c21488451086483492d9074819b00ec38e823b01992ac62e881d894cb176437287b7110d27c607c80188f47220c2ec47978f461e5a4f6c5770c79001e00380c88107020c0ff49eba4061762454c5c9115121b64368566918b164c03d8021041e026490d8378904b17042ce86970be1025e04b8825263522ce07692ba91430f54928489d804a01ec1eb9334912b108c57e487f86a20c4a438c511071521be17c817a90cb162434185d890c300f498a482580ea025a3cfc50d08c11e4e818868d118910ae2a5842a8f1f16c41c6858d25a91e261ab873b8a7e471a2bed25b11024a8a2b3c0211d8512be2cb837a83bb4c7496d838e824713942ae41018b8617d204bc101095e055404b812300de401c2b390048247040456c4097895e05548428101012e00a441281dd024601bc39d857d00091cee3c9907c8247055400285e124ce412483e907103020aac5328123156107760aa8151000a07741ff873b008e1e7c03787890f1e209e0c2834f06a6075a3c4c78900091cee002815102aa077439d879fa4ce00120eed049212a40bc83e803701da06044329071008e07740378793a0ee159e1ae8c2e83bb29940ee85cd10fd12be842856720162094800900f08e612bc08080050a9636d42af8daf112a22e40378ad2895f42140808825000a159c8009011095e403a2b3d085020220942b3878b80de31223c4c57d20911cee037873a8acf00142b3818115aa4284532473ba0e615f61ff8c428acf499c8244123869e0612080c097104a0014430815102aa421444e9013104e00dc0c087930afa079c02385c70ace4bfc95c82a717ce0ffc843902f213203b4012828b089a048c08088a10f3d15f6430815502a242143c988272026060401b889d00521e2403780570afa1e2c1ff873b205d1e2e413901303022f9c0c390a109c6136423384c48afb4ae42bd857d0b8242245f381872142138c3c54793a05641f23c5cbe7030a0bfc07c8019013e370c20f8c5e8f13209c8098861030205540a8803715da0ffc817907d0e7741c407682ab20ee048c11b92af0385178e34d85ee8bc3079c02380768acf011c2e381dc82df06942e692ff003209dc07c4097904a00140b781510f16025c7ed90091ffe0f5c0b580eb159e2944065c51d02ed025e412816f02a200143c590850bc2025c7f083ff0bc5))) (q (q (ReplayFast.packedGroup 6 0x6fa843c1b30539420605691fea0fb02b40ba50778a6a12e42ad5075877e103a839c42707e541c608b829e846708cc15c506b8c6a483a827c8bf209b20242a848c391861cd2824c5390cd9411e9538214a08b1f6412050098dfe1b8413590089fc30d4c7f0502f907a1022816c52f077e404a815c6af0da940a63298734a04f1b8470050158aee17ba3f4c7e9051d404e39a883d081d404640088cca01f1dd4466500b909a113a804d28d0e6d401e3299005870245ea801c52f07021b84252843108f5400637087329fff09ac0934ffd863e14040498fe581fa05c27f0c0d7114d210625f850d0ab51f763ee88409fbf215c4664fdd8b9e1ff27edc801117d3f1645e87ef07c93f0e056817a9d8711743234ec1806606ea6dbc1cd049936c6289817a9b4f166c0e44c698b422f8601681bc95e70edc8414173805e04740b0817309e92ba602591c895ab16fc0e34ad3850e0b5a402c43110092b0e12187d905e52a1e0279340895f113425741dd88d60a9c0ee4843809a210a524c57f0da927ae09387cd043121762bc885c91eb00c40de41eb806607aa358c6b104f9001e0c08006857b014415e92fe853300cc2d38299037d22ce42a847a90cf163c0e44371810a0dc2430c7e304c521160ff83128c0b18140ff456f8afe15bc36a44858b1e16b433e857d0391077e0ef92fc8907121424184f4838716b433d83fd0385209e1f287ef0ef51fe610582628fef16e496847c1820600620f5c1eb0b421e8614981be8b330a242cc81b0878b0f141ce479384e20b2a3c7c5d303b1007634683a90bb9002e005801d02aa448a169c3a10e45070e99b838c81ff27ac1bc4037808603a40408be0803b002c00e90c1006e46ac1dc80ff0b7e3b0a07fc1c301fd072600f820b035d070e0e481c3215d072601b91ab003a4304169800b03da052c83582cd055630aa07fc0372356007486082d30f1e41ac16682ab01fe1f143dd81c9215e07b461541c9a2a6002c0e487928f1f052c00541c9804a0a1c0d840ff807a0aac98e4037a1e60074860800b0b6600dc8bc8049076a03fc3c785db110219ac0e4803d20d6122624490848f1f16348a941c98b66071c11c8fda806f454c00e90c10082002c2c683a503920aac3e0401d801600748d58037073e0ed48bc919722a612447fe87a10f1e00fc3e0c14b20d51e86879868d0b62011c1fe83ff235e409c6d8884303c242ba3c9c15120891e46426879a806f00dc3d09044806f00dc0f090af21e600748d5858f008e008c3dd88830f22465c34685db0b621fda3c8c5ab0b9a176c33e91ae806f00dc0058151208a30841458287236242bc01682db8b4e06fa00ec03700163f147e183b903ce00742e38151215e4ae482291b1051a308201bc00b0f2600dc8d583b903ce171c95c40378016454c13f82d30b1a00dc857879122f20e949518887246643cc1ae82da806f163402380370f821fe23c9c2d30f261e8415047f9a39e45e201bc027074a00dc0d847c180160e7c1da917922a64a8c0138ec111051e860a8800a8f2743cc7e18fc5003a46ac0f080470f261e8497f47939f863f1400e91ab21e60784023879303b21e862e691af0cfa1a8c639479384e20b4c005834d02960b2a3c8c1e1008e174c234814b03b209c41a682ca8f17098c3b9d26f0ac51cfe2b692268bc302c41f8412f825e03e200ec1ed005a011c00e457d8f761e8a01bc7bb11064a8a003c0370f224c5c003416d88c204a627185588017465c8d2915300160eb4077c0710f15002e8d280ef22f2002c1d39196801746940058129215e05b40e1c59b22a505b68579153004e05b440f877f0362050c0a481c282db009c1bd844902d9070e8918287208904a600591a5025246ac016857d00ea070a2bec045263601da094c00b21e607b40a4912306ba29e2077c00b008a469487980ef003600b4015802922a642bc8228ffd0892082c094820b0afa0ec447a4129873e23d2077c00b234a04a4813836f008a43cc07790c10bc20e7c1db91532356465c2c685b30d1a177430088831ffa48340408db1102642bc82281a32391178602281c30afb1f048d541c3a32e0ecc56c40ef808a174c91381a506de0114879839f076e454c8d591970d1a158c441920d1026159c82280ef1ff904a600591a521e604a41cf83b722a646ac8cb868d0ac6220c906881302db050c8224129808a43cc03b814302924114891835d01ba46ac07f812921820784857828700461fe416d4129807208dc2d98c8681ff19f47ed40dd808a1f02005d0f320d6002c7fe802901ba409c01b80ff22f201240b691ab076e17844348077218211ac0f7823722460aac0e187c70f420604094416d81fe45e4024816d0b56489c8d280dd204e43cc1cf9153232e1a342b18883241a204c822906b00ea1dca0b6c0ff22f2012406e816d08d636dc2358793210905b683580dd204e00dc879873f218208dc0e387c70f4215f4879814f22460aac0b64793873e1e4a39fc0ff22f241ac06e9027006e469439f839f22a60d9c2c6807508d20a9c98c90450ee71dcc52e473f81fe4b2c8bc40ff81ba03fc8d2457d9166411207fd06b204e2ba48cb40dd80163ff4014906b234a010c06e8077073e03fc860803d0afa45e423985bf071e20ac64487992246053c82280ed10ce05fc9498231038d15f61cf8043076e) (ReplayFast.packedGroup 6 0xb498e8485121e24b24bac3d7151124b67b98f8b07ae0e846564485918a0bec186822d01ce3d44016931d09c213cc1fa8e45090a4d04487c067268e2a22485c16702c62a1c03380de890b2314073802d1d963d447228fbd090a242c7d783af1f15242e46280e7005a3b2c7228fbd256212162428faf076e492a46cc07b0131231617d830d045a039c27984e1005a0fd498e9335197522461ee88c48fc322449178378871b1eec3f0423b8fc60d7413341ab8b8e07620acc4870595039e17d830d045a13cc0b284e102ce056407381a303563864976801907ea08ec1c6820f26624c9c0f68e40871b138427983f5061a05841818e451f7a07841278eed0472266c049890e84770bec186822d01ce059c0b281a3003205840b1892d12ea242a073c15905f60c3411681650606059c996934d263a039c12781a5131a0062073d31d02ca059c98f823b01ce3ef476582391dda069400c88d912f23eba073d31f02ce058c073816502ce4d240d2838d003108ee98f816702c6392411d80e71c354c769a5931d1c894d3627984e107e94d2e105820f1d954d269a4823b046e3bc29a4c4f309d213842778e55047239b299fc16702c6039a996c2fb061a08b427984e11e224cb4714415985f60c3411684f309c205647888e2925da4cb61f98eb3042225fc1ec8f04a5db38a478882fb061a08b4279816509c2059c0d18e1900320fd477e836f07ba3c0447592ed00e627a2976c3a503da3c32975cedd046e396270cc16502ce38620acc15905f60c3411684f302ca13840b392eb041a083c71081a300320fd4718836f0ae638d40de93351c7228041ff83a11c3627a40399200a5d7056417d830d045a13cc27083f5266a25fa70cc1bd034615cc00c4975831e25d24bfc16502ce25ec4bf801892db48040b281671113222400c806f12992226037894a871b058c4c1897f125a031c72c83dd1c3505660b2816702b200647a882fb061a08b40d18ecb1c8a082c27984e107ea4d1c4bd415985f60c34116932d1dda3914324816702c60dbc7a88f73004216fc02081591d96082c2cd81af071a1ee20acc573037a05640f68fae871b19ac97681c725d639a20acceed06de3dcc02085bf1ea2008470c830d02b2058418183a50b1a222491787fb06f60de42b3838d071e14041e884310a521db441c840f018a08dc126890f012625b2444c5bf111200747c5532d89e605942708167034a00642b983f5267e39149a4932d1d954d267a8820b12fe4d1e1eb8f8a92f3082c0f3894c91b323641b78f731ea20e944bc807312994cfe27084f307ea4cfc99853458afa1de299fc4e109e60fd4106897f266b4cd471883d51c714cee3bc93378f76220c2ed53318ae64cc4107897f266b0f741ec8f40a6633884996c1e103794c9e7248e450b120bec186822d1c52059418181671c4a093c11c931f041a38840d180191c620dbc71a8041074a217a98fc16502ce25b44b48018a63b083471048298a2e0cbc414531b8cba489a311c6230c5e16121b9c37306de125a98cc5a308bd4c5e38393158c0613d2988c1a7034a0932987d1ff005e49a28dac13b027e006210ec6330a3610dc259821d08be46d4923530b886e12cc23052fd83f6094a1f2c4fb07c94bc631686210b094bbe36386cb0b094ba61a7853d02820622973c5790ada1b5296fc34f0266061296ec53d026a061a96dc40b0f06216296ac53d026a0622968c3490ca64732172c34f027a061210ec5e507260eea10bc21d05ca085a531c4b5255d293e527819114c507460e882cca1571bf43aa90aaa58f17fc1e452c3866a0e6a8e9c51f23a549a628f9268a57f0c6412c92bea4df147c93743cd89a20f342284d6b8d76114a12ac4151ad5094612a830104a14b060888720a4730cb491c482f89f6413c41752bf83ea086295dc4310eed4ad60e682cca5671d7c941c65f250542ae8558712a55f0444230529582860b2a949c25f0c324a1620b88c2a5070d54220527d8a26476a93cc8c90e6549be0879268a4db02bc8ff526b8a2214dc3ae855ca4d30cd48db5267897e4a92927c0af02ed493629a84b90ab1492e98f8c48a4931b041474ad1883a2b42922c04d03ad46ee12d81f50c32024c10c48bba37622ea91fc64d069614cc39a523b8a6e156a91cc10f02e948de2d281bc8fbb090c3ee840ea4570c947fe86c10f6223048f04a498b46292432052258a0e1c4a4f5c1f513d5487e35982c0a43702348fb5213824e1f3410a4285850a05c2905c50f115947de07d8174a3c707d412d8218a3c3186c2838714a3a70cd490751cf8a0e20ba8e4c33502f11fa636087e8a37b03ec22843e5877e0f92461c74f0682192c29788c2a377213422951b183a64a62312c6310c4a16128d7c3410e654236297908ca3570c8c3608710a34b0cc405681750206043402b806f25024222849c3332125465e2878558a18302a486051798a620d2c846515383660a6a891c5c70bdd43ce3268734a183027400c50af84e20a7a839c0b10c7641ca856c4e507e542ae3ba88bea1533f6c1ef50a5877e0f7a3e0c5130f81426e3af855ea13314dc3ae855a8f8312ac8db802f01421f023f4c3230fd21c42849c5112125425e28991b6a1170cc48455095887603e2849c76120d542463b0855ea11b192c39a508b8a263f0a844c0ad02ea08b4113810d0b4a)) (q (ReplayFast.packedGroup 6 0x2b1c2cd895f1886070c00c803b00ce480470d486d84160f5c7638ecf10da284a483ce3904160012444c99b1c6108ae18683030022171c0f381d904a6059c0b180df00e208aa2f8c69d0be108ae00885c703ce039c2ce85f4802308ac38e822b240208ac00f890905f60c3411380111112236c0388a8691b713cc27484e109de38d4105907a911305844b6802b121601947428dad1c6908ae18689091112007c0738303049a236c1159349120e243449488670f7e48bc2b392ea9253399411b8ee8921b3abc11b8e52920f17f497c422b91b60c0c186824d05f624241138161045625a4486809324b2265a115c88906060c34126801109e60594270816707de24a4115801891b70c0c186824d0022222400f8e351c4a386c11b836f02ca059c115898d0032489c4a7807311b508ae27984e107de08ac54c8a9b14ea104c0368a968457019c0328c0f1816104c60640119112007c18681650606059c0088907049a08ac7128e1b07fe08dc607899d1536019400c422b86060c34483824d09e6004417d8909044e222400f84e113420fbc4a683d713aa08ac1058cad00ce25d2115ceaf0456394c2df83ff00f608dc99449d582ca059c00c897f13fa082c1ff8e5293430e844a6ceb91cb23b7410583ff046e31fa483c8890e3a241c4a683a9126f0e847a6492d80da019c5238a7b012629ca483c0e705f60c34484822712591c761868303120d004617d830d1212089c444801f01ce13cc27484e10ae616041f786410ce200447188e251c420e8402085bf004e317c72492d90d3239048068883110248343dd866b24b649443bc81c70c0e096420a855d13bd004638e82fb061a242411384f309c20fbc0088889003e059c0b180df12da24dc4cdc20b1d7124de1eb83a1126d1c762c082fb061a242411380e70ae613cc27083ef0c8219c4444801f060609344ea899b26924b6438e49099112007c07384f3061a059418184e102ce068c01683ef131a00644948909049a27544cd934925f619c434b871d93423ba472a8edd07520ffc01d871c934316fc11b8e5907421804732499b933626841eb83ff1cb127567128e1b12a70ffc11b89a0921322240b3816509e613841f781a3005a0064494801f01ce242471883a1129b03bc900490982ce05940d1802d003216944a69201005a05844a981e9037e0a4c740816b1211254e792835d00de254a4a6c3d7074223ac49bc07113d124a61b7816102c638d479d83d7122b245449b818f13a922260b2816712523d9c1b7888911bf068c01680189113222446f492991be05940b0816702c622240d1802d00323d0462089091252063c4a948899c72007c186816505f6059c1138005041639e4444494b82ca059c4a5894d003139e60b0802b00ca3a1c6d6c16b16250996338869904c609947cf820104160d7c0028f2b005a07a470c4c4183da01cc7c38c15874a492a46fd2011dc638e400f830d02ca0bec1818167049a398c11b88df11b600640168227000a082c5404ac79c6a0ff47244a9f9eaa39644218edc94271a041fe84289417089c32147f99e823ae434087f8923f05ac5944907849e4cfa462c35d06c63cda2efc5df118a2a1412d8ac6918b096412e8a8e8bbf2a0454f825f1529160e2ce90150c81155e2bf86448a93010442f40cd80f6101c06643738bfa49ca00fc5491e1a155c1b98e29061a0bec62088c5034606941138eb31db207c400f858f0b66160c2ef894b1106024c90683791df9231646285491e1a155c620924a918b05940b3807100d601d446a801886e7155c2a48f0d1c5205940b08167141631040a48e9706e6492c0a780751cf205ac2c1801906de247c2398f008b07058448343738aae282c0a484a102ca13a40b383730032152478681a51db216cc0d182fb061a089c2c18575118a039a505c5570942152478684e909de305476c93391e3a052424c8a0b073e0eac4358f009417282c5098a04982b3054620c3b11df930562d98a0b0bbe284e441920d00563bf44098e788aaf152478685571e1238a4016802b1dfa3acc73c8f050ace207c3bf802302aa3bea505c58d1df928162d785de8aaf152478680e7061a059417d81670aae00640d181a50aea160c1138ed90b6623167828e2909e6138477e83ef075e180433886408aaf3c1471484f309c23bf41f783d7141d152671480e709e605942708167118a284c00c836f1dfa3c0478283ef07ae0e844f4854907723c222a4cefd0b02167427084ef0942152434e863d0e2e3c6422f8447140915262508f0509d2138479085570a92282a509c2fb061a068c1138583034a039c2ce8e2909e613a418184e11e0a3bf41f783d70c821a7434b8f15049e11044cb8a130ca627f24c6c16502ce4c32394c7291b5925e61d0924a921f15dc32248c59dfa243c784802b1cf2112427784e108c200b47148f0524b20f5c4628c50921f3bf4714890f0b8a3c04016802b07723c1492c83d707422314620490f8056243a496c59d09e6138434b85fd07de1902487c02d07723bf4073859d1c523c1492c83d70bea23167598e7905f60c2403281ef1df60a6c1438aa6890b35043a58d4287eb0ab460a40e7890a3bf42428e291e22039c1fa8211005a3aca1fac4e109e60fd42428e291e220f7417d830d045a32ea242c0e705f60c3411684f309c2231472283f51ea2) (ReplayFast.packedGroup 6 0x48040748010876f24dc7b741c9801a00a400840e789d2047c277849f06060c341268f051cae3c0476c8f151e3a072411f84791a0903062e48668813313cc27083ef0022010c0248f051cae38a477e8f0107fe207a03dcf8b0132138427983ed00f6391418682fb02c2059c01482290181026603d8e4509e6138401883ed250e03a403d8e4502ce00c40b280991e22068c00c836f1ee6039c776830d060639a41268952813301ec722803109c213cc1f68f11250e01247b9809901ce3bb41db80e91cd10ede1868303018a0ffc11b824d00b633da04cc09900920eda3c7c155053d026604c836f076f3d441d08f7281cf011c073816702ca068c03d8e45006200641b781631ee639a41ff893b02c2242c48c40e780f6391401884e109e60fb4074928680f701ec734808d01cd02660b2816711bd01ee27984e1011a0fcc0b2816700f61f7c20083ff1f7a3dcc1b785cb0092489c7a883b700420f5c7d7856710321e3404c820110c200643c788e690c3058449647df89e6138404683f30fbe01247b98f51103f0f5c1d08adb00b636923efc4f309c202341f9816502c2059c7a883d713fa28045c38019005605ac747478f80c601c43bfc98d244d039e02180e68be72bec2becb050ea22b22214c50b06521c4a1c6c1210dc23aaa132c0cd039310041ff8f76823b01543c740cd89e613a427084ef1cc639b41fe8e5e803b058c0b0801d019a29140c98a56819b06540c78a6c803b058c0b0801c80db08e43ef87f680cf063c52c4065841e1a14131401f8b3a17ca00eca4f158900460738011019a007400f8f8703ce209200fc011034a00747a0816502ce019400f802d00320dbc7b383a511aa01c44ab401f803a38e400f8011019a01942e681d904623d0407385fd09e613841f7830d05f605842778227120e0014433894b17fa1ef4015892d0fc62fec13283750c8230042d1846680cb00440d2801d1e82163471c80e7019a17f427984e107de007c186816505f6059c0f181e1044e241c00281c90f76220c032801906de15cc7b38641074a16c4338900c80cb001479582fb061200ac0328e8705360a1c541401d8022069400f816502ce007403381e703c201b41b78069003101b60368f4d1d8e3dbc1eb80210416166c0d783a124120de2036c4f309d21384277868d045601b42b38601103e16c43bf886720f501b679d8eb90b62219c2c7857c80cf019c036811d04570ea41d78f3a823b01b40338011019a17340ec8231003a19240e0811d1e762a7c2d8803b00f60ffc994411d82ce059400881a5023a00640668843003a13cc27083ef07ae03ac475411d80da007c033868d002213cc27083ef019a210c00e830d05f600b4113811d07ae159c40c881f0f3a1dfc21488671ca60ffc75e406d803e019c00884f309c206941f780cd0b9a0764421801d061a059417d816706de0064016802b044e01b408e85671032207c3c6877f10ce394c44e8e72823b00b40b08889125a2fea036c68d073e0ebc98d88891809019e073801109e613840d283ef019a2094421801f003a0c340b282fb02ce3d341eb806706de006401682271d8e082c65d40679cca3d340b281671ede0e841ff8a011b4a2b6c0338018803b0334073801d00da2094720406d803e0044066801d1086386c0d2816502ce01b4016801906de38d41ff80eb11e101b60d28e31075e1a3470d816502ce01b400c836f1c6a0ffc4af406d9c6200ac70e806d213e393c2d790790892055471e406d8056387471082fb061238b414d82871832019c53b401d80220694718801f03ce078c0f08e411c5a38841d7801d00da492a00ec0270b1a0ebc0b2816102ce00641b78e350b620074441920d0f760dec0d88023088609fc08e8e1c819b004400f816502c208ac06681e303c20e344308e211c8239247188e2d004e163c1d790a7110648343dd837b0362008c221827f1c3a00ac08e4861803e004411580cd03c20e3417d830d044e13cc27083ef10c22424486888911b60ebc436490d89e6007c00884e1034a0fbc11580cd05f60c340f08227071a2184073890d00ca253454549099ede3b1c7d98f4d07fa082c1eb8cb290c306940b2816706de174c00c806d244d0e3671c8f411f223e1c0028da70b5a19f42c69336819b08ac00881a5003e05940b38909071a38e47c88f870cfa03341b7878f003208c401680050ff3219c43087bc819b08ac1c68f871f223d0471c801f02ce058c7b383a5019a398c07780de871b00440d2816502c2059c0b1838d005a00641b787f912520f5c563891492530dbc0b081631252245648c893b1217063c4eb47f989e613841f7816102c624521c6c01f002208ac48484f309c206941f780e7061a0bec113890d003600ac4b485d30f1e08c4485838d12ea019c913438d9e9a3ae47aa87f9071a219a485ce411c620ebc485496989e613841f78bff129b2b1c49483d712ea019c65683a1075e3dba494cf3b07fa3d52486c16502ce00644bf85730b02191432089830d4e10543b08988921308044868909120d24360168e189213222448483af1c82082c7634909834a22240b281671212236c1b78019003600ac485820b1d8e3b1476785ad0c01242e0b08e211c82392470e859b0d1a16b483c90a70892220c71e87bb076a06c407e8b1a921322240b2816706fe21b47108e411c92)))) (q (q (q (ReplayFast.packedGroup 6 0x103c268847e988331046cb4cb38692193412141418a7a05040c64c7f8b9e1bc253dca7b059531a627684df08c131064fe8e0e983314bc8094c0d826e46c25dec70105d2030c29f85c913bd16062bd85810cc92e1e27280a101152c6e13882c695ab194c8d9404b8312012c8e34ac78656046405981749217242c1134a9f916a2a5e8e284e894fb179c2c2407d855201f253dc5d1009a076253bc5c30de108f616084f480fb0d0c156823d00f929d6129824d0b9a29ce02392fe8ac307c4023856091e323c47064a638a7e030c1748189238e192436c811f018a4752509c31d0e2127f63a78e0a93d3182410c49dfa3ce49024ebc1b5054127560e682d29343044c14d499d8c6612b24cdc6490db223b24cbc52f205124de08b8273131906a60d489369327197c061418b86560d4c91c91d9014202cc26c84df0316059400c499189b242b2400c80107c50ace159824083b704c40ed473b86ae031439d498d825642524c4c4b5086e118a0b2c16504e6477a4a6c0db1299260e3e887ac92ff471c040890892eb200c407496d8a7e19b24b4c6cf053d257e08481190031254e226907892a30f1c484494f8ada4c924a6c0d90031252e0828018927709d424946c38d8612ba49bc273003124b628a88d508bd24a6044808107dd02f68db817b005e02f248cc17b236e00bc948491584ea0c4a486c5710ada1bd2485c1f901c124260c491c700960382483c6b30b09075e02381d683ff021c0ff48fb89821192478c7551c1523b629f83570e8523ae331858491cf130495748df8c92030a46dc7d1257d235627583ec918b1854912489d90021f4a444c32d236d196632c865d0b09132e26b91a481330ea404c43cd89960f3243cc51120e512461d484908c030ebc30043f7875e0fda436c34921e50c36291830c80ff16b403f486b8b162812433c43714c50f9620a83e490c30cac84344e9868a13a242fc04115a9211e28191aa895f00942574833864e478240fc3311f851f7e28890988f8300fc4194291a3d649520c5c1630315070e14881c28eff147c961473183da31a236dc05510d51ac629c84bf0ab518ae0bd930f017913ce19781170d9a0a7a277c1cd253113a6295900089c30cc43e044d7815a48e2267c0af25810ede71f8e3d09e90ace8e287350e62133c1598126871b0cb40bc430d89464792181c34d1b6d0ba629f835708d90b9e1df850109ad0b4e099834f058d099618382f7036608a2115c51d02f508961aa865f0e79088e2d1837283930ba4173877a838f14a421892db08f9070e07886b082cf169411181bc80ff162403f40e38b464bd2066c27f0c8d026602081c280f71b6c9814073889a0a3460e4061a666071a00ec58d0762217a008c011003a01cc024801100c101ce1cf81c9131a489c030c0611ed63d9c1d68f3a80c301847a383a71e8101861d183a11f050076077801109d2138400e405b8b3613ca008c01100920ed40e4877e80b301dc0aa81f080230164008924b04563d9c1d28f4080b3016400883b72495004602c816502ce0e7c1c681c900223c347b78f8700b6018477481a500321f7c73283ff12be01cc478406180b61c8c3ef8e6480b7011c0218ee90e463992008c07b061a0c0c02d8071013200440238043049a018204cc16102ce0262030c07b02c2059c0308099844a02e2030c011013201840218a7d14ea1a34169405b861a0c0c0668011013249d402d804700c2010c430824d14e903361cf807b061a0584274830309de059c03880b9017608041e5862b04ca03340238043008a038c12680c1093e025c2c784f31e763d0476e87231cb103360b0816701760f2c05c820102ca26340668019108e1634279881f0009211e7a0881f8d1a23ea066d20101991c76020886689e7009c43642659d663bf40138878819b069444488ed04ca033444e8f671f220104423438d871a004402d806114fd0e361cf807b005203bc46d42d3903e3c1202cc3b900b1039e2df80410cd649ec0e3405980f61674073912301ce01ec2ce925300f61c742ce80e7071a010c07180590bed038e07184f309d213842778ef11eaa3e447bb82d31cd9038e9a4830d0606093c07141af804e166c0d7471d802200a403d80e70b3a1c721c6c30d0606093c76c838d002200a438ec98d0bdd0e367808f150086395c203823f00ba303a073c07b061a13a4181830909de1a7434b8441118a171c2e185e7049e1c740088043008a127c168838d2692039c74b438d82c62ef46098c11071a301a38ec8c50b8e01ec34b869d0e3a003402b88da918b01ec34b869d11aa004438e88df0052236a38ec71d118a3c047828f151db23bf472b80410742211a462c71d061a0c0c127801102ca059c9a4802911ce07bc462899113260062473c16502ce253c4a8801891bf0044186830301d2079c12981d891ab01ec2ce800d11aa236c02c85f491b705840b380b90c6e02ea46ac07b0d2e0c0c279830d09c2010c023824d01320fbc9a49271152e2a640718a9b08263e42071c16301c62a6c13280cd080e3d9a44ecee31caa10047784889861a0c0c92b487980f605840b380bb01720f2c10082251d66166c436c379241206ba433c5bf10f12186539825b14f900762ac801c903f3b8c11b8e628efb00c440f45f18b3a17c2361c77d0d850ede1db8f86903f169411281bc8fbf) (ReplayFast.packedGroup 6 0x3eac1568d630cfa4d0c7d34cdf861e0c14127830b05923d8476f8f271dfe3d5c156867d0472337a891cee71e163cbc7d58fa71e960ab411c858d258a071284cd07121324c82856d0ad07520ebc79f50ad9ed20e947a15099829642641d590ab87523e1284ccf6d07663da2838d32103d207840f687031e623bac78790711ee201042df9099215a0a9c1568fb9215617247da87f70f921fec379846b07220ff47c450ab8e0a1c0c85586f8a15b3c3c79890ad223b0d746a850f38b4e1b3a844cf0f1dd60c3c182824f1f6a08e484450ad9dd63dc4187830506160b2485685c9049e3ed478782391e620d7467850ad8e0a1c0c37790ab9e9e122c1d18fa2a13307b40f08eeb20e23dc40f48f311d4a1e6415587c724663c3c97b8f30a0e307b478781e11dd64c841cf81e920e2426411c82371f6a2a1c73350999dd63cc475282ab06160c14163839f061e4264543824f211142667758f311d4a0aac1858305058e0c3c12690899e1e42647985071a11207b40f08eeb03d23cc4990839f00a63ee4156830b060a0b24787830f20e2093c84cc35d19b142260f68f0f03c23bac11c90711f69421e1da924aa0ff3b940208f68a0e341c41b781ed0e0e1c1427384df0e06068c2e586650b0a1694354907b8ab21bda839c5cb0cdd41c61da8488a06715b437750318b9219ba2c8c591088e0f541bb5029846219ba80ac5b10b663b8238ec2390e39162e2c6858b1eb9404e02381e300ed40260208060a0034b148184fff807208dc0304aff8ea246ba56fcfff15fe186c56f4fff8c32185c5714ff98b1a0e9495140618b6601827fbc0af07e120d62df92768fc30f7401087e110693f9614491409fb7001488e8fc3851a40ca7decfe10cd10a4618b825f0c2e0a427d9c27105ba41c27d7c3530a7e1e240c4812b12993e7e27f8a589f23097c1b24f8b8c661d6c1c5462785aa0d921e2c627078927f637f81f5251a21b245dc8470d8222ea473c51911cd275e3a889fc89df0b7c277499785c2275a4c6c10713191ac61a4899689271434358427b84f6124a7c3c31d21553e0e1a290089eef0cc48444c27823e309a7b9c34519b1338e1a0833d0676338a7b7c3270e213dae14f8f6785ea0b2a097c105025d3d560ca8bde9ea3473c54240b98026003405c45d38ba6161215ac32f05693d3628f82b49e8f41040b58ff692bf257c8db45b9847216e27a0c4fb09f235ca21ec5a50c8904be21e812e9563491455887929e7713ec27c8adc9e6f08341058ff88c57147c8ff80810c553cae2d192cf0c8916e62dc8c869e4b1b846c84f2186360c6459d4f1d89d2353278cc4ff09f613e45c44f1597d2128c5f54f119c0e128c6fd4f0d865e4bbc15a4f09855a30aa782c51b07d908f6139823c8aaf15c42ab423d861609d411e40ab81560062780c5a517c104be139812e921f15b44874efd8322064c5bf4b8f97be2aee0ca8b1094f313f427f84fb171d1a2e17f868a94a32aec0ca8a50948f29e40ca8a469cc70cac14f494b805e252a374c3510dd2398a77dc31b06320c7459e49f1829e05244f8487f8e0609c443f4ef18b5a1772771cee31b21293e139810501f12916527819503262912776ca9904b22a22567c543159d3ba62bc856d0d9d08ae057822a9b9b13f427d84f91b993b8e2518d889dbb136c07c49699b5a25a276cc52308f53b3e28c881e895b0d5c25642178c32024c10b4ecb90da47cc4624ec784d639ca762c5a70da13af6368856d2459219e28c886681e703cc1894e0f86ae0584381833523de383a161c0b3021a05d2079c2c301e53ae629d8440920f479c48384f4895b058c38191ef095903ce07986b58d6a09f2759c3210a0a3f92757c0c525bd3a1628e810d1d0913be09684ee9d5747442744e97863a0b54423870fa3ba4972090c121115d12ce1a284b2840f0c7c103828905021c3a747c08d23fd0a3e18b828e9d0f00cc1134e85816a05da740c31d0e2539e62e7926092a313944a84e7383ea0c7c3a0471586461c52736c6c1224d29f62f48a7c9cd3169431e4bbd86ae1c0c0b191ef241e18a45de4e6586863ffa731c2790591397e0e6834d23f1124e21f8492896714ac2594e598646231272bc6bf2605395601480ba9ca709dc1654e4f8bda1aa2724c6ad0de139162e2858482830d3c0a044ef84ee13ba177c313010f0924043421385de0a041094e4181860ba48dc80c0915f0d1437088af09d11c3e40388c10e1d29ee96f813314f60b4a71fc5a1037d38f62d081249c7303f492447e98a1603f43f44e35868a4232718c59f0da10b6e116822900620b6a716c75b132523ae1a0908c8cc3198447549d5863208624d0c2e113a906d60da89a09c530cbc366851705691cde39b802d053538961f18fdb239d38860fd80a320fd38762d0859f0541069e0d381a5049d386e953870e8e6f0a6c6d681bc84374a9c10d41cf839e0942259c6e10e6d04f621b84b30a2a117a09cc13d02720062028cd9700a209324eac27113a9245638289149b2f094c12685cd25fd23c64788d969c331454918460586ae25fa043c0870c0936de6db8e0c9c1f147c0b091d3177a17f406144ad8a3612b43138bbc9b6f383c3a58d9691eb36b447a829a9b5b0a6c2d3829e9b4f0c9c10c92a70e29341628d863305690ace1a487d70565275e08989d699ef14a441b885309a3)) (q (ReplayFast.packedGroup 6 0x3d0c34185dd1102224c44183691eae0ff42fd86550012257403d41eb806e06347a785891e861c1c38281a303d616142e885c91dbe02647ab41eb83c2259a0c6c03700da07840d185a1031a3d0c383870512ae16142e08f5707fa310a0c6c5a1006e3d0c03681e10e0e1c140d183bb031a19dc7ab85c10b0216120c6ce1f18e500de0ac81e1031a297401b85a1031a164c0f5802501f6056403681e103461124838844318d20dec40a925b0772052c08091aa889303ec383870509be1c0427684671f3231242268c5718ce258430a85850bca318a01bc18d03d6009407d815900da078426f870109da00dc2d38467089216c42488f99089a319c628861520f1124645092031c9911267c48fb707aa11346284037831a164c0f5802502b20da403681e10e0e1c143808703034600dc2248f8907aa31644ad895918b60de462a860b0b0a205433b85ab0cd63ed443d92730b923bac7dc86dd0d71112601b818d02b2078422483d50d063152224c5b1031a07ac03687050e023c1c3428490806f06342c981eb004a01b438287010ce200dc2d885dd20f2220c221844d241a228422440378ce206342c9860903d600940ac806d03c21c1c187870505fa3e241ea895b06f2205440c802d111e06f410093131f6a49cc1168723006e3baa0c6c1eb02b201b40f087070e0a1c040d1818d1f1a169431e867107763e242d88491a0f2110c22684498d9e3e621ddc7070e0a387c624418d892206341dd43b79f4a1df41db43bb83d603ec2488c6906fe01b40f084bd0bae0eec6228449089a3ea225ec1eb01f61244634815906fe01b40f088251c5e1134622896107762b1462f449183d6056403681e1097a394424888251c5e11346228961158a317c7d84ac583c21c1c382870103461df42d28e430b0a179431e482583c20f5c628844d1f822b144128fb6892307ac25e8e5100da12447fc8f351c5d3946382870121e512f60ac81e118ae078403684bd082a318225ecc49097a31c2726c5b10d064032717c1e11f821df47264a5d87aa315a0f5c1e114ba0a6427684df03d6054422f4e1f8bca387a627c60f238107ae0f58a5d03c20a647cc81511f0a111c6324ab186ba30f4618861b04cd07ae0f08a5d05320564383870115620f541eb8c4f0b4207ac62f877d0c7a38bc71586970d3a392c72883fd06be30ca62fc5a100da0784383870503463f047898e670b0a171c2e08eef18be3efa733c95712c20ee42238fa49c3f259c2c24c4f989e01b49254c4f86fe05441dd4ac59f920ff46274a5d9d122974558c15903c2315a52ec1e107aa0f5c3d0ce910efa387a3c7c4030eed1cfe38287030ba20afc378418d8b4e06322bdc0330f4106360f087050e020a640c645738472302a0c6cc690d9d05660f084f109be0fbc3be83ec80db05640f0802d00da38fc0c690ad1ee106360f0806d005a38fc0ac90ad0e7d01b6036805702b242b4844830500da010c2738045031a078438282fd09be1c04185857302aa05442d0829f23b62b143674573860a139c0c68e6714ba3a92036c02d02b2078403685730af606fc1cf82fd06164224856878f257223d67b8873f9e9e0e847c4406d83c20e7c01680770e7e005c0ac82fd0616068c844815102aa01b486088f5037501b60f0802d073e0564278830f00ee1cfc844815502a2052c85687070e0a0bf418284df0e020c2c0d1808b07de03445368ab116361cdc6d68201045a161431e867100da41fc1d08ee11e523c0c74f90a385560d74611507f85fa137c8db8e331dbe3bfc7418f271d3a05ac1ae82ab16c501b67c48f071dca41fc2e0806d1f291cfe016830b09da068c00c873f02b2422684490a31eda0e847c250a3875a0e8c7b450899e7e3d0c1d38f4a94db078418782fd037606fc2d2822c8e7f052c0a880f882b30e7c39f908903c20c1418581e9029605540ac8a6ca11339147a7461f8bf619cc30f473fa1121cfc1cf83b1075e068c382870706de16142d585d31f0a052c0a88155210a3b947508e891e5a11ac85140398cfa00e4036478f82a21e3a39fc39f00921cfa844c39f00921cfc722836f0e0e13c4382831109ce0c1426f830b0346174c73c85851f72172c7c483ad1f46052c0aa8ea505963cc415790889c8b068c2d08e449f571c1438185cf1f55056623481590db508ee11d88849e6b480c25749539e623c9c79a8e7d0d06254a2e9c7070e0a0dbc2e951ab9d421f047ce51a5877e14a43c850738e0a1c0c8394c7f8e0a1c0c63f50738b9e121e24386ee9d8b1c1c3819072852b1c1438082951d891c8e7758f0f0e0e0c3c1828703049a399c3378723224f172c7b851238cf201b288ec28b1a49426624586ee83bb16fc02087050e061bbc0ee86f09c8b1c1c382836f1c8941c638287010d9d160638185809f57121c37c4e9b855a0adc74d4fa78e021c0c3b14cdf8e0a1c0c53b41e983d23d2c1d78f848f4b117436741e987620ecc7a141e199be41c499081e903c21e941d78a6c958b12fc52b47a59d423c1c77287a51e5929b674e8edf1e4e1e9477f406780ce2b2252bca4514da2b140c78a5699bf4c841cf909909124c841cf909900a6011483881e903c2337c3388fa71dce16cc9a091229f4f0c2c18282c907623d8476f8f271dfe0ab488e4cdf873e3e9c1d8934119bd3e9e185830505920e7c7738f0b1e5e) (ReplayFast.packedGroup 6 0x93c11c8cf500e22a6202ac36f0006056403687070e0a137c27681a300aa01847a78fb507aa172c2c285a71f6e421c7d1845f088e3e8c27384df0ab2152c6e3406180da01847ab90870346000c3418589005a0564036818d1dbe16cc2ec88850fc63bfc341858900920dbc17e84df1ffe3974762823b04620194719418d83461c14383836f0b9616142d38f4b1eba000c3418589009201b40f08469054e06340ef909f1d3a3d842d786ab08ea29920c6c0030d06056403681e10ac622143f1818c80c30784182830b00c211a40ce933d02960554165419d80c2000c1ea819d0346174c2d38fa9000605640f084e709be15642a58c52833b068c03085d30b4e13b426f845f00060f540ac81e11b9611342238e8b029e3c2c797807f86ba30c2030c00307aa1a0c304836f02b201b40f087070e0a137c27681a300fe172c2c285a700c23bd415f819d1dcd0afe77a84df09da0ed40a88e7708ce1dc20dcc1b90b2101862d985cb0d06162438387030bba220c90688a1000240a403041bd84623b1203fc6a318a9015600186770c9218240ac806d03c2068c016805500fe1a8c0de83d518a906f62c480490cee19241b7830f05fa0c1426f81bd0476094c72e811d1ffe3b7a11dc0e901024a2400c8103236d06f6304830f05fa08b471983d9041e32e203fc00302b201b40de85a700fd06e690681b880ff19dc324860909be13b477f86a31e360f546d483b500fe3c2a0dec02d000619dc324860902b2078418287030346174c0de8eff0d4647e41ea8dd71a02194c6e041b99106219202ac0030cee18247a783d500aa3c3a0cec45f088e372a02acf4f0c92056403684df09da1a8c6d483b51f4601542d38fb700ff117c2238dc880ab056432481e1060a068c2e98be11dd647e411c8d0080630d7461a4003801201b40f08707061e13c4382831109ce0c1426f87010e06068c0ac8f691e860dbc7228f890062000c7c685a50c7a18942e98e791e0e16ac2e58ee5049e3e747ca8239214e304c6058881072619ac60886e10389000e01882011e8600247b48e451f1216341b3836f00da078438384f10622139c26f81a30c120eec7cc80031f2a17ec33985ad00fe220c440888d0c3a1a8c4b1887b0d561afc7ce8c1f037239e2001c0091ed239147c4843d0062068c382870700123da41b785cb0b0a06e47228f8900aa0eec100806d03c2158c44188811e0e000c2d98ee508920472001cf991e8648342578e891f1216341b384df0e0213b40ce823b1f0a117c966844700060ddc6338c1d0c1e395a0cecf2d1f123e647a1858d06ce1c047ce86ab057e11a4772819d0ede0ab443d92050c1e30b215fc30506164a5202ac0091ed239147c483bb1f3200c41008f430b1a385c03681e10df6121c772846900aa077c15382bf1d423e7435585af07b63e5478386850bb2220445186e508d611d416b82d887b716bc355858d06ce17ec339807f0dae220c440872d0e56223490693031146187c30e819f0006068437283cf07b61c34402837a890f00247b48e451f120eec7cc8609006208047a1858d06ce01b426f84ed033a16cc2438f950bf619cc03f8883111a4c0c30e86ab0d7a3e7483986a308be37da243c2011c8a3e240368f070d0a3b14224c2310f1510f63428f06877700247b48e451f120dbc7a1806d03c21c1c27887050622139c26f81a30b4e0a642e98e790b0a3a242d582951f3a3b94182830b1e5a0b241568c2503960b5e1da8f84806305640188e3b07720b5c7c643b98e0e1c0421e42d79e860f7465d820f1e0d00c60048f691c8a3e240f08031037a169c7cc856d0efa3e347a1858d06ce0564036870105ae31d438287030772121c7ce43b990d61aac2d7888107722ff44a4860f10f50ee6308861b12b221ea16bcf991e86137c38084ed1f0a117c2238c511802186c633423b8e0a1c0c24341eb8b1a12bc361920d0ad21e8a0ecc7070e021a5c31e417d8e0e0c3c18287030cca03942e6824c806f00b426f80e923b64a2201ac7070e0239a2019cdc11b4a28042f285848013056403681e10e0e1c0c01b8f4300123a0c14c817d1e9e16c42c580331c661df47a986830bba2204442925b0fc63bfc0c6857b052615b4760820104c608c401a83fd0cde3d5a01ac60720963b7c01a81d8831b3bfc3808ab11e4d01ee01d83ff209500ce01b8eff011a05f40f0803700123a0c14c803300da29b4149807b0402083c91b8f5282fb00dc0ac806d03c21c1c38081a30b4206347a983bb0c7901ee7938f5d1e863d3c2d8868d04764c8a004c0371e86056403681e10e0e0bf426f8701034603ec0048f530efa1694322863d1c6605f41008eff07763d3c03d8f5707fa05ac58f407b8ce21c0434c8f6503d601ec0b58b2683d71c0c48f407b8e961dcc1334009806e06347a785b100da3d0c0f081eb0ada169c0048f6100f6077476f407b9eba3d3c2c486830bba221c91980fb267229cc4a982a705160b5a004c0370b4e3d742b6818d1e9e16242d8806d1e861a0c2ee888124b603ec0ac81e105fa1c04381830b0f8201ec0048e9d1dbe210c15e8e5d1b5a254c1ff828b183507ae0c680371e9e16242d8806d1e861a0c2ee888102b2078438387050e021c0c0f58f61001201ec76f896724e501ee92d866b06d2067435c88350dbe1b8443d8c790c1e316a004c5890b62))) (q (q (ReplayFast.packedGroup 6 0x5540224055a4963d9402a8fbb075e3e8202ac5c51eca01547d6804500023b5c17e84df061613b40f7815125723a541518fd508ce01ca02acfdd1fb2139c182830b09da12847b280551d5a126423a86db1df20b4415b8d5507622bcc7dd40559fba3f6402a80dd1f7501567b280450b5e072c0a28e94808b3ce418784e7060a0c2c2768f2300aa010c0238049008a39c41268ef91f023ab41638237055615847ec849f08f2337202acf3900aa038c0ee81bd00020bf418581c5053a088c0f38c2084471c14182870306160b2416385c321310716000870505fa1c0418581c483bb000476b87050e0209fc1448e311fa906f6071805500020bf43828701061606f40e2c59f077638c20deccdf1fb23ce400082fd06160a7461081e71df20ab468e40e39e72015407180011dae1c0413f8289050e3f547618e9481c73eec02a81bd267a3e042d880011dae163c7918701038a3d9401383a503621efc3dd922f110600841bc85dd0732110c1e5867101c63f1a0e2cfbb00aa06f499e8f8100020bf4185829d1a520ea47d041bd9fb2000479c8305061606f477c81f105923c220dec3db1f763c8c38292cb1f023e840de868d075233f46dd8d6f04b21aa43538cb10c620dca0dec3db1f76000479c8f2305fa1c141858fa10d1a0ea46dd8c491ade1aa435381cd2396088c14e405580aa3be49658fad1f0206f492540559f5a3ce402a8ead038a3e040de8820838b0c1418581c1058e31fc75681c11f5a000479c84e709da3f6424c847510d207c461340558382000479c8f23060a0c2c02a87c70f6e07140298fd9059216f415681dd0b2307c461541dd87b61c1c38288690b8a11ac37286ab1faa167c2c2835d1385071679c8f231f5a01543e3923303820c141878f8103ba07147e6824f047206f41ae8ce48ac300043828703180e29dc2b041dd9e72000476b8fd9055a050c5698e94838b17240ee81bd874e3e8202ac7070e0601547c0804110be1fdc93f82311f9a40c47ec405580a63f642de82ad00aa07140de8fcc8b1b17240ee458b860e0be414d458184161fe2055c3db013e02aa2bdc3db014e22c22bbcddb0ea235da2b4c10f22a5159e1a7813305ba1e4a2b1d1bd24d112f606b92de895f14ac37f843109f2154443991c510a61ccc397847b05da1e3a248c53708dd121e293886c88d31d248e7445f89460782224c34913f9111e108820b21c910f60008005041a3c1a215c0b107dd10061ba8381082644aa1fbc3f706c20d7487643f7a2420d8c86443db920201bc4b343bb8f4a0a6a1dcc58d004e03fa0c6c0d70319039e07383b78f7206821dac0d70f110e4e1c0840886fb18cc8e9437b882e0efc7e2436f866618d41cb4311866641aa177c27d05dd0b5e05783ee85970d5c96a42bf8a3a493a14cc2b722210a5619191eb108d0996132886085271054417423b9eca0e847d041eb8a4e2bfa0f0d23d0aa1077e3d882e6837f07b40df41d98602089a0ddd0cb06ba43ea0dcc36106c643120d1c239190d068610681ae833f0d4c96a419d89b246da0c6c353238d05660cf81a10e81047628590a9085101b61a9818880cb11341be40618ada15dc3204055855a08e40e240378d9a3eca01ac5a30e2e4a6a019c181178900c628685588043009c1bd401d9e063c7c2388f0a80131b8463b400389ce137c83d400180060564004806d03c21c1c187870505fa068c00085a11c8a3cfc01687311c7e00740108f75045a0f540188f7b006600dc02a40318e0e1c142e08a0f0b0900860048e451e7e1684001815900da078438387050e06068c3be803503b238dc34e8f7b07ae3e0450785850b8617943948f7e803b00240008e451e06000c0ac86710d1200d47ba40018002000c0048f3f1ee200847ba83d5005a056403681e105fa137c0d18f03003a38dc0188ee107ee256c7308043047501562008e60806300240f080031e7e3dc40108f751e060f540ac803100fe3ca2018c00300123cfc0108f7500da0a5499c8f7d1efe16bc0dc81551ed90076341858d0fc2224400e8f7b10863982010c0091e7e1634001815900da07843be8035077238dc338820100420f5c2b38819241a1e3444188d91cc200744218ef11ef5007680a860080030154030836f0006056403681e10e0e1c1417e84df034600b40248001003a01940c6819d1f4a3efc2e585850b4e3f0422381df1c8e08ec73582991e260fdc777811d046200c40dd82010f1500c6789806d03c209fc0f58e91052600c4799429980061a3478941df80020074032819d1f4a068c382870706de3efc2e585850b4e3f04223818d000605641eb8dca833b0dbc001815903c21c1c38281a30efa169401a85850ce216ac2e586011c9500761b787070e0a068c7a98f570b4a172c2c240018006056403681a30cf600047a985a50772174c77f82011dbe08e43c540018b5a000c33d806d03c2163403285d9110648342b3801d1026000471782990f4100760f084f109ce137c27683b6800301b42d680030cf616342ec8883241a159c442879d009200b41b7815903c2068c9668001033a1df42d285d31c560074713419d85fa137c723823b1cd61004215418d83c2137c2768c690532117a032c06d210d018602a836f0006056403681e10e0e0c3c382830503463ec47a7877d0b4a390c2e985851e1e0f5c77585cb1f6a) (ReplayFast.packedGroup 6 0x86005801d007e00e4010405587de282a024c04902fa0f6c014830b09da02044f84049808605f201cc3af2495008634680011d760084100820b1c6600e476f80011d76163c17e84df005201247ff8e5d01d24a740a791b6809300a476f85b300023aec2c790ad03d2012402c80e92002397201cc0011d7600841058e330052404c0aa81e901dd008618782fd000200841138ebb0b1e1a3401480551eae027476f80991e7e012401c805903d2492a01cc0e90072397204ec3db00520c2c27681a5029e011c809814901f2430202ac3db061e0bf40008227005213b434c929700aa17340f182bd029e011c809809d02dd015676f80011d76163c1878305046209345438f3f215a4022010c68d0e0e0c3c1828703004242b402a85cb0d322a1c602866703c6093202ad2cb1eae000475d830f060a3b7c127823900722a042c08e5d01d238ca010c30f060a32bc5fd869903c63d5c76f824f047231f2005c01d007e000418782fd0452002c75d8f53041a32c4010856d1e9e1ff485640219e9e000475d8f53041a3d0c34684df09e20fb418782fd04521c14380870300aa42b40f480211eba012436786f70ec612c416c86a280ab0f6c7a780011d763d4c10685951e861a3426f84f107da0c3c17e82290e0e1c146568caf07b21a8c7199273257a3b7c7ff8e5c8043000475d859503361c0485681e920e63d842d786ab0bb6262c6688c4f1975002e26f84f107da0074000800b0b2600842d4805501ce1a1407f8005087a009c99d40ff81ce0f541d78daa81cf0f6c000830f05fa08a438387051d923e2410683d50d1232b465c897b07421a8c893858480ab0f6c26f84f107da000418782fd04521c1c38285ab0b0a01547648f89041a0f544bd4055834a16bc2d980e71dca0f544f34021803a002c26f84f107da000418782fd0452015401085af0b66039c07f83d5195a083476a873f1d6103fe7ce873f1dc9039e1d790ad03d241cc7ce405580020c3c17e8229003a3b2402a8f8880430084066c15503d1008634285930002008400283d500021c042ee80ff110600949068e7506ee0a5c221864680431a142c98027041a4d12005c0010e023e347668fb10d1a009c2cd83af01ce002c8068883241a1eec01081b108860332005c5af0b66002c39f8eee81cf0f6c7d880010e0e1c142d48fc101ce16ac2d98585034a3bba073c0011d9a166c380900d1106038e0718dbc803b0f6c01f80010e0e0c3c38282fd003a06942e381e50e7e16142fb85f12572161c34d822901ce051492584df09e20fb40e58f431ea64af40de83d91c65072e1ed84df09e20fb43828707034a16142c3873f03963e347cc8f9d0d563e54000800503360d9c2fd85b510f60eda0e5c3a103960a947ba41cb87aa06f600092bd197608340d0c20f1c4505160008f071d6a3c5c7898eff1e363c7c0cd80270bf60f541b385b50d5615ac9178065029e39ea073c01d03ca00fc2fb830f0d360c1412980470355007643e801c807b137c27883ed06160c14168803d1dca3bbc76f8055841a0f5465d403d81ce015401e82b700163f2c106912280ab3aa402a8ea681cf301c5fb82390289037626f84f107da0c2c18282d11db63c1c7898f1f1dfe3a641ea82b71ab100760aa801c808b00041878305049e3ad476880051d620ff411c8d06803b00fc02280dd03de13b4273849500020c3c17e83050bee1a6c34e824f045200740738ee51dce3bdc77983a707fa11c46d7401d89da139c24a8f0b003a3c1c78b83a707fa36ba073c0e7028a08e46058c0f070230420a2c0011da208347df40e797fe2fec1c08c0281bb07bc039cee100023afc18782fd060a17dc781869b0d3a093c7bd82291eea015611c820d17e90116000830f09e20bf426f85c3008a3afc7b481ef0be20fb41148f751e063cfc1ea820d17f90116022846b19be0a9c2e1924b01ba16fc02086b90f8a1f243dd87fb072207bc2f885f70d36015403980e7074206847c640e79e860ff47ab40dd9dca0e8476f4073800200141d08eba80ab3bfc1d08f06807f00fc02a823b1f01011638287030b861bba01fc0731f76011401f8ef903ca312201fc3db00aa3e040398fbb0e0e1c1406e8fcd0b8200fc79180e713ea1612073c5c100023b5c383859d0bd23d940738fc6807f0f6c0398fbb01ba3f342e0803f08d601547c080011dae1c1c38287010e0625546258c4d257216147ea85871eca038c3e286b9054e1b8437c8fd881bb037432481c1061e0c14791824f0ae503761ed8649038201cc7dd80551f021c1c1878705060a1c0c791824f04721c744ca8cff0c9629f467d403f80e63eec02a8f81008a03740de8fcd0b6e00fc4158c89028a3be402087f71e45051627384ed028900fe41a838f1df200fc1588eac837b0f6c06e80731f7601547c0804500023b5c383870509ce1c0427685c103de255462592b90b0a3f542c38f6501c6208c41a8ef9028b0ac439f849e81c7009c90687bb00421b040d840dd80e63eec02281ef188d01ce02a8f8109ce13b40398fad07560514022873f1df201547c080e31f9a01cc7d683ab00023b5c2c780dc81c701547c080731f5a1c14273870309da038c77c82c500aa3e040398fad0756139c27681459fb2125499740e38756000476b858f0082038c7ec8a0525a64b92071c3ab0b1903762a48f2280e7)) (q (ReplayFast.packedGroup 6 0xdcc00c45ada60e0e6a16bc50f0ab2139416b45a982ea05dc17a84d90311169629b859b8a2615622cac5131159164e1a491cc8b23144c926458f897e00c22c6c53925511616196822a8b0307d46594327864e473c30d90468aeb13f482788468ae70cac43f45618a720ee44844549896e4ab20bec1b702f906760ce818888a7141407e845288bb186c7124399a4d20e6422e87de89e30cd47a644ed8b3e16741c541e3830e061426c81e289cf03f401e44e198762c940c78bc4844312e40a882210ddd111e2238fe6890f135c7bb41bd894606f2032c02500c90b163a68486856f1d6c15b41dd858a077214ec3550539137e3a788ea806f0cbc01b43eb8b3e4a6a042c3eb0109000e2d08002847f0d0c53142078422081a03ec23f00f9132e38089de85671bfc15943098a563e0a0cdc32d033508f6184823c85c70ca471c421385c6084a258c333177906d617081b4893f14ec107846c89331d6c4ce41a5a5c206943c4448992fe4b020edc75d03b511be1aa8312887b130c945442584d604821ffc4c30abd0ff6288928a851f0b54135828e87f31d2427443f58ebe0ba2005c3ff00150f6e32787dc878b14e40c443bb8a1a12fc94543b98a6e4aca1dbc51b1f150e76293873487331d743bf4235916a471409382350e690e463a3886c86f307d492f43778f5e3ff21b9c96500de23f2175c8bd11821f4440889d505d60d92187d1bf24b90c2e08f88ae860b0e0417ec4a5038d0b660ae8531077e209a162c1610e020cd48f742bd85ea0b1a15bc621056e110426c84e5241e0be41ce42b785ea0c0490784dd07390ac637581e88547105c83a429d8cbe1d0a126c24d15a22b5a126c42508322baa0d3cadf15122a3c30a8a9281df094c077824c8177094c0d3810a801b004c00680ba843b004c006821c852f09c416e829e851b1bf4281876c849f14e40d8423b870210420fec1fd0789089e1a980d70309088e12c925c843b14e40a280d3030d069606781a4841f1bac373801c84171bfc1fc83fd0eda231c39741e98a7611ba0edc5370a2211b40ed844080d7144c91d405f80d6017c00c402f810200bc0d241e5a38e078e17a817a83bb144429c8335236e36c498788a7031202040d241db8b92483c2fe803e8397170483741c5809e48a20dfc34b0e8e42320dec4310a4611f20d8c50f0ab906a637a887f0ddd02162ff8085079106961ed8ae883430f6c7d7419b87b6257a0c5c3db1e1905f61ed81a882df0f6c4a5413987b604e20a2c3db03b504561ed866082170f6c4a640ff87b6062a077c3db06e5039e1ed84e081c70f6c31240dd87b61962066c3db236902761ed811481330f6c978407b87b60872039c3db0c45016e1ed92ee80b30f6c085405587b64302024c3db0995011e1ed9280808b0f6c923403f87b6490200ec3db0b0900661ed801880170ea47f1807a800700b40df40018016000c00e803f008a42b424490ad060a0c2c1638fab00023e741d78f608003011c74d830506160b1c2eb80010b21011e77283af1dbd011601f80030bae002c00081f1189100fe001924b0bae4b2c02c403d8862008e28188ba804322d48e286b0803b492c001801d00424b2c8558f6c80430eac1d992cb1ed1007600580010006175c0f88021249600f40a18671003a01141ae8eb51db639ec2c785b3266e008a00ec00106160bf414d801d182d00f618280010bae07c4273830b058e062401e803f008b3cbc1d98f2c807f01541558ea307663a8201ec4e709be308c5df81930ab230a200ec01d00b500867d3803e803b137c38084ed08c2191a001c01d001600fc00082fd0616008414e81c50005008601f801d0042052c0014021807e002c7d3809910fa00842e185c7007900861ed803f0016026418282fd1f4e1a7426f84f107da1a6c43e80490e0a000418782290e0e0c2c2c285e9008a0b1c02381ab04a64af40108c8a808b0f6c38287070d3a137c27883ed009216142f48cdf14e600f61ed830f060a1a6c127869d09be13c41f6800105fa08a43828707009201142c285e70079011634d830f060a093c00082fd0d3a08a42f4803d81ba01cc01e80448093000418782fd045226c44d9896f136e104c02440998e0a1c0413f8e3100b60544001405b8002016c75b8ed3051639d202dce9305120a3473e40218002008475a8e2b04223c4a029c5c703ce29ca00ec00b003a016c029800106160bf414d8f0f1e620d740378aa480a7000400e805303e1016e0008ec91e6200740f882871d1a014e7a7924b02a23e8c1d192cb1ee10076925805900023b247988f0f060a0c2c029801d050e3a340a18ea525963bac16390a280a700047988f0f05fa0c14185829b02863a949658eeb1636428a00ec705060a1c0c18592cb003a3bac798830506163ee416483f4803b014c2e782c70de1002e925801d00163c3c0058f07075e3bfa02cd0ad11e9015677283b31dcd012621e8f8c8043000401081a11d990086106820b1c8d002e00e800b1e9e3e2492583ad02aa3e8a005c00b007e00043838701004200147a1859b00923e542d6867d00aa033485383b911060f2c32285a301c63e6202ac001000a3d0c01382010ef21eec44180cd214d01267a18001000a1a6402a8707060a1c0494b80490aea4c448fe863d150e08041e590ad00b50156000830f09e20bf426f870100a9) (ReplayFast.packedGroup 6 0xdb442386c124c910361ef8a2911fe10b452089f706823f8408e836b147610344d4858d25ba28fc0628a1d0e96104c2e644b7843a4aac09a888b092d0f7e1ef8a29085a0fd4289924d249610362528a2e87eb17c44a243df94821bfc08e83df144e250c29983f5031e24821fac3670a020db41b5815d0eee212422880fb089e144c4449269137a1b0451e43df9452140452086ff029a0d9c1b6836b128a05742998777109222d422880fb0be2144c1ef8a3f0e96211c44489be87c71d842ad43df82ba0d9c1b6836b0ec21dfc35d844f1e9221242ed877687331c2c227414d873229041f1892507be1034216836706d212c497183f5029a44dc1b090fa8963063c4a243f59a4e0fd222dc5d31165103608e875f14750ff632d849087c704742ca8a3a87bf047451d439989721bfc250836706da0dac517852b097e28a428082fd209225140ae818f0eee2494424927d089e11444df80fb0d8249a451f42fd945e14ac39386ff06ce0db41b4836b0de62734370847b10aa3d7c3b642b38f22114208ec11d05661d3c19f82fd14390bc625f8a28856718ac1788a3f0c560acc52083670eba4512159ca4105661d14315853723a618243bf86bb0732144c1b3836d06d614041ef8831109a113c250855a87330e6451442f186ce0dac25842b38be20476178811d056649ac49383410e9e0bf448b42b385e247fc046894503ba0d4c1a78357067219c41e5842d0566422c3038a4085670d9c15989fb135a263c21086190632478c40087d285671d3c17e899f138e260412e81f50c9a186418c91e305661f3217ec36906d6105c29785fd21190bc651f842d06ce0dac30a87550a0e0c7446288bd0fde12dc1ef411d928a19c41e582fd023a14c430388ef0c1e24141f18902823b0bf4284815b0ce23f8408e82f101831d7406182e90b92030497d845a85e33f84338842d06da0da41b580e50c8a0cf417885e50c9e08741fe8a33245214a47bc876d1072105c20442f18a72288433689c705e228641fec4b907f90bc637f836d06d6195208ec2fd0a12056c1e5842d05e217741a085e513de047450f42f185fa14240ad836d06d20dac31587890c1e03144d58a1f067a097432782cb081a28c441c85290eda0bc43ee42fd8ce210b41b4836b0e8a1d5431880c305d218ac3c492e30b92031408f86591fc23ef497d845b13f2287c165849314620bf4515445b8186180c2bf835725c61c0c174853902c614443ef9317071647a4245845b0581196693589028cab14ac80784e88bcb1bfc1b6836b0bc919161b6836b135a267c37f83410bcb14bc2f246318e9e2902315c42d096f108425b460f86ce0dac264411d8c2a047225bc41713dd076e1aa81da823b0d9c1b58421023910b62168945096e143c21e44b7887a23fc29c818d0c62183c33880e5096e27841b6836b09ee144c28885dd0a5619144ff8917143e18540ad8f868bbb26b45218a151442152612e831d0eaa105c31544b791fe14e40c686310c1e19c44f085dd0a1e144425b85488c8b1bfc1b6836b0a5e192c26f88c70eda056c7c784171225152651989a5140e28c412e8615250a286225bc4b70a92157c320c5110ec518c621689450a6e49ac26188ff031a183c4f086ed0abe465c3a28a1d124a28fc4d48a0d082e0c6c12e862b8c9e218a307ca3b0c1e130c84d460f943a23fc318860f0a72063436989e1085a0d9c1b6836b147e29044d48a290e9614bc3588503118e212c45b828d108e056c4df862b124a0cb42508513237a46da318c60f0b1a28ea258c31d0a0e18543aa863087c70d5c1b3836906d614443ae84b10186077446b864911a2024c30c83e3105a20dc39d840c8c0f23bc29786068c7b1aec2274631a1522312315c9450dda2492312c4171831188e358852f201d187e8e7861b117a1fbc1f3461d90961142308c5390a261572307c42d1289180630484f0885b10b426187df148227842168601031e23fc506926d1249182e503926d12391806261855f085a1d843a28a1d147614cc1b4836b0c01181e1b4836b11de238c47c85310bfa137a300c41722f217f6325902e8bf727648e48910885b10b44f0453191de23a420b88f8885b130c2af842d0a6201c4477442d8e8a28fc37e84c302ba0db41b5842d0eee22d450986bb0bf628a442389bf24fa17c22fdc03109c6118c2f8c18f12491796807908c8bbb152451745db8a6214cc51045d98c2a10a2264c615023910b651f850b0a0e140c4928a0d085a28a21a8c35103b51166805879a88ab115426484588baf36dc2eb87570ea238522ebcdb71b3e1d246d045d386d60db43b6442d8982145408888e7085a10ec051805e8b9b194c60c45bf8af621bc04544479e6e111a2dbc1030af516d618c8f908b670cd431545b18c121d148e9449f816226421b9c373093d06961b981a4805f0dcc017421d86e6087202fc37300bd083e1b9820e83b70dcc0ed457b86e615ea055c373015506861b981a083370dcc0cd418b86e6062a2d7c373120d05be1b9816e82730dcc09c414586e6051208ac3730229042e1b9810a81ff0dcc07f44cb86e6132a071c37301c503761b980dc819b0dcc066409d86e6027204cc373013101ee1b9807a80e70dcc039405b86e6016a02cc37300b101561b9805481cf0dcc073404586e6011201fc373007d00761b9801c8033))))) (q (q (q (q (ReplayFast.packedGroup 6 0x140c3c8836706da140c228411987fa06f44928119147e290409d802f12890ac63ad91d30efe188402282938cb60ac208cc119145d04fe2928292823329041fe81190277064c4f0411987fa251447f87090dfa0d9c971813f02761e242bd80cf0c46116c5148a1d0a4a12c407d8119056612de4df86470d823d62258c4fd02ea278419687570a6226fa22ec51909fa3b3c0bb808d0bf9113e14e876a885b473c12c870e87cf13ec1b3836b07ce3a3c1f043e786ce0db4418884d0ac50da620e8550837b249447f842d006206f48e4811b02f24b0417b82f5014e026c176836907ce284427d8a3687cf00c427e850714110da6046803106ce0db41b58369146e28244a089870dfa0574296861b0eee20b41f34369811a0db41b5852306d2057451f86fd03261ddc41685f086d3181c4a342ed931a188c0a28184837b10b42e981bd24d24c3c081844f08ba0da449e802f0c5628b44e486ff13b21b843a882ec86d349a48ff80fb011a0d9c1b6836908a2212442788530fde3b642588935103a24e2258d269020647fc046930f06ce00bc31584b10dc2271440e89c689630d9c510881d14291176934810301f64c3c018836706da0da4512894108a200bc31588491472272c429852b0dc211ea227c0310bf628942808a08837b00c40de84f7098e13346e691db0b9a28da0dec03106ce0db41b4844f01f6043408181bd128e28dc51586230c5611443c489cf1092290c42986e11db106f62278103021a03ec1b3836d06d61bf425884511092213c42888530fde1e1c0de808d015a12dc49a845d125512de056808d0062181c2f8860f141106f60878103021a03ec01881bd128226ec31586c113960a3c4ee41bd820604341b481bd023e25140f1c62303c512c60188a25127a188c3158789139212c451686e105d9113e018836d06d2113c5128a2b127a280c291860702ea16a44ec8331023e1d5c4c2847d10b6473a227c031096e28dc5048941089e183c4ee444f80620d9c1b6923902ea26ec19886c1130e113c93188328c1f00c41b3836b011a029c04d80ad028a261c113861b134e0f9c44e92be896f0d9c30f89471422278c318808d014e026c0a2822725c626ac50f8a43096e183a318c36906d605dc0ba85a909b20bd408f91c7018a287c20a81c68c3f148c1b683690c0e48e40ba83310c3e215423e811f0b5224c449787570bb5187e1b3836d109622dc22786c1136a26bc4b88757239d181e37e8523011a029c04d80ad0bfa051411392e30c0e274c50a897d133227fc3ab82ed03ea194c12c86e10b263abc4e2460786ce181c4b9896b1302263c3ab860f903a4044358460786ce0dac30d83e70fde22f48e784690eae27922fec36706d624c449589350eae187a2e9c42d0c1e174c2fdc4f909f6280a2e9c42d0c1e174c30388490bfa0d9c1b6926901f611440c985fa8c0f183c2e9852d02ba0db41b4836b10a61ddc23e860723fe17f2303c60724d217f2303c5b706ce0da4303460f8ba614b40ae803106ce0db41b4836b146e289450491ff24d214042db80fb08a22124429877708fa181e79e8181009e396a2e9c52d02ba00c41b3836d06d61bf42e991db2472135c27b808d0eee20b42f88193130e117450445f186ce0dac4b9845d13a5174e296815d0be217360188a250b9a26ea216c0310a3a23fc26780af23b647fc15f8e85020607942168941146e174c51289bb02ba1732216c0fb0c0e28fc49887570c1d07960bd82f50c4606140f28131085a0512311c0d30c4518ae96f82e50c47033c00c460f86da24f4011892e8c0f148c2f885fd8326278a2f8c15d032627642e689ae8bcb010c0c245dd86a6042c0c245db8a0614c22e9c0310a52286a2e6c6fd06ce0db41b585030d821162159c36706da0dac27c82b285fb051497142e581a60b92176c52306da0da476c82fd0f020bb493c44b78eae1d4452144b194561d24516445d8c360f9a22dc0590e4110b627285be881b187446343fd806228d2017d2e323fe49a4017878887eb129492543df83ea1f7217ec36d06d2116a178c36706d6141c85491ce829b106c92540318062278208ec09d08c100c60188a0d0a1e047452085370ab204745208031141a10b44fb920b1476053449284bf097228a451784b109420da41b5878925c6031450e811f0836071a0a6c11d148214dc47f8031141a143c2ae874524d628fc250836d057e08ac07d832d137e008c2678a28823b23fc0188a0d06da0474250814d057e49b411580fb147e0cb43a589bf00460bc20a6c11d09421bfc1b3836d06d20dac492815b09720bc451785050a561e6c426878108a2113c23e847b01f603f435d811f0db21b844df89cd04e20b747b5411d91fe00c4506850f2516251416b85f08063047451d8031029a426a035c75f00d50b3e3af8395059e0ff2018c11d147600c40a69090806300c417e8a4107ea4b0408d808d147e10b41b3874b07be24cc495845d082624e21efc5070dfe10b41b3836d06d6057429987750ef622fc3f791cf07c225dc2098980806314e417e814d00610a9624b85cf05490bf61ef8539029a047417e8a27145a0f8c515874b0a0e1034289891b02b623cc7f089a3142e1bfc1b6836b0c4510360a6928a87c714441f142fd87be0534945850109b60f7c20685390cda05342168a4111fe12dc17e453186ce) (ReplayFast.packedGroup 6 0x34946cf86c11b1117fe3588aec8bfb2b7420a8ae68bf72aac4238af48be72bd458186c1155517c63298cf08bcb0d041a48f728af302842bc45db8efe13c431a87688ba72fa43608bd48b9b225457045a795ca105457840218042211a059c0b30ad32b24187c19314dd08d629284150ae908a620a8abe819b1ac455f40b38a7a16ec198822906a607dc8e3818901b203340598e8702e908a653f82cb160a16ec16585430be64b5419c830105fe03fc974853d061e15a417082290eca2ae432385270dfe2b245508af515562c0c18b826b1d2e1b044238fd1046915a62f9856904521d9455c864715922bd45558b0305aa39b2114c0b70662058c31a851f23fe13c441f82290142169c1e4902a861f150c2f9876915720c3c17085cd16062b245508af515fa2aac12e8e968b9b058c28f91ff23a61dfc042863920550c3e55c856915922a8457e8aab058a097418b82d5061d15a619885688b772b242dac19514b103c600b80f1108916a60a390a083bb0d4c0ee4579816600622b5c64f254103d635980f50581158e32782a28a8b0d4c0fb8331058606742ee810b028a2e1c8e3419d8256040c0ce45318986465a26bc6b11bc912de17a897e8963140c2838dc487c30dd41f043fd87fa34e2161c33105850ff63608df480630ff401844a98af215fc33488ec8937185430b8cb688bb1c1491a444b81f20062221c74b1c0d11065d786b11729103670186b11bc500c6018856a87fb00c439243e7a37e1ac21c5c5030d821c521b6c5251bc90dae328872f0b7610221b3c10b1c410c462928b94835324540d442fb8a4a37a2178c81723ba16d2176c653082a40b215bc75b06210ace06292dc839314ec21b85170e020e2c90786c905ea0bec1b99315088100c601883fd032a2782022c517008a0e2a08cc5ff241d032e32b82b6806300c40658a3481473a1405180b5028a1792065c9250196046451484a913ee01c447f40b5814602d400c413b8af647fa07fc17905ea4b52065c0cb239228fa065c2ed09fa1bf408c836d06d6151407f81c9116a1ddc0ae82f102760acc25180cb081a0794165890485e313f41b5836d0dfa04642a282ed039222d43bb815d01fe110c2988867099e032c25384b08393153427e81c902f2044418a87110d76262417889db11f6129c4e842f18392044427e854d02f20c5438886bb1312110c07f81930a62133c47d83e6839303fc2a689e1032604ec6da82b3108e07244e042b3927a079447941c98946211c4dc82cb125d04ee50a893514060b2c2518a0681ff15142a6854b08ba13f409d86fd09420d9c1b6836b056602341f0882d0fde1ddc0e487110d764864520836702ba0bc408791db1cfe13642258985127a028426b835701fe2422178c2f114510ace2a2854d0a96117427e813b258248e42b182f125822614198817513b204340c982b3127a126c0d2c3570349117627e813b0dfa0d9c1b6836b116a22f43bb87ef02ba0f8404692c12472158c25b845d127912de1b38709096d158e51689c1131e0cc48fb856288bb0d5c96a845c8ac70d9c1b686c1108e131e931845687cf23dc25388e485db04641f382ec88bb28bc2518a2885db28bc22e84a709461d242a584c7032614c409d82ed13e601c424d42ed823605e496088d705da24aa298ca03126a23a4266c17925820bb617b82f5014e026c17644c793b2274c08d813b12e5117651784a709461174258c49b11ca05e474292c111ce238c17a80a309c610ec0c980190096234a22ec0af03ca11740c992c113b1079615f80af0a3a079222ed2c108b9032e27e86fd06da0dac45a877702ba24fc06580af11ed032e28e80cb11ee0796742810303c9126e47b84a311e5117649f84a312790f9e3a4852709fa1bf41b6836b07ce05e408d92c113120bd418a808d0d764b5438888b50eee05742fe80af11a50f9e3a485270232128451484a907ce04d496a92dd037a0bd419c835308ba126c02780e1010205ec26d84b12555126e3a48527093612c636c8733118e22dc42388e088d3020402180290031117696e9239025e020402f89f687cf149c27e86fd06ce0db41b5845d07ce36d491c808d11a605743bb854b105a0f84474445d88b60f9e20687490a4e13f437e836d06d61ddc1f3445b825e48e402b857a881b05744a243e7916a0bc642389be8567064c479893d037b0f9c96e810d0206188a09dc61b05e104660de892502320ff41598a2f11fe04ec2064451866241f2206c2bf09fa1d2429386ff06da0dac1f3840d02ba064c3bb88b508a20c54198871312e6186c4e944518e920f9c20684fd06d60db429386ff02ba1ddc4398551116a0afc0ba80ad141a11a420a8980881b0afc27e8749081a05d404680ad0bf9103615f832d08ba24bc2ed893c87cf04d496a92dd0b520bfc17a80d3236e3b742bd413b8e92149c39386ff01f604ec43383e682771c24018836702761d947b143e793b2064c0868103127a188c96e42b393c204641fe8751124a06f40c982b3146223dc8e4860b14460f9c20a8a188567149c37f8367081a251c4699269239249b407d893d126a0acc7a283e7083e12ec925440d826a4b5496e82ff05ea0d4c0bc8451021a040c206862311b9114693485a9236e240c05384db01f2188a206c36706da03ec08681030c4623cc47784f9081a1ac209dc36d06d6)) (q (ReplayFast.packedGroup 6 0x1a846da923923b60b0c05084d9028a18140c380c515da2b841768b048d4319646da9239011a1a8236bc25915191a865818a910f0e2b8234fc757176d19be37084e908973f7c18643eb827e2a6a1a5c45d05810a16058863707e10a0e18f834703f103ce0b1870306ae030c174878901e64b8a10dc50b0dfa0c7c049821b239e22d445f81270f0a0a12039c07307e1047628a811c8437186c049821b239d0a06031814f089508b61f5929b0b461a82096c12d1ca50856304899083f307d430b86fd03f20a0410387be83f31bf490982831c360852092c2f701f103ce04380f281a7049411681b7060207e40a28189030a138c06981050cdd09461a582508bc318ec2f0412fa5ba04bc311416f828a136c26c8189030e0bfc069862302de03e2259c6530965070e3ad832f0196264c16586d68107070c0414219863e07d410c407b896a10dc03d83068393058c3ad81c90a7e0ba406187890cb6180c37540458c661d6c0658499008a0bd432d873d0b861a7a15ec0d125f909de17b82bc820f09dc08390948f8f02ac1f847c38dee231a3e0c3252375186619286190126158c90b91e28f7f096c4f547b7898224b211dc41b04751ec69718789019e018c0a244b3896620f41c94307854a4b72077c30704ea03ba37ac0cb044a4a0c26c803e8d17027437a45b1877e194c3d74309877e1e2a10cc6530611083e0fa82590fd61f9c3e8880d043216c411141e980de29ea0e4c0cb0eb607240f48373041e1b14345474d8a3e0cd48db91ff00ae16da375c0cb0e02145c48685ae8daf058c3c4835705d2030c0ff874c85271d6c14986d6890f18b436a41e383ee01bc24341778cda4b7c29086ea80a307dc0284047815a188c0f18131008d043608681768f5f1bfc218900f09651eae1a08eaa824309ac16a81208f4b03943cd47918ed21e423cdc64d04ba43da028c4bd06a601bc028430389de1e6c18147a380de31c23d0c05700311e7629f83571c811e6e06a80d100d20062089c18f17d90416082811300311e4e28f91db23921e468e98a490efd072625a843703910b6620982d88f1b12842ac47878c361e348e7453383ea096429987868f1f2a7c8e7478d91b622f211fd25d10161f5c3e1823e8c4b0efc32586248f1714a495d43e18a020efc20983e084a319341df841704a11e1e32980c70b250e4e29483bf08260e4a0efc15b1ffa10c40ef4251818e306205ec2f903f602f20bdc2510729026604c920e82130cb444481090af605ea32bc8570fb5172e3ad865684a307142e592cb04a11dee86a8fe907ae43b22c5d1091fd60f5c890421f843e162a237c161066211ba35ec5070d791b7e69787571a3d0e2636f8d76870f0e1c1c480308ef307ec00c4775818a1f723b9c7a710a60c3232bc0c30cb6195c174863506de172402286ad0daa1dc62cf86a88edf352c1c08d46879b1e9c3d583cd0eed1d4e5e7825f178d180612e8b38834b1aec30083e4805700ac0d245c98eb60dbc06582e90186172402d474d8b9206a23a4c30705f20a7a109c2131ce50f3642683cc8e8713a455c45ff8bfe2a8209cc55110e647140cd8b5080b31c048ff930f00b2026c09c82268e7f3c946a8473b89f61cbe20a869a8e5b105437084ae8e571054257405181ae0144113472989d2066c5a0456f882a2d220cdc6b1173103c620a904c80b347fc04d9269066a147c0b0834f05ca15ec02c819b01e218842b74725a38a33c46d086b11afd1c8e2748bd68e431ac46ad471d8ca62e6217dc52305f5072628b931903911c5630c8d9a8df314942938d828cbb1be43ab8bba839f19740e7470f99a61d44653470d9ea22b2a385c0d101aa006237dcd41239e322a37ccb810e922e0a322c5430c8a275c3ac8e12884704fc5f343db884614941df83da83c3149c0f0872e8def0d2437f8ec68423084465d46f58a2e4c2a330c7471d95011e02386608ddb1b746bf42ed86920bb2178c75505e115861ab8560804b009445546bd8eaa1af233ec4150cf907a63ad81e88b03096c2c046558ca223c22cbc3170ca90c0e0fb830280cb165c032423f86ae08fa105c52f0415081e37e820680fb1bfc03e42eb86320baa257c4a3095d0a463aa829081770d4c05d46eb818a164a372c33d067e2f4236bc75b01960cbc36b805b09b60e5c3168099041e24ea36fc7571bb11b763ab8dee84ab09546b884191ad1095620f82548daf0cbc02d839a8da72df420e8b768d8710546bb46bf8a86175a35ec6151d010dde0fa83768d6713ec5ba442d969e137c5a942238632088a18ec31d08591aae02a80ea86ef0c940ad826b06ed1a6e0f086b08d2f19346be468d95b6186c545422984522af2342cefb0caa321224ac5c509291a0e6f68d130ca6384a33ec52520e919ee1448fc28cef167471e467389b24b5a337c30701f2011a334c5cf1c91199e2b689ec8ccb4a3c332918b0cfa464a332c6790d0a4632330c0190af2022a32ccac90eae2c0a0f4c0cb041e007432d81e88cab0c8c1908b808ca319443ac87571c2119466cc87531b3d19166d0874d1b3118e629d92828c63136c46a44cb86760cf4670440b8a4a0efc20a840a82330464265462b89f22e8a2e9c5d317e1187e27f84f916f10a9609a853d054a4aaa237c70303ee11ba307caef082a2b8a305c331236d15be2b784f08c07180c04483c88c0f) (ReplayFast.packedGroup 6 0x93652281a1948e01a40d041a78a861da4126926f1b6a190c2e681a723310936522835325aa0934336827125be159c16e8c0d0266138c06c88a905a604140ea8247017703e499580bb005a0a82126c24d148d110652d819515990936522835325aa1bcc57c85430ed2162422083c300ea09348d0458995f2129c03a8a50878716240ca83c28dbf0b841a992d5030a036406d81050dbe055a220c44116011b2e2748b6888832ae45768b05093a11022c2c0ab14dd03565e680ab83263bf41c6817f01562b24365858501aa35dc09f8d7e81ab064c65340ab8e7a064c6cf408b811602ac06a861e8e7b49bc77e46fb868a189236fc07509891b2e22d8ee28d8f32842518ca28d2b11445d546639996128c66341fd844e04c409584bd01ae0d4c031806f03f9113e253844e8bcf052c971444f894636ca032c53f089e0ba2012c065242a009223dc47b1b0d146e486810081a313fc5bf408b83f603441e3809f01150bee29382fa88f735e43258d8c84931b6423d41fd8ef2365a0c5d06308f2456206ec32f0c66341428d86cb0d8e03740fe86a30bce062a0d4c35302c6030c17482490cc606a22a5cbef0eb22f7a269c04714dd02ae0758057015505d603187a0821f149c20c869a815b02b4023810f03262faa087cd91015b02b40c980ad03222dfc22d8ac8815b152c02386b7015a1d44359829317e502b635b869509a6011c0ca86df16220cb4087817517ca1bec05680b28df70cb40878175011a1e1c5e646df97e249bc55d46b7808e2f7a34ac695008e161477e46b397be1d5c5f84695808e1a5234bc32f09311a565ef81950b0a2c4230fc0630031180646386b08b0b16146da8a448a97011c2a5860117de064c6cc46018a8619543ac86008a97011c2a5861f03262fac30f81950326116c588461f9b222f7c0c8845b16fd180693785c997be06445bf456b8ad6097412c8bca8ad72f7412d8bc88a97011c2a18af90166177c522926f1b6a190c3b581a721e9134e0238bd1032633c21e0c4d307810c9667887571a29029e46486e10f0211ea023c04719e2029c192806f18410c960538aaa84fb1b8468e41ff8d6e09f2053c047014e152c2e440d3994e034c6bf8d9916fe35440fa8325083a193c12d815b068612b2043c7890a7e0d5c0ff8087237223b22a5d2e30f12033c0a280691875134e3ad882889832df45bb8b2f16c6096c327841d0a4a0d0c2b584af88be1f6a256c7dd09a62b0a053c0470b92029c6d041e99b22129c6b741b58e7e46cc097c6530d2d029e29381e9014e150c09781b50a8e1d142eb8d911afe0cbc256882916fe36246a886531aee056c25741b583d204bc39f86f31afe06d430084150832130412a8075186113062a5854307821d948d484c100de30ba300c1e9025e1bcc6bf81b50e7e029c2a1861f0c0213fc35946018c0236442538d6f00ea30ea30fc3c10eca46820dac0a71dc6187c30084190a4e029c35888c90f0206d46c8873f08f619760388d6c836b01c45b9412f825e4b5417f82f5036a30ea300c5270d3635fa162c2c509d2353a257c3bf0f5d11ee27f815b0862128c23d84ae8b93011c564447b841611ea2c4c6d90ace1cfa26ac419094e154222fc8091006470c2a8445189462e8a220c6e1083a078203ec6b100f90f7e25184a71ad90f0e3708b6c81431b8455c407d858a2e5a023c04700fa335a015c02b057d01163ad8044808f028403e83c30f12031419e8195088211443a287570186192422f8b5f005e011c69a8c8d0a4a10541df83de88bf1b7c0178b5888a30654971812b06ae14fc02582cb08a234cc5af8d39005e011c2bd8d4119164b0409f84a31a6d1146696844183ca2d7a1e1c07d0786110403e80a1032a34cc292845109aa2d7c6a18d2d1a72472435884fb082a117c69b44d59a66135435888c716be34b445b80470df51356228852516c234c469d8d45008e1054647882f094e01c46954451837a4b745b08b59018a0bb2023c451103e0b0c08184dd008d110605081e500fa11021efc25907bd0116174851b076e011431986ad0daa13b43544441832a2d7a1e1c7511a850f06197873c80fb01f405080a7070f06545a842f38c9e46ca0f4c34f04e20b740f4426f8a4e14945ce407d81421ec403e426d9e42034c19e8b3b1766248c5d58b9916da07d4327841d0ad61f743ed87d90fae134c26a83c10786200c44b82f308221a54349826d04de16241c341c38b92070a1b6c2590c01034e291836c80fb0284069807c83b31d440dbc1951771034e9378195015301bc592407d8a86175c03e80a1032a029c5dc80a70a8602a43b387a5176502a629380a70a86034c0548a790eca2e645c68bab0d62194c20a83bf05da232c46680c50f06202496f84090aa21bcc23891a081530cac09792d5015206dc0ec42418e5211020b7d3011be1034e058832b0c6e034a03ec0a1032a01f43a880a70cb901f60ca80a71772029c0ca8b3b03ea09640ca8527014e3bec19e854302de1d945d58b990d62194c46588cf02ee164c3ec881116da1bcc120925d0dc23f5c03e416f814e4b7406292d11731029e8ed9239014e026c0b747bf80c604ba050c0a115411cf636688291a0a1da2375c7571a8102860508aaa8d43383c2da40a1814249bc2da462b80524a72256c745095a2674322460589fe18aa050c6590b6a))) (q (q (ReplayFast.packedGroup 6 0x352c1bb8ce8834335c46a48c9d19ce04e63e186b0820b00dc077815b033e35d46518d7b01263ff420a83bf0f4e1eb43d487770fde21d440e84450aa103be023819f1a45029e6d080ef006e029c07e86ff0862128c291815b020a04e43618d71193e0f347fe41398aa21a6c43a8d71193e1ea47fe410599ce31ec0ef8ce881df00dc05386ff0a46089c25e811f0cde35246a581df1921029e2918047097a34840538d1a81ab006c78c81fd01aa4b7c97480c501de2ebc5c58b4d05da2e52077d2df018a19b429084a3177206840778105173207d432982ed02ee09645ba41058ade2d1a077c4a30271035600d8f1903fa041401b80d517722d440e080ef16ca073c5b341c196662cc459b815785660bb2077c0ef0382055c0e7c2ed018a4b740378b2083432ccc598872f1655055e0ab8b76820b00dc06a84a30a46041439488cd119e2024408855103422ccc20a8b3083430c7c0e0841516ee2d240d08b6683830c7c5a38b7516ca068612c82d524b904165c88b3f16e22e0c5ce8b5305aa1054082822281ab2d640238b61033e12f45ae8b5b0e5a2d5200dc605003503360ca815b006e128c57c92e9033e2abc2208a85154a2a5437b88c70199006e06a801b025f065456440d580362962068ce05108e22d48e284d680371ec40fe801b008e03440ca8cf1006e03540978ca11af236346c586b1118e22dc3038f6e825f4ba40ca80fd025e06846c0803d1af5068635888c7116e211c0378c3c825f368c6ca803d894600f206ac19502b6011c06a8d791b1a068430040d5808e165c0ca815b038204bc06a8021193d04be09780468383368c6a98cab0dfa211c1a1826b06f1034600d81fd008e03445bc8b8116ee2d0c42388b50f6247143588b8281a3006c0fe804701a225b45a881c117262cd45d3865303ea09640bb41c192da2ee40cd80d500422cca0cdc1f504b21c740bb40d1803607f402387b101a22d440cd86b117262e6c5998b67034f096474b419b919e066c4088b3502ae2da20cdc8c7119e22dc408884701aa2dbc0abc2d50445034e476885d05dd01f62518574803707f402380370036065403e80450f1225b416580c519e2354413580d280fb01f431981570ce619b20abc04719e23684653812f9afe056c35888c70dee3542053c0a709d101f637c815b008e01f433692df25d204cc1a784e5018a33c40ab86ff069204bc39a88c71192232c46687810fb220240cd81f51ce6160412282691b1e35f46c381c104920b420cdc6c7194a0da464f41578df2360c6c68d9d1956365420e864f04b6128c2a8845f10ea227c3d486931d661824046920680fb1be4023832102b601f40ab92dd25aa031419c819b025e1cd446388cb119a06843ec8809034e329464f8071083a490c64d419b8df2360c6a98d9d19561074135864f04b607d4256415780fa03940ab807d0df2056c0cd88c711961ea43ec81a11d66023407580c5034e329464f841d0d8e1a6a0d3c6f70b02353a0d0cca10dee35320cdc6f9058a21b420641578df20c840ad8d831b1a354c6ce8cab1b2a0d0c135841d0c9e07d4251855110e63e4c093407d8642056c6798cd918f633ac6748cef0dfe1794135841d0c9638d446388cb0f521d0444d8eb30412080c349401b83fa00dc03e80450f124b8c4b682cb018a033c0a28695003613045a1401b80362d441b6826c820b0fa42a840dd8a460c4203ec1fd01ba19b496f92e909ca031403e86331e0901f6137807d0da62de45bb8b8316862dec251869a80fb041403e88cb0fb201bc58a8b230b022c4a082c26f174e2e7459f8bb516a62ebc0fa841d04be0cf432784a3095e090a06ec0dd00de2c6206ec1fd19c6034403780dc81df202c8e2819a81bb037458a82591625037658b8047062e0b541b2880b238a0e7458a8653163d03460378b2880fb01f42168b48806f00dc27b91db1f3e09fc077804701ba00dc27b91db01a1037606e803681df00dc27b91db09fe2dfc01b81fd01bb13dc8ed80ab83262e3a01bc27f0156011c0fe803681ab2cf40ca8ca8815702ac06e838d006e035422d8f1481ab035406e8db524de02ac5f88be50156108a06ec0ab171d02ee586819517b101a6587819517b900de01b827f0b0a011c6da923923b613641a992bd238d00de01b827f148a0684023403784fe2914023835325aa00dc336827125be159c16e8c0d0266138c06c82d3020a0754123824b017500de5238543006e1d94522827f008e0d4c96a8af908820f0c37982e1225243e41ae8ac8806f09fc52280470a860cbc03480ef05ba04cc01b80dc81df069c0ab844104fe2914023835325aa2be41e180ee82af09fc522804706a64b542508acf022e1b3423240ef8882148c13f8a45008e0d4c2a180ef09d223344048551039e18cc0f083c1023e055a0f0c6730311073e2da822882af13a44648781061a2bd2077caaf032a293206ec35325aa061406c80db020a055c262873704e6017a034c44104fe2914023835325aa2be40d389a105c2162437983c300d224dc3668e2909e6265c316810b01dd01a613f804706a64b5417089a10a861b7c08f813102560374034810a81bb09fc02380dd15f2073c91081e10bfa112c3a141e183c2447c8b190eb204a101c0d4c35d157d069e055827f09a602ac2a181a706aa0934196926f0ed629bc96a81a90f11) (ReplayFast.packedGroup 6 0x1ec17d81fd008e07940778da106921cfc39988c71aa22dfc0ad86f7194d03be0f2810d023207f4023831703ca03bc12c8195167504360ca81e51771035600d81fd0a860394086813f03421da406a817683431da406a8d94827f04340fe80e50a8611ac09f81778de61da40da413f9b42043600d81fd008e07942a18769021a0354092c19517550356380851502c60352086c1b7021a04660ca8b6c821b0c5c077819506d903c60fe8cf103fa07941c340d58a7a4b5409a84b5086e125c9558e1905ea173c08c4059886e0c1a025c31701dd006e00d80590596043457c8523005e012c6e680d5024a372c07888bf10122b3c2fe8550824b00bc6fc40f1a39e331a06ac01b00b2012c4b682cb01e2043457c92e3023e1e24062802f01a904363d8805881ab128c291804709f20684086812501aa2bbc54581a7156904965718ab31dda3a5a086caa315020fac54c40f18036016402582cb005e0ed409f8af880974b8c09583570a7e012c0f2851d02ee254405a83ee80b303c402c8af481e301640788125008e0434010419d95de2a8c1768ae2821b006c02c810d0b664b7457c812501e2128c29384f915422b843978aec824b043402c819f15f2049409fc4a3027e06365818ae1046a2bb209fc03715062aa4553813f1559049600d9269261e050c092410d821a006c0bb804701e20164010caed15420084581410d803603c402c8ac90a4e05dc02391ff011a49a407d8aed15422a44086865304b207d455c8eaf0b2505de742812502560d9c0a2412586a617740c48103033a138c09240f1960a016600d81bd03ca0bec06b805901e205dc7718f4119d635cc3978d7882ef37ec078c01b01ae011c0de80f102ee0634068818d00360164078817709f2035c02381bd05f6079425181a50e5e35fa0d2cdc30d62231c45b88471bb10636078801b037a3c440f28ddb1be2035c107804682ef035c0de8d0b01ae011c0bb8d070946080a0bbc0d703ca340a078c74d0035016600d80d7008e06f417d81e501e2342402c8dcd02ee06343318cc10e5e32d20c6cdf503ea09640ef8ddf044635720bbcdfd199237846e78f11027d016600d81bd03ca035c0788d09008e0bec01b854324d247fc3c880fb011a01640bb818d0cc6330439d8cb4831b04346ae4177999204346af40f18036035c02381bd05f607940f080f10cc605dc0ea8cc282ef006c0de80f10cc6078427c80d7008e0bec0f280370a8649a48ff879101f6023402c81cf02ee332c3708cc30e5632ea0bbccc5034a32fa078c1e10036035c02381bd05f6079401b825903ea082432380f1031a081c6f2865302ee3582103cf11043503c62a1876503ea096419e84f9094603c410d823f0e5e37bc360831d0f0e0c9c7e88206847f35646e182238ca605da10dcddb1be2083e11a8e148413078400d80d7008e06f417d81e5006e150c93491ff0f2203ec0468059021a358427c84a31ace356c3978d5883c3006c06b8047037a07940f08d0b0946340c6838203846a34520f0c01b01ae011c0de82fb03ca00dc2a1926923fe1e4407d808d00b2342c27c84a31a06341c0d28ce083bf096418b82d501de37f418e8dce83ab13e40ea86b10d36231c20a88b7108e32f20eaccd5046a32fa0e7cc99192a1cbc64941a5882a154443a87e70f960694147418d84b20b5474b82231c120f9c6f340f184b2128c27c831705aa03bc74b82231bba37cc078880e821b07d412c831705aa083c111828f101a1aec3e789e909e1035e0c6822701ae13642728131025615ec2df810d0031070601b8aaa81bb09043948b4c819b0b7c95a40a785aa2db200dc0a7003603740ca8ac080370334971811f0f12031416580a700363c6406e819515f206862918abd01aa2afa0abc2ed15cd03360538af5014e037400d8f19019a065401b8441150a2a9455e85271ffa1ea443a82290aa1037652c80a780363c6405383b50f120b2c06780dd02ae06546c28dcb25c604ac4b68523008e0c840ad92e3023e1e24062853f0e06058c01b8ca119d635346bc809303ea186413583430436361c6c5875b019603cc06182e90792192436c921f0cfa13d441c883b0e361ea473987f102e23f4c14582ba82af037405383b5008e25b400d8b89166a2d2c5b48b9316f20d0c0fa831f0f12031412c82d507b60c7411f8ba10eb62e9206ec0a70f1203141da82cb00363c6406e819502ae37440238ca319da35ec7fe922b0a4a1e9c6c98619106e363c33e875b11bd055e9718789023e03142918d7701aa35fa06ec0a7076a011c165896d00363c6406e8b4d16d62e2c59b8b9516f60c7c1a181f50f12031412c82d51d2e0f6c11f8bad0eb62ea206ec0dd25c6047c3c480c5171a2e6406ac4a3082a0efc2a88873106e214c207899b0619029e00d80a701aa06540ab8d8d1ae6361496e819f018a33ac1768d7882af03540ca80a700363c646fd8dcb1af2055c253865c82af148c20a869b0aa233ac43984bd238a3c7206ac0a700363c645c48ba702ae03545cf4157a5ba067c0628b4b05da2e4a06ac0d51725041612c80ef85aa1eaa06ac41508a2149c34d8551169621cc25e91c50d95029e00d8f1901aa06540538da10dfe149c08280ef25be4ba40628d7519da0bb46bd40ef806e03bc0ad81a10382327c651815718f507062f286ff1ffa1e9c8e2839d0be2)) (q (ReplayFast.packedGroup 6 0x6860c2802b0e8a2dfc0d38bd9038606820d3c02b0d6e153c2a68745194e36246bb8b8f1ffa0ba4061878925c61e9c36c8649018a047c67b40d78a460ba406180470f124b8c36c8649018a047c06b8b9316662d2418686572541035e971811f0f120314061864905d21b640d2881b165a2d945a081f5077e035a0d2c7f30fea1e0c42b84d0834335c45ec8c9f1af2348417492e31ffa1b6408f8772830b00ac09287b102330644359402b8e9a00aa06bc0c30f1219243ba402b8a86175c03880d700560464359417b9ade1d5c6de411988d6150c2678db5098a113c32381190326181a08cc54f230d035e1c480d70eae04640388dbc82331b7420f84a70eae0efc1c0819d25c613343c4811f1bf203140e340d780e205ec359838901ae0c9412a86ed018e367c23581e909f635bc1c0840b10721f2c42581191b12046c9608ca7011a186c1f2417b8e8a4b8c17480c3099a1e2408f86d90c921bb406282550a4605ec42c87830cfa10441c08d6882f70f7c2918481061a0e046b6411988620dd41cc90a481af061406b87450232078c936879282330cd4112865f0232170c35340d782f6035c0cec1930d6505ee32886ed030a1d1494184d923b6089432f822d09c605ec088846682f708b423585431dc6181c038846b02f613148b6819b8702492a0c2c6bf0c8a1d148e98621066a26743bf80d708d6150c2a0813ba39249bc00bc5a30a3e058436a86af0792004c00b813a827f04fc0ca817780de30ea0a0c1911ea904fe00d80490151016e199863501961d6c15b83970d4a1aa426c859f0cb617b402d801d05b61ab4180846c827b1af4460881104ba152403d8b66827346fc03d413584ba012a099c529047504be3a7879a824b1a7c5bf411d88d61cfa03dc31700f5011634b804482331d6c37a41158c8a3102056c27f015903de07b81fe820f14bc1b540ff8e0a16b2078cbf30e462faa077c1911765036e6c483751add03662d186d0817f186c38a40a380de2f1204ec5b724d101ee19d8626803701ec564807b00360c3a03dc06f187601bc00d819317890196277808a80bf3ff44c187c0806b15ac3a9402d805a2f4c0c88b56805b064c0ca8b08803703c41ab853f00f6006c016848901dd00b608c80f10a7e006c01b8543005a472407f8519022219b4232846108723af4032402d81e20b2c07880350a7e0a7408e80db0036036404e802d006e04644b6890d2536119201ac107005b03c400d8517023200b43c480d901b6027402f8460805b006c03d80f10232028c71685cd0a2e02fc01b811d01b2036c04e846508c21b24362843b022a042c06188ed006a17e401680050cca111c667411d8f1203c208cc5e701e1017e21d805e820f00dc19b80f10a861dac07940f1823a006c083807b15f203fc08c8a79006e1a1429e813525921b6407881250c1e08a40f588c7116e1c4c3468415032a294a092c11d0036041c03d8af901fe046453c80370d0a14f409a92c90db212d421b849706fe03c429392dd018a4b540cf8339033a1ccc46388cb116e1e0c389868d0822194c2058a988233006c083807b15f2046408ec01b00f6041c57c92dd023a12d421b853d026a125c28a804f1252038208ec4b5086e14f409a849706a6159402780d90239046629e8135259212d421b849702c61c0428b848d02320504152804f01121a2a08cc53d026a4b240b184b5086e125c28b8701091a173c378857f0792022496e410781e2028c00d80ef02f20bdc4c682f52582472403d81c10232047c0998107157209ac16a88ae823311a40c2410f8312043613582d50615041e55e870d153e2aba051c01b01de05e496082f705ea263405140f180f62c12077c07b025e01ec52c40dda0d24624239916281ab446410690c880f71ec403d801b01ba03546a840dd81ba01ec0ca801b099a03bc59d8b5103362db2077c4bd16d9037603d801b01aa359a03dc01b00b2133403d810c80b312d4038805880f701ec06e80ef02b607f40238d7f19e2086465340ef8036133403d8b7e81bb368403dc07b0036133401b833b01ba1b8427488c9119606543f8878301de011c13582d5057203c459583170f5608e411b8b330cfa2cc2078c319020a2d42077c1950dc2089c08f881b16bd03760ca801b099a2ee203dc01b03ca07f402380d501de01ec6858e071ac22eac6f28ccb02b604e203dc01b01aa03bc379807b03fa011c0f280dd020e0d240788b6d0e42325c0ad801b03fa011c19184fd0dfa231c45b8e730e2609a4304898d00ae1f1a078c32309fa1b8427488c7116e1c4c38886090d761edc08786f7198603c4658410f82b63e6c5cc84191709041e00d81e503fa011c06a807b01de037417d8d67064613f437e826b06862ee46698df102b607d4739880710ea230438987110c121aec3db84d51b7d037637983231a2e0374670815b064613f437e826b068a1b842748c831a0e231c45b87410e261c4410286090d7643ac3db841919f903c6253810e81bb148c23584fd1692037446388cd116e202438987110c121aec3db84d51689035696f82e50266033c083861e80f7006c03d80d51c0a03be29e8135096a10dc24b92ab00b219a409e40d583fa01ec68a804703ca38545db8d6502b60d2437f826b09d2231c7398cd080f7006c0f280f101aa01ec077810d824a3642077c01b01aa) (ReplayFast.packedGroup 6 0x82056c46b0de6191c303811d218641b48be8473234e130c0a9876f05564492035c0ad25c61e240358561028e020444c40ada5c604ac1ab87890e06144c29c816112fe2424960808909ea487c25482c0805f2a8400d803d0a72144c0178b03066a49a401b909307c624642d4402f807a006c01780598e8a1842017cac9007a006c824846b005e1bcc03980e500b22ae402580a184ba2bf202ccb0716022bc402c82f2805f00bc581401b94de0284564801b160a2a843a580ad02362a442998aec815b006c56480a101572c143a5870900422bd2050ca6f007a144c456803d0a26006c3849267159200f4289801b0e12028426192a481430cfc0ae8afd15ea2a8456c875504ba10c4252829500460a0c07d860b152101f628186c107a20f4c263838a80b7140c360884b116e0a3422b83cf0715011e30b86151939006e5508b03007a144c00d8ac904fe05842ca80370ec2424c8e491ff0efe474c04680850b46182436a86af0a422c145708aed15ea2a4437f8431257e1f54537815d05cd006e5818aa1159200f453791c9008e006c3bf91d30e4e09fc973929f025e2bf200dc6ff0a5a057419a8db1011a0cf418b874515fa097443688c7119e204492e801b152202dc570825115d9011e93483351b621c040b0804700b21dfc8e9926b00b501663ae8b04808f0cd41a88b04807b005c57d40378ec20df200dc7cf0425005e07781950142005c00d80370a8a032a01bc0ef002e04fc0ca8a59015601640238017027e006c0598af9023602dc01b8a9b153a2a642518234806f016400b801b016e046c01b80ab09fa011c077813f01662be4291803d15ce2b742fe810b0ca61ac41df872f018a232c96f8783156e102413582d508e622ba01ec059002e006c19880370156011c09f80b315f2211c01e88b501f647148db83f90d6213643368ab4806f02ac02c804701de005c09f801b01662be40ca803714b6046c05b8af70b4e01f2055c0ef002e04fc0ca8a590156005c09f85ff002e04fc00d80b302362b3c05b8f3b15f2148c01b8543118e233442588090aa2183c2fe92690bb610c4056405981de005c09f801b01662be42918193006e150c52b805914e2046c05b8f3b14d6299c251872f14d1042e01b801715ee2a740ab8adc8143028452c40ab802e04fc5828037822a005c01b870301960d5c055804702ca0ed43c4810b158e16ea08ac017027e02ac00b8119022a006c0558545008d045605581148233292c0ca8aa4822b2a940c98a6080fb148c00b807c815b03ec6b540ab815602b2077c017027e2b22055c0ab005e032e050856881770b7c0968579026e0742055c0ab002e04fc05980ad066205e405b8acf031a2bd2056c017027e16ea055c0170035028600b813e80d3171c166401780d2005a041d1fb2005005e00b857c80e70284582406980d2005c564406980d2005c3a286a1002e0c3a034c0170cb1016652f81931529011637f86fd1c2900b6936802c8057180c27a4017808a1d4400b802b1c0e06540c98bb9037a2fca022c543002e175c3a28115008a267417a837d16fe00ac6c892d50281011600b802b0a86175c0228d2524de2dfc0568d91033e0502022c02b002e15dc6c885430bae04546d0804516fe17240ad92d525ba01640cf92e91afe0bd418080c51b1233c46a886530cfa20e43d486f71d661c3c046921c808b005c2a1874d0bad005e03480450eb2150c00b8655032a49b45d94069802e01143ac802b1c02150c32a8745059600b40344045808a005c2a1865524da00ac6c882cb0b91011600b802b1b220b2c2a186550e8a1724016d0810f25005e00b802b0e8a00b4039804506fa02aa039c0cb032a064c039853b024e0b2c5c7407397d6383c5d5402d802e1d5c0158e050596067200bc02b0e8a01cc05d80cb010618e4149853b005a1dfc8e9837d0562005a05dc7450176364431c80ac80e71d14077808300e6032c24c83b70c660bd43b8837280e709fc3a280ef050a01cc19b812501e60462039c74501de020c29d80af04560bd475c846d0cb61b9c03940ef8e8a020c165853b01de032c2e481278efe04ec8e940ef81060b2c35986ed0322049443382cb0d6606440928745045e35441358639064a031c1a3815d04fe153c2a686070c8e36240a280ef0092329a077c27f0c8e0e243a28639064a0c7c0fa80ef107219f43248eb905ea049a0a2c4bb230d049e1c4854d02f60dd40a28f5b024d05161ba882d10920f8490d845481df153c7cb8e72810700ac6c84069832601a202dc359010500ae2a1805b022a051401583b501de1d642e440ef80b605141da854b005603ba0c2c2f71ecd051602d802b0a461d142a6854f028a1d643a88195032601a45da804705d2030c3c492e312da1b6432480c5023e2e5c6b181a51035051601581450b9105de218839306ea187441c414580b6150c3a2879d0229016e02d802b03b205da08ec11d1b41035e0a28186805b011c01640bb8dd6349202dc05b0326016c0c8802b16fd016e0c2802b0e8a15342a7805b06c606541ad8b8f132625b402285cb0392035a02dc18500b601145ef405b8e8a016c0d0899317bd016e2a3854d030a00ac291846b0e8a150c2e582b706de02ec02d8be51616145c35d83bf098a492c0ad8bdb06ea10c47a48458834306844b68bde834306140d081c917bd)))) (q (q (q (ReplayFast.packedGroup 6 0x18246dc8e4f18e100fe01b803f16be34e46458d411a7e056c29582850a1634b40c78bd5209214e47f08d1d0b1e335c69985b11a6d00fe01b803f19962cec66880830e96412429c8fe1192e163c065403f807e0a1402d80a9031e028a03ec50b02b62fa45f280fd0862211c45a88bf0eee1e1403e8eb28157063c5f8405b8e4e014429c858f00b237d47028d0b0886034202cc5390b1e412402c8021a0920c5c02d8ba316da00845db40598e8a1d2c1ff805880b7056c295904901564a2c27b80bd019633846ac8d5d1ab61ac407e843100b6231a065c15b062e0d0437f82d504d61b8402584e90fd2231c4648d090e821fc411940bd8a5637646b28d151bde16c46fc40ab8942130c02c850b015633846ac8d571aba356c32980fd02ed02ae16a826b0fd234246d98ddf0966372a02ccdd91aca34546f784b31b7900fe3938763009a2ecc01f818f17dd00fe393904900a21bcc6b18d1301ca37b48138ad4806f016401b80ab017a350c00b87a30fbe12fc01f40bd802e02ac3d1851116be02f4063c18f17a902f669f8d390e4e08748248051087a48a4379827d19ae03946948d330c9a4012055c0170f46144405580bd097e21e43ef8ddb1c0e384c5dc80c11be20c5c8248051087a124c6718d671a2e36fc3a282d504ba193c1b28975072502f600b87a30a2200fc5dc80bd0183063c5f940bd9c26381c10e8051087a48a40728d171b7e37c40b780bb8702106c8af403f802e0ccc3d181db066614443ae920f073618a4973803f25f61242055c0ab0169029e5b680a7084902de5a88b99247e193406388cb0f0604ca05ac06f09c102ce5f7818f176502ae00b83410f46144410e904900a210f40558e011a1637946b0874f04ba04e484640aba4521c9c37980ad0e9e178405540ad8e4e03943798dbb1ac6344c6f69027200d02ae39380e5068202ac05680b31ab604d468340b38c9642341c088cb22f61e0c37083931ab102b66ab813519f902ae6ea8dbb1ac6344c2598dec806f00dc6454083831e2f3201bc01700b21e8c01b808319a6023600b87a31fc20302041cfe12092020c6658ccf192e04d464140838e9e333a02cc0170f46424c2c68037979a063c59d401b802a2be42c8803c80331d2c2744015802a49f401e40159556005401b8059007a00543a28037003201741ff801b03ba472493491ff0efe474c1be80fb011a1aec3048ac9160a02ac5eb8be917ce2f8c041828e81571bfc57a8ae115b22bb4218850105b101765648b050e9e2bf200cc01b007a005401b8745003201665818ac90e962c12026c04d00b21d543a58e1280b336643a38da0809b384470a874f1b3d00de00a8745007a144c4524019869a058419a91c924d24c3c3bf91d30206168c36a827908ba07ec00c855f02a6303200ac03d003600541dc80371592013455c8b0514de14e41a9810e809b006c1dc8058806f00f400a9049159229bc296815d007a006c1a6803716060ee4022851300ba044425f811b009a2a445708aed239e141c1df88b50eee10bc230405d803600f41a680371606017419f852d02ba0ee4022846b0c8e2bd42fd84310d82140c45a91c50eee1cd4576840307f610148b09023009e48a4035c07514fd01761dc8b04809b12fc088919709c6488a01bc51302c20cd48e49093006e1d8405e80ff0efe121c8e94015807a0054026806b0e121d8c564861100b901ae0268015007a2b24581801b03ba0176537805995720484582404d807a144c9359267007a14dc93580150a26006c5818ac900b22bd43608ab914de0cec2a2804c80b32bd419f852d02ba1bf4381816108621b042818847116a1ddc1de84f501ee11bc026cab915fa2a4416a8290802b00f4824801500b20134564805d17de2fcc5f48847116a471426f8be680bb2bd4582833f0a5a211c45a91c5093a1cd202cc5132392044425f87630ab6138c230404d802a00f4026805923fe2c0a02ccb03007a016453f404d803611ac255804d14fd016600d84ef00b2017405a4059803607349348335069a144c2358161123202f43c9825708ba4c240a180cc809b0d3472f88a90175005601e904914de00f429b85130aba00f400a8ac90a5a016400d846b15222bf403582f705f2013425f85a4809b0cfc2fd88b50f66013453f406b8c2e097c296815d0a6e1c0c00d834d0a2611ac0b08db102f246dc0468af5020610c436085031f0e369c1de81f3069613d202cc03d24d62c0a026c34d039a0b7c37482c70592047c98491ed0305005601e85370e06006c1a6851308d6058419881f701ce12ac05b811b236e117400a81d3058205cc1b891f880431b042818020805f005c638401b807a49f400d8aaa80432a7c388401b805e008401e801b01560444684402f805e008401e801b209211ac0358059108e22d468b8a9719c1008601080ad009a11ac00d802f007a01ac82480cb0156044436b80b281971d1424980ca804302b4235801b005e00f40358020815b11ac00d802f007a01ac824804d0e1209fc379811d015a02ac08886470c0e36346a68ca11af23f3c10c40ad803600f4235802f00d601644238725116902ae2898539113212dc8db404d88d6006c017803d00d6144c82485390e1209fc19880e702360b0c8db80130262035c026804f015602b2065c74b1bf502ce6ae804b1bf500863848b050e96) (ReplayFast.packedGroup 6 0x1382051c6f30162028a068c08901d5033e210924a807b02ac288803c819b01cc57c40cb83fa00f4287853925160d4c0a58188818f0dd492540c198622c740c78bc280cf019c53740918a16024205ec10d15f102ee69f8e110d8237da00bc09300ae005a05bc50d097e05b2058ce13204e358a054c0a918e902b62b890328157144401b40a998ca1b0461040a78d32190a051c0a3014e46441d09150814f0ea41d291428147458c89a83af22e9025601b803c8127136c09440918c2a0dec2ec408d8f12033c17e408789ba048a03ec0230c0d01ee26e8426806301bc01787b10061016e39f811d1b2900d62af86410ab100c603790490062312461d825d18c230ac63b841b0e9e137c46188c9119e18243c0881100f6308401a8e2918ca400c3df8c6a806b31dc3a780310ce21d8c01a824f18ad00d626f88cb0f06193c19e83930a9218941598c6c80631ec401a87b11fc219c40728087043a412429c80310a1e07941278531249a1d149148d070de6192c68584310176336c5a286e102b614148cd820b22f500c603e8fe10062412467040318f623f8433880e51a0e02341df852f0c96105c1a280870a0205fc3a784df2526189446388cb018a22dc3c192dd0d7a102401d80310f5e056c0af805b0f2e0322018c087043a3f846408d0d01ce14445a6843d006233e2046c64b082e0d140438fe10a72023467684b925ba031431287450e8e156c2888d9e811b0efc29785011f1e1eba043cfe107763422041c06f0bed00d67f08d1680630c6c7f0842106ea0efc264850902d2056c04180c50f12428408f92dd004600d4416884907c24294048808f0c12183430980870dfe4234325852f118e232c3b681590f0610cc21a840907060e1401840879a32343c28882b50862129431e4035a38a214c26f80351a1d020e3128fe108420dd41df84c90106346416592e31a1a047c18240838c4a3f84338808d1a2d01f67f08d0280cb005457c405f9dd24ae200bc1490501002e00b800a80b7005c0cb4059802e0662028c08101d2395200ec7050e0e0072025c2f5012900d62948431094a0e0423e4023806e0086022926b008a00841008337004602a4063804b006a063c5f88bef0a161d5412f8617102e2304408807b17ae016c45f8785117a1f4412f83190126085c0b8828705d500d60ad831904021b940c78bd117e200d45f7875500a1012e29b920b0b1e063c5f88be524562fa2011d0491fc24b8c043812b0045011601080451c0e2eac69c815b031e2fac8248fe11ac2342c37b8259101a01ec221874f1c0a1634700404580420c6405a821d20923f8402285110b1a10f402c804b1a86345c6b38e1304b2019403d87450926093c6fd805f1bb5019668b81f51b7e056c4058e6501ca37c4914816f07023de2025c15b0a2210f42c68fe120920874032804b0e9e48a4056404b9fc20c6403e81050096097c689407da09201bc61540658a56132c18c8cd71a7e347412c81f50e9e193443684490f56232c154904480b30c645dc8b5f16da2d445d9874f0209011605a8fe12092008418c8045077601940ad80591a86385468b8d671bf607d416a826b1cca028a02cc021016a41247f08065077601f47f080830e8a093c02c40839fc214e482483190106465c25080a7020a032c68a40a79aca139c6ae40839fc2016203ec539209212146a08d1d1a6e1e3c2748d2d119214c43c08d33200634a2032c31917722d7c5db8b6d16a21d2c082405b97ca01945e2405183f20bc2011c78906ae1c0c0b180f306261d7c35a80d2804300840118e071756063c3d88bea8047008c01bc0170f45008e0288317004200dc02d86710046412429c8fe100fa38546b28d150f3a1e2416a825d1bde1d14062925d0a52193c40588370ac604cc6ec85311b7901f67f087b10eaa412426586710ec6359c68b849305aa097414a8dfa804700dc05480ab0042014402d80a9018214dc2c787550dfa063c5f38be90a5203f4218807d0046143c3c6405b80a2008401b805b0106029c0378c74814f1ec428586fd0a7241240ad8cd31c26359c14282d504d637c42c78ddb1bf60efc3c580a38fca0b8a041c0ab018214dc28586fd02b6163c0c78bef17d2174c84d920b086212845f28be7234a114a02dcbb316762ee414285370ebe163c5c683ff17320b3c5d18401170901460108b5f1a86063c3d88bd4807f143c2154021802e00dc393803f0ce21d3c3b1808300422eac6ff818f17d63f842498d0b01a237d2010c017006e00fc04187270ce21d8c3a780a300a238340558fe1049e124c0104051802e1c9c3388763014e02c4666805100b63442058c52b062e1d3c8248fe1049e124c0658ce10cc23562053c0170e4e19c43b181130a560c5c3a78727014e02c40c78bcd016e22d48e280f106062f1205bc8471cb210a45f48be50c12127c42040b1831e2f42053c74f07221984463818f116e2f345f28429036202c410a40a3802e1d3c59d8bb71762028c8248fe1049e2d4409e8b8c81472c943a78b110146029c1818b508147005c5888bb10e9e08c41ff80b72495020e00b80370e4e00fc338876316be350469e818f17aa3f841278cd71a5a1524699405b81ca04ba01fc0170e4e00dc01f87650bae2ec46ff8e0b1c1a33340c78bed00a20a146888deb1ba61ac432988c7119622dc3c184290726)) (q (ReplayFast.packedGroup 6 0x1843fe40db81b601bc017807103320676886911512f243fa0ccc0df02d743648708979219d04d609a9139225a042c8a34135826a456460a9180826b25e401c916681b701bc038813501b6041407f90cd01bf0d7461d409582d6037a015c02b0129023e0478094802f005c04a405980b20252010c0210129005600a8094832f1e7c04a40ef81de02520cac5910129064e2cd8094810f021c04a40938126025203dc07b012900d601a809483230f1404a4045808a025201fc03f0129063624880948317165404a4183a32e02520bfc3bb012905ee16b809481e303c404a4179836202520bbd27d012905ce456809482e3482c04a416fa09202520b6d0a1012905a644c809482cb4a2c04a41618fda02520afc535012905762a9809482b312fc04a41578a1a02520a9c4c30129053e3b08094829b1d7c04a41498a6e02520a3c539012905162ae80948283156404a413f8aaa025209ec513012904ee287809481b7025409a919700e2163c09d80d721ae0d7406d413ba256432c1ae81399afe043c6bb40bf817e37540878d7c826b01bc0178071026a442c09bc0d721f504d6038810501fe01bc01790fc803f007c030c0610146199a072d26b012902360fe808d01c902ce0598d9880772bf452c8b0300762c1208ad0970129041e82d915108f244ba067d05920ba3054832409981322b82064c55f012902660678afc812312e404a40698bea040403440278bee009c2fc408f8ec2026201dcae115da0ca43a388c5117a226c3f788b5106e471430a86fd0a12056c1df81bf082e192c297809123e2041c35882a3214a1ddc3488409011e305423b803b01921e5408a402b8eba1444381853902c600aa099cabd018e2b0204cc511013104961ae911306c6431c1b090de820744241ae90d481ab22e401385e28187035406180d7020a44c206ad183229225e48b440b78bee009c2f740ab815602dc8b78979231502de01c8c1522b902ae8a69131021644f204dd1411ff60f74108402783ce17ac2b687fd03de026c2ce80ab2232167c8ca85a1000a44f401385990f7219ac85d85e90bd64574020885f016e1fdc09940ab815617ac2b687fd0b42026c00281ef0b3a167c08187c50f760354866410383de026c2f580b7a192433485890d701fe01043cc86b921c249fc82982a721d6122c48640ab8b0e167c2ce809b03de1684002820d016e1ef43f187b9114619ac2b685eb0ffa02ac2f4806f15fa19e4081913f22be42f488d80ff0f3246140a59066820747d44a787390e4e08c4130810306ba42d2081c85f22c6442c8b082ad0b7a1b8a05bc0d5035a3f9487e40ab8b42026c00281ef0b3a167c2f485eb0ada079c3fe80ab2332451485f90ed22ca035410680410f72448c33580b7233902ae2b685eb03de16840f387fd013600142ce859f0bd2025443880ab0f721ef433587e3024a446487290bb22ba0d7c020885f020604ce118894f2325049609286870cea42c486b80b721cd0496092909d21d10496106826304ce08c41af894f216a08e488d40ab81aa43f489e90cd22821a1c106835f051202aa06ac027035e03542cc90e9041a4652088c18117d1040e33f85b8816f217c118894e81432b240508aa0813717a404d806f15f9026e03785eb029a2bb200bcd91002e19c4289809b057e49b40a892a48137374400b8513103e026c66592931bc9026e0998e06802f380400b80b7013601bc0ba810324d231b205bd1ff00de31b200bd27d0e12005c08883fd0c8e04da00bc0b70a2646dc18a82f71132026c15f870924fa0ff432384b101d201bc00b817500e204940a580f909c610fc2ae87450e2222d48e2813918ba04d43588d0a82730be417a8a7504a64c24096413780e20544092d085024904ce099926b1c0a14dc09b82bf02a2465a09bcd9124fa144c40f859524d6190c29b858f0a26207c24d83fd0c8e43c412f8cca826b16540378c6e8267165470041098266367a02cc5130211001e0c080070f6a0162097c12f1b3d04ce30d8bf8826338741508ee90be904be6bb861b194d00260048c6a817f05340678d70808f367c0238ca50c2e02fc6ea40e781ce35da091d11721fa305488541218246048460a811321b1037606e818b08ea11c482e40cb850e410a040c0810196038206fcb79018e2dd2065c0cb01bd036e06d8d7682534cf4094412b987230cc3258c3e8013002461541298db60b32015c4930055049e0878ae0802b144c00a907715f103d65708a910c362c0a061d15d01fe44f2015d2e301860ba43c480f50055008625c8020824b0494093914101fe461a093c10512f2452a092d16d2266035c8b0411d821630548a0402f823a00bc2704123a1a2436c07f90ee8243433c08690ca805f00bc00d8017829e144c8db82f71132055404d8016823b0524017814f02aa29fc29c818905fe42840318623012603e208dc0ad020104660cd917e822b0e7c1c741138762492a087c413249504361d5924a82170ea49254105874e492a07fc3a3249503f61d9924a81f703a43154037a12200da07ac48f01e903de2c6803681e714ac3d740f18296088200ec01d0b5d03be3af849081cf376c3a58dd881af0eb492540d384be09745fa40ab9a7e099465240a380de00dc03880a30062422c27040a3806e424c935908b01564934038806f249642142fb80a32092) (ReplayFast.packedGroup 6 0x42401180be804305a4037816109d60f1c0ba80f905fe0644270401f8042007a034d101021643ea011c1bb06ba042c880402182aa008c00381590122054c0a8814b00de01a42cf8e1d0b4200940318021022a062c08d818480c7181c81d908f220a00de1438c16804b00f40a784ec8047054c041801f82de0554003809102a605440a5806f0252042400f80e902d2138200fc01f02162f1482b8181202d007e880905b20320d740c08bc080231b64077805a800f004400383f1013e18c47fb8091029601bc0ba8a4f0325001e00f81530122421401c8979000e436c0aa910f06ba35da003c01f02a60244842897902aa052c037800720a201fc82a400782aa054404880790ae215b42cf8e1d004a35640a9815500de17dc031814b02a2015c0ac8091000e046c0a680e5031601f401b90dc800f0b340c281ab022a023c118834d004601f4003812d0e164082012c2a700a62434012407982a60554037814b0bea040403485c71ab2009601282af055642e2012c2992165007e0a9809102b20044842897907aa0f5c0638ff5029603a4830816d0222407a008c01f0796054c01c897902b202440aa8151029601bc842808d0bee021482f910f01da009403c803912f217dc86d910f06ba417c30480110152028c07280c30c7e191c8ba821f0ae60abc61140a3815200e44bc90db221e0d7404280a322ea016c0c2930522e642bc88e40a9807225e486d91770d1e009a051c03912f2436c45491710d0211ec013844d25e601e2046c01f02a20afc0a98091210a018c037814b02aa00e44bc86330c5e18dc0b89237011a436c06f910e811b0564048815300d2017c0808131008a01f402d917c803f054c00f80c7021e05646ef401f82a60004048815500de007c842803912f2436c01bc1251861007e0a9800102aa01bc02b897901222bcc00f859d039617d4080818d006e023407b80c0811b039c86f81251aed00de09e881f006e243a042c085021600e481a4085a07e25e481c402d821644d2013c083002e0244842800f004e052c074816d010a00b405a4085803a05dc05940598146438a013c0eb0086003c013805923fe0072013c00f010e37dc00b806302aa01bc0b08dd5018e042427081fd0bce3664046835d0d06440a00ec647017601e2007c15901910006000814b004d0006013815d027e000434e814d029e029c0ac801d00ca05540a8800f010a01e4033818905fe0bd414f85f28113019406b80cc810b029c0ac815502a2003c53f86db072a4cf40f8890f059a06cc2f980cd22ae46b401c919e801f182400885a3256e191c79586cf06561abc14d81b3001e4b1a024c00d245100760539085004e056400080a70d32053c0a6869d02aa05440378063010a01e400e86070542059c14b829f0de609d4071401d80ae05440aa80a70c1200440a7814d02ba04fc05486f3015a012437780f10afe155c0ba86ab01120072024c90f0ba2012413b8297004502a6037815102aa056434c814f0d3a057409f81130152038e031806f00ae0a84780816701c625a414b85d505fe05f415e81d68227015c053855704f601240ba86ab0046022411e8e62810b05643048011029e057409f85a30d9e0214357407980f2044c01c897922e5044e899810b229d042686690d10216432a068c109208102de085905a8147435c60a90cc80f3463c08e91608003034405180790c8616cc0004079804e054409f860b000303440288001014602dc0138151013201e48ad8f4714aa02440cd8af880f3044c60a903d00f23fca089cfef00f240da06ed163232230548a140b7804e010c0a8813f0b0602dc2fb81ed0c16199c02887191cde242a068c0a3004e0244032815d030e019a051c02702a2013c0514085810a034496340a3804e028c321871700de018c0aa92370542008461d40a3814602d49718762809f012493486428003067c013815d027e1d1400080d902c605b40c4804f038a0d4c3ff8482804f005c0908099022616742fc80b70b8a199c049803d004e059457c80dd00ce050c93441218d3a044e009810d814e4212084d03d182a40da07fcaf900ca03fc082c127033645641fa8af481ff055c0b2806681fb1a740644013802604d206dc1a702d5036600d806681af05bc03340cb8cf6032a009c01301fa0362009c013020a035c897401381b644ea007c00f002601da06dc0ff22b5036609a810d022644aa013c15f016e009c24a40c38b464842053c0910126057c06d80a700d60c1a053c09102be036c0ca8066802f015c0378071005e036c0af922901920684024817b006e036400b80a70242042406140d980ae01c406d815f245201bc017809d033201c4037802f00ae036c0af9229034205ec04e8037009203240d3835d0bee1a7409780c2813b04dc0ce401780ae036c038815f2452069400b80db00de01c402b815f245205240178121025500de04e91fe802f036c0af81a1002e01c40bd81770092015c91484e300de00bc01b86a30aae04d409080d907ea118c6c44121826a04841ae8137835a041409b41ada1fa03fc88541a7834e041406b90ca834f435c07f90cc834b06940d39185021a457a0d3c0fd021645aa0d2d1a322e204148c641a181b6051c05a4193804630ea069c0d317f2096c60440db80e2036c842806f00e2024c0c9830709c104260848c30833f))) (q (q (ReplayFast.packedGroup 5 0x1ec0b080ff15d90016004806f005e0434002803900210016001800902a205a40378045000600240378159000e00bc0a880050bea170408080ef00be003434e83f7187500360a883f1005a0a843a491d70e6100160b480a70b4219dc2cf80250b3a3874002807d07e2026c8ca4009814e000c032815915ea002400680870026058457080c7159205540dc4013814e000c032815915ea00240068af9021a004c0b98aed0de601cc08c4013814e000c032815915ea0024006813b15c21dec564815506ba162a006cab914b2056c2828af9086212843a2814f029a04fc0ae8b0315922c1403980190a56019c46388c9116e0a343c08e81077a11fc30483f3023e03d402581888013029c03280d6800700340ac80a700260074003815502a2015c037805301d2017c0048003012e0104610401d803a029c032800d0296019c02d816c803b029c032800d029601440b680668027004c00e800c802700340148049014e01940a5802315f2019c23c816f25c61bcc0094049801a00440aa806f0073037c0054029801a00a4019c007029601bc0748023203a05b40194029801a029c032814b00ce05bc97186f3019a004e01c80dc801b0124009800d027603f43398140801b00a40308049014e005c032800d00ee2be40f7809d01b604140d4406182fe029c00b806500c10126053801700ca012400b80b924510126053801700ca012438f908310ed012600b804880c3005c033405b8086020201ccaf9011200e202ac09102a60564044911f228643ac1ae8132807300e40858979020d00e689a803922e9014e934804581ee1382004c2a100121cc41398054805b05a40a98159000e0244323804500fa450482180951ff5008e067802d0046415a020c0cb1fb500b601c897920bd008e05b80ce80430214068401f828e0512005c00b0245004602c810912f200e486d400b80d225e401c910e80130a7c150832b0e61001e0a9809102b2001c0aa801f00162bcc010815100de014c28d802d002206e400480d50205002607780088023008c2e08010805b441c016835d21a500b633880230b5617042e19155226a42dc02081a321a5008e2fa92b90b42009470e80628043054c041800b8122054c84281550016007c003809102a60424011802102e204e2010c6f300b600b48a8400b829605440aa80070122054c010800b01d20fc400e810901561a246ea83d91fe2042c7f6401d82a60244842400b82a602440ac800702aa007c0a8814b004201bc842816d021202ac344800b01ca00740bb84e080171bcc058901b22a2002c89a402180de00840b680eb00c202bc270402181d20084030c061072a) (ReplayFast.packedGroup 4 0x40c1400b8012006a003c0070013000400b4007828e0362000c14b000e006c0008066800f000c00b815500e201bc2fb81510122001c000908500b2002c1ae8c37000e024400185f7210a0164005835d1afe000c2fb84e1033600cc0b440018006000400b807100de00c404881550bee42146cc801106ba002a000c16d0086051c0368001014e019400480fb0ffe0582004c0030002051c0b6804303124b8c036800901c20294025863b0ec5000600d814700da05b40c492e302de00240068001014e2be2000c00301320004028846b01121bcc02585df21d500360a392e30006054c01a4009801a00240a3806c8013002400680a70006005c038800703fa01bc043815102aa17dc007813b01160fbc1f6908502f203a43be80590042002c271809706ba293c01b400d814e000c006801700e2001c037815102aa004c1fb800f00623662007c00f24d21382009c003002e01bc03885f7010e001c842803f004e034c02c400f8006003c1fb84e1027a05dc40f804f0c8e181c0239194801b00240a38145001a05bc971802f014e04ec00180c902a61bcc04c8054801b029c0018075001a00f409d8099001205bc97186f3011201348d0400d803e002600a8066800b056408b8093032d000e0018153002e01ac001c0a7210a029c00280170006)) (q (ReplayFast.packedGroup 3 0x2bd40008005155500060018009001a2ae416a8317001e000402e8b0515fa001c1a98aa101424974008880a800f000c0038009001e003455c800100ba2c1496a80bd031100360b7800e8017002c004800d00cd00060728000801b000c004800d15c214040008afd001600ac0b78a5915722c1424e8aed00ba056c37d83bf018a03cc96e8af8800300245818009001e00040ab801500262bd200ac0030012003400582cb0075004e0048af90006002457e800d15c21af445a85070dfa002c5768009001a2b84184815b14b1000600380010281003e004801b00122964004800e8023471426f8aec801f063c537400d800e) (ReplayFast.packedGroup 0 0x2456480090016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28835 : (runProg 6 (evenMask 217) (s28835,get4 s28835 0) p28835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h60 h68 h76 h80 h88 h96 h98 h103 h104 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28835 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,Z7054,(R u1 Z3 1)⟩,⟨Z1095,(R Z4592 u103 103),Z1095,Z1095⟩,⟨Z1987,(R Z5320 u20 20),Z1987,Z1987⟩,⟨(R u113 Z2714 113),(R (R Z5857 u60 60) u124 124),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,Z7515,(R u65 Z221 65)⟩,⟨Z1309,(R Z4799 u8 8),Z1309,Z1309⟩,⟨Z2214,Z5425,Z2214,Z2214⟩,⟨Z2850,(R Z6194 u98 98),Z2850,Z2850⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4040 u8 8) u60 60) u124 124),(R Z7691 u98 98),(R Z483 u12 12)⟩,⟨(R u93 Z1490 93),(R Z4900 u8 8),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z5555,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6458 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4339 u103 103),(R Z7797 u104 104),(R u16 Z729 16)⟩,⟨Z1770,(R Z5146 u96 96),Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R (R Z5730 u96 96) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3333,Z6600,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z7142,(R u1 Z42 1)⟩,⟨Z1131,(R Z4647 u103 103),Z1131,Z1131⟩,⟨Z2042,(R (R (R Z5349 u20 20) u60 60) u124 124),Z2042,Z2042⟩,⟨Z2762,Z6046,Z2762,Z2762⟩⟩,⟨⟨Z281,Z3848,(R Z7542 u104 104),Z281⟩,⟨Z1357,(R (R (R Z4823 u8 8) u60 60) u124 124),Z1357,Z1357⟩,⟨Z2242,(R Z5457 u96 96),Z2242,Z2242⟩,⟨(R Z2888 u88 88),(R Z6264 u104 104),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z531,Z4175,(R Z7711 u104 104),Z531⟩,⟨(R u29 Z1506 29),(R Z5082 u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,(R (R Z5600 u96 96) u103 103),Z2382,Z2382⟩,⟨Z3207,(R Z6490 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4392 u103 103),(R Z7817 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1819,Z5174,Z1819,Z1819⟩,⟨(R u113 Z2552 113),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3427,(R Z6628 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,(R Z7266 u104 104),(R u1 Z104 1)⟩,⟨Z1170,(R (R Z4727 u60 60) u124 124),Z1170,Z1170⟩,⟨Z2133,(R Z5373 u20 20),Z2133,Z2133⟩,⟨Z2783,Z6078,Z2783,Z2783⟩⟩,⟨⟨Z298,Z3879,Z7625,Z298⟩,⟨Z1401,(R (R Z4852 u8 8) u96 96),Z1401,Z1401⟩,⟨(R u76 Z2283 76),(R Z5481 u103 103),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z2965,(R Z6369 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z557,Z4235,(R (R Z7745 u98 98) u104 104),Z557⟩,⟨(R u29 Z1557 29),Z5103,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2433 u103 103),(R (R Z5650 u60 60) u124 124),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3261,(R (R Z6538 u98 98) u104 104),Z3261,Z3261⟩⟩,⟨⟨Z936,Z4467,Z936,Z936⟩,⟨(R u45 Z1885 45),(R (R Z5197 u20 20) u96 96),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2602 113),(R Z5792 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3496,Z6680,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3729,Z7365,(R u68 Z177 68)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4771 u8 8),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R Z2184 u98 98),(R (R (R (R Z5394 u20 20) u60 60) u103 103) u124 124),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2828,Z6136,Z2828,Z2828⟩⟩,⟨⟨(R Z349 u103 103),(R Z3999 u8 8),(R (R Z7660 u88 88) u104 104),(R Z349 u103 103)⟩,⟨(R u76 Z1453 76),(R (R (R Z4873 u8 8) u60 60) u124 124),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2317 109),(R (R Z5529 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3018,Z6416,Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4288 u20 20),(R Z7773 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u16 Z1625 16),Z5126,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z5695 u60 60) u124 124),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3304,(R Z6564 u98 98),Z3304,Z3304⟩⟩,⟨⟨(R u68 Z1018 68),(R (R (R Z4543 u60 60) u96 96) u124 124),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1946,(R Z5269 u103 103),Z1946,Z1946⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z5822 u103 103),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3546,Z6950,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R Z7085 u98 98),(R u1 Z15 1)⟩,⟨Z1105,Z4603,Z1105,Z1105⟩,⟨Z1998,(R (R Z5329 u20 20) u96 96),Z1998,Z1998⟩,⟨Z2734,Z5862,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),Z3799,(R (R Z7523 u98 98) u104 104),(R u65 Z233 65)⟩,⟨Z1322,(R Z4804 u8 8),Z1322,Z1322⟩,⟨Z2224,Z5436,Z2224,Z2224⟩,⟨Z2856,(R Z6204 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z491,(R Z4128 u20 20),(R Z7696 u98 98),Z491⟩,⟨(R u93 Z1494 93),Z5060,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),(R (R Z5569 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3158,(R Z6466 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R Z773 u80 80),Z4352,(R Z7801 u104 104),(R Z773 u80 80)⟩,⟨Z1783,Z5158,Z1783,Z1783⟩,⟨(R u49 Z2523 49),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3372,(R Z6608 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3649,Z7174,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1143 u88 88),(R (R Z4663 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2053 u8 8),(R Z5358 u20 20),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2769,(R Z6054 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z285,Z3855,Z7546,Z285⟩,⟨Z1362,(R (R Z4830 u8 8) u103 103),Z1362,Z1362⟩,⟨Z2253,(R Z5462 u96 96),Z2253,Z2253⟩,⟨(R (R Z2892 u88 88) u104 104),Z6280,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4192 u20 20),Z7732,(R Z537 u12 12)⟩,⟨(R u29 Z1510 29),(R Z5087 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2393 45),(R (R Z5614 u60 60) u124 124),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3216,Z6500,Z3216,Z3216⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4411 u60 60) u124 124),Z7832,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1824,Z5179,Z1824,Z1824⟩,⟨(R Z2574 u98 98),Z5757,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3452,Z6644,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3707,Z7311,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1190,(R Z4754 u8 8),Z1190,Z1190⟩,⟨Z2151,(R (R (R Z5379 u20 20) u60 60) u124 124),Z2151,Z2151⟩,⟨Z2787,Z6086,Z2787,Z2787⟩⟩,⟨⟨(R Z321 u8 8),Z3883,(R (R Z7635 u88 88) u104 104),(R Z321 u8 8)⟩,⟨Z1408,(R (R (R (R Z4856 u8 8) u60 60) u96 96) u124 124),Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z5493,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2989,Z6380,Z2989,Z2989⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z4253 u20 20),(R Z7749 u98 98),(R u76 (R u68 Z599 68) 76)⟩,⟨(R u29 Z1568 29),(R Z5107 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2452,(R Z5654 u96 96),Z2452,Z2452⟩,⟨Z3267,(R Z6543 u98 98),Z3267,Z3267⟩⟩,⟨⟨(R Z960 u20 20),Z4487,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1920 u103 103),(R Z5211 u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2612 113),Z5798,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3505,Z6692,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3737,(R Z7375 u104 104),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1254,(R (R Z4776 u8 8) u103 103),Z1254,Z1254⟩,⟨(R Z2188 u98 98),(R Z5404 u20 20),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z2836 u103 103),Z6150,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4015 u8 8),(R (R Z7664 u88 88) u104 104),(R u68 Z380 68)⟩,⟨(R u29 Z1472 29),(R (R Z4877 u8 8) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),(R (R Z5534 u96 96) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3038,Z6426,Z3038,Z3038⟩⟩,⟨⟨Z671,Z4314,Z7777,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5131,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2496 49),(R Z5708 u96 96),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z6572 u104 104),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨(R u68 Z1029 68),Z4556,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1950,(R (R Z5295 u60 60) u124 124),Z1950,Z1950⟩,⟨Z2667,(R Z5827 u103 103),Z2667,Z2667⟩,⟨Z3566,(R Z6981 u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,Z7089,(R u65 Z23 65)⟩,⟨Z1114,Z4615,Z1114,Z1114⟩,⟨Z2002,(R Z5334 u20 20),Z2002,Z2002⟩,⟨Z2743,(R (R Z5869 u60 60) u124 124),Z2743,Z2743⟩⟩,⟨⟨Z265,Z3816,(R Z7531 u104 104),Z265⟩,⟨Z1343,(R (R (R Z4810 u8 8) u60 60) u124 124),Z1343,Z1343⟩,⟨Z2232,(R Z5443 u96 96),Z2232,Z2232⟩,⟨Z2861,Z6216,Z2861,Z2861⟩⟩,⟨⟨(R u76 Z498 76),(R Z4147 u96 96),Z7703,(R u76 Z498 76)⟩,⟨(R u93 Z1498 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2358 109),(R (R Z5578 u60 60) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3181,(R Z6474 u88 88),Z3181,Z3181⟩⟩,⟨⟨(R u16 Z781 16),(R Z4378 u96 96),(R Z7806 u104 104),(R u16 Z781 16)⟩,⟨Z1791,Z5164,Z1791,Z1791⟩,⟨(R u49 Z2527 49),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3382,(R Z6614 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3674,(R Z7207 u104 104),(R u65 Z67 65)⟩,⟨Z1148,Z4687,Z1148,Z1148⟩,⟨(R u45 Z2084 45),(R (R Z5364 u20 20) u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2773,(R Z6062 u98 98),Z2773,Z2773⟩⟩,⟨⟨Z289,Z3866,(R (R Z7570 u88 88) u104 104),Z289⟩,⟨Z1374,(R Z4839 u8 8),Z1374,Z1374⟩,⟨Z2269,(R (R Z5470 u60 60) u124 124),Z2269,Z2269⟩,⟨(R u113 Z2928 113),Z6352,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4211 u96 96),(R Z7736 u98 98),(R u76 Z543 76)⟩,⟨(R u93 Z1534 93),Z5093,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2397 45),Z5624,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3233,Z6512,Z3233,Z3233⟩⟩,⟨⟨(R Z907 u20 20),Z4430,Z7846,(R Z907 u20 20)⟩,⟨Z1832,(R (R Z5184 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u49 Z2578 49),(R Z5763 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3458,Z6656,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3715,(R Z7334 u88 88),(R u65 Z128 65)⟩,⟨(R Z1197 u88 88),(R Z4758 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2158,(R Z5383 u20 20),Z2158,Z2158⟩,⟨Z2804,Z6100,Z2804,Z2804⟩⟩,⟨⟨Z329,(R Z3979 u8 8),(R (R Z7646 u88 88) u98 98),Z329⟩,⟨Z1412,(R (R Z4860 u8 8) u103 103),Z1412,Z1412⟩,⟨(R u45 Z2306 45),(R (R Z5506 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2994 u124 124),Z6388,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),(R Z4260 u20 20),(R Z7757 u98 98),(R u76 (R u68 Z606 68) 76)⟩,⟨(R u93 Z1592 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2456,(R (R (R Z5660 u60 60) u96 96) u124 124),Z2456,Z2456⟩,⟨Z3274,(R Z6550 u98 98),Z3274,Z3274⟩⟩,⟨⟨Z970,(R Z4515 u96 96),Z970,Z970⟩,⟨Z1931,(R (R Z5232 u60 60) u124 124),Z1931,Z1931⟩,⟨(R u113 Z2616 113),(R (R Z5804 u60 60) u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3531,Z6705,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z3756,Z7492,(R u76 (R u68 Z185 68) 76)⟩,⟨(R u93 Z1281 93),(R Z4783 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2197,(R (R (R Z5409 u20 20) u60 60) u124 124),Z2197,Z2197⟩,⟨Z2840,Z6168,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4020 u8 8) u103 103),(R Z7679 u88 88),(R u65 Z440 65)⟩,⟨(R u29 Z1481 29),(R (R Z4882 u8 8) u103 103),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2325 109),(R (R (R Z5539 u60 60) u96 96) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3047 u124 124),Z6434,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z696,Z4319,Z7783,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5137,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z5717 u96 96) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3319,Z6580,Z3319,Z3319⟩⟩,⟨⟨(R Z1037 u88 88),(R Z4560 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z5310 u60 60) u124 124),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R Z2676 u124 124),(R (R (R Z5836 u60 60) u103 103) u124 124),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3575,(R Z6995 u98 98),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3635,(R Z7131 u98 98),(R u65 Z34 65)⟩,⟨Z1119,(R Z4627 u103 103),Z1119,Z1119⟩,⟨Z2035,(R Z5342 u20 20),Z2035,Z2035⟩,⟨Z2750,Z5935,Z2750,Z2750⟩⟩,⟨⟨(R Z270 u8 8),Z3827,Z7536,(R Z270 u8 8)⟩,⟨Z1353,(R Z4817 u8 8),Z1353,Z1353⟩,⟨Z2238,Z5453,Z2238,Z2238⟩,⟨Z2868,(R Z6248 u88 88),Z2868,Z2868⟩⟩,⟨⟨Z502,(R Z4160 u103 103),(R Z7707 u104 104),Z502⟩,⟨(R u29 Z1502 29),(R (R Z5077 u20 20) u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),Z5586,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3199,(R Z6482 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),Z4387,(R Z7811 u104 104),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R Z1814 u103 103),(R (R (R Z5169 u60 60) u103 103) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2531 49),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3413,(R Z6620 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3682,(R Z7251 u98 98),(R u1 Z100 1)⟩,⟨Z1155,Z4707,Z1155,Z1155⟩,⟨(R u109 Z2115 109),(R (R Z5369 u20 20) u96 96),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2778,(R Z6070 u104 104),Z2778,Z2778⟩⟩,⟨⟨Z294,Z3875,Z7603,Z294⟩,⟨Z1382,(R (R (R Z4846 u8 8) u60 60) u124 124),Z1382,Z1382⟩,⟨(R u76 Z2275 76),Z5477,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z2942,(R Z6362 u98 98),Z2942,Z2942⟩⟩,⟨⟨Z550,(R Z4223 u103 103),(R (R Z7741 u98 98) u104 104),Z550⟩,⟨Z1553,Z5098,Z1553,Z1553⟩,⟨(R u109 Z2412 109),(R (R Z5640 u60 60) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3242,Z6532,Z3242,Z3242⟩⟩,⟨⟨Z927,Z4447,Z927,Z927⟩,⟨(R u68 Z1864 68),(R (R Z5191 u60 60) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u49 Z2588 49),(R (R Z5780 u60 60) u124 124),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3488,Z6668,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3721,(R (R Z7354 u98 98) u104 104),(R u68 Z173 68)⟩,⟨Z1203,(R (R (R Z4765 u8 8) u60 60) u124 124),Z1203,Z1203⟩,⟨Z2162,(R Z5388 u20 20),Z2162,Z2162⟩,⟨Z2817,(R Z6130 u98 98),Z2817,Z2817⟩⟩,⟨⟨Z340,(R Z3992 u8 8),(R Z7653 u88 88),Z340⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z4865 u8 8) u60 60) u124 124),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2313 109),(R Z5521 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2999,(R Z6402 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z618,(R Z4277 u20 20),(R Z7769 u104 104),Z618⟩,⟨(R Z1604 u96 96),Z5118,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z5677 u60 60) u124 124),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3284,(R Z6557 u98 98),Z3284,Z3284⟩⟩,⟨⟨Z985,(R Z4527 u96 96),Z985,Z985⟩,⟨Z1940,(R (R Z5260 u96 96) u103 103),Z1940,Z1940⟩,⟨(R Z2649 u60 60),(R (R Z5814 u60 60) u124 124),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3540,Z6712,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z194,Z3763,(R (R Z7504 u88 88) u104 104),Z194⟩,⟨(R u93 Z1293 93),(R (R (R Z4788 u8 8) u20 20) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,(R Z5417 u20 20),Z2209,Z2209⟩,⟨Z2844,(R Z6186 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z455,(R Z4035 u8 8),(R Z7687 u88 88),Z455⟩,⟨(R u93 Z1486 93),(R (R (R Z4891 u8 8) u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),Z5545,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3051,Z6448,Z3051,Z3051⟩⟩,⟨⟨(R Z720 u80 80),Z4332,Z7789,(R Z720 u80 80)⟩,⟨Z1735,(R Z5141 u96 96),Z1735,Z1735⟩,⟨(R u113 Z2512 113),(R (R Z5725 u96 96) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3324,Z6587,Z3324,Z3324⟩⟩,⟨⟨(R u93 Z1076 93),Z4583,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1978,(R (R Z5316 u20 20) u96 96),Z1978,Z1978⟩,⟨(R Z2680 u124 124),(R (R Z5850 u60 60) u124 124),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3582,(R Z7011 u104 104),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3594,Z7082,(R u1 Z6 1)⟩,⟨Z1098,Z4595,Z1098,Z1098⟩,⟨Z1989,(R Z5321 u20 20),Z1989,Z1989⟩,⟨(R u113 Z2719 113),Z5859,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3794,Z7516,(R u65 Z226 65)⟩,⟨Z1311,(R Z4800 u8 8),Z1311,Z1311⟩,⟨Z2217,(R (R Z5428 u60 60) u124 124),Z2217,Z2217⟩,⟨Z2852,(R Z6196 u98 98),Z2852,Z2852⟩⟩,⟨⟨(R u76 Z486 76),(R Z4043 u8 8),(R Z7693 u98 98),(R u76 Z486 76)⟩,⟨(R u93 Z1491 93),(R (R (R Z4901 u8 8) u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),(R (R Z5556 u60 60) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6460 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z750,(R Z4340 u103 103),(R Z7798 u104 104),Z750⟩,⟨Z1771,(R Z5147 u96 96),Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R (R Z5731 u96 96) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3335,(R Z6602 u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R Z7149 u104 104),(R u1 Z43 1)⟩,⟨Z1139,Z4651,Z1139,Z1139⟩,⟨Z2044,(R (R Z5352 u20 20) u96 96),Z2044,Z2044⟩,⟨Z2763,Z6048,Z2763,Z2763⟩⟩,⟨⟨Z282,Z3850,(R Z7543 u104 104),Z282⟩,⟨Z1358,(R Z4824 u8 8),Z1358,Z1358⟩,⟨Z2243,(R Z5458 u96 96),Z2243,Z2243⟩,⟨(R (R Z2889 u88 88) u104 104),Z6268,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4177 u60 60) u124 124),Z7725,(R Z533 u12 12)⟩,⟨(R u29 Z1507 29),(R Z5084 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),(R Z5602 u96 96),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3208,(R Z6492 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4395,Z7819,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1820,(R (R Z5175 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2553 113),(R Z5752 u96 96),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3428,Z6632,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3689,(R Z7269 u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1172,Z4731,Z1172,Z1172⟩,⟨Z2136,(R (R Z5374 u20 20) u103 103),Z2136,Z2136⟩,⟨Z2784,Z6080,Z2784,Z2784⟩⟩,⟨⟨Z299,Z3880,Z7630,Z299⟩,⟨Z1402,(R (R Z4853 u8 8) u96 96),Z1402,Z1402⟩,⟨(R u76 Z2286 76),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z2970 u60 60),(R Z6370 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4239,(R (R Z7746 u98 98) u104 104),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u29 Z1564 29),(R Z5104 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,(R (R Z5651 u60 60) u124 124),Z2435,Z2435⟩,⟨Z3263,(R (R Z6540 u98 98) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R Z957 u20 20),(R Z4470 u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u45 Z1886 45),(R Z5199 u20 20),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2603 113),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3498,Z6682,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3730,(R Z7370 u104 104),(R u76 (R u68 Z178 68) 76)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z4773 u8 8) u96 96),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2185,(R Z5399 u20 20),Z2185,Z2185⟩,⟨Z2831,(R Z6138 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4007 u8 8) u96 96),(R (R Z7661 u88 88) u104 104),(R Z350 u103 103)⟩,⟨(R u29 Z1469 29),(R Z4874 u8 8),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),Z5531,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3021 u60 60),(R Z6418 u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4297 u20 20),(R Z7774 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u16 Z1626 16),(R Z5127 u96 96),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2490 49),(R (R Z5702 u60 60) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z6565 u98 98),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u68 Z1023 68),(R Z4547 u96 96),(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1947,(R (R Z5274 u60 60) u124 124),Z1947,Z1947⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z5824 u103 103),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3547,(R Z6951 u104 104),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,Z7086,(R u1 Z18 1)⟩,⟨Z1107,Z4604,Z1107,Z1107⟩,⟨Z1999,(R Z5330 u20 20),Z1999,Z1999⟩,⟨Z2736,(R (R Z5863 u60 60) u124 124),Z2736,Z2736⟩⟩,⟨⟨Z244,Z3800,(R Z7524 u98 98),Z244⟩,⟨Z1323,(R (R Z4805 u8 8) u103 103),Z1323,Z1323⟩,⟨Z2225,(R (R Z5440 u60 60) u124 124),Z2225,Z2225⟩,⟨Z2858,Z6208,Z2858,Z2858⟩⟩,⟨⟨Z492,Z4132,(R Z7697 u104 104),Z492⟩,⟨(R u93 Z1495 93),(R Z5062 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2339 45),(R (R Z5574 u60 60) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3169,(R Z6468 u88 88),Z3169,Z3169⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4359 u60 60) u124 124),(R Z7803 u104 104),(R Z774 u80 80)⟩,⟨Z1786,Z5159,Z1786,Z1786⟩,⟨(R u49 Z2524 49),(R Z5736 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3373,(R Z6610 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3651,Z7204,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1144 u88 88),Z4667,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2055 u8 8),(R (R (R Z5360 u20 20) u60 60) u124 124),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2770,(R Z6056 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z286,Z3856,Z7550,Z286⟩,⟨Z1368,(R (R (R Z4835 u8 8) u60 60) u124 124),Z1368,Z1368⟩,⟨(R Z2264 u12 12),(R Z5463 u96 96),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u49 Z2895 49),Z6286,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z539 76),Z4195,(R (R Z7733 u98 98) u104 104),(R u76 Z539 76)⟩,⟨(R u93 Z1531 93),Z5088,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2394 45),Z5616,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3228,(R Z6502 u104 104),Z3228,Z3228⟩⟩,⟨⟨Z883,Z4415,Z7835,Z883⟩,⟨Z1826,(R (R Z5180 u60 60) u124 124),Z1826,Z1826⟩,⟨Z2575,(R (R Z5758 u60 60) u124 124),Z2575,Z2575⟩,⟨Z3454,Z6648,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R Z7312 u104 104),(R u65 Z125 65)⟩,⟨Z1193,(R Z4755 u8 8),Z1193,Z1193⟩,⟨Z2152,(R Z5380 u20 20),Z2152,Z2152⟩,⟨Z2795,Z6088,Z2795,Z2795⟩⟩,⟨⟨(R Z322 u8 8),Z3884,(R (R Z7643 u88 88) u98 98),(R Z322 u8 8)⟩,⟨Z1409,(R (R Z4857 u8 8) u96 96),Z1409,Z1409⟩,⟨(R u45 Z2299 45),(R (R Z5496 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2990,Z6382,Z2990,Z2990⟩⟩,⟨⟨(R u76 (R u68 Z600 68) 76),(R Z4254 u20 20),(R Z7751 u98 98),(R u76 (R u68 Z600 68) 76)⟩,⟨(R u29 Z1569 29),Z5108,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u16 Z2453 16),(R (R Z5655 u96 96) u103 103),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3268,(R Z6544 u98 98),Z3268,Z3268⟩⟩,⟨⟨Z962,Z4495,Z962,Z962⟩,⟨Z1924,Z5218,Z1924,Z1924⟩,⟨(R u113 Z2613 113),(R (R Z5799 u60 60) u124 124),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3506,Z6696,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3738,Z7390,(R u76 (R u68 Z182 68) 76)⟩,⟨(R u29 Z1255 29),(R Z4777 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,(R (R (R Z5405 u20 20) u60 60) u124 124),Z2189,Z2189⟩,⟨(R Z2837 u103 103),Z6152,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4016 u8 8),(R (R Z7665 u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1474 29),(R (R Z4879 u8 8) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),(R Z5535 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3042,Z6428,Z3042,Z3042⟩⟩,⟨⟨(R u16 Z682 16),Z4315,Z7778,(R u16 Z682 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5132,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z5709 u96 96) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3316 u96 96) u124 124),Z6574,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z1030,(R Z4557 u103 103),Z1030,Z1030⟩,⟨Z1960,(R (R Z5300 u60 60) u124 124),Z1960,Z1960⟩,⟨Z2670,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2670,Z2670⟩,⟨Z3568,Z6991,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,Z7091,(R u65 Z24 65)⟩,⟨Z1116,Z4618,Z1116,Z1116⟩,⟨Z2031,(R Z5339 u20 20),Z2031,Z2031⟩,⟨Z2746,(R (R Z5870 u60 60) u124 124),Z2746,Z2746⟩⟩,⟨⟨Z267,Z3818,Z7532,Z267⟩,⟨Z1347,(R Z4811 u8 8),Z1347,Z1347⟩,⟨Z2235,Z5445,Z2235,Z2235⟩,⟨Z2864,Z6224,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z499 76),Z4155,Z7704,(R u76 Z499 76)⟩,⟨(R u93 Z1499 93),(R Z5073 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2359 109),(R (R Z5581 u60 60) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3182,(R Z6476 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u16 Z787 16),(R Z4380 u96 96),(R Z7808 u104 104),(R u16 Z787 16)⟩,⟨Z1799,(R Z5165 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2528 49),(R Z5741 u96 96),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3384,(R Z6615 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R Z7240 u104 104),(R u65 Z69 65)⟩,⟨Z1149,Z4691,Z1149,Z1149⟩,⟨(R u45 Z2089 45),(R (R (R Z5365 u20 20) u96 96) u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2774,(R Z6064 u98 98),Z2774,Z2774⟩⟩,⟨⟨Z290,Z3868,Z7579,Z290⟩,⟨Z1375,(R Z4840 u8 8),Z1375,Z1375⟩,⟨Z2270,(R Z5473 u103 103),Z2270,Z2270⟩,⟨(R u113 Z2933 113),(R Z6354 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z544 76),Z4215,(R Z7738 u98 98),(R u76 Z544 76)⟩,⟨(R u93 Z1535 93),(R Z5094 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2398 45),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3234,Z6516,Z3234,Z3234⟩⟩,⟨⟨Z920,Z4434,Z7851,Z920⟩,⟨Z1835,(R (R Z5187 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u49 Z2579 49),(R (R Z5771 u60 60) u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3460,Z6658,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R (R Z7335 u88 88) u104 104),(R u65 Z129 65)⟩,⟨(R Z1198 u88 88),(R Z4759 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2159,(R Z5385 u20 20),Z2159,Z2159⟩,⟨Z2807,Z6114,Z2807,Z2807⟩⟩,⟨⟨Z331,(R Z3983 u8 8),(R (R Z7650 u88 88) u98 98),Z331⟩,⟨Z1413,(R Z4862 u8 8),Z1413,Z1413⟩,⟨(R u45 Z2309 45),(R (R Z5507 u60 60) u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2995 u124 124),Z6392,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4272 u20 20) u96 96),(R Z7761 u98 98),(R u76 Z607 76)⟩,⟨(R u93 Z1593 93),Z5114,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2467,(R Z5662 u96 96),Z2467,Z2467⟩,⟨Z3278,(R Z6552 u98 98),Z3278,Z3278⟩⟩,⟨⟨Z979,(R Z4519 u96 96),Z979,Z979⟩,⟨Z1934,(R Z5236 u96 96),Z1934,Z1934⟩,⟨(R u113 Z2617 113),(R (R Z5808 u60 60) u124 124),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3533,Z6707,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3758,(R Z7493 u104 104),(R u68 Z186 68)⟩,⟨(R u93 Z1286 93),(R (R Z4784 u8 8) u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,(R (R (R Z5412 u20 20) u60 60) u124 124),Z2198,Z2198⟩,⟨Z2841,Z6178,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z446 65),(R Z4023 u8 8),(R Z7680 u88 88),(R u65 Z446 65)⟩,⟨(R u29 Z1483 29),(R Z4885 u8 8),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),(R Z5541 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3048 u124 124),Z6436,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z715,(R Z4327 u96 96),Z7784,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5138 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),(R Z5718 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3320,Z6582,Z3320,Z3320⟩⟩,⟨⟨Z1042,Z4563,Z1042,Z1042⟩,⟨(R Z1974 u104 104),(R (R Z5311 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2677,(R Z5837 u103 103),Z2677,Z2677⟩,⟨Z3577,(R Z7001 u104 104),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3637,(R Z7135 u98 98),Z35⟩,⟨Z1120,(R Z4631 u103 103),Z1120,Z1120⟩,⟨Z2036,(R (R Z5344 u20 20) u103 103),Z2036,Z2036⟩,⟨Z2754,Z6030,Z2754,Z2754⟩⟩,⟨⟨Z275,Z3829,(R Z7539 u104 104),Z275⟩,⟨Z1354,(R (R Z4818 u8 8) u103 103),Z1354,Z1354⟩,⟨Z2239,(R Z5454 u96 96),Z2239,Z2239⟩,⟨Z2871,Z6252,Z2871,Z2871⟩⟩,⟨⟨Z503,Z4163,(R Z7708 u104 104),Z503⟩,⟨(R u29 Z1503 29),(R Z5078 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2363 109),(R Z5587 u96 96),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3203,(R Z6484 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4388,(R Z7813 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1815,(R Z5170 u103 103),Z1815,Z1815⟩,⟨(R u49 Z2532 49),(R Z5748 u96 96),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3417,(R Z6621 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3683,(R Z7254 u98 98),(R u1 Z101 1)⟩,⟨Z1158,(R (R Z4711 u60 60) u124 124),Z1158,Z1158⟩,⟨(R u109 Z2116 109),(R (R (R (R Z5370 u20 20) u60 60) u96 96) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2780,(R Z6072 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z295,Z3876,(R Z7607 u104 104),Z295⟩,⟨Z1383,(R (R Z4849 u8 8) u96 96),Z1383,Z1383⟩,⟨(R u76 Z2277 76),(R (R Z5478 u60 60) u124 124),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z2946,(R Z6364 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z551,(R Z4224 u103 103),(R (R Z7742 u98 98) u104 104),Z551⟩,⟨(R u29 Z1554 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),Z5642,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3258,(R Z6534 u98 98),Z3258,Z3258⟩⟩,⟨⟨Z930,Z4451,Z930,Z930⟩,⟨(R (R Z1865 u98 98) u104 104),Z5192,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u49 Z2589 49),(R (R Z5783 u60 60) u124 124),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3489,Z6672,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3722,(R Z7356 u98 98),(R u68 Z174 68)⟩,⟨Z1205,(R Z4767 u8 8),Z1205,Z1205⟩,⟨Z2165,(R Z5389 u20 20),Z2165,Z2165⟩,⟨Z2818,(R Z6131 u98 98),Z2818,Z2818⟩⟩,⟨⟨Z343,(R Z3994 u8 8),(R Z7654 u88 88),Z343⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R Z4868 u8 8) u103 103),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2314 109),Z5522,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3011,(R Z6404 u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4280 u20 20),(R Z7770 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u16 Z1616 16),(R Z5119 u103 103),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R Z2484 u80 80),(R (R (R Z5684 u60 60) u103 103) u124 124),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3292,(R Z6559 u98 98),Z3292,Z3292⟩⟩,⟨⟨Z986,(R Z4531 u96 96),Z986,Z986⟩,⟨Z1941,(R Z5261 u96 96),Z1941,Z1941⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z5815 u60 60) u124 124),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3542,Z6887,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3765,(R Z7512 u98 98),(R u1 Z195 1)⟩,⟨(R u93 Z1299 93),(R (R Z4790 u8 8) u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2210,(R Z5420 u96 96),Z2210,Z2210⟩,⟨Z2846,(R Z6188 u88 88),Z2846,Z2846⟩⟩,⟨⟨Z459,(R Z4036 u8 8),(R Z7688 u98 98),Z459⟩,⟨(R u93 Z1487 93),(R (R (R Z4895 u8 8) u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),Z5547,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,(R Z6450 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z721 u80 80),Z4334,Z7792,(R Z721 u80 80)⟩,⟨Z1736,(R Z5142 u96 96),Z1736,Z1736⟩,⟨(R u113 Z2513 113),(R (R Z5726 u96 96) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3325,Z6588,Z3325,Z3325⟩⟩,⟨⟨(R u93 Z1082 93),Z4587,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1980,(R Z5317 u20 20),Z1980,Z1980⟩,⟨(R u49 Z2682 49),(R (R Z5851 u60 60) u124 124),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3585,(R Z7013 u104 104),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3595,(R Z7083 u88 88),(R u1 Z11 1)⟩,⟨Z1099,Z4596,Z1099,Z1099⟩,⟨Z1993,(R Z5323 u20 20),Z1993,Z1993⟩,⟨(R u113 Z2720 113),(R (R Z5860 u60 60) u124 124),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3795,Z7518,(R u65 Z227 65)⟩,⟨Z1315,(R (R Z4802 u8 8) u96 96),Z1315,Z1315⟩,⟨Z2220,(R Z5432 u96 96),Z2220,Z2220⟩,⟨Z2853,Z6198,Z2853,Z2853⟩⟩,⟨⟨(R u76 Z488 76),(R Z4047 u8 8),(R Z7694 u98 98),(R u76 Z488 76)⟩,⟨(R u93 Z1492 93),(R (R (R Z4902 u8 8) u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),(R Z5560 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6462 u88 88) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z771 u80 80),Z4343,(R Z7799 u104 104),(R Z771 u80 80)⟩,⟨Z1772,(R (R Z5154 u60 60) u124 124),Z1772,Z1772⟩,⟨(R u113 Z2521 113),(R Z5732 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3337,(R Z6604 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R Z7150 u104 104),(R u1 Z44 1)⟩,⟨Z1140,Z4655,Z1140,Z1140⟩,⟨Z2047,(R Z5353 u20 20),Z2047,Z2047⟩,⟨Z2764,Z6050,Z2764,Z2764⟩⟩,⟨⟨Z283,Z3852,(R Z7544 u104 104),Z283⟩,⟨Z1359,(R (R Z4827 u8 8) u96 96),Z1359,Z1359⟩,⟨Z2244,(R Z5460 u96 96),Z2244,Z2244⟩,⟨(R (R Z2890 u88 88) u104 104),Z6272,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4179 u60 60) u124 124),Z7730,(R Z534 u12 12)⟩,⟨(R u29 Z1508 29),(R (R (R Z5085 u20 20) u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2384 45),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3209,(R Z6494 u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4399,Z7825,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1821,Z5176,Z1821,Z1821⟩,⟨(R u113 Z2555 113),(R Z5753 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3430,Z6636,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3690,Z7285,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1174,(R Z4751 u8 8),Z1174,Z1174⟩,⟨Z2138,(R Z5375 u20 20),Z2138,Z2138⟩,⟨Z2785,Z6082,Z2785,Z2785⟩⟩,⟨⟨Z300,Z3881,(R (R Z7633 u88 88) u98 98),Z300⟩,⟨Z1406,(R (R Z4854 u8 8) u96 96),Z1406,Z1406⟩,⟨(R Z2289 u124 124),(R Z5487 u103 103),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z2978,(R Z6371 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4243 u60 60) u124 124),(R (R Z7747 u98 98) u104 104),(R u76 Z594 76)⟩,⟨(R u29 Z1566 29),Z5105,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u16 Z2442 16),Z5652,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3264,(R Z6541 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R Z958 u20 20),Z4479,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u109 Z1905 109),(R (R (R Z5205 u20 20) u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2604 113),Z5796,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3500,Z6684,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3733,(R Z7371 u104 104),(R u68 Z179 68)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z4774 u8 8),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R Z2186 u98 98),(R (R (R Z5400 u20 20) u60 60) u124 124),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z2834 u103 103),Z6146,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4011 u8 8),(R (R Z7662 u88 88) u104 104),(R Z351 u103 103)⟩,⟨(R u29 Z1470 29),(R Z4875 u8 8),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),(R Z5532 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3023 u60 60),(R Z6420 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4302 u20 20) u60 60) u124 124),(R Z7775 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1628,Z5129,Z1628,Z1628⟩,⟨(R u49 Z2492 49),(R (R Z5705 u60 60) u124 124),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z6568 u98 98),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z1024,(R Z4551 u96 96),Z1024,Z1024⟩,⟨Z1948,(R (R Z5282 u60 60) u124 124),Z1948,Z1948⟩,⟨Z2660,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2660,Z2660⟩,⟨Z3563,Z6952,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R Z7087 u104 104),(R u65 Z19 65)⟩,⟨Z1108,(R (R Z4611 u60 60) u124 124),Z1108,Z1108⟩,⟨Z2000,(R Z5331 u20 20),Z2000,Z2000⟩,⟨Z2737,(R (R Z5866 u60 60) u124 124),Z2737,Z2737⟩⟩,⟨⟨Z247,Z3811,(R Z7525 u98 98),Z247⟩,⟨Z1327,(R Z4806 u8 8),Z1327,Z1327⟩,⟨Z2229,Z5441,Z2229,Z2229⟩,⟨Z2859,Z6212,Z2859,Z2859⟩⟩,⟨⟨(R u76 Z496 76),Z4134,Z7698,(R u76 Z496 76)⟩,⟨(R u93 Z1496 93),(R Z5065 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),Z5575,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3176,(R Z6470 u88 88),Z3176,Z3176⟩⟩,⟨⟨Z776,(R (R Z4360 u60 60) u124 124),(R Z7804 u104 104),Z776⟩,⟨Z1788,(R (R Z5162 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u49 Z2525 49),(R Z5737 u96 96),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3375,(R Z6612 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3671,(R Z7205 u98 98),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1145 u88 88),Z4671,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2056 u8 8),(R Z5361 u20 20),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2771,Z6058,Z2771,Z2771⟩⟩,⟨⟨Z287,Z3857,Z7553,Z287⟩,⟨Z1369,(R Z4836 u8 8),Z1369,Z1369⟩,⟨(R (R Z2266 u12 12) u60 60),Z5464,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u113 Z2921 113),Z6292,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z541 76),Z4196,(R Z7734 u98 98),(R u76 Z541 76)⟩,⟨(R u93 Z1532 93),Z5090,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),(R (R Z5622 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3229,(R Z6504 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R Z905 u20 20),Z4419,Z7840,(R Z905 u20 20)⟩,⟨Z1829,Z5181,Z1829,Z1829⟩,⟨(R u49 Z2576 49),Z5760,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3455,Z6652,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,Z7313,(R u65 Z126 65)⟩,⟨(R Z1195 u88 88),(R Z4756 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2156,(R Z5381 u20 20),Z2156,Z2156⟩,⟨Z2796,Z6092,Z2796,Z2796⟩⟩,⟨⟨(R Z323 u8 8),Z3885,(R (R (R Z7644 u88 88) u98 98) u104 104),(R Z323 u8 8)⟩,⟨Z1410,(R (R Z4858 u8 8) u96 96),Z1410,Z1410⟩,⟨(R u45 Z2301 45),(R (R Z5500 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2991,Z6384,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z601 76),(R Z4256 u20 20),(R Z7754 u98 98),(R u76 Z601 76)⟩,⟨(R u93 Z1590 93),Z5109,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u16 Z2454 16),(R Z5656 u96 96),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3272,(R Z6546 u98 98),Z3272,Z3272⟩⟩,⟨⟨Z967,(R (R Z4503 u60 60) u124 124),Z967,Z967⟩,⟨Z1925,(R (R Z5219 u60 60) u124 124),Z1925,Z1925⟩,⟨(R u113 Z2614 113),Z5800,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3527,Z6700,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3739,Z7395,(R u68 Z183 68)⟩,⟨(R u29 Z1266 29),(R Z4779 u8 8),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2193,(R Z5406 u20 20),Z2193,Z2193⟩,⟨(R Z2838 u103 103),Z6154,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4018 u8 8) u103 103),(R (R Z7666 u88 88) u104 104),(R u1 Z408 1)⟩,⟨(R u29 Z1475 29),(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2323 109),(R Z5536 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3044,Z6430,Z3044,Z3044⟩⟩,⟨⟨(R u16 Z683 16),Z4316,Z7779,(R u16 Z683 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5135 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),(R Z5710 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,Z6576,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z1031 68),(R Z4558 u103 103),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5304 u60 60) u124 124),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2673,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2673,Z2673⟩,⟨Z3570,(R Z6992 u98 98),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,Z7093,(R u65 Z25 65)⟩,⟨Z1117,Z4619,Z1117,Z1117⟩,⟨Z2032,(R Z5340 u20 20),Z2032,Z2032⟩,⟨Z2748,(R (R Z5872 u60 60) u124 124),Z2748,Z2748⟩⟩,⟨⟨(R Z268 u8 8),Z3823,Z7533,(R Z268 u8 8)⟩,⟨Z1348,(R (R Z4815 u8 8) u96 96),Z1348,Z1348⟩,⟨Z2236,(R Z5446 u103 103),Z2236,Z2236⟩,⟨Z2865,Z6232,Z2865,Z2865⟩⟩,⟨⟨(R u76 Z500 76),Z4156,(R Z7705 u104 104),(R u76 Z500 76)⟩,⟨Z1500,(R Z5074 u20 20),Z1500,Z1500⟩,⟨(R u109 Z2360 109),(R (R Z5584 u60 60) u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3183,(R Z6478 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u16 Z793 16),Z4382,(R Z7809 u104 104),(R u16 Z793 16)⟩,⟨(R Z1812 u103 103),(R Z5166 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2529 49),(R Z5742 u96 96),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3385,(R Z6616 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3677,(R Z7248 u98 98),Z88⟩,⟨Z1152,(R (R Z4699 u60 60) u124 124),Z1152,Z1152⟩,⟨(R u45 Z2090 45),(R (R Z5366 u20 20) u96 96),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2775,Z6066,Z2775,Z2775⟩⟩,⟨⟨Z291,Z3873,(R Z7580 u104 104),Z291⟩,⟨Z1377,(R (R Z4841 u8 8) u103 103),Z1377,Z1377⟩,⟨(R u76 Z2272 76),Z5474,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u113 Z2934 113),(R Z6356 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z545 76),Z4219,(R Z7739 u98 98),(R u76 Z545 76)⟩,⟨(R u93 Z1536 93),Z5095,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2409 109),(R Z5630 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3235,Z6524,Z3235,Z3235⟩⟩,⟨⟨Z923,Z4435,Z923,Z923⟩,⟨(R u68 Z1853 68),Z5189,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u49 Z2586 49),Z5774,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3469,Z6660,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,Z7344,(R u65 Z130 65)⟩,⟨(R Z1199 u88 88),(R (R Z4760 u8 8) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2160,(R Z5386 u20 20),Z2160,Z2160⟩,⟨Z2808,Z6118,Z2808,Z2808⟩⟩,⟨⟨Z332,(R (R Z3988 u8 8) u20 20),(R (R Z7651 u88 88) u98 98),Z332⟩,⟨Z1414,(R Z4863 u8 8),Z1414,Z1414⟩,⟨(R u45 Z2310 45),Z5508,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2996 u124 124),Z6396,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 (R u68 Z611 68) 76),(R Z4274 u20 20),(R Z7764 u98 98),(R u76 (R u68 Z611 68) 76)⟩,⟨(R u93 Z1594 93),Z5115,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2473,Z5666,Z2473,Z2473⟩,⟨Z3279,(R Z6554 u98 98),Z3279,Z3279⟩⟩,⟨⟨Z980,(R Z4520 u96 96),Z980,Z980⟩,⟨Z1936,(R (R Z5244 u60 60) u124 124),Z1936,Z1936⟩,⟨Z2626,(R (R Z5811 u60 60) u124 124),Z2626,Z2626⟩,⟨Z3534,Z6708,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3759,(R Z7501 u88 88),(R u76 (R u68 Z187 68) 76)⟩,⟨(R u93 Z1287 93),(R (R Z4785 u8 8) u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,(R (R (R Z5415 u20 20) u60 60) u124 124),Z2199,Z2199⟩,⟨Z2842,Z6180,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z447 65),(R Z4025 u8 8),(R Z7681 u88 88),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),(R (R (R Z4886 u8 8) u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),Z5542,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3049 u124 124),Z6440,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4328 u96 96),Z7785,(R Z718 u80 80)⟩,⟨Z1723,(R Z5139 u96 96),Z1723,Z1723⟩,⟨(R u113 Z2510 113),(R Z5719 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3321,Z6584,Z3321,Z3321⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4578 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1975 u98 98),(R Z5313 u20 20),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2678 u124 124),(R (R Z5840 u60 60) u124 124),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3578,Z7004,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3639,(R Z7137 u104 104),(R u1 Z40 1)⟩,⟨Z1121,(R (R (R Z4639 u60 60) u103 103) u124 124),Z1121,Z1121⟩,⟨Z2038,(R Z5345 u20 20),Z2038,Z2038⟩,⟨Z2756,Z6034,Z2756,Z2756⟩⟩,⟨⟨Z276,Z3830,(R Z7540 u104 104),Z276⟩,⟨Z1355,(R Z4819 u8 8),Z1355,Z1355⟩,⟨Z2240,(R Z5455 u96 96),Z2240,Z2240⟩,⟨Z2877,(R Z6256 u98 98),Z2877,Z2877⟩⟩,⟨⟨Z510,Z4167,(R Z7709 u104 104),Z510⟩,⟨(R u29 Z1504 29),(R Z5079 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2364 109),(R (R Z5595 u60 60) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3205,(R Z6486 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4390 u103 103),(R Z7814 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1817 u103 103),(R Z5171 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2549 113),(R Z5749 u96 96),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3422,(R Z6624 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3684,(R Z7257 u104 104),(R u1 Z102 1)⟩,⟨Z1160,Z4715,Z1160,Z1160⟩,⟨(R u109 Z2122 109),(R (R Z5371 u20 20) u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2781,Z6074,Z2781,Z2781⟩⟩,⟨⟨Z296,Z3877,(R Z7608 u104 104),Z296⟩,⟨Z1394,(R (R Z4850 u8 8) u96 96),Z1394,Z1394⟩,⟨Z2279,Z5479,Z2279,Z2279⟩,⟨Z2952,Z6366,Z2952,Z2952⟩⟩,⟨⟨Z555,Z4227,(R (R Z7743 u98 98) u104 104),Z555⟩,⟨(R u29 Z1555 29),Z5100,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),(R (R Z5644 u60 60) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3259,(R Z6535 u98 98),Z3259,Z3259⟩⟩,⟨⟨Z932,Z4455,Z932,Z932⟩,⟨Z1871,(R Z5194 u20 20),Z1871,Z1871⟩,⟨(R u49 Z2590 49),(R (R Z5786 u60 60) u124 124),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3491,Z6674,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3725,(R Z7362 u104 104),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1210,(R (R Z4768 u8 8) u20 20),Z1210,Z1210⟩,⟨Z2178,(R (R Z5391 u20 20) u103 103),Z2178,Z2178⟩,⟨Z2820,(R Z6132 u98 98),Z2820,Z2820⟩⟩,⟨⟨Z347,(R Z3995 u8 8),(R Z7657 u88 88),Z347⟩,⟨(R u76 Z1442 76),(R Z4869 u8 8),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2315 109),Z5526,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3012,(R Z6410 u98 98),Z3012,Z3012⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4281 u20 20) u103 103),(R Z7771 u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u16 Z1623 16),Z5121,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z5690 u60 60) u124 124),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3293,(R Z6560 u98 98),Z3293,Z3293⟩⟩,⟨⟨Z988,(R Z4535 u96 96),Z988,Z988⟩,⟨Z1943,(R Z5264 u96 96),Z1943,Z1943⟩,⟨(R Z2651 u20 20),Z5816,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3543,Z6918,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3767,Z7513,(R u1 Z206 1)⟩,⟨Z1304,(R (R Z4795 u8 8) u20 20),Z1304,Z1304⟩,⟨Z2211,Z5421,Z2211,Z2211⟩,⟨Z2847,Z6192,Z2847,Z2847⟩⟩,⟨⟨Z478,(R (R (R Z4038 u8 8) u60 60) u124 124),(R (R Z7689 u98 98) u104 104),Z478⟩,⟨(R u93 Z1488 93),(R (R (R Z4898 u8 8) u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),(R (R Z5548 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6454 u88 88) u98 98),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z722,Z4335,Z7794,Z722⟩,⟨Z1737,(R Z5144 u96 96),Z1737,Z1737⟩,⟨(R u113 Z2514 113),(R (R Z5728 u96 96) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3326,Z6592,Z3326,Z3326⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4590 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1983,(R Z5318 u20 20),Z1983,Z1983⟩,⟨(R u113 Z2708 113),Z5852,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3586,Z7029,Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3596,Z7084,(R u1 Z12 1)⟩,⟨Z1101,Z4599,Z1101,Z1101⟩,⟨Z1996,(R Z5328 u20 20),Z1996,Z1996⟩,⟨Z2731,(R (R Z5861 u60 60) u124 124),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z232 65),Z3797,(R Z7522 u98 98),(R u65 Z232 65)⟩,⟨Z1321,(R Z4803 u8 8),Z1321,Z1321⟩,⟨Z2223,Z5434,Z2223,Z2223⟩,⟨Z2855,(R Z6202 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z489 76),(R Z4126 u20 20),(R Z7695 u98 98),(R u76 Z489 76)⟩,⟨(R u93 Z1493 93),(R Z4903 u8 8),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6464 u88 88) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z772 u80 80),Z4351,(R Z7800 u104 104),(R Z772 u80 80)⟩,⟨Z1782,(R Z5157 u103 103),Z1782,Z1782⟩,⟨Z2522,(R Z5734 u96 96),Z2522,Z2522⟩,⟨Z3339,(R Z6606 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,Z7165,(R u1 Z45 1)⟩,⟨(R Z1142 u88 88),Z4659,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2052 u8 8),(R Z5357 u20 20),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2768,Z6052,Z2768,Z2768⟩⟩,⟨⟨Z284,Z3854,(R Z7545 u104 104),Z284⟩,⟨Z1360,(R Z4829 u8 8),Z1360,Z1360⟩,⟨Z2247,(R (R (R Z5461 u60 60) u96 96) u124 124),Z2247,Z2247⟩,⟨(R (R Z2891 u88 88) u104 104),Z6276,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z536 u12 12),Z4187,Z7731,(R Z536 u12 12)⟩,⟨(R u29 Z1509 29),(R Z5086 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2385 45),(R Z5606 u96 96),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3211,(R Z6496 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4403,Z7830,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1823,Z5177,Z1823,Z1823⟩,⟨(R u113 Z2557 113),Z5754,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3451,Z6640,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3691,(R Z7310 u98 98),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1186,(R (R Z4752 u8 8) u20 20),Z1186,Z1186⟩,⟨Z2150,(R Z5376 u20 20),Z2150,Z2150⟩,⟨Z2786,Z6084,Z2786,Z2786⟩⟩,⟨⟨Z320,Z3882,(R Z7634 u88 88),Z320⟩,⟨Z1407,(R (R Z4855 u8 8) u96 96),Z1407,Z1407⟩,⟨(R u45 Z2297 45),(R (R Z5491 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2979,Z6378,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z595 76),Z4247,(R Z7748 u98 98),(R u76 Z595 76)⟩,⟨(R u29 Z1567 29),Z5106,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u16 Z2451 16),(R Z5653 u96 96),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3266,(R Z6542 u98 98),Z3266,Z3266⟩⟩,⟨⟨(R Z959 u20 20),(R Z4483 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 Z1906 109),Z5208,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2605 113),Z5797,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3503,Z6688,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3735,(R Z7373 u104 104),(R u68 Z180 68)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z4775 u8 8),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R Z2187 u98 98),(R Z5401 u20 20),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2835,Z6148,Z2835,Z2835⟩⟩,⟨⟨(R Z352 u103 103),(R Z4014 u8 8),(R (R Z7663 u88 88) u104 104),(R Z352 u103 103)⟩,⟨(R u29 Z1471 29),(R (R Z4876 u8 8) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2320 109),(R Z5533 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3037,Z6424,Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4304 u20 20) u60 60) u124 124),Z7776,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5130 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2494 49),(R (R Z5706 u60 60) u124 124),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3314 u96 96),(R Z6570 u104 104),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u68 Z1025 68),Z4554,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1949,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1949,Z1949⟩,⟨Z2661,(R Z5826 u103 103),Z2661,Z2661⟩,⟨Z3564,(R (R Z6974 u88 88) u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,Z7088,(R u65 Z20 65)⟩,⟨Z1111,(R (R Z4612 u60 60) u124 124),Z1111,Z1111⟩,⟨Z2001,(R (R Z5332 u20 20) u103 103),Z2001,Z2001⟩,⟨Z2742,(R (R Z5867 u60 60) u124 124),Z2742,Z2742⟩⟩,⟨⟨Z256,Z3813,(R Z7528 u98 98),Z256⟩,⟨Z1330,(R Z4809 u8 8),Z1330,Z1330⟩,⟨Z2231,Z5442,Z2231,Z2231⟩,⟨Z2860,Z6214,Z2860,Z2860⟩⟩,⟨⟨(R u76 Z497 76),Z4136,Z7699,(R u76 Z497 76)⟩,⟨(R u93 Z1497 93),Z5069,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),Z5576,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3180,(R Z6472 u88 88),Z3180,Z3180⟩⟩,⟨⟨(R u16 Z780 16),Z4367,(R Z7805 u104 104),(R u16 Z780 16)⟩,⟨Z1789,Z5163,Z1789,Z1789⟩,⟨(R u49 Z2526 49),(R Z5739 u96 96),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3376,(R Z6613 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,Z7206,(R u65 Z66 65)⟩,⟨(R Z1147 u88 88),(R (R Z4683 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2083,(R (R Z5363 u20 20) u96 96),Z2083,Z2083⟩,⟨Z2772,Z6060,Z2772,Z2772⟩⟩,⟨⟨Z288,Z3861,Z7559,Z288⟩,⟨Z1370,(R (R Z4838 u8 8) u96 96),Z1370,Z1370⟩,⟨(R (R Z2267 u12 12) u60 60),Z5469,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u113 Z2927 113),Z6350,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z542 76),Z4203,(R Z7735 u98 98),(R u76 Z542 76)⟩,⟨(R u93 Z1533 93),(R Z5091 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2396 45),Z5623,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3232,Z6508,Z3232,Z3232⟩⟩,⟨⟨(R Z906 u20 20),(R Z4427 u96 96),Z7844,(R Z906 u20 20)⟩,⟨Z1830,Z5182,Z1830,Z1830⟩,⟨(R u49 Z2577 49),(R Z5762 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3456,Z6654,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3712,Z7314,(R u65 Z127 65)⟩,⟨(R Z1196 u88 88),(R (R Z4757 u8 8) u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2157,(R (R Z5382 u20 20) u103 103),Z2157,Z2157⟩,⟨Z2797,Z6094,Z2797,Z2797⟩⟩,⟨⟨Z328,Z3886,(R (R Z7645 u88 88) u98 98),Z328⟩,⟨Z1411,(R Z4859 u8 8),Z1411,Z1411⟩,⟨(R u45 Z2305 45),(R (R Z5503 u60 60) u124 124),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z2993 u124 124),Z6386,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z4258 u20 20),(R Z7756 u98 98),(R u76 (R u68 Z605 68) 76)⟩,⟨(R u93 Z1591 93),Z5111,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u16 Z2455 16),(R Z5659 u96 96),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3273,(R Z6548 u98 98),Z3273,Z3273⟩⟩,⟨⟨Z969,Z4507,Z969,Z969⟩,⟨Z1930,Z5231,Z1930,Z1930⟩,⟨(R u113 Z2615 113),Z5801,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3528,Z6701,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z184 68) 76),Z3741,Z7490,(R u76 (R u68 Z184 68) 76)⟩,⟨(R u29 Z1267 29),(R (R (R Z4781 u8 8) u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2196,(R Z5407 u20 20),Z2196,Z2196⟩,⟨(R Z2839 u103 103),Z6156,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4019 u8 8) u103 103),(R Z7667 u88 88),(R u65 Z434 65)⟩,⟨(R u29 Z1477 29),(R (R Z4881 u8 8) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),(R Z5538 u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3046 u124 124),Z6432,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u16 Z684 16),Z4318,Z7782,(R u16 Z684 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5136,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,Z6578,Z3318,Z3318⟩⟩,⟨⟨(R u68 Z1035 68),(R Z4559 u103 103),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5307 u60 60) u124 124),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R Z2675 u124 124),(R (R (R Z5835 u60 60) u103 103) u124 124),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3572,(R (R Z6993 u98 98) u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,(R Z7128 u98 98),(R u65 Z28 65)⟩,⟨Z1118,(R Z4623 u103 103),Z1118,Z1118⟩,⟨Z2033,(R (R Z5341 u20 20) u96 96),Z2033,Z2033⟩,⟨Z2749,(R Z5922 u104 104),Z2749,Z2749⟩⟩,⟨⟨(R Z269 u8 8),Z3826,Z7535,(R Z269 u8 8)⟩,⟨Z1349,(R Z4816 u8 8),Z1349,Z1349⟩,⟨Z2237,(R (R Z5451 u60 60) u124 124),Z2237,Z2237⟩,⟨Z2867,(R Z6246 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u76 Z501 76),(R Z4159 u103 103),(R Z7706 u104 104),(R u76 Z501 76)⟩,⟨(R u29 Z1501 29),(R Z5076 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),(R (R Z5585 u60 60) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3195,(R Z6480 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),Z4386,(R Z7810 u104 104),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R Z1813 u103 103),(R Z5168 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2530 49),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3386,(R Z6619 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3680,(R (R Z7249 u98 98) u104 104),(R u1 Z99 1)⟩,⟨Z1154,Z4703,Z1154,Z1154⟩,⟨(R u109 Z2110 109),(R (R Z5367 u20 20) u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2776,Z6068,Z2776,Z2776⟩⟩,⟨⟨Z293,Z3874,(R Z7595 u98 98),Z293⟩,⟨Z1380,(R Z4842 u8 8),Z1380,Z1380⟩,⟨Z2273,Z5475,Z2273,Z2273⟩,⟨(R u113 Z2939 113),Z6360,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z546 76),Z4220,(R Z7740 u98 98),(R u76 Z546 76)⟩,⟨(R Z1552 u96 96),Z5096,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2411 109),(R (R Z5635 u60 60) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3237,Z6530,Z3237,Z3237⟩⟩,⟨⟨Z926,(R Z4438 u103 103),Z926,Z926⟩,⟨(R u68 Z1854 68),(R (R Z5190 u60 60) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u49 Z2587 49),(R (R Z5776 u60 60) u124 124),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3472,Z6664,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),Z3719,(R Z7353 u98 98),(R u76 (R u68 Z172 68) 76)⟩,⟨Z1200,(R Z4763 u8 8),Z1200,Z1200⟩,⟨Z2161,(R (R (R Z5387 u20 20) u60 60) u124 124),Z2161,Z2161⟩,⟨Z2815,(R Z6122 u88 88),Z2815,Z2815⟩⟩,⟨⟨Z334,(R Z3991 u8 8),(R (R Z7652 u88 88) u104 104),Z334⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z4864 u8 8),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2312 45),(R (R Z5518 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2998 u124 124),Z6400,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4276 u20 20),(R Z7766 u98 98),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1595 93),(R Z5116 u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2482 u104 104),(R (R Z5669 u60 60) u124 124),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3280,(R Z6556 u98 98),Z3280,Z3280⟩⟩,⟨⟨Z983,(R (R Z4524 u96 96) u103 103),Z983,Z983⟩,⟨Z1937,(R (R Z5255 u60 60) u124 124),Z1937,Z1937⟩,⟨Z2628,Z5813,Z2628,Z2628⟩,⟨Z3536,Z6709,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z190 68),Z3762,(R Z7503 u88 88),(R u68 Z190 68)⟩,⟨(R u93 Z1292 93),(R (R Z4786 u8 8) u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2203,(R (R (R Z5416 u20 20) u60 60) u124 124),Z2203,Z2203⟩,⟨Z2843,Z6184,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z452 65),(R Z4027 u8 8),(R Z7684 u88 88),(R u65 Z452 65)⟩,⟨(R u93 Z1485 93),(R Z4888 u8 8),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,(R Z5543 u103 103),Z2329,Z2329⟩,⟨(R Z3050 u124 124),Z6444,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4331,Z7786,(R Z719 u80 80)⟩,⟨Z1733,(R (R Z5140 u96 96) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2511 113),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3323,Z6586,Z3323,Z3323⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4579 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5315 u20 20),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R Z2679 u124 124),(R (R Z5847 u60 60) u124 124),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3581,(R Z7010 u104 104),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3641,Z7140,(R u1 Z41 1)⟩,⟨Z1128,(R Z4643 u103 103),Z1128,Z1128⟩,⟨Z2041,(R Z5348 u20 20),Z2041,Z2041⟩,⟨Z2757,Z6036,Z2757,Z2757⟩⟩,⟨⟨Z277,Z3831,(R Z7541 u104 104),Z277⟩,⟨Z1356,(R Z4822 u8 8),Z1356,Z1356⟩,⟨Z2241,(R (R Z5456 u96 96) u103 103),Z2241,Z2241⟩,⟨(R Z2887 u104 104),Z6260,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z512,Z4168,(R Z7710 u104 104),Z512⟩,⟨(R u29 Z1505 29),(R (R Z5080 u20 20) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2365 109),(R Z5599 u96 96),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3206,(R Z6488 u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4391 u103 103),(R Z7815 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1818,Z5172,Z1818,Z1818⟩,⟨(R u113 Z2550 113),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3424,(R Z6626 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3686,Z7259,(R u1 Z103 1)⟩,⟨Z1167,(R (R Z4723 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u109 Z2128 109),(R (R Z5372 u20 20) u96 96),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2782,Z6076,Z2782,Z2782⟩⟩,⟨⟨Z297,Z3878,(R Z7611 u104 104),Z297⟩,⟨Z1395,(R (R (R Z4851 u8 8) u96 96) u103 103),Z1395,Z1395⟩,⟨(R u76 Z2281 76),Z5480,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z2953,Z6368,Z2953,Z2953⟩⟩,⟨⟨Z556,Z4231,(R (R Z7744 u98 98) u104 104),Z556⟩,⟨(R u29 Z1556 29),Z5101,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2424 109),(R (R Z5647 u60 60) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3260,(R Z6536 u98 98),Z3260,Z3260⟩⟩,⟨⟨Z933,(R (R Z4459 u60 60) u124 124),Z933,Z933⟩,⟨(R u45 Z1873 45),(R Z5196 u20 20),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2591 49),(R (R Z5787 u60 60) u124 124),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3495,Z6676,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3726,Z7364,(R u76 (R u68 Z176 68) 76)⟩,⟨Z1216,(R Z4770 u8 8),Z1216,Z1216⟩,⟨(R Z2183 u98 98),(R (R Z5392 u20 20) u103 103),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2822,Z6134,Z2822,Z2822⟩⟩,⟨⟨(R Z348 u103 103),(R Z3996 u8 8),(R Z7659 u88 88),(R Z348 u103 103)⟩,⟨(R u76 Z1447 76),(R Z4872 u8 8),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2316 109),Z5528,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3015,(R Z6412 u98 98),Z3015,Z3015⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4284 u20 20) u103 103),(R Z7772 u104 104),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1624,(R (R Z5124 u60 60) u124 124),Z1624,Z1624⟩,⟨(R (R Z2486 u80 80) u104 104),Z5692,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3298,(R Z6561 u98 98),Z3298,Z3298⟩⟩,⟨⟨Z1017,(R Z4536 u96 96),Z1017,Z1017⟩,⟨Z1945,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1945,Z1945⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R (R Z5820 u60 60) u103 103) u124 124),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3545,(R Z6949 u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3773,(R Z7514 u104 104),(R u1 Z207 1)⟩,⟨Z1307,(R (R (R (R Z4796 u8 8) u20 20) u60 60) u124 124),Z1307,Z1307⟩,⟨Z2212,(R Z5423 u103 103),Z2212,Z2212⟩,⟨Z2849,(R Z6193 u98 98),Z2849,Z2849⟩⟩,⟨⟨(R Z481 u12 12),(R (R (R Z4039 u8 8) u60 60) u124 124),(R Z7690 u98 98),(R Z481 u12 12)⟩,⟨(R u93 Z1489 93),(R Z4899 u8 8),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z5550,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6456 u88 88) u98 98),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z724,Z4336,Z7796,Z724⟩,⟨Z1765,(R (R (R Z5145 u60 60) u96 96) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2515 113),(R (R (R (R Z5729 u60 60) u96 96) u103 103) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3328,Z6596,Z3328,Z3328⟩⟩,⟨⟨Z1091,(R Z4591 u103 103),Z1091,Z1091⟩,⟨Z1984,(R (R Z5319 u20 20) u103 103),Z1984,Z1984⟩,⟨(R u113 Z2713 113),(R (R Z5854 u60 60) u124 124),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3589,Z7039,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28835 ok28835)
