import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s34373 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522835) (lf 5460866824533992112136) (lf 57349)) (node (lf 122606218043535) (lf 112163272949836) (lf 9002839860469435924516) (lf 122606218043535)) (node (lf 4362592303) (lf 138548935098396) (lf 4362592303) (lf 4362592303)) (node (lf 6376054863) (lf 1135017065582329928) (lf 6376054863) (lf 6376054863))) (node (node (lf 22541129293831) (lf 3178821) (lf 8560226073697495678984) (lf 22541129293831)) (node (lf 1417261) (lf 86867055984656) (lf 8560226107782356140102) (lf 1417261)) (node (lf 57729259987013) (lf 95662746484776) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 1130493675550572552) (lf 7986798631) (lf 7986798631))) (node (node (lf 86871016292486) (lf 3187075) (lf 9076689875064563744782) (lf 86871016292486)) (node (lf 93091568025198314593222676) (lf 7084252369413516525592) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8117504253868195217548) (lf 100067101294636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856897071) (lf 1130534358286712852) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 118208171548823) (lf 774708756708950046) (lf 17181212708) (lf 118208171548823)) (node (lf 4362543157) (lf 10201464856) (lf 4362543157) (lf 4362543157)) (node (lf 999917328870719638) (lf 9298077846437966217268) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 974905) (lf 1130531060959739942) (lf 974905) (lf 974905)))) (node (node (node (lf 1597587) (lf 3440927) (lf 8707538817509052563464) (lf 1597587)) (node (lf 55528894308389) (lf 1597518) (lf 8781478932684030279718) (lf 55528894308389)) (node (lf 175926223028284) (lf 783713201815928862) (lf 175926223028284) (lf 175926223028284)) (node (lf 140752589652176) (lf 8265105227498765598796) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 109961364447366) (lf 3490125) (lf 101164465455116) (lf 109961364447366)) (node (lf 15906218125) (lf 1008900880973791248) (lf 1153056760107286632) (lf 15906218125)) (node (lf 57729796874249) (lf 900825483422728232) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584161865) (lf 1130538755527983112) (lf 7584161865) (lf 7584161865))) (node (node (lf 1543675923) (lf 5235040272) (lf 127553281785876) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 83568521183256) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62127843434573) (lf 963864884029325356) (lf 62127843434573) (lf 62127843434573)) (node (lf 1657386792662138960) (lf 11007123492) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7896026205551422750854) (lf 98966985670696) (lf 135252279214136) (lf 7896026205551422750854)) (node (lf 105565532881048) (lf 85767544438812) (lf 105565532881048) (lf 105565532881048)) (node (lf 696393) (lf 12080513076) (lf 696393) (lf 696393)) (node (lf 114852565098911132447113276) (lf 1130533261190987832) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221568645) (lf 3457321) (lf 7231862342004387381256) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 138551552344176) (lf 7674737348549831868472) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 864777995511398430) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 15033172046) (lf 1990819) (lf 1990819))) (node (node (lf 24740957921293) (lf 3539291) (lf 8560172032700990390284) (lf 24740957921293)) (node (lf 16040452263) (lf 918839882200645648) (lf 16040452263) (lf 16040452263)) (node (lf 1044949476249747592) (lf 13690830888) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943787) (lf 1130538755796418572) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840616371656237074) (lf 810737553325326360) (lf 114359276273686) (lf 83418980840616371656237074)) (node (lf 101717107957911) (lf 7084360455804573614104) (lf 101717107957911) (lf 101717107957911)) (node (lf 101553310987325458780586000) (lf 8264961095818015064110) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389566579) (lf 15973179502) (lf 8389566579) (lf 8389566579))) (node (node (lf 828746454143238280) (lf 13087637548) (lf 127557308317776) (lf 828746454143238280)) (node (lf 1564827) (lf 98966515908636) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 1008906379606097974) (lf 1810587) (lf 1810587)) (node (lf 141304157438144) (lf 1130517868967493702) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2617434119) (lf 3408183) (lf 7674674271766769500168) (lf 2617434119)) (node (lf 57728185999397) (lf 963853888912556048) (lf 8781713129760258621496) (lf 57728185999397)) (node (lf 1026932878448541828) (lf 1134993975838146590) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241445) (lf 14362214486) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828892453707914) (lf 3309933) (lf 91268994875406) (lf 918828892453707914)) (node (lf 12148170899) (lf 7516831760) (lf 12148170899) (lf 12148170899)) (node (lf 100344827885064449117683724) (lf 138546787516456) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639757) (lf 1130534357884059662) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 17044108140563) (lf 864780749122306076) (lf 1153022669743390742) (lf 17044108140563)) (node (lf 9076653869361651925142) (lf 112160387203096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852433429) (lf 117659421818926) (lf 7852433429) (lf 7852433429)) (node (lf 2023543) (lf 1044925283906158628) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020038606860) (lf 12215148598) (lf 135256305746036) (lf 10478164998020038606860)) (node (lf 8389107765) (lf 112160655638556) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 105560633147456) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 1130534363923857512) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 6789041405042750504968) (lf 1138821)) (node (lf 999903581552459918) (lf 13690830915) (lf 9076680879959936892964) (lf 999903581552459918)) (node (lf 4228243487) (lf 86867056066590) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 1008916275210747976) (lf 15101321375) (lf 15101321375))) (node (node (lf 40134926016521) (lf 3293509) (lf 9076842994153359736840) (lf 40134926016521)) (node (lf 11068532865973856059428) (lf 94560953106448) (lf 8781695123058330501190) (lf 11068532865973856059428)) (node (lf 44535120453641) (lf 900818886352863272) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 1130504670667014152) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206178758790) (lf 3416479) (lf 9003056021156922195982) (lf 783713206178758790)) (node (lf 99517816152213) (lf 85772107743256) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854109071898083468) (lf 105564659515436) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040935654) (lf 16845553686) (lf 16040935654) (lf 16040935654))) (node (node (lf 100615985488019) (lf 918823944785068062) (lf 127554489745446) (lf 100615985488019)) (node (lf 4362543145) (lf 7084261378811794538524) (lf 4362543145) (lf 4362543145)) (node (lf 9076798001593970114710) (lf 1135006070466002996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 860217) (lf 1130537658029604902) (lf 860217) (lf 860217)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 101164197019656) (lf 1409359877)) (node (lf 99517413499013) (lf 138549404860500) (lf 8560181054193896308774) (lf 99517413499013)) (node (lf 141300197744825) (lf 9297942726354516951070) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925349) (lf 9298167931624653324364) (lf 1925349) (lf 1925349))) (node (node (lf 9597722763) (lf 3457359) (lf 127552744914956) (lf 9597722763)) (node (lf 1433647) (lf 819750793317302288) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 918844280247222312) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807456308923179341512744) (lf 16845471756) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161191059) (lf 13086916624) (lf 17181081620) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 7379472332187444281368) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62128917192783) (lf 11543412780) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852679219) (lf 12349300792) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759301641) (lf 138549404860456) (lf 127556503011396) (lf 31337759301641)) (node (lf 516147) (lf 7527046286976412385308) (lf 516147) (lf 516147)) (node (lf 794649) (lf 105565330604086) (lf 794649) (lf 794649)) (node (lf 139104664527037) (lf 1130538758749208632) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11074183301) (lf 3457325) (lf 9002749773083725561864) (lf 11074183301)) (node (lf 819750800901554310) (lf 16912769148) (lf 9002902921859335503928) (lf 819750800901554310)) (node (lf 1613893) (lf 109961766567966) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 117655261069396) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000833945388945089052676) (lf 3473761) (lf 8707908114877520871436) (lf 81000833945388945089052676)) (node (lf 96218744414351) (lf 109956397858832) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772262603) (lf 7516831784) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930667) (lf 16845488142) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 99516071190675) (lf 107212584943640) (lf 134150485868566) (lf 99516071190675)) (node (lf 135802505339063) (lf 8264961083723387158552) (lf 135802505339063) (lf 135802505339063)) (node (lf 15034097868) (lf 900815588220796974) (lf 15034097868) (lf 15034097868)) (node (lf 8389566549) (lf 16509747227) (lf 8389566549) (lf 8389566549))) (node (node (lf 101165338640520) (lf 11678277678) (lf 135253889826896) (lf 101165338640520)) (node (lf 2056371) (lf 864776895999770652) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 138550679928886) (lf 1826971) (lf 1826971)) (node (lf 3219847) (lf 1071965573368102982) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 9002839845076273135624) (lf 10134560903)) (node (lf 10920940896786378424328) (lf 711654505045000208) (lf 9076897063737167347768) (lf 10920940896786378424328)) (node (lf 98531217821732469624815622) (lf 1008893185466564638) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 138553498501216) (lf 16443547845) (lf 16443547845))) (node (node (lf 17043571204103) (lf 3244399) (lf 127552879132686) (lf 17043571204103)) (node (lf 8929043885775664726162) (lf 138546787287056) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724082829) (lf 7379508371979579588652) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590573) (lf 10403086356) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47832447000599) (lf 89620667285532) (lf 8560226081394077073430) (lf 47832447000599)) (node (lf 1515577) (lf 83570400542744) (lf 1515577) (lf 1515577)) (node (lf 5839151175) (lf 138550143057966) (lf 5839151175) (lf 5839151175)) (node (lf 135805189939383) (lf 1098968479434702884) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 846763051944411276) (lf 105564055650368) (lf 7231871364596804927524) (lf 846763051944411276)) (node (lf 12953559221) (lf 10469621788) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 117660629778496) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 140753058881640) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 9002677715489687502856) (lf 1138823)) (node (lf 352291) (lf 13086916686) (lf 9003056033251550101540) (lf 352291)) (node (lf 12819292335) (lf 7527046288075924013086) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348688) (lf 138551887888456) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 79791760605869320014209030) (lf 3227975) (lf 78074720927756) (lf 79791760605869320014209030)) (node (lf 11611234469) (lf 5234819088) (lf 9003074066341757288518) (lf 11611234469)) (node (lf 5436416069) (lf 864791188308672552) (lf 5436416069) (lf 5436416069)) (node (lf 16040911015) (lf 936833943771676680) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361882121) (lf 3539325) (lf 9076870019049658892302) (lf 44531361882121)) (node (lf 103916265447573) (lf 8264852997332330070040) (lf 103916265447573) (lf 103916265447573)) (node (lf 61028197523471) (lf 7896125292435443646508) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040902830) (lf 1130493676490096662) (lf 16040902830) (lf 16040902830))) (node (node (lf 118208171532423) (lf 89620801781790) (lf 17181229094) (lf 118208171532423)) (node (lf 106115288719541) (lf 9297870667660967264284) (lf 106115288719541) (lf 106115288719541)) (node (lf 5839167513) (lf 12080283700) (lf 5839167513) (lf 5839167513)) (node (lf 2072827) (lf 140754334040102) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 127552476479496) (lf 2483134469)) (node (lf 1026915284114751620) (lf 117658683834454) (lf 9003056034351061729318) (lf 1026915284114751620)) (node (lf 17248559293) (lf 810734799982854174) (lf 17248559293) (lf 17248559293)) (node (lf 1925351) (lf 7516880974) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 3244369) (lf 135249326424076) (lf 13624270987)) (node (lf 11142328842320922066958) (lf 11677319184) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035269) (lf 1135017065582231592) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108541542600) (lf 1130511268005314572) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1220629) (lf 138549404860432) (lf 8707908119275567382548) (lf 1220629)) (node (lf 34638441930791) (lf 774702706307989528) (lf 34638441930791) (lf 34638441930791)) (node (lf 44535388905489) (lf 1008900882047959084) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577896691) (lf 13288824902) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677893641) (lf 819749701120606252) (lf 17181474884) (lf 1677893641)) (node (lf 94905178124558540946620442) (lf 9297933718055750565916) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761931) (lf 9298077847537477845046) (lf 761931) (lf 761931)) (node (lf 9445872513899808129212) (lf 1044942876092203076) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1105927) (lf 3408175) (lf 7305658325498614562824) (lf 1105927)) (node (lf 8486322024707295297670) (lf 83565568262160) (lf 8781587028970692018232) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 86867056377886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1135030259721961556) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552835723) (lf 3162467) (lf 1153051256375050252) (lf 112711552835723)) (node (lf 12886327468) (lf 112155823800336) (lf 12886327468) (lf 12886327468)) (node (lf 44535388921925) (lf 138546787287080) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930637) (lf 882790748645785614) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516071190661) (lf 734173611149213724) (lf 6789140491931134230550) (lf 99516071190661)) (node (lf 100617327796375) (lf 8265006119719660945432) (lf 100617327796375) (lf 100617327796375)) (node (lf 7718215763) (lf 112161863598126) (lf 7718215763) (lf 7718215763)) (node (lf 139104664576181) (lf 2097307) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 221203) (lf 98966985932852) (lf 134155988795496) (lf 221203)) (node (lf 9224227824150015983770) (lf 900805694897848348) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 7896125303430559924288) (lf 2056395) (lf 2056395)) (node (lf 3326211) (lf 1130538759688732742) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 8560172030501967134728) (lf 11208351879)) (node (lf 7181033515) (lf 85767544340496) (lf 9002902928456405270596) (lf 7181033515)) (node (lf 1035945575462789314) (lf 138549069316126) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892455) (lf 698136016694919176) (lf 1892455) (lf 1892455))) (node (node (lf 43432789794827) (lf 3408241) (lf 17181032462) (lf 43432789794827)) (node (lf 64324987412501) (lf 1135030259721961488) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510062301381) (lf 8264952087519248678956) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413930598572) (lf 1130494775867523092) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 84023517438318590189256710) (lf 107212853379100) (lf 101166076067876) (lf 84023517438318590189256710)) (node (lf 35737953558569) (lf 83570400591896) (lf 35737953558569) (lf 35737953558569)) (node (lf 7986667543) (lf 100067638165556) (lf 7986667543) (lf 7986667543)) (node (lf 1112522164304265398) (lf 140754334023716) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8117414155484147122316) (lf 12885450816) (lf 9002758795676143108132) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 10469670940) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 12885819456) (lf 15101304989) (lf 15101304989)) (node (lf 3244303) (lf 140754334613612) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204363) (lf 3490077) (lf 7231799291609604079624) (lf 1204363)) (node (lf 1400995) (lf 7516831811) (lf 7305739406784581795878) (lf 1400995)) (node (lf 1581121) (lf 8264916051025648255006) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 1008918473160163404) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 83572078723204) (lf 3244363) (lf 8559955859918876213260) (lf 83572078723204)) (node (lf 11611185293) (lf 327696) (lf 1153049061915164752) (lf 11611185293)) (node (lf 4899512329) (lf 1008906378532012072) (lf 4899512329) (lf 4899512329)) (node (lf 9076870068535266164902) (lf 1130534357481406472) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1225023080250851340) (lf 107214061027344) (lf 82473304375316) (lf 1225023080250851340)) (node (lf 134702591025301) (lf 819738698689347608) (lf 134702591025301) (lf 134702591025301)) (node (lf 100949364644900102929465358) (lf 963864884029276204) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856913489) (lf 1130531059885998102) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7895918115861830975622) (lf 10603749406) (lf 127555697705016) (lf 7895918115861830975622)) (node (lf 105565532897460) (lf 819740897712603164) (lf 105565532897460) (lf 105565532897460)) (node (lf 5839069209) (lf 1008905280094470196) (lf 5839069209) (lf 5839069209)) (node (lf 14020088513050675347548) (lf 936849887965347896) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 135249057988616) (lf 4630814725)) (node (lf 30239724216359) (lf 15033172003) (lf 7305793459875714990136) (lf 30239724216359)) (node (lf 565315) (lf 819741998834958366) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 117655261069390) (lf 1990891) (lf 1990891))) (node (node (lf 15944059559947) (lf 3359067) (lf 8707691942095406694412) (lf 15944059559947)) (node (lf 11745452175) (lf 1135006070465789968) (lf 11745452175) (lf 11745452175)) (node (lf 1044949476249747652) (lf 963882476215304232) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976939) (lf 1130531059214909452) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190542357) (lf 548880) (lf 91269531746326) (lf 46731190542357)) (node (lf 34638307581975) (lf 8264925054926368129048) (lf 34638307581975) (lf 34638307581975)) (node (lf 53331750363153) (lf 138550008840236) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880243) (lf 15570526312) (lf 16577880243) (lf 16577880243))) (node (node (lf 84122774184073) (lf 94568939421740) (lf 130855172161606) (lf 84122774184073)) (node (lf 1548443) (lf 810733700068573212) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 1008906378532257846) (lf 1827037) (lf 1827037)) (node (lf 17249042624) (lf 1098986071620747332) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 4764803079) (lf 3375413) (lf 9002758780282980319240) (lf 4764803079)) (node (lf 31338833174537) (lf 900803493189845008) (lf 8781695115361749106744) (lf 31338833174537)) (node (lf 1026932878649893058) (lf 1134993975838097438) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6778560549) (lf 16912449620) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552966797) (lf 3309929) (lf 7674521152677973508110) (lf 112711552966797)) (node (lf 3691421747) (lf 13690830864) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162573) (lf 14362001448) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 1044920335231418382) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 810731505810817156) (lf 878296495806578716) (lf 7305739397988488773654) (lf 810731505810817156)) (node (lf 135802505322663) (lf 109961363914776) (lf 135802505322663) (lf 135802505322663)) (node (lf 1089988771729391762) (lf 95665028448302) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 138554908754100) (lf 828752501791981604) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1269899) (lf 100066497511478) (lf 17181802604) (lf 1269899)) (node (lf 4362575901) (lf 7896125283639350624284) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 963875879145553984) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 1130537660848177232) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13356032135) (lf 3473729) (lf 7674737322161552801800) (lf 13356032135)) (node (lf 15772000427) (lf 819741997224149008) (lf 1153035866970128452) (lf 15772000427)) (node (lf 1035945575395639430) (lf 1008900880973791272) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986864231) (lf 698140414741495816) (lf 7986864231) (lf 7986864231))) (node (node (lf 81605370723237347941498886) (lf 3539315) (lf 8781478919489890746382) (lf 81605370723237347941498886)) (node (lf 64325255864341) (lf 16912449552) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306960629957) (lf 7527091331768779194412) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413527748780) (lf 1130517865612050452) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 100615582834835) (lf 1135014318951071772) (lf 127554355527716) (lf 100615582834835)) (node (lf 3825655849) (lf 1008889886931681304) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164759) (lf 109963242962996) (lf 135804116164759) (lf 135804116164759)) (node (lf 974965) (lf 1130511269750145062) (lf 974965) (lf 974965))) (node (node (lf 10551960982613777399830) (lf 112155421147203) (lf 7305739405685070168100) (lf 10551960982613777399830)) (node (lf 16980091053) (lf 9298167905236374257692) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 963880277192065096) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 1108016358472204398) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 76974940848136) (lf 155653)) (node (lf 855771350710796430) (lf 112157702848579) (lf 1153022670682914852) (lf 855771350710796430)) (node (lf 4362592287) (lf 783713199668396062) (lf 4362592287) (lf 4362592287)) (node (lf 6376054815) (lf 13422461000) (lf 6376054815) (lf 6376054815))) (node (node (lf 40133315338247) (lf 3195205) (lf 8707800026287440527368) (lf 40133315338247)) (node (lf 59926403964965) (lf 86868935032848) (lf 9002947965552190685254) (lf 59926403964965)) (node (lf 40136939708425) (lf 95663149137960) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 747682759421771784) (lf 6912794663) (lf 6912794663))) (node (node (lf 95667109314694) (lf 3219847) (lf 8781587005880947834894) (lf 95667109314694)) (node (lf 101716973740197) (lf 7526974227183351070744) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707800064226900869260) (lf 864785692092792876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856700463) (lf 1130537656821645332) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 100615582834823) (lf 878297595452440606) (lf 101166210285606) (lf 100615582834823)) (node (lf 31339638497305) (lf 138548666662936) (lf 31339638497305) (lf 31339638497305)) (node (lf 1108007568553951382) (lf 98961684283444) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 958569) (lf 1130533259983028262) (lf 958569) (lf 958569)))) (node (node (node (lf 7158066364012550996100) (lf 3473695) (lf 1153003977105915912) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 117653516222499) (lf 9002839861568947552294) (lf 88255274378863047984037892)) (node (lf 175926223028280) (lf 7895990176750040891422) (lf 175926223028280) (lf 175926223028280)) (node (lf 876647) (lf 963882477960216652) (lf 876647) (lf 876647))) (node (node (lf 109961364447364) (lf 3539277) (lf 107761535320076) (lf 109961364447364)) (node (lf 130303739076749) (lf 94565516541968) (lf 1153055660864077932) (lf 130303739076749)) (node (lf 7047028745) (lf 1008911876090232872) (lf 7047028745) (lf 7047028745)) (node (lf 7584161833) (lf 140747891343368) (lf 7584161833) (lf 7584161833))) (node (node (lf 82814444134824463330082835) (lf 13086867472) (lf 129752305074196) (lf 82814444134824463330082835)) (node (lf 9002857885867424759972) (lf 1008889885857480728) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 44535523155985) (lf 1008900880974118956) (lf 44535523155985) (lf 44535523155985)) (node (lf 1657386792527921232) (lf 16845668388) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1253401) (lf 112163272884264) (lf 17181376568) (lf 1253401)) (node (lf 516157) (lf 1008892084880736284) (lf 516157) (lf 516157)) (node (lf 5704851481) (lf 138550545711156) (lf 5704851481) (lf 5704851481)) (node (lf 141304224719085) (lf 1071957876786708536) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10000375941) (lf 3309867) (lf 7305649318299359805448) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 1335408) (lf 8560181064089500958776) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 8265006123018195828766) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 138546787516494) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143965709) (lf 3318163) (lf 8560181039900245147660) (lf 42333143965709)) (node (lf 12819226767) (lf 105558351282192) (lf 12819226767) (lf 12819226767)) (node (lf 1044949476249731208) (lf 5637783592) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15772246187) (lf 698139315632504846) (lf 15772246187) (lf 15772246187))) (node (node (lf 83418980840614172431630340) (lf 819744752580083736) (lf 127553416003606) (lf 83418980840614172431630340)) (node (lf 135802102669491) (lf 8264952076524132401176) (lf 135802102669491) (lf 135802102669491)) (node (lf 101553901283135817486237712) (lf 100067235512366) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7852679253) (lf 16846274670) (lf 7852679253) (lf 7852679253))) (node (node (lf 84122707067016) (lf 819750800632234030) (lf 129756331606096) (lf 84122707067016)) (node (lf 2056383) (lf 819740899725983772) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 9298167919530025418806) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 1044943975603830854) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764917767) (lf 3424567) (lf 8560117987306438590472) (lf 4764917767)) (node (lf 57727112224777) (lf 1008889885857349648) (lf 9003074058645175894072) (lf 57727112224777)) (node (lf 1630279) (lf 10603888670) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 138552827412566) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828892453707908) (lf 3342701) (lf 101164599672846) (lf 918828892453707908)) (node (lf 16308936883) (lf 138546787237904) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114947084) (lf 917544) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 1098963530759962638) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 17044108140551) (lf 918823944650850332) (lf 7305793441184017317910) (lf 17044108140551)) (node (lf 9076626847213796245654) (lf 83568521494552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 1008901981559586862) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896951) (lf 1130531060825522212) (lf 7986896951) (lf 7986896951))) (node (node (lf 85837127663780156267462668) (lf 12214362166) (lf 17181868148) (lf 85837127663780156267462668)) (node (lf 4094009373) (lf 85767544750108) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 1135012667535818816) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 1130537662458789992) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 5534689829625983565832) (lf 1204357)) (node (lf 8191210140077751713934) (lf 13691805772) (lf 8560181053094384680996) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 1008893184392364062) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 9298167929425630068808) (lf 14967038111) (lf 14967038111))) (node (node (lf 79791760533807327459983364) (lf 3342661) (lf 1153049057083326472) (lf 79791760533807327459983364)) (node (lf 11068532857727317475340) (lf 95660598951952) (lf 9003056051943247773766) (lf 11068532857727317475340)) (node (lf 7047028807) (lf 98961684070440) (lf 7047028807) (lf 7047028807)) (node (lf 15638257831) (lf 882790748243132424) (lf 15638257831) (lf 15638257831))) (node (node (lf 9346855575561) (lf 3441021) (lf 9076842997451894620174) (lf 9346855575561)) (node (lf 134702322573477) (lf 6641539518842936737816) (lf 134702322573477) (lf 134702322573477)) (node (lf 61028331806791) (lf 109962706092076) (lf 61028331806791) (lf 61028331806791)) (node (lf 131407344877742) (lf 738672804676984854) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118208171532435) (lf 89620801503262) (lf 130853024677926) (lf 118208171532435)) (node (lf 4362543129) (lf 7526983236581629083676) (lf 4362543129) (lf 4362543129)) (node (lf 6510272597) (lf 1008905279020630068) (lf 6510272597) (lf 6510272597)) (node (lf 1693418338862825528) (lf 1107976778201088038) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 107761266884616) (lf 2483101701)) (node (lf 125906229502117) (lf 1335380) (lf 8560226090190170095654) (lf 125906229502117)) (node (lf 17248559295) (lf 95668115193886) (lf 17248559295) (lf 17248559295)) (node (lf 1990885) (lf 123158993305676) (lf 1990885) (lf 1990885))) (node (node (lf 11476770955) (lf 3490127) (lf 129751768203276) (lf 11476770955)) (node (lf 34637770711055) (lf 900815587817930768) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035271) (lf 109956800512040) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108541542600) (lf 1130494775330652172) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12013723795) (lf 123158389325840) (lf 7305739396888977145876) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 7527046284777389129752) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750412305) (lf 8265105209906579554348) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986896947) (lf 16845832248) (lf 7986896947) (lf 7986896947))) (node (node (lf 1677910025) (lf 1335336) (lf 129755526299716) (lf 1677910025)) (node (lf 516139) (lf 7895981168451274506268) (lf 516139) (lf 516139)) (node (lf 598041) (lf 109963377180726) (lf 598041) (lf 598041)) (node (lf 9445872513900345131228) (lf 140749837656120) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221666949) (lf 3506477) (lf 1153011673687425032) (lf 13221666949)) (node (lf 1035927981531652258) (lf 16912449603) (lf 9076689898154307928120) (lf 1035927981531652258)) (node (lf 55531042086981) (lf 918821191039942686) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258181) (lf 1135024762163740756) (lf 7047258181) (lf 7047258181))) (node (node (lf 81000834017446539126980612) (lf 3490145) (lf 8781695091172493295628) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 109956800512016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980235) (lf 639016) (lf 13758980235) (lf 13758980235)) (node (lf 62129722712141) (lf 738675560569667598) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 99516339626131) (lf 1008913529116033048) (lf 135249997512726) (lf 99516339626131)) (node (lf 101717107859607) (lf 100065759117336) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034097864) (lf 109962840309806) (lf 15034097864) (lf 15034097864)) (node (lf 8389566517) (lf 16510050422) (lf 8389566517) (lf 8389566517))) (node (node (lf 101165338624136) (lf 11677491246) (lf 17181573200) (lf 101165338624136)) (node (lf 1400987) (lf 7896071240443822080028) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 109964048269376) (lf 1728715) (lf 1728715)) (node (lf 3227907) (lf 1130534361642156102) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 1153022668803866632) (lf 11208302727)) (node (lf 1400875) (lf 85764591550480) (lf 7674737355146901635140) (lf 1400875)) (node (lf 98531217821735768159698950) (lf 9298167906335885885470) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547813) (lf 16912449648) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603766799) (lf 3285391) (lf 129751902421006) (lf 25840603766799)) (node (lf 1482805) (lf 688144) (lf 1482805) (lf 1482805)) (node (lf 130305886871749) (lf 7527082324569524437036) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 16845537300) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47830836371475) (lf 85767142006812) (lf 8707908120375079010326) (lf 47830836371475)) (node (lf 35737953558581) (lf 10201186328) (lf 35737953558581) (lf 35737953558581)) (node (lf 6376054855) (lf 7084369478396991160372) (lf 6376054855) (lf 6376054855)) (node (lf 135805928259798) (lf 1107975678689460260) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 990878240020267148) (lf 105564055699520) (lf 7305658340891777351716) (lf 990878240020267148)) (node (lf 12953559213) (lf 1008892084881096732) (lf 12953559213) (lf 12953559213)) (node (lf 8389369885) (lf 1008911877164236864) (lf 8389369885) (lf 8389369885)) (node (lf 3195149) (lf 140754334580840) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 1153002877594271752) (lf 1204359)) (node (lf 417827) (lf 117658683621454) (lf 9076843009546522525732) (lf 417827)) (node (lf 12819292319) (lf 774706002561171486) (lf 12819292319) (lf 12819292319)) (node (lf 141302345490641) (lf 1008918473160114252) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 79791760605869320014209028) (lf 3260743) (lf 8559928838321111941132) (lf 79791760605869320014209028)) (node (lf 11611234445) (lf 5637472272) (lf 8707908152260916215888) (lf 11611234445)) (node (lf 57729796874309) (lf 900819985864507432) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 1044920334828765192) (lf 16577781959) (lf 16577781959))) (node (node (lf 1224988445433233416) (lf 3383707) (lf 1153052356020912142) (lf 1224988445433233416)) (node (lf 134702859493557) (lf 9297870665461944008728) (lf 134702859493557) (lf 134702859493557)) (node (lf 100949364644900102929465414) (lf 8265060173910305767468) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131407344877742) (lf 747682760361295894) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782210711) (lf 107212987826206) (lf 107764488110136) (lf 118209782210711)) (node (lf 101717107974297) (lf 86871887822876) (lf 101717107974297) (lf 101717107974297)) (node (lf 794711) (lf 8265105214304626065460) (lf 794711) (lf 794711)) (node (lf 2056435) (lf 882806692436803640) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 129751499767816) (lf 4630618117)) (node (lf 1026919682161262724) (lf 14362001443) (lf 9076843010646034153510) (lf 1026919682161262724)) (node (lf 17248559289) (lf 8264952079822667284510) (lf 17248559289) (lf 17248559289)) (node (lf 1990887) (lf 138546787287118) (lf 1990887) (lf 1990887))) (node (node (lf 13624500363) (lf 3375445) (lf 17181016076) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 918833285130780688) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912455598217) (lf 13422362664) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638249672) (lf 1130512367516958732) (lf 15638249672) (lf 15638249672))) (node (node (lf 29139004465171) (lf 138551552344080) (lf 9003056024455457079316) (lf 29139004465171)) (node (lf 31339772698647) (lf 94568200896536) (lf 31339772698647) (lf 31339772698647)) (node (lf 62128917192781) (lf 9298167914032467279916) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443662547) (lf 16845946950) (lf 16443662547) (lf 16443662547))) (node (node (lf 3825410069) (lf 864785697394393132) (lf 114362497499206) (lf 3825410069)) (node (lf 1564861) (lf 94568469331996) (lf 1564861) (lf 1564861)) (node (lf 761883) (lf 112162400469046) (lf 761883) (lf 761883)) (node (lf 9335178535360133824700) (lf 1130531062973005892) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1006706695) (lf 3506479) (lf 7674593206973476683784) (lf 1006706695)) (node (lf 31338833174565) (lf 774702701744422928) (lf 9002947957855609290808) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 963857187447881758) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 15033172052) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293049477) (lf 3195235) (lf 82472901722126) (lf 95118293049477)) (node (lf 1573038) (lf 1008918473160097808) (lf 1573038) (lf 1573038)) (node (lf 51132727140421) (lf 688168) (lf 51132727140421) (lf 51132727140421)) (node (lf 68727060930605) (lf 1130511268139532302) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339626117) (lf 878288799225069596) (lf 8560027923010472411158) (lf 99516339626117)) (node (lf 135801968418983) (lf 105563317338136) (lf 135801968418983) (lf 135801968418983)) (node (lf 5704933395) (lf 95663149400110) (lf 5704933395) (lf 5704933395)) (node (lf 139104664461493) (lf 2097403) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1286299) (lf 1008913530995081268) (lf 135255500439656) (lf 1286299)) (node (lf 1548349) (lf 109961632350236) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 8265060184905422045248) (lf 1663131) (lf 1663131)) (node (lf 3350935) (lf 1044949473161969744) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 8707745983091911983112) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 10469212176) (lf 9076689904751377694788) (lf 90068884478223274941366282)) (node (lf 963880284776317062) (lf 900814488306286632) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449944167) (lf 1130481580922486792) (lf 7449944167) (lf 7449944167))) (node (node (lf 43433863536651) (lf 3457393) (lf 1153012773601722382) (lf 43433863536651)) (node (lf 33538930286629) (lf 15033171984) (lf 33538930286629) (lf 33538930286629)) (node (lf 130306155323589) (lf 810742498443296812) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 828747553519894548) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84023517546404981246148614) (lf 89620667564060) (lf 107763145932836) (lf 84023517546404981246148614)) (node (lf 35737953558553) (lf 10201235480) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426780905495) (lf 8265006135112823734324) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805122822326) (lf 828753601303609382) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1302559) (lf 13087801408) (lf 9076545771971115532324) (lf 1302559)) (node (lf 12685058205) (lf 963856089681149980) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 138551351017536) (lf 16980353229) (lf 16980353229)) (node (lf 3375377) (lf 1099009161364930670) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335435) (lf 3522845) (lf 7305586267904576503816) (lf 1335435)) (node (lf 1466531) (lf 13087146062) (lf 7674674288259443916838) (lf 1466531)) (node (lf 1441187619047702584) (lf 9297933719155262193694) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140752589668572) (lf 112157702914124) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 900803497552822404) (lf 3375437) (lf 82472767504396) (lf 900803497552822404)) (node (lf 15906218149) (lf 810742494416699408) (lf 8781713156148537688168) (lf 15906218149)) (node (lf 57729259970569) (lf 100063074762792) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1098963530357309448) (lf 1908841) (lf 1908841))) (node (node (lf 1225023080250851336) (lf 112161125400592) (lf 6789077440436839301140) (lf 1225023080250851336)) (node (lf 134702859460773) (lf 864774695634141208) (lf 134702859460773) (lf 134702859460773)) (node (lf 100949364644900102929432590) (lf 1008900880974069804) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695761) (lf 1071941933532561430) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7896026205551489900690) (lf 13087522846) (lf 129754720993336) (lf 7896026205551489900690)) (node (lf 864792845495992472) (lf 864776894657396764) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 712729) (lf 9298167918430513791028) (lf 712729) (lf 712729)) (node (lf 14020088513050675347516) (lf 1130517868027969592) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 17180983304) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 15033720928) (lf 7674728341350577111096) (lf 88858040197222780681601030)) (node (lf 581699) (lf 8264961087021922041886) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 14362001486) (lf 1925315) (lf 1925315))) (node (node (lf 42332338626571) (lf 3391835) (lf 9002839847275296391180) (lf 42332338626571)) (node (lf 16040452267) (lf 12080021520) (lf 16040452267) (lf 16040452267)) (node (lf 936859236700815496) (lf 1008918473160097832) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960235) (lf 1130533258238197772) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801155093) (lf 1597456) (lf 101165136543766) (lf 46732801155093)) (node (lf 65424633159703) (lf 9297942723055982067736) (lf 65424633159703) (lf 65424633159703)) (node (lf 62127843385361) (lf 98967723868206) (lf 62127843385361) (lf 62127843385361)) (node (lf 16309182643) (lf 16846225512) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715094462613) (lf 1135001675037114412) (lf 134153707094086) (lf 101715094462613)) (node (lf 2056381) (lf 810733700471226396) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 12214501430) (lf 1810643) (lf 1810643)) (node (lf 141304157438144) (lf 1130537660042870852) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1543626759) (lf 3391797) (lf 1153012773199069192) (lf 1543626759)) (node (lf 57728185999399) (lf 918817891967762448) (lf 9003056044246666379320) (lf 57728185999399)) (node (lf 918844288368394372) (lf 10603839518) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906709733) (lf 1008923971792142422) (lf 15906709733) (lf 15906709733))) (node (node (lf 774704907278172292) (lf 3342697) (lf 8559964868217642598414) (lf 774704907278172292)) (node (lf 7717953587) (lf 5637783568) (lf 7717953587) (lf 7717953587)) (node (lf 59928551661581) (lf 123152819290152) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623630630988) (lf 1130531059349127182) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 810733704834072708) (lf 783715955829489692) (lf 7674674279463350894614) (lf 810733704834072708)) (node (lf 135801968320663) (lf 918817892505059352) (lf 135801968320663) (lf 135801968320663)) (node (lf 46734814781461) (lf 1135002771931119662) (lf 46734814781461) (lf 46734814781461)) (node (lf 134706416615604) (lf 882795697320525860) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1286173) (lf 100066497560630) (lf 134156391448686) (lf 1286173)) (node (lf 8389140541) (lf 8265060165114212745244) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 12885540928) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 1130538760359821392) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7305658333200028598407) (lf 3506497) (lf 8560181037701221892104) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 864777994168942608) (lf 8707908145663846449220) (lf 11745452171)) (node (lf 1646665) (lf 94565516541992) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 10402988040) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911371) (lf 3252619) (lf 9002839848374808018958) (lf 96217938911371)) (node (lf 64324987297813) (lf 702645107438092312) (lf 64324987297813) (lf 64324987297813)) (node (lf 121509793800333) (lf 819749695819005996) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1044920335634071572) (lf 1957999) (lf 1957999))) (node (node (lf 118207768879251) (lf 10940022812) (lf 129753378816036) (lf 118207768879251)) (node (lf 3825655833) (lf 9298167903037351002136) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068487) (lf 918833285667848244) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913337) (lf 891803996086911014) (lf 7986913337) (lf 7986913337))) (node (node (lf 10551960982613777399822) (lf 112163272900684) (lf 8560118002699601379364) (lf 10551960982613777399822)) (node (lf 16980091037) (lf 123155772080156) (lf 16980091037) (lf 16980091037)) (node (lf 6510338135) (lf 1135017065582280776) (lf 6510338135) (lf 6510338135)) (node (lf 3490065) (lf 1130538762373087342) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 5534662808028219293704) (lf 77978150488493595035746308)) (node (lf 999886538786652302) (lf 112163273179212) (lf 7305793448880598712356) (lf 999886538786652302)) (node (lf 4228309039) (lf 918821190502776862) (lf 4228309039) (lf 4228309039)) (node (lf 6375989279) (lf 963880278936961096) (lf 6375989279) (lf 6375989279))) (node (node (lf 22541666230281) (lf 3227973) (lf 1153035862943596552) (lf 22541666230281)) (node (lf 59927477723173) (lf 1134993975837704208) (lf 1153035867104346182) (lf 59927477723173)) (node (lf 5436416071) (lf 11677319208) (lf 5436416071) (lf 5436416071)) (node (lf 16040927463) (lf 1130494775062216712) (lf 16040927463) (lf 16040927463))) (node (node (lf 95668115988618) (lf 3375485) (lf 1153035863346249742) (lf 95668115988618)) (node (lf 101716973740181) (lf 702645109988229144) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854109071898132620) (lf 7896071249239915102252) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110620845065368920025317422) (lf 1107970730417373204) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118207768879239) (lf 810737553727979550) (lf 108862791794726) (lf 118207768879239)) (node (lf 3825639465) (lf 6346391615862070296604) (lf 3825639465) (lf 3825639465)) (node (lf 1108003719927611542) (lf 963869282075787316) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852597305) (lf 1071947981182058534) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1089541) (lf 3490079) (lf 90169080578056) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 123158389325908) (lf 1153022670817132582) (lf 88255274414891845003001860)) (node (lf 175926223011896) (lf 8264925058224903012382) (lf 175926223011896) (lf 175926223011896)) (node (lf 106994141370981130044981282) (lf 117661435084876) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 3359055) (lf 108861046964236) (lf 1138699)) (node (lf 130304812884109) (lf 1135001672419213328) (lf 1153056760509939822) (lf 130304812884109)) (node (lf 114912455614661) (lf 105560632983592) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129453998121) (lf 1130484879725854732) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10134659219) (lf 10939432976) (lf 134150351650836) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 10200875032) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62127843434569) (lf 94565516869676) (lf 62127843434569) (lf 62127843434569)) (node (lf 1990771) (lf 11141341222) (lf 1990771) (lf 1990771))) (node (node (lf 13745439023113) (lf 123158389325864) (lf 108864805060676) (lf 13745439023113)) (node (lf 499755) (lf 85769423487004) (lf 499755) (lf 499755)) (node (lf 696345) (lf 864791189650931766) (lf 696345) (lf 696345)) (node (lf 141304224719037) (lf 1130534360702631992) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11074117765) (lf 3326251) (lf 8560027915313891016712) (lf 11074117765)) (node (lf 100617059360903) (lf 917571) (lf 8707755016679445807160) (lf 100617059360903)) (node (lf 1663171) (lf 105563719991326) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 917582) (lf 1876069) (lf 1876069))) (node (node (lf 42334217707533) (lf 3375457) (lf 8560226075896518934540) (lf 42334217707533)) (node (lf 16040583343) (lf 105558753935376) (lf 16040583343) (lf 16040583343)) (node (lf 5302231115) (lf 117653516173352) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 698140415144149006) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83418980840616371656237060) (lf 918823944382414872) (lf 129752439291926) (lf 83418980840616371656237060)) (node (lf 105015777091751) (lf 98966247473176) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556937) (lf 8265006131814288850990) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329415221) (lf 16375832692) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 101165338640532) (lf 918829992434565166) (lf 130855843250256) (lf 101165338640532)) (node (lf 1466539) (lf 8264961085922410414108) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 123157516910646) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 1130531063107223622) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3178809) (lf 8707691939896383438856) (lf 4765048839)) (node (lf 57728185999369) (lf 83570400100368) (lf 1153051259327840312) (lf 57728185999369)) (node (lf 98530627489893313900199942) (lf 963857189192777758) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676933) (lf 1135030259722092640) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 3162479) (lf 108861181181966) (lf 1171471)) (node (lf 12282388627) (lf 638992) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939109294114897932) (lf 16912449576) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307900154029) (lf 1130537656418992142) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 30238650343447) (lf 918820090991370268) (lf 9076680872263355498518) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 963853888912998424) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726246480931749908) (lf 123156980039726) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986667575) (lf 1130533259848810532) (lf 7986667575) (lf 7986667575))) (node (node (lf 103914386137229) (lf 13087719478) (lf 17181884534) (lf 103914386137229)) (node (lf 8389107757) (lf 963856087936253980) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 12885590080) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 1108013062084804712) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 81372987424776) (lf 1335429)) (node (lf 303139) (lf 10939433038) (lf 8707908128071660404772) (lf 303139)) (node (lf 12953575599) (lf 86868935114782) (lf 12953575599) (lf 12953575599)) (node (lf 123160269340830) (lf 123158724870216) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 79791760605864921497911300) (lf 3162439) (lf 9003074032256896827400) (lf 79791760605864921497911300)) (node (lf 11068532865973856059404) (lf 109955994943504) (lf 9076843028238220197958) (lf 11068532865973856059404)) (node (lf 4899528713) (lf 1135006070465789992) (lf 4899528713) (lf 4899528713)) (node (lf 16577847527) (lf 1130511267736879112) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898509) (lf 3473789) (lf 9003074035555431710734) (lf 44531361898509)) (node (lf 134702322573461) (lf 711652309645639704) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535523106831) (lf 918828887218683948) (lf 44535523106831) (lf 44535523106831)) (node (lf 131407344877742) (lf 738675561106538518) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782145171) (lf 107212987547678) (lf 134151559610406) (lf 118209782145171)) (node (lf 3825541145) (lf 711654508668895260) (lf 3825541145) (lf 3825541145)) (node (lf 5839167561) (lf 98963563380788) (lf 5839167561) (lf 5839167561)) (node (lf 1024123) (lf 1130538757541249062) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630585349) (lf 3227941) (lf 108860778528776) (lf 4630585349)) (node (lf 810742502000967812) (lf 688195) (lf 8707908129171172032550) (lf 810742502000967812)) (node (lf 12953559225) (lf 6715425577628246376478) (lf 12953559225) (lf 12953559225)) (node (lf 1876163) (lf 13691125836) (lf 1876163) (lf 1876163))) (node (node (lf 13624254603) (lf 3539279) (lf 130851279847436) (lf 13624254603)) (node (lf 61027123585063) (lf 1008901980485435408) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912455614601) (lf 1008916274136809512) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638249700) (lf 828747552983023628) (lf 15638249700) (lf 15638249700))) (node (node (lf 14161207443) (lf 7516741648) (lf 9002839851673342902292) (lf 14161207443)) (node (lf 1499191) (lf 774702704428941336) (lf 1499191) (lf 1499191)) (node (lf 62127843434513) (lf 963864885774172204) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 13154607172) (lf 7718199347) (lf 7718199347))) (node (node (lf 3825410071) (lf 1597480) (lf 134153572876356) (lf 3825410071)) (node (lf 1007679) (lf 8264916049926136627228) (lf 1007679) (lf 1007679)) (node (lf 12691792315561036808216) (lf 918834384776822838) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 9445872513900345131196) (lf 140754334187576) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221798021) (lf 3522861) (lf 6789149491433807593480) (lf 13221798021)) (node (lf 1035923583015338118) (lf 16913031292) (lf 8560226100085774745656) (lf 1035923583015338118)) (node (lf 97926681115943860034904130) (lf 7896125284738862252062) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258149) (lf 14362001492) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049483) (lf 3514795) (lf 9003056020057410568204) (lf 95118293049483)) (node (lf 12953444525) (lf 109958679560208) (lf 12953444525) (lf 12953444525)) (node (lf 1053954476615417994) (lf 117653516222504) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 59930564993069) (lf 1130494775464869902) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 86321931657349) (lf 10200834072) (lf 17181098006) (lf 86321931657349)) (node (lf 135802102669479) (lf 864774696573861912) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159329734856) (lf 918829986730311726) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852433461) (lf 16509788278) (lf 7852433461) (lf 7852433461))) (node (node (lf 237595) (lf 13087653934) (lf 129757942218856) (lf 237595)) (node (lf 2056363) (lf 8265006121918684200988) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 918839882334961728) (lf 2056403) (lf 2056403)) (node (lf 3260675) (lf 1130537660177088582) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355786375) (lf 3506491) (lf 7305793433487435923464) (lf 13355786375)) (node (lf 3154485291) (lf 810733698323546128) (lf 8560181070686570725444) (lf 3154485291)) (node (lf 127008023060679) (lf 123155906297886) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369543845) (lf 698134917183275016) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789811215) (lf 3342703) (lf 130851414065166) (lf 43432789811215)) (node (lf 31339638579237) (lf 14362001424) (lf 31339638579237) (lf 31339638579237)) (node (lf 112713566560397) (lf 810742496161595436) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 738675560972320788) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47830836371463) (lf 107212853329948) (lf 9076843001849941131286) (lf 47830836371463)) (node (lf 31339772813337) (lf 963853888913047576) (lf 31339772813337) (lf 31339772813337)) (node (lf 7986667591) (lf 819754093865517108) (lf 7986667591) (lf 7986667591)) (node (lf 135805928259766) (lf 1130538757407031332) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 990895282651873428) (lf 105560633008192) (lf 8560036937906308562980) (lf 990895282651873428)) (node (lf 12953559197) (lf 85769423847452) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 9298167925027583557696) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 1130534364192292972) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3440925) (lf 82472499068936) (lf 1335431)) (node (lf 1351843) (lf 117660831105102) (lf 1153049058962374692) (lf 1351843)) (node (lf 12819226783) (lf 774706002963824670) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474257) (lf 13690847308) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 110511187370119) (lf 3293511) (lf 81373255860236) (lf 110511187370119)) (node (lf 15906218155) (lf 123151745089552) (lf 9003056057440805912656) (lf 15906218155)) (node (lf 44535120437257) (lf 918834384642424872) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 1130531058946473992) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389073414974177288) (lf 13086916643) (lf 9076897040647423164430) (lf 10035389073414974177288)) (node (lf 101716973625493) (lf 86871619387416) (lf 101716973625493) (lf 101716973625493)) (node (lf 100948774286038799349235726) (lf 112161729380396) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856946281) (lf 891797948437413910) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782145159) (lf 1135014319085289502) (lf 108863999754296) (lf 118209782145159)) (node (lf 106115288719513) (lf 774704900767809564) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510272537) (lf 963869283820683316) (lf 6510272537) (lf 6510272537)) (node (lf 2056427) (lf 1130511270958104632) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483200005) (lf 3211559) (lf 130851011411976) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 14362632278) (lf 1153049059096592422) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 9297969747952281223198) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 688206) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 3211609) (lf 8560027917512914272268) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 98961684070416) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128106595131529) (lf 112155421147176) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638233288) (lf 1130517865075179532) (lf 15638233288) (lf 15638233288))) (node (node (lf 46731190509587) (lf 286736) (lf 1153051256911921172) (lf 46731190509587)) (node (lf 65424767508519) (lf 783709903683698712) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750395921) (lf 123156845821996) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662515) (lf 13959913552) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825410057) (lf 918828892922937388) (lf 127556637229126) (lf 3825410057)) (node (lf 1548467) (lf 95667980976156) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 963870381587415094) (lf 778315) (lf 778315)) (node (lf 141304224555201) (lf 1130533261996294212) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1543577607) (lf 3522863) (lf 8560036922513145774088) (lf 1543577607)) (node (lf 22542605918217) (lf 783709901133381648) (lf 9076734934150581715000) (lf 22542605918217)) (node (lf 125907840344261) (lf 1008893184392675358) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 138546787516500) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093893) (lf 3178857) (lf 6789077437138304417806) (lf 112710479093893)) (node (lf 1573036) (lf 112157702848528) (lf 1573036) (lf 1573036)) (node (lf 59928820162629) (lf 1008923970718318632) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 891797947900542990) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 702645114753925252) (lf 89620666974236) (lf 6789149499130388987926) (lf 702645114753925252)) (node (lf 135801968418967) (lf 900803495874592792) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309215443) (lf 963865983540903982) (lf 16309215443) (lf 16309215443)) (node (lf 138554908754148) (lf 747687708499165220) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1302683) (lf 1135006073083625524) (lf 17181769832) (lf 1302683)) (node (lf 4362575925) (lf 918820091125661724) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 112163071557696) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3416479) (lf 1130531063778312272) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 9076680864566774104072) (lf 11208417415)) (node (lf 11745468587) (lf 86864103194640) (lf 8560226106682844512324) (lf 11745468587)) (node (lf 1035937878814244998) (lf 918828887084204072) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274567) (lf 698139315229851656) (lf 7047274567) (lf 7047274567))) (node (node (lf 43433863667727) (lf 3482023) (lf 7674674275065304383502) (lf 43433863667727)) (node (lf 31339638464533) (lf 138546787516432) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724033677) (lf 9297969755648862617644) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930401964) (lf 1130504671472320532) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 84023517546408279848181766) (lf 107212853608476) (lf 108862657576996) (lf 84023517546408279848181766)) (node (lf 4362543159) (lf 963853890657894424) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164807) (lf 105565196386356) (lf 135804116164807) (lf 135804116164807)) (node (lf 1112522164304265398) (lf 1130504672680280102) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10551816850382935736334) (lf 13422362691) (lf 1153012775078117412) (lf 10551816850382935736334)) (node (lf 16980091061) (lf 117658213859356) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 918844282663174216) (lf 14832738461) (lf 14832738461)) (node (lf 3408145) (lf 1130537662861443182) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597579) (lf 3359007) (lf 7674521149379438624776) (lf 1597579)) (node (lf 1351717) (lf 1335374) (lf 8560118003799113007142) (lf 1351717)) (node (lf 1441187619047702584) (lf 94568603549726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942032) (lf 1135019264605585484) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 109960357789828) (lf 3391821) (lf 90169349013516) (lf 109960357789828)) (node (lf 12684992653) (lf 918828887084204048) (lf 9003074085033454960744) (lf 12684992653)) (node (lf 7047094345) (lf 1135007169977434152) (lf 7047094345) (lf 7047094345)) (node (lf 7584161895) (lf 1130537656016338952) (lf 7584161895) (lf 7584161895))) (node (node (lf 1225023080250834952) (lf 112155286855696) (lf 90169885884436) (lf 1225023080250834952)) (node (lf 134702859460757) (lf 900803493189976088) (lf 134702859460757) (lf 134702859460757)) (node (lf 1712209) (lf 94565516820524) (lf 1712209) (lf 1712209)) (node (lf 1657386792662171752) (lf 1130537656955863062) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7896026202252887867526) (lf 94568939094056) (lf 130854232637496) (lf 7896026202252887867526)) (node (lf 101717040857240) (lf 900805692213231644) (lf 101717040857240) (lf 101717040857240)) (node (lf 794709) (lf 123157382692916) (lf 794709) (lf 794709)) (node (lf 14020088513050675216444) (lf 1044936279022436408) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 10000343173) (lf 3375401) (lf 6125057697579801018376) (lf 10000343173)) (node (lf 88859811120685952419553314) (lf 15033172035) (lf 8560172056890246201400) (lf 88859811120685952419553314)) (node (lf 614467) (lf 100066161770526) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 123152819290190) (lf 1925283) (lf 1925283))) (node (node (lf 24740957888523) (lf 3473755) (lf 1153022669072302092) (lf 24740957888523)) (node (lf 12819226791) (lf 100060793061392) (lf 12819226791) (lf 12819226791)) (node (lf 8560226109437932765320) (lf 112157702848552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 1130537656284774412) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801187861) (lf 734172511369134104) (lf 107762206408726) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 95667712540696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62128917192721) (lf 819750794927980590) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056519836713138) (lf 15838961772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715094462601) (lf 1135014320024813612) (lf 135253218738246) (lf 101715094462601)) (node (lf 1564851) (lf 8264952078723155656732) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 8265105215404137693238) (lf 1810635) (lf 1810635)) (node (lf 141304157438144) (lf 1107993270875504708) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2617368583) (lf 3424565) (lf 7231952413996934955016) (lf 2617368583)) (node (lf 57727112241161) (lf 83568118398992) (lf 9076843020541638803512) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 1008893184392724510) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 9298167937122211463254) (lf 16443580645) (lf 16443580645))) (node (node (lf 918820095354028164) (lf 3195245) (lf 9076473702282449567758) (lf 918820095354028164)) (node (lf 92487031301390908245950482) (lf 117653516173328) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344827939109294114947140) (lf 1135030259721961512) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 1071941932995690510) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 810733705035423876) (lf 810737553593761820) (lf 8560117995003019984918) (lf 810733705035423876)) (node (lf 7010591510958326464662) (lf 8265060162915189489688) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852433477) (lf 11677581358) (lf 7852433477) (lf 7852433477)) (node (lf 1135041812513980596) (lf 891802896575283236) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10478164980977407000588) (lf 107214598438966) (lf 135255903092846) (lf 10478164980977407000588)) (node (lf 4094074925) (lf 918820093407363100) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 963875879145603136) (lf 8389402717) (lf 8389402717)) (node (lf 3547567) (lf 1130533264412213352) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3522881) (lf 9076689871766028861448) (lf 1122313)) (node (lf 15772016811) (lf 918821190502694928) (lf 8781695121958818873412) (lf 15772016811)) (node (lf 44535120453701) (lf 1135001672419213352) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 16845438984) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911367) (lf 3424633) (lf 9076626824669780443150) (lf 96217938911367)) (node (lf 93091568025198314593337380) (lf 6346382606463792283672) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130305886822541) (lf 8264961094718503436332) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856929839) (lf 1130531059751780372) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 87421443301511) (lf 10469531676) (lf 134151425392676) (lf 87421443301511)) (node (lf 35737953542185) (lf 123155503644696) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116066455) (lf 8265060178308352278580) (lf 135804116066455) (lf 135804116066455)) (node (lf 974953) (lf 1130512369261789222) (lf 974953) (lf 974953))) (node (node (lf 86441664369572064459407374) (lf 112155823800355) (lf 8707691955289546227748) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 1134992876326748188) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 13422411848) (lf 6510338127) (lf 6510338127)) (node (lf 3522833) (lf 1130538762775740532) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 1106053) (lf 3277077) (lf 78074452492296) (lf 1106053)) (node (lf 999903581552459926) (lf 13691543628) (lf 8560172045895129923620) (lf 999903581552459926)) (node (lf 4228309023) (lf 86866653413406) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 117661166649416) (lf 15101321431) (lf 15101321431))) (node (node (lf 40133852274697) (lf 3260741) (lf 8707908112678497615880) (lf 40133852274697)) (node (lf 59926403915789) (lf 10603446288) (lf 8707908146763358076998) (lf 59926403915789)) (node (lf 57729796874311) (lf 864790088797028392) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 828747552714588168) (lf 16577798375) (lf 16577798375))) (node (node (lf 95668115988614) (lf 3391869) (lf 8781695092272004923406) (lf 95668115988614)) (node (lf 134702591025331) (lf 8264843990133075312664) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854107422429315212) (lf 8265006130714777223212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503516619794991923246) (lf 10403102742) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 118209782161559) (lf 819744752982736926) (lf 114360350015526) (lf 118209782161559)) (node (lf 3825639449) (lf 6641539521041959993372) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568553853078) (lf 1008905279020580916) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 958521) (lf 1098969578946330662) (lf 958521) (lf 958521)))) (node (node (node (lf 872488965) (lf 3522847) (lf 91268592222216) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 13087146068) (lf 7305793449980110340134) (lf 88255274414894044026257412)) (node (lf 12953575609) (lf 783713204097630238) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 1008918474234003532) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3408207) (lf 114358605185036) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 11543085072) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147973) (lf 12885426216) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047028777) (lf 10403020812) (lf 7047028777) (lf 7047028777))) (node (node (lf 12013707411) (lf 5637693456) (lf 135249863294996) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 6420241640352802766872) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 44535523123217) (lf 1135001672419541036) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986913395) (lf 16845684774) (lf 7986913395) (lf 7986913395))) (node (node (lf 1677910037) (lf 13087146024) (lf 114362363281476) (lf 1677910037)) (node (lf 1007677) (lf 10469310492) (lf 1007677) (lf 1007677)) (node (lf 794697) (lf 8265006136212335362102) (lf 794697) (lf 794697)) (node (lf 141304224653501) (lf 1130537659237564472) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13221601413) (lf 3391789) (lf 8707601867903835865096) (lf 13221601413)) (node (lf 127005875364007) (lf 1597552) (lf 8781541992974418231352) (lf 127005875364007)) (node (lf 1728707) (lf 900806792530427934) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 16912449614) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217805837) (lf 3408225) (lf 8707800028486463782924) (lf 42334217805837)) (node (lf 16040452239) (lf 12885426192) (lf 16040452239) (lf 16040452239)) (node (lf 99740291179273090748661770) (lf 123151745400872) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 10403037198) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657363) (lf 89620398899224) (lf 130851950936086) (lf 86321931657363)) (node (lf 105015777091735) (lf 7084369463003828371480) (lf 105015777091735) (lf 105015777091735)) (node (lf 14027423944) (lf 105564793733166) (lf 14027423944) (lf 14027423944)) (node (lf 64329148440629) (lf 16846323828) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 828746454143238280) (lf 107214061568046) (lf 134154378182736) (lf 828746454143238280)) (node (lf 1466523) (lf 100066027552796) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 12214730806) (lf 2056415) (lf 2056415)) (node (lf 3195139) (lf 1130533262130511942) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3277113) (lf 8781478916191355863048) (lf 9597689991)) (node (lf 10920940896786378440712) (lf 10200743952) (lf 9076870042139403075640) (lf 10920940896786378440712)) (node (lf 98531217785703672605851654) (lf 117658348077086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 15033303136) (lf 15906676901) (lf 15906676901))) (node (node (lf 17043571204107) (lf 3211631) (lf 114358739402766) (lf 17043571204107)) (node (lf 16308953267) (lf 123151745450000) (lf 16308953267) (lf 16308953267)) (node (lf 114912724082885) (lf 95669054717996) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590605) (lf 1107970730014720014) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47830836387863) (lf 918841536836894748) (lf 8560181045397803286550) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 1008889885857792024) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 11677859886) (lf 1761367) (lf 1761367)) (node (lf 135805995245751) (lf 1071946881670430756) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 121506572181645) (lf 918839888039215168) (lf 6789149506826970382372) (lf 121506572181645)) (node (lf 8389107741) (lf 85769423798300) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 8265105220901695832128) (lf 8389369933) (lf 8389369933)) (node (lf 3326217) (lf 1130538761970434152) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3293463) (lf 8707529810309797806088) (lf 1597573)) (node (lf 319523) (lf 5637783619) (lf 8781695104366632828964) (lf 319523)) (node (lf 12953575583) (lf 10603528222) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 13422690376) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605869319544422404) (lf 3211591) (lf 1153056753664835592) (lf 79791760605869319544422404)) (node (lf 11068532865973856010252) (lf 112155286634512) (lf 1153049061244076102) (lf 11068532865973856010252)) (node (lf 57729259986953) (lf 12080021544) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1130512367248523272) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898505) (lf 3506557) (lf 9003083042754686468110) (lf 44531361898505)) (node (lf 103916265447589) (lf 7895918115857467949080) (lf 103916265447589) (lf 103916265447589)) (node (lf 61028331806735) (lf 918828887621337132) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040935598) (lf 738672810515529750) (lf 16040935598) (lf 16040935598))) (node (node (lf 100615985488007) (lf 89620801552414) (lf 135251071254566) (lf 100615985488007)) (node (lf 94298575369917379513745432) (lf 8264852999531353325596) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 712789) (lf 1135006070466052148) (lf 712789) (lf 712789)) (node (lf 1007731) (lf 140748629696550) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 114358336749576) (lf 1409392645)) (node (lf 1026919682631049378) (lf 1597524) (lf 8781695105466144456742) (lf 1026919682631049378)) (node (lf 141300197728441) (lf 810734799580200990) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 138552156323916) (lf 1876131) (lf 1876131))) (node (node (lf 11476787339) (lf 3178833) (lf 134149814779916) (lf 11476787339)) (node (lf 61026049777679) (lf 1135002771930857488) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147913) (lf 109958679560232) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108541542600) (lf 1130504670935449612) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7748434236364146507923) (lf 13087146000) (lf 1153022669609173012) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 8264916047727113371672) (lf 31339772796967) (lf 31339772796967)) (node (lf 62127843418185) (lf 117659287601196) (lf 62127843418185) (lf 62127843418185)) (node (lf 111830139851395719213236274) (lf 16845930564) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 31337759285257) (lf 810742501865848876) (lf 135253084520516) (lf 31337759285257)) (node (lf 417835) (lf 774704905331245084) (lf 417835) (lf 417835)) (node (lf 778333) (lf 918834387058524214) (lf 778333) (lf 778333)) (node (lf 9445872513900345000124) (lf 1130512371275055172) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7231862348606289805445) (lf 3359023) (lf 7231871349203642138632) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 702645106632753168) (lf 8707800052675719594040) (lf 1035927981061849222)) (node (lf 97926090784102505085681668) (lf 112160789856286) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852630117) (lf 123152819290196) (lf 7852630117) (lf 7852630117))) (node (node (lf 112710479093899) (lf 3539297) (lf 1153049057351761932) (lf 112710479093899)) (node (lf 1425580) (lf 13422362640) (lf 1425580) (lf 1425580)) (node (lf 1679437) (lf 7516880936) (lf 1679437) (lf 1679437)) (node (lf 62129722662989) (lf 828747553117241358) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 99516339658901) (lf 10939990040) (lf 6125057705276382412822) (lf 99516339658901)) (node (lf 135802102669463) (lf 864774696976515096) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839167571) (lf 918829989012013102) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 16846340214) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 253979) (lf 819754099167117364) (lf 130857453863016) (lf 253979)) (node (lf 2056347) (lf 105563585773596) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 918839882737614912) (lf 1728667) (lf 1728667)) (node (lf 3293443) (lf 1107994370387132486) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134610055) (lf 3522875) (lf 7674728314962298044424) (lf 10134610055)) (node (lf 7181017131) (lf 85767141687312) (lf 8707755023276515573828) (lf 7181017131)) (node (lf 118210990497927) (lf 10604118046) (lf 118210990497927) (lf 118210990497927)) (node (lf 9003074085041038983332) (lf 1130480481410842632) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43433863553039) (lf 3375473) (lf 135249460641806) (lf 43433863553039)) (node (lf 29140480991253) (lf 123152819290128) (lf 29140480991253) (lf 29140480991253)) (node (lf 130305886871693) (lf 810742496564248620) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930598604) (lf 747682760227078164) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 47832447049751) (lf 89620667334684) (lf 91270471270436) (lf 47832447049751)) (node (lf 3825655861) (lf 1008889885857841176) (lf 3825655861) (lf 3825655861)) (node (lf 5839052823) (lf 8264961099116549947444) (lf 5839052823) (lf 5839052823)) (node (lf 135805928128694) (lf 140748495478820) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 990895282651873420) (lf 12886237248) (lf 8707610890496253411364) (lf 990895282651873420)) (node (lf 16980123837) (lf 1134992876326518812) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 123158187999296) (lf 16980386013) (lf 16980386013)) (node (lf 3293453) (lf 1130537662727225452) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597575) (lf 3473693) (lf 6789077433839769534472) (lf 1597575)) (node (lf 1368227) (lf 10939662414) (lf 7231952430489609371686) (lf 1368227)) (node (lf 864796144030826654) (lf 7895981169550786134046) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1153045214564942032) (lf 963882476215369804) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110511187370117) (lf 3342663) (lf 6789068428839538032652) (lf 110511187370117)) (node (lf 12684992677) (lf 7516520464) (lf 9076843033735778336848) (lf 12684992677)) (node (lf 7047028805) (lf 100060793061416) (lf 7047028805) (lf 7047028805)) (node (lf 15503777959) (lf 1130533257969762312) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389073414974177288) (lf 107212987154448) (lf 1153055654555844622) (lf 10035389073414974177288)) (node (lf 134702591025317) (lf 810731499300388888) (lf 134702591025317) (lf 134702591025317)) (node (lf 100949364581849158054887438) (lf 94563637772332) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129856946257) (lf 1044920335768289302) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6715326495144419672198) (lf 10940039198) (lf 114361557975096) (lf 6715326495144419672198)) (node (lf 106115288703129) (lf 810733698323644444) (lf 106115288703129) (lf 106115288703129)) (node (lf 712777) (lf 117659824472116) (lf 712777) (lf 712777)) (node (lf 2072701) (lf 1130512370469748792) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630683653) (lf 3260711) (lf 134149546344456) (lf 4630683653)) (node (lf 1368103) (lf 14362894422) (lf 9003074048749571244070) (lf 1368103)) (node (lf 1597507) (lf 98966650126366) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 1008923970718318670) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3277145) (lf 8560117989505461846028) (lf 1155085)) (node (lf 11745452199) (lf 1008905279020367888) (lf 11745452199) (lf 11745452199)) (node (lf 128107132035209) (lf 112155823800360) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 1044920335097200652) (lf 1925227) (lf 1925227))) (node (node (lf 29139004497941) (lf 1335312) (lf 90170020102166) (lf 29139004497941)) (node (lf 65424767508503) (lf 7895990173451506008088) (lf 65424767508503) (lf 65424767508503)) (node (lf 62127843418129) (lf 11543642156) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577880275) (lf 16846028880) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330428896601853558792) (lf 94568939372588) (lf 129755660517446) (lf 10330428896601853558792)) (node (lf 1548459) (lf 7527082315773431414812) (lf 1548459) (lf 1548459)) (node (lf 104576584825608356753915930) (lf 12214452278) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249042656) (lf 1130534361507938372) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 2617319431) (lf 3277107) (lf 8707610875103090622472) (lf 2617319431)) (node (lf 57727112241189) (lf 864774695634010128) (lf 8707908139066776682552) (lf 57727112241189)) (node (lf 112713432342661) (lf 86868935426078) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 917588) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835717) (lf 3211625) (lf 7305586271203111387150) (lf 112711552835717)) (node (lf 1466419) (lf 1135019264605519888) (lf 1466419) (lf 1466419)) (node (lf 44535388872717) (lf 117655261069352) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930162339885) (lf 1130512367651176462) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 810733705035423890) (lf 774708756574732316) (lf 8560036930209727168534) (lf 810733705035423890)) (node (lf 105015642742935) (lf 9298059816646293913624) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134419) (lf 1008901980485697582) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980596) (lf 1130494776941264932) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1269907) (lf 12080930868) (lf 135255768875116) (lf 1269907)) (node (lf 4362575917) (lf 918820091528314908) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 105558754050112) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 1130533262801600592) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 1153029265873731592) (lf 13355901063)) (node (lf 11611234443) (lf 774706000279355408) (lf 9002947964452679057476) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 963864884028997672) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 1130484879457419272) (lf 7047274535) (lf 7047274535))) (node (node (lf 81605370651179753903570950) (lf 3539313) (lf 8560117990604973473806) (lf 81605370651179753903570950)) (node (lf 64325255864357) (lf 917520) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306155323533) (lf 98967589650476) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298226494919463764140) (lf 1130512368053829652) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 87421443301523) (lf 1134996726765027356) (lf 114360215797796) (lf 87421443301523)) (node (lf 31339772715033) (lf 117657945423896) (lf 31339772715033) (lf 31339772715033)) (node (lf 118211661586583) (lf 900818887158333492) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913385) (lf 882796796832153638) (lf 7986913385) (lf 7986913385))) (node (node (lf 10551960965571011592206) (lf 13423370312) (lf 7231952429390097743908) (lf 10551960965571011592206)) (node (lf 12684992669) (lf 1008892085954936860) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 112163608428616) (lf 16980353181) (lf 16980353181)) (node (lf 3440913) (lf 1108016360619688046) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335443) (lf 3408159) (lf 8559964864919107715080) (lf 1335443)) (node (lf 29140078370853) (lf 639043) (lf 8707691956389057855526) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 7379481342685233922078) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140752589668560) (lf 13690896460) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 900803497552822404) (lf 3457357) (lf 91268860657676) (lf 900803497552822404)) (node (lf 15906349229) (lf 94563637493776) (lf 9076897090125446414440) (lf 15906349229)) (node (lf 5436416009) (lf 12214255656) (lf 5436416009) (lf 5436416009)) (node (lf 7584161893) (lf 1107970729612066824) (lf 7584161893) (lf 7584161893))) (node (node (lf 1204243) (lf 112163272884240) (lf 101165002326036) (lf 1204243)) (node (lf 134702322458773) (lf 918817891967893528) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750412365) (lf 11543363628) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657386792662171728) (lf 1107970730551590934) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7896026205551489900678) (lf 107214061027368) (lf 134152767569976) (lf 7896026205551489900678)) (node (lf 105565532897432) (lf 918820090991149084) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510256153) (lf 1135006070466281524) (lf 6510256153) (lf 6510256153)) (node (lf 14020088513050138345532) (lf 1130531062167699512) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11074084997) (lf 3424553) (lf 6789140484234552836104) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 15033983072) (lf 1153029269094957112) (lf 88859811084653856798556166)) (node (lf 680003) (lf 7527136360068471586846) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 1135030259721961550) (lf 1990851) (lf 1990851))) (node (node (lf 15944059559941) (lf 3490139) (lf 7674728317161321299980) (lf 15944059559941)) (node (lf 11745419407) (lf 12214255632) (lf 11745419407) (lf 11745419407)) (node (lf 1044945627757707400) (lf 1135019264605519912) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726059) (lf 1107970729880502284) (lf 15906726059) (lf 15906726059))) (node (node (lf 83417800140907063963435012) (lf 774708756306296856) (lf 108861718052886) (lf 83417800140907063963435012)) (node (lf 101717107957927) (lf 6715425574329711493144) (lf 101717107957927) (lf 101717107957927)) (node (lf 101553901350691461298487368) (lf 7896026214343152943150) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 2007157) (lf 16846258284) (lf 2007157) (lf 2007157))) (node (node (lf 101715094446217) (lf 11544059948) (lf 17181491270) (lf 101715094446217)) (node (lf 1564843) (lf 9297969746852769595420) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 117659958689846) (lf 2056413) (lf 2056413)) (node (lf 17248813248) (lf 1130538759554515012) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 4764852231) (lf 3359031) (lf 7305739390291907379208) (lf 4764852231)) (node (lf 31338833158153) (lf 83568521052176) (lf 1153049060304551992) (lf 31338833158153)) (node (lf 1026930679425286276) (lf 86868935475230) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241477) (lf 123159664394326) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891447050372) (lf 3244397) (lf 90169483231246) (lf 918828891447050372)) (node (lf 12282405043) (lf 123151745400848) (lf 12282405043) (lf 12282405043)) (node (lf 100344237589254090412032012) (lf 15033172008) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016824868412175078228012) (lf 1071934784895041550) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1237015) (lf 819744752848519196) (lf 9076626829067826954262) (lf 1237015)) (node (lf 9076653869361651925158) (lf 918817894384107544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5704818709) (lf 11677630510) (lf 5704818709) (lf 5704818709)) (node (lf 138554908639412) (lf 1130512369127571492) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10478164998020038606868) (lf 1135007172595253302) (lf 17181818990) (lf 10478164998020038606868)) (node (lf 4094074909) (lf 9298077833243826683932) (lf 4094074909) (lf 4094074909)) (node (lf 6510321693) (lf 1008911876090396736) (lf 6510321693) (lf 6510321693)) (node (lf 3383707) (lf 1071984265065775208) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13745036271623) (lf 3547567) (lf 1153030365385375752) (lf 13745036271623)) (node (lf 8633859947400709554314) (lf 86866653331472) (lf 1153049061109858372) (lf 8633859947400709554314)) (node (lf 4899528773) (lf 11543085096) (lf 4899528773) (lf 4899528773)) (node (lf 7986798663) (lf 738675560167014408) (lf 7986798663) (lf 7986798663))) (node (node (lf 783713206178758790) (lf 3449251) (lf 8560172033800502018062) (lf 783713206178758790)) (node (lf 93091568025198314593337364) (lf 6420169582758764707864) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898132676) (lf 9297978762848117375020) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856897103) (lf 1130533258775068692) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 100615985504407) (lf 13087506460) (lf 135250937036836) (lf 100615985504407)) (node (lf 35737953542169) (lf 1134990677303492632) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108007568553951430) (lf 918833287546896436) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986815033) (lf 1044926383417786406) (lf 7986815033) (lf 7986815033))) (node (node (lf 105014031999119) (lf 112155823800387) (lf 8781478931584518651940) (lf 105014031999119)) (node (lf 4362592311) (lf 10469900316) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 109958679658568) (lf 6510338079) (lf 6510338079)) (node (lf 3490067) (lf 140754334679156) (lf 3490067) (lf 3490067)))))))
set_option maxRecDepth 524288 in
private def p34373 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b427480de820f01dc083447991fe2042083c4430afa1a4c23c40838cbe116203fc05500ae0164029805100fe439489f9185057e085c9c291b501061a548de877f232a0d2c1244083a70a46d410b937f04a246541ad877f23790206326822280ff015402b805300a2110c03f8f0721a644e415f8697020e11e499e860b0826081a03fc11100ae014c028807f21ce461c15f8697270a4cf49bf91c106b6465c3bf91c880ff020403f808300ae014c02893710d2e4dfc9ba938d270a4e2c87453758d2e4dfc15f937527171e24871537f842e4e2a9bac2170d2e0afc87484ab26ea4dfa9c6d33d0d2e110c083819308f14e2e1a5824ea6eb4dd4127538989561aca9c3c68b049d4e1610b868b04990b2605782c901fd4e0e32e86aca7030b9c1e8537f888612ac3448476a6fb1e243c09232a6f70b7c1af529787b6108292ad297249a1df492a52978f121e0494b537985020b429bbc1250339442e9b9910b0f1243f29bac18716394dce3c0877d21ed219e4758866a6e301449b0918908864dcc23c869326e14dce0289361231215f49b8c77d231d4dbe2208215009a008a9b6c4f30a914dae253935ea6d3199427c8460a6cf13cc2a3480592062012770c90111c93b767708edd0ba94d96336804d08b922264618888a6c7240c415536189564d7e34493589063049c1e847d38fa620c205ac1d901694d7615e82b707a122de47588b6a6b702c40804473888611ca9acc44308e94d462219350904f0c2c33587350eb91f7641386110fba233a9a3c5ff0c0a346a40ed34710394d5e28a93558fb2208a9a9c6bb0e114d4634b8474a69f1a54127534d8256065a9a5c125032d4d262a28618a57317c495c5347922623129a2c6932687110c23c5341a656184299fc4430d2e11e2994c1d326514cf610b869704a14cee2f685450a011fb647d87eca64f074c99348a59226229299cc887100f23ac40348df91f6237a99bc7310ea94cd62f68500a6671e443d853319206220a997c697049d4cb646f88fb110922a640988c68fb31f6445448479212211a995d2c7118d2e760e98b9ca65317d4993c3ed03dd4c9644488c3105d4aee2f98506a3b7220c48188b49bff17d495d481590ba23fc40a4b9d8bee2e725e8c8831206235a42dc1d503b20402104c54504121c3c7078d4b1bfa1c0c169843310b52e761fd81ee96af1d2c1f0879c96ab1aec3784b2990ba23fc48547d58c4e1db2104c7d504121ed42a285ed086610c416686b323b62e748cc8b5517a62ca41c685a519552ca679c82eb03de07b459484f7029e47343698b56973b1e247948b550d462e746588c7303de1b4c27b919a96ab2f440f6814f16aa16946ff53238f061e1c8cc51db8d66476c98e93219af24c7e3a58e10a3b71acc35a87570e621d663ac91990f02474a3acc7890efa468235ac62b0eb11ace35986270d69216e8ce87870f12476c42d91cea63b467c3c491d0a6370e1410f9170a63318cc31c8708a62b189c3148708a60f206448752f18d1a1db23eac2090a8a1ed43ea8e0e91e71f6447952eb87c64bc23eac51d1c221e342f583e7059a32cc68586a30da64bd43cf471187be4c1a104c7b90e22151430985ed0faa372c10481d317a508263c8851d25f22f4c95d83fb03de07b49899311016e13a406785d50252008c567820901ca01bc03381190ff21f6443c842306d20e2c0e48b58841308246fe93151a164bac6245317878a0b2a989c0d503dd4c4610c821b07a11f562a28dcb0bda184c2a287110f724c443d287a30fa9216e32e86b48fab147498993110f220b5413a8e0f07b237f45678cb3262a0e24351842310ea21e43ea87d910b61fe408c80b7054e087433586b51e7246641e8831705ae0bf46bc531581ca03b49668c48a6271cfc988d30d05a94c3e26585d4a61b1e441fc86ed0f654c2e3518720a5c71e34971530980ce02740048100a60f1e342f5874b0f394c163ec87f902314c0e43a88139212204a980c8ef08391fee43d81190fb71f6c3fd52ff81fa082297ec87525f7242442d52f9888a111c2ea52f781ae08a415352f5a5921c8a975c3d725d54bce369828ca5e317ac369879ea5df0b7c95f52ed81da4bae30292c4a57f09d41f883d0920f07342f581de91df4b1c43a47df8f1a0f94369871f11de23c43ef87d5114a241c3cf85af257d4ba61f9814f03d94b9e0f781eb07e60562972c2d906794b8e2f5879ca5c307540bf8206a5bf197435552dd8cd2117a96dc82925b3240441947118a8a1c445674ce981ea4b6a388d2d90e22105420c82d28e2317b46248dfd01da181496283d707b233a2387c70f0c621c4296dc70321d94b662158dca91a343b4082c1050022041a43ec7dd10f921563ee88548f8b1f144688624a5af105416852d583060722674cbd32576342a594d2bb03da2ca40a78ce8a5a710343dc52d1856623bc427c913109d4b3e0928022a59b075410452cb8e3e1e7c964c8f1258f242448352c5839e100c21081fb258721cc960c913103920964668824a57f16c428c52bd8c4a235448088d0a577074c06c92b987ee07ba95bc3d9039a1084060887b03c220663ed8818a56b073406081e125670464958c81312121fd2957c529084b17f430841ed83a607b2211c4250746108a956c1cd0bbe0f640ef52ab8e061c82954c4c909fd4a9e1b983ff0845) (ReplayFast.packedGroup 6 0x50c6a18876a88a710e42294241841e0902a42c20f0cee5212a38c6bf28e153061fa83d0a97f0d2c1cf5445841e527c1579444a97b042c046425180ea085c1ad8250a8af198ca2b532f842e4cbaa5dc0290362023aa5cc56f08d14cbe1a5932ea96f01cc9a154b58e6219a49e954b3865a1dbaa2fc69528bd52c639886950ed5236e3f388db0d5152be441808e82e704840d38172a95306fca5453b18af64ec2a56c44300ee15f423b54ab8d1211d6221806d08e9237648188dc91d323ec47454a9807a027a434c91310d20ec2a53c6870d6218ac3b654a58242069c2af80370285528e1f8832881f3144407c949ea91f15bca4754a18cb60242a4fc67b0a22119aa47c43b04b2523a0bac0eb02e9523e341948f293b0ccca24549b8e621db2a4cc4430d1212bc23a5497842e4cbaa4ac1b9013d4e1e10b9386a92700f404c445f8882117aa48c68300ca10ec1bd859b2892523ea1b8468a91b0abc23380f981f21fc4448548b8cba51a2a44c5cb290f17142bf54638d1612d4a314809806e157c090845302e622044808808a90b0ccc12054738882011ca3954838a221c12a40c2b907a10c46188830507a10a9615286f0a8ff1ae436e547d824205caa3dc2bf270951e631a8637004551de1548102a86f50dc44a54758032002c06d547389fa117227dc4fb09da17529d8c5750ba923969d888e4a8e30ae414a80af04fd51be0c381c8a8870164a21546d8e6a0f429c8c7a30f71234e1a9835907a1189648188d30c491ea637786f30f524e42a35c65b28d31a1c3565467842e093aa32c689094e518e32f86b0a8c3220c04553d386321d6a049c20f00ae1a049e940918d761bca000c0910002024aa2fc34d049d517621c802d08a54dde0dd9376a8b71a143865459a85a1bbaa2bc7310f461d52a2ac813103d4ede13e83d091074edc4415453805a161aa28c20f0d020cec120544f8e621daaa26c65d28971a2c3565449841e1a0c12054478d164dfaa22c895286e08faa21c43b0cfe15b4234544185824e12a1fc5670edd50f614e829307a150ee998888ea8730c640ac5437918620e2a1ac5c509fd50ce15084fd01bd50c631c8712a7fb4e6c46a41e5853a07949fe542f8de250b631c87548b0f10e432a855d08a516162c285c30b0d4d4603c9350a8571cc43348642a853157c22952dd88824b72a13c43b08d205c440688928fcb023c1b2c8c30fc90d8e1b183bd06c9509601d8772a8471d5417186b4a843083ca0c47f191f61fc2a0fc00b000e065aa0ec0070331506e1078259047e4eec04754198cee01841204471888611c2a0bc837101b23ac406432b80e611d2193c32b076a0c9aa0ac6070c314cbe03c932ea82700ec04c801101bd067e0da81b1223d066e0cf801303355046a08941322f2097c8cc541384c609948b85411a06240a41309024a81f0854022822ca81b0e341c48b408ebf1d7c88f81ad22311d7e0d981a722751ad635a875e8df3006406792e68deb1be431486f4a81715142f68508a8131e342f380c50b621b641469407921a212647a8848a80b1ee430f484d90fe2132a01c26d0565500633682348fbf14b43ef53ff8d761c2a9fec0a901b54fee2f787b8a7f30d241a183d0a21310441ae50f78c82008a866d10921ed42ee0928198a16f433485d90b6a7ef18a438553f58a5a4fd287bd0f70f0643ea884c7890f0e4422927d24d24a21c5492753f581de1c0c8814e138a5a14f429b8e12a52b03145ed48db90e2236a866c7890f0e433285dc7832175494e92992950f0e4932111c20d00620a1c11152538f121e0c92953f38e624bc29f8c12502b14fbe0548102a7db02a407f47738152037a3b7c76f0c661dca9f5c60b0339094634a8250a7d3040c13b80a9054d188622085ed08c1187e31085b90c3d21be1d8887f10dd218e47f8862a7cf11043348460a7cb1db43b5835b0b014f8e1a7858083df074c0f753e18c1218629efc0a901b94f760ec81d301b94f6e0548100a7b3086413b8022a7af1de474d53b380b24eca9eac6850e114f4e19a8240a7a3005432153cf8d06119a9e6c2c127971a4438644678876119a934c7830f1249a29e4c1bf07414f1e3478708a78b10ec0328468a7870b1c38753c185be0f429dfc32907414ef60258154a7774b643f04ab9a7762ae43a48ab4a7771d2c3a68ae8a7730234415c82b276f240c3f153b5a5b22352457d39b115d4ece21d8467011a223644693b192021f829d7c013003204029d6c50d15914eae294853d15214b2e3c692caa7531cec1e853a78c861e4c39b85d4a74b0834018864d044d4e8e34286aca743100420e48fd87b2107a3ebc7d711f94e7e21c8450a73b20a49cdc90111194e6610682228f371e343cd47998f1a1e62432c79310c94e3e33187a3271e1bc29cbc30707a14e567a5877d1e714e4e21c864b092611429c8c29507a14e3e3dc82cd0e1d219639985d4906720cc4808864a71b09d405780fea71704940aa5375840e105438740e3898a176c26f40e181c2002407152e188264b829b8c1cf081203d40fd529788024a5a2d8c3e50db21e7a272c6110842232c466887a840f075410344e189c216c427247b18bce1b44965415d8be61ec20abc15700160572051c215007e19ac18b82328143028c00380a0a1a701a405048118096116a3e4c7e30f8f00143e487c689d3)) (q (ReplayFast.packedGroup 6 0x544c88e917f296605ca3f8c59315b903dea9b80f723da1e243be91e723e6536c8fa40f7a2ee01a4466950b0a1a10ec6fc847b2a02223c44887f101ed54de0de9535a2f21e248b852099bf254d425c920700da1df49a29208aa6b37e42549174a9b70d3ca6d5533a79e22bc2a0444f8abe113aa98c2a1282554be15482ce8b2b01a42ca5445a5de0e7a6dac43305a5047e62981651b6903de02e820f213a029c07b81f3033242ec08f9445223905d60d6833314c205d4121552d86820672a42c0612909165604c800b0332067420992cd15ba2974304859515bd54ae349944eaa5317b427f5527865a0672a47c033291d549632a84528d631a1c358548387da07b29c7c40f040537e686f950f271e520c6fc9176a75b0b84097538fa2ee4eb49c755238cbe230a69ecd5502de34f2a90c06b013950c6343944ea75b4eb401d94310cbe117aa8fc2e5025d50ae01d809ca75b437c8bb942b275a4e3ea87938eaa3b50ec234551b8b8a1862a8cc06b27c9545e4368884a857437ca159177275b543ca8593acaa2b18241024df9a2ea14346fc9513a2ea15bc89b5511a4161e248fc53ada75a45d2a87c06d08e54c4e0369312a857543c036942b22ed543e020809ca86345dca87806d2861543e8bb84732861543626580b4aa13135c9cf5483aa1201a4a4193132a0a00eca869176aa1301a4a4193132a0a01049c79176a90754248bb9505008200eca41950daa162b2486f850d22e9542e86f810d2139520e0349482aa1301a4239550797a25272a41c4732906482c2499204aa0b01a404e54fda93a192c01b88d72662114aa79c67508cd527632586a8a92350dca24548f89ae4e4aa41c48708fa481aa22c02f0f8d50c68bc848722e950ae2429174a84f4c64a6c541b8826502630492cca7cb0b04348824ca71f12442429204a647201c002531d8d2e11da989c68908ed1ea633187a89013069c40452ff8d2a4f92979c063284d4bae02b941a8f631e343d852e783a64b9a95ac3e32569114621c845096af1a34a1849138cf65112484c67b2905240e2d5949092030194a4748ff87ca502247dc6bb271d23e61f292f291eb4c8c98e48eb888253f2466c03b0131232e033809891871a1435748c18cb61ab245fc441285522f6032949c8103083404045b18f1a16c2071c51f01c5077e0e681de83eb073c0fa41fb839e07ea45dc5f526251e863c687a0844f08341134225841a08920f0c1cd03c1078e0e681e283bb07340ee444d88721132227c439089d07f60e781fc83f3073c0fc41f7839e07da121c20f048508ee107823a88d310ec234423f841e08fa11ec20f047922e620a92fe91631e3497548ab8f1a2d5a3cec78d0f39119621d846488d710ec235479f8f1a1e7a43fc49729e5048e43f8122903721fc40d47fd90fe1ff2422c8cd10891f3646687cc91432334465489f919a22aa438c8cd11411ffe43887fe8fa321c43e847e790e21f9a3e7c8c30f9d22564618894901f230c40747ef91861fba44ec8f5113d210647a88408ff323d43fc485d91fe217241fc8ff107d210e48488429003242440048999212227242bc91310ad217e489885e85bb23ac16e44c791f6131a436c8fb11611fae48187ea8f8724043e1472f91f21cba2dbc8c10b6d21ae45e85b690af22e42db4845917e16da421c8bb0b6d131e44c84c6876321b41d8480190d60ec216ec85705b909ce42182728fff211413941239002048a3e6c7ff024500163e680048f971f2c00247c38f8600123e7c7cf00091f463e88004a85f1e8c331942eaa0718e437855018d0601942868466a93f017ca4f54ff8be24f82a24c0652891510e24694428657110c1955401842a5002111c65304454f3e03293ce82bb1e440ae53718c0a4dc2408c44110214da6220936881071104041537f80ea4dfa164c07105914ae60e992b8825f075c097473d8f261cf213fc21904fd093610b824c8497085c12544cd888a13320f4c1d303d107ae0e981ea83e3074c0f84235842a08d2119c215046508be10a822e846308541184249842e092222dc44108b5118622084608d8b1e5436247af8f221eba3d6c7910f591eae3c887aa88ef110c23b42e984360ba22acc4470ab108b610a822c840b0754102420b83aa082a101c1d504051ece3c887b2a5c70f9c971445d8882117222cc44108b14d3e03a934ea95b1a4ca56544780ea511aa38c21928e151ee038947aa67b01e499e536588824d92986c5f3261953f627a845ca9f70f141df835ea9f3008c31a824ca9ef05dc01154f5861a0f42a1cc125287153a60369342a83316dc1d894e9117d505e030820f02e6505ca0c5429892e50a2a79c037285153c603694ef8d1e4d62a76c06b013151ce3329472a9d70b4c95f82d4a5df104497754e9919a21b2a73c2eb02b15396035945e907721c441d54e38632538621983a0a90b096ca4254df8b7615faa6ec4cb0a090cfe19f83d088a300cc0628450a9b710cc1cf54d380ce534aa6cc68d0ed5535603494d4a76b4ed435454d7833a006408154d5833a002c04c54d3813253460048102a69f085c1ad934ea7fb4ff435454cf8f8e223aa66c217069a1a54125424f842e093c126833f26b91be62fa86f8a8bf085ca2f54298872192ca1454cba606106aa5cc43b2971532615082d4a98f0afc9f754c580f24cfaa61c1290ba9) (q (ReplayFast.packedGroup 6 0x1872b21c28d075e0bfab20c663012158fe1229108ac7b2444afe4b5786ba0d7c0c38b56ac17582c478563b85be0c92b1cc5c50a0958de332845eac6b4c043ce563385fe4becad256318e9e5872b17c41d2c5b23bc3cf562b8b961412b14c87109b9589e2f892b903da010c06681470045589616c961d87c25872431c8631041588e348824aac431894447561fa602583ab0ec2ff10ba242c3ce561b8d461c8ab0ccb9d0bee0a84999561791e61c82b0ac6070c3514662628518ac27546c28255e98c5657a2b08c3850e9a1a8c92d560f8bc622aab06c3190d69582e44c84e2ac13182497056078d2611c2b02c8650eb5580e09b81deac03178c3a4879cabff16d427155fd8e924b8a5fec6d917f957ee2f89482abf357d426f41e387ba1784063813d03c557de345824aabeb227440b55f38d2611d2438c871121d57c6335822eabdf13342ea55ed921a227427155eb8cc61d5caf4c6390ddd579e024822cabcb1f6428a55e38cc208baaf0c5f1264d577e2f881ee88e701dc23955dd88160e5421a55db8ff2208aaecc411067e0b2aaebc057091a1a0c047888d08d157560dc90baaba71984ae8c03f0461027e98984af030e027a989c4af2625573e01c957f264a161a0f3c04302b6074c0f385d4a59f01bc96754c18d0608fa459c75b0eaa0b7ca60456590ae22cc2b255cd824e0ba2ae5c64d00561f8c3f0936325b20204112917507ba09b42024851811e01fc00044058cee015c8ba824105b210144008851056556d629685372b6953be03994eeab9300b40da95c7a95e161aae2c6610d5950a601494bb110650a2a92c5632a49570e3ec886aab8319749d155bf85d60892adec6390eb556ee01484992a7956e60228230ab6f10ac1e855838956560aadad39f287750ec9e755998cda5662ad9c661274556c64158224ab0f0124ac352f38cb24bcaad7c60b259956b639a82e8aa6f19b40269536ab570124335831f046556a6023845aab4f19b40268460ab4b21d420f46c185221b0413f55a3805a023aad0c1290ab1567e31c86290eb5567615f82cea97b009c02994bcab370c5c1195599809a117aacbc0270ce6044446dc71911b60232acac4e70ba9564e21982d4ab230abc8ba558f836a00029fec6730e32142c9fe48eb8cbe12c4475558d809a54e2ac5c04b25b923ae02388eaab13138c44e886aab0f1984ac2c315046555fe17b957eab0701dc9af55818cb24e7aab6c6892ad955be33e8027021655baabfc6570449542632c9508aafb12c4357557b89921b12abcc2df06c155de23d86b2aaeb19f411f4c9386c60ccc649557380f2093aab8c67d00ae043cab7c2af011a4eec11f556d89560caaab5c0752a7155a6ab3824f0c4e08cc118830305224d741e883450491559e14b830f0459559634b824caac70a441e855618586109c169555f804e042caad555d8cf60164013850b02225564233555b80a6527caacc88d01151fa63e187e9019520ce419838ea7fb4ff42335557a73e2f44354555580ce02a48a85553806e0bd4112555180c20ccc120554f8cd608caaa6c5b90b05552e3139358aa93189c118554782f604baaa2c03f00d654e2aa1c661046155062e18618aa7f00e432c953d05ea222c3e98224aa7b157c229553b8cb24e649928452aa731a2c3309537a8ce093411992ef046154d63368232aa670104259809caa5719b41185527853208c2a8bc069037a0262a67c43b299e4472a83c03f04594c8e01b843902424c8ca5247d18fa2225c23554e3a6c60dbc11254db80da12bc04e54b980da5262a5ac4cf0a8d52ce02084b5013952c60a783f30bea07b2a3bc0390c9a1aa446b933126c64e7c9cc84cf050250929c9c2c727dd4bce01c94e7044945d633b825d047d0bbe3f187e126c64b641129399047e09041ee82ef04da101440088610679142602b825d2975140e28185bd0a1145ce96c915128920064a93444f806e113a8a8c68300ca4b64a3b823ea29f541ca4751378cea235c46a933127364e4c2918466a23b018ca5c4f0f8ade4542785c2df064137e634a824c8fe309f432140f781ee37e4a72917f0fe21de47854df981ee45c46fc87871e1751348be4df9a2e245e43bf878522fe52c48be4b75a876527a56ec7a50d6920f631886ee8fe345e4a9a877d29ca45fa2cac5a90b262dd22b5d3152745134e34288c081ef03dc86f44d18bea520a0bac56f229d03de8b7856b1bf211ec8bb91752a02223c998850d01ee12d4257859502ea13448b991372a26134c88e87f122fe1a1c8bb8b650b4a1ab4322865b089a13548bd47f18ef245f4a71918089a71a0c21d805d041e04840d384d289a345dc2ca8df9096a1a6c23d807d09a245ca0bad1772a02225c41d8893101a1a0c02e9171226e544c0ba459580d216522b5cdf9034611ec8bb91752a02223c341850d0876017410780f7096a12bc34d807d296606f40df917309a2447489b95130242134e01b87c701ce4bca268c3690fe245dca998a9109a61344134883d15ba15bc2b585691e163c3c42b54b381ee45c43c3878122fa522c8bf51759bf203dc2579174a41313549c951f3aa2e150a07bc0f7241237e422484b922f21e0c3be917f2a5645f22cac8cd2a16165207bc0f722de37e423184b908f645e4a9a877d0f0645fc8be94b522ee5404449880d08c6017c8bc877d226e) (ReplayFast.packedGroup 6 0x3a1c7738f1a9d0f3a1c7768e929d5b0d3c74186671eee0a6c0248045004a0134117959d1cf63b3c0298ead1f3a3adc7d88efb093206d4085808b0fce222c22784cf1dde1bd2756c053094609947798ead1f2606c443f810b28c13bbe1dc83c7064a1e8c7f482651f553a0e7778e931d06096c7434ecf9db209947674e7f9e6a39fc74182531d0d34f60e981d91a793d567c282551ecd3c567b782551f1d3c1e78a8f071d253b2e76c82631d953c4e34882c127fd3c3678b82631e193bbe7778f129e6b3cd412f82591ea93cd67b982551eb13c6e7ce82631eb13b9e1328ee69e2b3c547bf82551ec13c5612e82631ea93c4e7ce825d1ee53c1e74182571cfd3bbe13282591efd3bb613082651cfd3b9e749825f1ec13b560c381c49d8b1a2cb634d7b83b2075415f80fe9a7f06e404c4d3d8542036a358c4d30595117633382a304610d3e22e834f18423c921a7c34f1e52094c358445d869e3ca479c82610d610d3e22e834f28be4e54610c68b11812dbe254809c869f11741a78b6f0cb61acc04b94790d5911761a781bd012a019c035806d08ba2dbe7ad86b196e23c8222ec5c90b9e16041e583c1078e196c26986b105960d9c22e8f2516de3b547e78fc9055e0cec2b88d3e96df3d040ea8b6f1dce15bc19d8dbe96df0abc2888d3d184111762e483cb07820b2c2e785811d8a3c4c78a8f1b1e3e15b415796c4869f2dc422e81d703aa3c1c0348199032e0d3c1a58f2116de3d6a5b8c03f1eed2dbe35985c90b9e12bc2bf445d88ba0094020803f007600f45b786290c6235ec14086e50dc63a9c7908f2d0cb22dc479a84d71dda089c41788892b02523c23d86af1e713bb677482eb05f657ac7a24d7b88ba00ec01e803f00822dc42e985c10a021bd41dc83c71d4e3c847968ee91e6a135c7a887a3065235ec7a24b71a77e02825b7c45d007a01042e485c11dda2dc4219861b16de02825b8c0a1007600f401f80411dde2dbe7748f2d1ef612b42af81a71e6a297c5b8853d16dd3bbe2e983b9078e4cec7774eed9dda10cc7a84eed9dda0b4a9dfc4ad1ef717242e7815f0b023cc479696e51dd13bb622e803d007e01040af83c1078e0e7c12383670d261a1c7764eef9ef6198c9df4eed9dda3bba7bdc3b9078e1bbc9df800d001e4af41d0445d8132028423d88cb08ba01ac7bb83cb07823d7426982cb059e0a8479a806d00d65234753810d1d8d3d767908f5b9e4a095c79c445d88ba028404c84b7095a01acb5f8eef1eee3bb62e785c902be16047768f5b2dca3f0c12b8f5c9eb73d6c12b8fb09ddb3bec12b8eec9eef0a6c3d04eef8b9e17240af85811ef63ddc77796e58ade157c0d38b6cadc7220ca5d559b8cd6566ab70c88105524b6411f4ab38cc21aba54dca9b018e2aca96dd2db27315b7e02180daadbb0b2c16756db807603729dcc65900724ee49cc56d9858e0412000c26503520002b69c2bf2da55b5e12a808c9af70bec2b18d7aadab191c12e86a8ada707640ea807102115b46033885aad9f17ac1f3879ead9b4b0c20f548d9d8e3a9c7988f411e4a029c285867b00be5232ab2c0792ac9565e250864d04c6565ab65c84910f158be2f5962ead933d9c1318fdead8f196c35756c58a223552480c48d120153be0d5856f2bad1176332804109661172a2dc4a929dd2a3e35d945a9513075c0ec84410082008a535ca6b151e031c54456a980925aa2b61c05908d15b0618f815aad7f075c0e98154ad7b0d343b650f783ae076431f90f688bb13cc22e56b980b2097cb5c56bb84b25ae60da808ea8f3075c0ec9478ad6f088c417836510a13da63bc8f689d173a2c02680411cfd3a2e745803f1eb551f602a81a528f95ad6201841ead67059c0fb55378d2e01e4a9b56b1862e08bab57c0c703c15ab622384430b015a9628f85db018e0784afa96a4ad572e74021967a8323062c0c88022ad530c7cb4156a78882111427f56a58bb6591a95ec7510ea6190a36bc6d70d9a4af2b51c4130c16064c10356a18bf637a2b4fc6330c4e1d6ab4ec4c309761a249a1569b8bbe5a2ab4cc41302fe080ab4bc60b03020812b4ac60b0302081ab49c413031e080ab48c52b0bfa5a3e2ef968b115322a4308568d8cd2562c22f80d503e10a3e2e585c50b050a2e14783a505155a2e1f180c103c14af695e86a8ad130fec3d7564b8bee592ab3dc5f72cf55a1ea118320ad0b053c193566387ae5932594d047241a09748f7430196520c0242ec90b10ba598ab41c66b046959f62fb967cacc30fccb305681830a0722b3fc5f125d159f60a7967b87f607b2b3cc3fb173a13dc0ae42898e960f94369879b1216243442e88490511217e3dc861a90b3217c42c565d8bde5972b3bc695049559d613688feace7155c0975671881a0b3ab37c03d013959b61f787b52bb959ae1f79332acd30fa41cb8434accf01c4124566591e61c8ab31c3dd043e0e141805661829e07a23d0c6670461078e1f181e30e9e206c48887a0acbf1ed43d793332b7b198cade86f2acbb1ed4999565b8bce1e7ab2cc1292caf1cdc2ac5655869601d49a556538e725732429c3af05652096333822e875f20944294289843e0a241d782fcaca30fb421a564f8cd6199c3d9564d84da0a323d0c6d90bce1e82b25c3fb266516c62f385b0ac87211c97d9642ac9310741d482feac8f131427156458c0e)))) (q (q (ReplayFast.packedGroup 6 0x4fb69f680070ee55c9e96680a92d915c9603a824cae471d54192532da65a1b720a9c14b02a6008ab90c38b06ea2d22b8fd30308415c769618420ae371084b8cd2c303f55c5e1c4838b164558662f386d92c315c5600e8100ae2703ac634571189965b22b87d1df23aa1c548ec570d878a0edc1e587f0ae170f141db8322ae1303ec011570786460c94b82c04904615c0e296961aae030b840114853a6e2102442956ff8bea07c237cc5f507e622ec0f688b90df2052c01156fd8fb621eab7dc27b05955bc60f696f103dd1fc698887f107a15be620183ff18755bde0229542adeb21d49638f14ade701cc25f56f18086037ab77c1ef03da010c3b956eda606108a86fd0df21d2098c12b90072d624382b75c2e307a15ba6874877d21dd2fae5f584f91c315b9e46f882cadcb0f4498882790c855b76b6a8d5701da3092b6ac0eb01de3152b64c207259a01bc081556387e20c0cab156c5808e1182b5fc5f5239613dc0f756bb8e6e190ab5cc5370a92472ab5bc4f70a915ace05b811ca9d3130ca7484b8ad6301ac12456af815e09fab52c0ed0c0a07eab46d1b11cea4602b44c5491c26472ab2ecf5125dd596e18183d0acab0c0c15356278df61c82b0cc0c52c07148cb2355eb818a0462aeac2792af556d630181faab5b100c0fd559190ea204c27c558181da4b12abed4c117f523fe1ed85b111fe24441d5887d084155ce20983d0aadf428426d9192aabb5494734555386d2108aa92cdef07b65494aa95527808a549aaa9c4230712337aa9ec16f2a77180c0fc552d8da214dc97a951caa5721f479a552590ea4b1cb008e52aa3b1b44b2d55098d464752a63c5eb2d15530645885eb260e5a2aa55c6d323b152361e282a6a8f30a9c13a82d2a8d7213c4395461829e0fcc0f8545f87e607b2a2cc0ef1c81514e29d95b4a26f11f489b4efb89023bea0a1c035028550de25b95209d971a0c7654eb7890e3adaa19c6772da950a61f196a4a803015cb5d53ff891a5ae29fec0312d6d4f5e24b9428a7a31a5cab940f980be03e29dfc48727f9453e249914ea76b0174ab746f980121be27b0c6691ec14ece30196b285130e14144539587f258629a0c3df2c05214601388508a13128c284533f8912557299cc65f2af94c8e02b9590a63b00c4a8452f3807254ea934c0372a7945d6095952c83a3011ca19412383a2048a3e6c1d10f991cbe3c7872e85bb084c16e4273842209ca3ffc2110ffd131e21e84c692070e344814ff787c63daa789c3e71e253fce03894c69ddb01b47764fe5807256027e7c06529813f2633596b09f7b1264a294fb9806e54927d5c1bb2ca93e7603495d483cb010c0f24f93881e50227c7c77d24d122ee0e988ba9173075445c42a38cce0a8a779c30d1de53b8e3348ee29f170134a954f8787de59727c2c5f72d113dfe03c931c9ef70134a004f73881e5a527b7c5db0a6618427b5c5e92d5d3da62f4841f26065aba7b3c1ef2d56037a36bc6d50dad3d8622c85f52d193d662f2968a89f317a427c4f5587ee589a79ac38b08450dc61b884229e3f07ecaed811a9e3713142f085b69e2f05fc209835c9e2b0f6cb004f138bd60782786c1190fe61fd496088992bfe07ea782c6ed02b913e606181e085470114151823489d713ac27c85d49df700b432586751df6023c3f187e126624e6c229858f2d853bee33a802d0c9616942cd951d08a5050e2b082fb02853bce09395ac9ddf015c8ba4eed895a50aa773d36325e53b8e02584609db312d4a554ed1807219642294ecf80d204940dc819c9d974474a1b95509d87198ca2c4ebf9d4e042c7634eb780ca4ff2756c00726b13a7e9da823e9d370a040404e8b9e5a11fc7984e758cb200e473a491380ca244a73fc0390cb24e6273cc01727a139d69cf932527311f9673a81af0fca20ba73ac6592aa535ee28693b29007192c9cf445da6821e7a1e0c04508b9009679e834f004a200c61083c11cfe35ec78a8e718f4639b621987b89af751ac4018c21078235ec12a8f870ef23e2a6bdcf691ed534f679082551e490f06a358d3d0df6308414d8f77000e0f2c1e0885b2db934f62698c211006196c7c28f551fee096414d8fa32d621de47f94a23809a3dda401c803069e196c35686330eaa1e8c7514803869e196ca3493d71d3d009679e834f1d5a34f4333829b2d6200944018e930f063a6a401cf3904ba3c92012cf3d1a7a199c14d822f05d63ab4b588f77009a01240038045043a0d3c2e485cf1dce5b4ca2f8583004a35ec4018ed91d863b8c76884a31446514a6bdcf170efa3c7a401c8030ae23f947de8f050c9656ec511d3392949200e5198a231e0a200c75f4a2394461df477d4a2390061df475b480380a6029c9918fb10f063ee2012c5c90b9e160c0128e8b1cea39b473c8e711d3e10e4a52855f0242029c02d85711006288c3e14d3d869e39ec1a78f071d9e35ec00380711d963bb40858d3d1d6d3bb6756834f1e0e3b9c7868ecf1af601e47e1848d00e23b2c7b0802b0356556c78996c89af73ab41a78f071dce3c347678f61005606ac02a85c90b9e517c7f285831af63bb43f0808b08f6123498e8fc29ddb4e6ca21933f1f8535ee1a78f071d9e074c6bd8ecb0216043c75b8fd3054213dc0704ee783ae17242e781d500ea4d3c1a5932f0afe0682767c2631e413ab61a78ead1d0f) (ReplayFast.packedGroup 6 0x43560c1963e9e535c5c651838d16a1358e72785a516f108ae1668cdf04560e442b9842708664d346b196670492512c03a8d6504063ca414d96d521bd3ca611584270722358cb33824900ea080c2b98433269a512c1f887ad062e5d8a6b1c22b084e0e446b1422b859a08aa61dc6350c761c225abc3791b8908ae1158cde9673103c21a422b96ae15cc3c883f1045607542078c3b1e52435416f8b3907a25e748c182912f4240a286ac3372f2240a2794d0d52ed201a41e288cd013208a401e975c98775de4115433786f20e345a4422b96ae15cc3c883f1187610ac19b82df04565e246a0941105220a641e896d31d7f3afc73d422b85be0fc41af975b2ed208ac794938d205250f408590a084575e6c1159798866f5e7c11b824b2cee599c12496b10d1601d419b4c3b87e210d45ab83bd081630ecb338d412dba5ca43c490e896af2d5c2078cdf2316371416f8b391e2d462e1968d650472399c8c5971b0d460de48cc518b8c4e092c8c5571b8472512cbbd534d87e21d4c37487ac96af5cc4bd5842b1b8a337c63682df0ae61e441f88d65147e399c07586a316ae3504bc2978121d12d5e16f975b16ae060c0bc934d2e355eaeb9897aaaf5b1a1c1af57ab87e257746e24d418d163502b98cc6d065a337c6b280eb04720de4b9857978d0e5e5c3b641dd81860772bb8d03b2ee24532bd4c5c5019a02d2bbac3e709f115cebba85731bdd241e1f389068ae715cc21385730816371466f842b06f2468abc9d191066a468a2b9d7750ae637babc8c08516f915ce1668572aeb70b7c1ae574187ce17acba05713810a39ea803c20700de4b32802c099119a00f40f44d45a7de080a6a0c6ad07e23502621c755064508ae11594688ae75e448029565299a5dd41f897131a8a328cbad82df07260d2c5a880852f2640e48168e7b1cfa40542b983d11bce5a8c62182c901d6401abc9cd4521aa310cbc980eb0f7643c2badcca31a8a08dc124966700ea080c62180eb1d925e14ab1975aae270e44219824b0492599c3458075040643c48ea8cdf0d465c4abb7d76f20b54016bc8900507220b4a802ccdf2f220b4c6b1c4331ea210cc8c88f532ac6460412b825523aa40ec35984b7096a12bc8e591b1237e196401c94531ac608e46e04d41845619741914b3985be2ce41b082030d2a01c41264b3983aa0b7c1f8817f031e5da49c2941105220f4473e8f2b04ca3cea19bc33716723504042837720510cde6e296d5200a5cc419b90eea69b07647928f4101fe0abc7634c3ba69a350461d8b4901d602141c690e320525e4e03397a901314d361bc9793230608e459c808502ca40a489d8069269a5da2b1ec3e7120e206cb1e57a9801203fabc9d79318495e9e03393eeaf3f3714bcf8b39184a0214bd2c37702ca44ec814941fa83e01a404c579faf3e460c1bb8b7caf4715642ea57a184aa45c2bcfc2391b895e76bcd829107a239f412c8f26af375e6c12f825922dd5e6e813825320495e66bcc825b04b240c2bccd18904ca409abcbc62b0d59462e387918b2f2b1c0c720579384725deabc8d55d07e25e3e3db8434a1b70b841e850d5a9a6080a802d00521aa099486d576987e201a4bb48098af1b489482d825f23e95e2e130916eaf130fc4a76976984525da2bc3c23906ee4132bc2d6d31d8d5e0e034819caf030b241e8571b87e20f44b8d815127b14e3679490e307a201bc9c6577f80d637e2bbec06b28cd5dee1bc9182aef3103c1f88434aeef004406e577588325572bb9c085198d5dc6a0f9516a67b59dc99e824900ea1612bb7d04b04ae422abb6c3ff06e6107abb5c0ed0c0a3c7abb4c03d06411e761ed879caec75b7486f575783020712b65c3931da9598e363828caa4b14b4a92565d8a4638f2710c5371c415496b5280ed10953c3629b85e11e1909ae135814f2a4a59ec7344bdbad96598a135d5252eae2f6c16f9763082239a41fa87bf2cba2fec69a8e671ca60f640608f591ea2205c1e8884904d60a3436386d502ba38aabb2c0251d4e2e8c0618cbaaec70b44aae87bf07ea3c145fd8d651c565ae61ec84012d135c7c27c5455a8aa13e25edc2d52a4a39a43df83f51e0a5a245fb96b917b55a26a9297651cd20fd43df8f0506d25a24bb15765aeca5d9e3df91a2aecb0dd46e2576387b2370471383ff299613e2bb0c549232d5d761f8975cab2338acac884228dfb030c959427184e21bf4159575f8a5a0462baec2a70f460c9abadd0df2bee4382bacc3bf054d5d5e3c88e68aeab38fc43992c12d495d4e1ec84f8aea316ec2c0574f9ea64c42ba6c06700de070aba5c4032d492e3e5c78c18aafb55f47334b8f98d253045c74bc59b8253045e2574984f60f420a2c18508de16120a0c87325825d22001c14500060502ba4d6a51c815d1e2dd85cb0a0d5d161c48422ae87086cb8057418f3e4c1c78956398b7258e2b9fc79504f20f42b9ed6fd023553de0be94f6adeb0f6cb7a8420ae77019c04e5713ae26358ab7fc0d92dfd5ce6b8f8906ae370fc41e8832104524f62982c6032e35212e98288228fb71f6c42552c3a58607e2a82c1cb2a0a0712b9bc40903f55cd60eb82e1257d5cce2f583e72e5a077ab84c0fd2e1158662d888712c315cbe1bb972eab6b03ac20495b4ae63438cb339182ae5f08e48c1572da60e4b8ab95c849102d5ca608296dd21c5)) (q (ReplayFast.packedGroup 6 0x9ec15c80db259a080c005800727d5358e86f815daec610cc11597552f5e2c8c07083f502ba40ec6b184f716ce14b48e557639bd62c8c1fa8113082a5d5464c822b01c217cc0ea87912f5e38a481481b716ce14b48cb84f70f660c34bce911eaeab37ac08984152d2a0e5c3b78b57234237b66e28d078eca397a5abcb5719bd15ce1cf90a082272c8c0898b9d0456328c2b94cc78a9237b48534c0b9a0e03045e641138226302c5918cc72df3416cb6f48dd899e0fd43c8879705520bac18696a90f464d741e891712336460c15c82bb0ca6438c8ce805d0d7219f411f883511ba4d8c36d82250e2e00e48cb84f523255b7e3df8623234559762a48ded232d331e05b85739816044c82d8cc72df215ca663cdef0227044c663822b16462e746dccca32f61331e5918113173a302c1158c991623328c85041139646044c58884330c452c461158c0b0226358cbd780b7162210cc81d41139646302c1fa8c99198e044c6dc8dc4998f02dc605822b2f5e40a458881b69817437c1158b23072e5974b3e8dc51cce328c8508cc706f2302a663d0a12f720de4663565d816e37147338e412f7231b2adcc1a1038538a6ba48e289b830f5c1464b11af562d9cbdc8b11010a302a089c1131b8155f60038154934b0fd4bbc87b29297252c1c689a4aabb4e2cbdf4e6587ea003c95e832500920c8a714d6df2b7137b6709965d1c4d370e008800701bd36e66368b7d19be390404297c69a67007400780da96f300eca904b239cd22de46f58b2304562d241f483970f6e55f45bd8b7d2ec640ea5bdc41516f531ae0608bfa96f32de4aae4bc58082140a5bdd00501fa01a41014b2396462f146f6826b16f631ac1158d3307ae100c1c59755083531760dc8c19af7e00fc1904bc587d237ac2068bc507225e3a5e2cb2318d6370c5e283972ed23994be38e3e978b2c8c6e1822b1a66399466e8bc506f23064a588e290dea1b548cd4c199646370c7328c6b04563504bdc8e3e978b33746e18c6b16f65da4bd24b23964655725c7c47b1fc92c8e1f48b23072237ac208978e969308ac16a4b23aaba2f141cb8b23169216946dc4b23978a0e5c5918b110b4a3172591cbc508662f141158397171e30641f481130da6476437a96bf164614b40b28b672ee1306611583972f5a3062b90c0e11a264282b32c65d0eaa4d1e31986ac978b2de45e287bd2346416e82d97211b4d416e6f7837316f92de66f583e9081a5e3a089cb79036e044a5e2d0df1bd610343db9668971f08ac5e28b8e99fb096c82d4c6988da13025b3d77316cd208613d80cf2a191e6e1ff841a88f30a0c3cd41b796f2021466d411399b631a471e840702ca5bac30280ed10425c5c08984790a4602dc0db97c31c4d2f1667e8bc49a37198432e832699fb328c72097b91ccd306660c8cfd1a624d1cbe28d1aaafb55f469a4b2396222d245918b6716f25bac36986a30a5a599441157c78c0a5f16076852d2e2d5f0e2fa813103e1044e08995db03e95f0633186f0a80f0f9436988f9280e1e6a64cc33719320dec59157bf86425e0411857bd80ce4f6abddc6670de14ede3ca93b691ef213447b57b981da14b442596eaaf6f18c437857b5831e062401156eb880e5a92813c7932dd54096818902704ae409294ac0070205344e94a8bad0186344abd9c0090131188e3118f84af6310cc8595769aed22deabd7c8cd0076004406d57ad965e021463c57ab9692021464c57a180d223325edcbdb2f094a560609294af3f1d043e2579d97f62df409c8e52af231cc43ea8754af13155c2ea578587ae10823efc70301de1f7aadcd7812b720c82bc0c3210cd60c92bbdc7fd023955ce16f957290a709b442955eb8a4657aabbcc3230cce5c1abbbc3e52c015da60428cdcaecb17142c05763810a337abaed5db02255cc601e81549e1b03ac786437780de065a0dbc377010a06dab96c8ef0f355166a2c8d64ae274c0c79a56d588424c0c5f5567791de1082b1ec8ef25c5462e26a8fe4a0ab103c966503d827258f2774c6930ed937ae11582ce90a71c0c42947c98f92023a6efd72d298d2f165e28cfc971f2e3c6354dd3881231b26a0cd3301822fe2651cbfb018234d25aed04d207a098482a4b51af3240a48c1825d23311d4e07781188c470c64b3d457397f60f6420f8875102607842f28e528a9b1c548ce422b845615cc3c88d410ea6188c36386ed05360a84169976525de0e7c1358ca3179a37ac6e986a30a6e030c84e90a72152153425b8c212006095484f475387e259ec18c971a8c4735041b4822b0ae61e443cb83f105020bacb6a82a904ea462c1cf832d25de170479e87b306321d4c18b8ee9054e3c843298035044e20a441692d911be2d44211887510262d7426786df0c461ae47a082c127463c947ad823c96bb4f745ae803b17465c4c5834b5196a2377c5e652b1a56204725f5c5e52ced2d761ec8b5d0bca2faab94c8cd00765dda6efc1391bbd3ca62b0878a9a8335041158f2904565d9a5aec3d917d6077c27c813916b95c6e2fb8b9d05421eca6a0d6d5045615cc1358ca31a82369c1bc9766ae2f101c78f56dd84aa460a6a0cdeb19461e441f882df08224bbc2e080250d8e1ecc3a986a31e723504bd686acadab08ac16956d38bca0f64b3bc13903bd4e3612b9182a69b02d42de87b2a31708ac86fc26b1bdd) (q (ReplayFast.packedGroup 6 0x369a17fc85905fd56467c296412c954fde9d1868527ed20563a68814aa5b060c1228362a957503caf381e8a8b30d4c9ae53df87b64b129ddceef277614229a0c66b0ead4b2696496891b354b263a597ce8fcb00b43f24a39adf228e4321529580de066207fc0ff06ed431e069814d03d123e61aa88f8a0231d3c09e90109e3f019cbd981009e1b00ec9ef4e7980124a526f6c009000e04026e9c03f0131350669e8e7a81ff006400980fe99474be4b5d85d4947339e400e80fe91f304ac431c73905d120fe2a490c68fef101c43147c38f324b24b0d475dacf6051cbd296988b5f198c3ae42b58bea0534bd54221908e23e20b0c3db06d6583c47793a08283044c6ce8cdf056a31b40b08def07aa100c1be814083eb5acc5ce416387ee5bfa0b0c2b518da399c6a083ed194637b4b258f050d8e38ac0b082cd173a57747298d65016e5e3c78641619e0a38acb2586c7059a044c6ce8cdf16fa021429b8c6d147228f46b28dd301d63c7c08d85b50b5e1fcc3fa87f72582226441f81f509ba138c0b18161006602ec3e1888107061a8c2d285ab04d208842294ded9cd2328c6a08e670226367466f83e10d4654b4bd84d41856a31b473381131b3a2fec1ef8ded1a823c14715853709f2030c40b87f9023203b47204d41822636746a08d349bdb37b45fd42b5a9564d049ca94ab2682044c6ce8cdf056a37bc1be83d51cce39a42118875258e5f0a9a0c1131b3a337c15a8def06fa0f54a558bfb1bda3c14ac84ded82263674734938d1ca50ad6a558e6719be044c6ce82b5272a37fc7348e2b07c2242e351952c856b52ac73381131b3a2fec1ef82b51e0a38ac29b84f90186205c3fc8119059a516215acbfb081e52ac1f58e6719be044c6ce8e69086a17ac1b482b50d461d2c485890f0fae20643c5934116fa3dccaee8deca9570b54651cca30226367466f8d35043e399c1f68e410a5a5f2cb2594ab173a5adc8bb57cb8226367466f8d351cce0a247344ca399be34d40898d9d043e328cbe557d581864ac427c57d381d63c7abe8ccdb043e34c2be7c7491b155f36b3884349a835f3466f8113043e35041f79181295757c441287ac9a83337c10f811323025f2c41294ab1a815f3666f811317ee34c4060821f2f9742cca079180af9302dc5ce57c5857e5a62be1d51d2f6337fc71557ad87aa0bfabd5c0d503d55e96b559708af430f54210579d87b61e7a9d3c693274d5e6635a91e2ae231714b88578f880e3712bbcc26d07ba20023edc7db0519183630685d4aee759ecb5581589e0b0fe4782577186fe5bb49a05455a8aa5a92bb4c3f907a15d9e1c08422aec719a43ad57558cce1bba40ac3df102a3172b90c0d1054d5be600d801501fd1c0638096df8d3a1c82b6ec0190026040a471c83b11c50cf61b6833cad131d347284b7b87ce2dea0a0c141083d597639d855705d1593616c82fcac6318dc31e8708aa7b006400580dcaa6b006406e53eb8e9e178c09d961ca76f0f6421053b387b25a229c6cc5d260e583a6dccdb91ac9205609e8814a1bf0b941b04b118bd62c4282dc7fb0845400e246868325d53dae07693b29ccb1b1c39f87b29c53211cb314deb8bd2580a6f3c6890c8536e6bca8e669b4f5934b958f6a9ac71cc4b4f876c9a270e0420f4cc78cc208ca64cc2b729f50ad63888d9c85630ad41d582b098d7197435686330ead2c46588871098bb0f7c2f2813d03bd302e2f5813d2c612deebba93072a392d9e203953c96af189c3ab4b49809a54d2431c16f0c060cf443181f8964719743ab4815902a0bfa588c90f10324d024d2c00b0026026246ec0452a9d15ce25685808457006c00680dc82272c8c089857304560da41c896de845708ac59185731bd6044c46e82d492974e348cc48ddacf60b7c2fb89a52d520fd4208879103a60f4413d8f6702964edc98896ab173a59f4135935d2eb6252c46e917123060954bd0902892975d6c16f835f12964af4011868700d25e6466f4573822608ac2b9883387220b522b9c22b05aa20cc1158deb16461e441fa811305be10442b98435162217cc4d287a31692075c2e985071f164ef41904b4985be17cc3c883f5082215cc98893b707a24d7415c835f2eb6557400580071cca1da40cc92cd0b8a141428384570a952c4659183f51bd6044c208822b0f220b7c2b98b56906708ac6f58b230f220fd408982df082215cc4198b1119463a9a588cb230456044c16f85f3134a37ac1fa84110f224d741af975b1cce061c62e943119be1a8cbcc91989067044c1158deb16461e441fa82df082215cc5a4841903460cb415482eb1a265c8475383d126ba0aec15c975b213e42b48488c5d00ba19f4801824304b220ca2b9c1b701b6076471441b7808a010c190415d81c242ca089cb2302ba59f4b7c8b2302ba37ac089841504d610cc5918deb022610540ae826b07ea59f464c8b9d2cf617dc0ea8791045659745bd9029036e2d9c296919709ee1ecc18696a911ba4d74b6e917084d70fd4311843482bb2c44135905b02ba08ac651857284d72c440ae8deb02261054115969504d6379c3b78da718161d948584b578456344c6634b1184562c440ae8db896232d5c64c815d04562c425abc15d04560e5c69a8b5718d642820aec15d1ac6416c591822b01c217cc6f58113082a07541fa87910f7e1ebcbb3830707a2) (ReplayFast.packedGroup 6 0x512c7f68ffd1f122db4a219587112e3e9c41d809384b2024a7f6c7910aba387c3688e5896db171c23185cd0afe01f43c88ffd1ffe3c0c2b687b90abe06c45b6843303953c0619a8fb71fda3fec01686512886223c998858724d23fd4ad58f00b13337f43818e0eb12b6254c4bc4b70d65625633098951d3a1ab434387791d416256330986ab1271e543c886eeb12317442df97bb2dee141ac32c7910f6d61762e885bf0a020f0427f4335866a6194c2e95771f8961962459864b0bb0cd423d959930b96196abb8f3a866b11ec19a91fb30c9622e2e885bf144660bc282433589466224c458fb30b8e110c10a85bf0f2a17441e7866d274e3f9cb628f8116920cd43bc8fe2866b0bacad583171dfa3e7c0d882590669623e3bf87771f2a4d047dd46dd8d721c5436e5865b1166194746588b892e622ac46c83b0485622ec4484991d2a11ec8fd5889842a19846f358878f1262163c18fa6b107130c9ac5881805a4822b62c7950f26110cb62587f911a1192c3ec31f05450d6e3c9869506b61dd2c3dc4430f2a17441e785c70b7e08543be8f8d274e19ac3c18f889dd31e4c7745879a6823a72a2ec7831f75126e325849b28b961de3c18fccb0b71e54c2d53418f261e449a0543f8fc24e6ca1f93c4a6830c5c9a05491a9224f126f3c7950f26110c6f35875899e61ce02282990ee561c63ca85d1079e171c2df8fbf1f5e61be22193a6a95f52bca2e586d8f123caac35c7930f221d52b60c04d2d8161a6bdd8fc690cf009c088808c871f136c9cf4335812620dc43383350f220e3c20c87b91fd55eee3ca87912f75619e3ca93c6af770a6cbdd586588f65662ad1c49b2b45618e9988fbcb0c316043b7585f9fb61dfc7cd585d8916125c7d7585b8d1e1c4ac2cc6270ed5615e3ca8793042a11043368642b0ab193c2ae84d50899614e3c28feeb0a319d433b8f7cb09f1e243be8fa88c93192c3248fbab04b56642a295a6a3cf0fbcc124af580d6479a56ad84f15ea1b6456a584f8daa1b4c56b584d87da07a2c25c3092b996126330829b045d611e38b86b9050e1b72c22c315281d3a7e33b8e9eb0874094131825d22dd0ace1d282b2b07f14f4075983eb083100c2ff84e490a703d4429445d87ca1b4c22e583f8bfe1774b91583d81da14acb9e583b86ea1e6ac1cc609081e081ac1bc02d0ca2114a46ec31711b960d61298ecaa92b01a401e9494af1b4d8cabf482b905655fa809c1b50366404a825d78d04b2094c825583389921412c18c32d25b2512204dc06701355b5e01596d6b05f0a647c556f785325bdac16c567278960ae25b86aea78b1a0c9e25183a2e2460c12a9028afa300e411351f7a40215748fb5069ae3e4ab26ccd7d11b31417682e855d20d1414e1299052b053349436c8e1aa08f60a4823906504a6415ac14d82904be09648f75829a3fa095490f557d802655f2c13c3e92ff210d263ec6d518f91eb61f787acb04b1ed43d7565587e20f14b2a582387b61b4cb169784b043177c539581f86d61072238c68908e155ee370957ab03b1efc782581b87be077ac0cc0712709605e116822f000e189ca33571b87f25c6a0eec5e903b93bee02c8efaa7ff00ac9ff41fd880e07f2177c03505dd101612e8404ab970974ae5565f8bde597a8b9c06f22e5590e1ee9642a99f018ca6748098872202222ec5dd08b960361ec980cb02b10041ff8d42b0270c8cac58320b02317fc60754f9842e53e2c07c59d17196036a6581e0aa8f0524aa3580b92e21d244bc58098bfe17ec6335807a60e16c2c02c075217523f620188fcae6f03acb9b58039dc65c2a23bc07708ed6006008800701b5207640e8610ad8b1a5c32144fd89fa5b12bffd34f0afd5ff61f181deaff70fd43d957f9877a0ecc19157f78032002c06f57f58bee1ecabf9c0af07a155ce0ea9572afe3111c31f86350eda15fabf7c15303d95fb6023845e8b13111c31f86350eda1622bf5c3d903c1551e2ab9546afd3176c2ec8ad0afcf061cbad4f678bee2e740548f66a85b4cdc19146f78cc650b437b57e5ae0e18cc3aa57e38cba198419157e18bba17646f14f6987c63da2befc5930b3a3932beed03d1c3d5f6e1fa92bd0f655f662f984feafaf0b841e482e32f455f3e5d896b4970b030c5c2554785c2551abe5c4030841252e4a59170adcb0fc4b7257c38bba177c2ec8beeaf673b8c19157b18cca1162b62c6652d895a1e1f89686acb700f41944bb187b20f5c1ed8bb0a43b438c8cb810d214141162d49044a3f701b48f3c03f0139207640e81f8971703140608b8aa0c7100cb8c50458b2616745b6503f861e596a58ccb1906ea2c6a5aed04520c640fc12b826316b9418e822826504b62d7281fd03f04ba479a822d04520c6094c12f8b5ca0c7487412a9062a08b47ec8f6825920895eae1708149025d5e960c08580af1f0fcc0e99701a6225c041e84acb8b3a169c56556858c66189c3aa4c43842a086c6214b0d8b5216745865423a8465a12bc0c59d18c159de1ed96770f39310e320862f18854c0678a83db26012c862ce8b20ae7b17fc20197238c2220740fd4b4f8b522d3ab7fc5dd0bb6176470e4c4b8b3a312a5a7c59d169d5aee19287312d6f5e04b9156b387ae0f6c5525689ae7a108ab20c013000e056a0fec60302de07f2981cff726065e126d3c63f0c5a1d6a42cc0c70daa))))) (q (q (q (ReplayFast.packedGroup 6 0x3f447be86b90e4e083c3e2491f897a3e5c48f86870f023f4248fc4bd1f2e198465587950f260854321891f0cc212f47d798912a4e268c26d8eb2923f08543c987950cc2190c25e8faf04b23df4c48947b2a4e3b5c75984db0216247a346c09331123cea1a6c7911cd9024e25e8093069a3ebcc338fb6869b024c5e8834d0d191dfe0348d3e8d1b1e5460f8c89278e3a621a6c093097a0d347e5802d097a0cd43ca8f011efa61445558f970efe3f44346870b055206d49754aab897a4d04c3b434d81260d349a098670f063fd23a1c25d00ae3a7a1a6c09330ce1e247d2409397a20d3460f8aab0ce632ac38a87431a924cc47258cab0c8e12f419a82151cee099435488d511b24b641b28cbd1f7619acb62987101263de265ec647066a0e3c19a802d1006133c13281b510fe5004ad18053197a3af4c398ee4997b085433595ab197939de7ca8fa710fe56ac77a4e4b97a232ac60f834d15561d0c6a493310f0a3ef47ca4d498ce61c543238335042a235c354943304ca3dd4b62866b31091d0e74487851f1a3a721a6cc1f155632ac38a8647066a352446b88d526624b649a0834d0e863a3474e838f1f7239bc7258e768e874d049988cab0c8e0cd43a193231ef23e241c78fb91d563bc4725c29930891d0e65586fb2662392c33986b90c8e0cd4752820f04ba015c120832d0e853a967bc8ecd071e01cc9f78eaa9c97191c19a83cd07860aa41658eef1ef20e3c0168eab30ea200a6fac2a91ddd1d0e9988cab0c8e0cd43be93411dd23efc7fe8439306e1d0c3124d49a68232ac19a877d0f063a747fe943328863e2260fc4bd1e652aae25e8c8915561e247cb4aab897a028cc3b420b807e1bec19a83cd0b8e0f0c57a973b013a3df476b82cb00d20abc6a48aab041603b460f434d8b8e173434b949700f24cbc1a68583268532f6b628ef0995712f46559868996f4f547e54cabb11232acbdd8fdc99575eec3c18f8d1fdd322625691fa98e7623cc384bd1897a3f04c448fd517a212f47e098891faa110c3ca85d1079e171c2df82150cd64e9c9a0985e97a31e0c7ec4649a65a0e3a25ec4bd0c923cda25ec79517a24f545e88f2f097a135426b864930ba35dc75d93152a4d12f65e88f2f0c92617425e8d771fba4f0c7808f810ca20cd476d93152a02549c4478eb926620e3a25ec64930ba118c19a84bd097237d225ecbd11e021924c2e8d77097a1e4438d8f831fe2096c7368fa097a33d0c324985d1aee142c797864930ba3cfc26a8e148a87136408685428e271c4c7db464f80be1434a7944bd9e5e1924c2e8c730c9e12f43308caa897b31cc25e80370c92617419a8791197a19ac725867517a23f642b18cd1196e1b44a7e4bd1a4122f446444e4b9faa3f8c26a8563196d32f6639864930ba32f43278fd4997b31cc324985d1956135438d8cbc995731cc324985d2a4e3ad426d8cc098e71924c2e87950f2231ccbaa8fd698e712f4324985d1f1a31cc6558d771d5e3f72655c4d7196e158c7f78e4b09a63f8a639c64930ba3e3425e8c7309ae32dc2b197bb1fdd31ce25e864930ba3e3433a833518e6158c65b94fd0a6e2a4a644c6750e365272639cfef07823af2327c4d5198112f632795ab0c92617423183350f2232247ec8ef918e63ad475284bd19553a96ad58fd90f223bfc7528fd69dff1984c494c738c920f046398fd6995732ac3a48cb098e71924c2e8463066a1e44a9382990cc212f46588ca90db231ca77ccc890c9e0124324985d1df23ad414c822d2826053c0704ef999121924c2e864f1aee3f5cad58fd90f223a9626d8cbf0e9232da1c7c033071d35de3ca87912ea932263278d7709aa135c7528c889d5f1984a938eba9d4b012433095271eee3aea644c4d709aa56ac6448ea52b560f047d098531fb93a967578ebd0f0a3ae2644d5ab0c92118c19a879116da0c543338fef19123fec25e4e4b9fea142c65a4d778c9235da327c6491df2193c6bbd85d1981193e26a84d71dfe0f0475246499f1a5614a2e95850c92193c23183351df635dc7258cab097e00fc7fd87830cea3c0c43f888127364474a8b8f1c9c9715742af8e9d1ff63c0a6bbd8872b0919263278e4b1f66118c32484bf066a1e447c68fe3263e1e1c2ae87791aee3e7c7f383152799392e32484630f26171c2e687830efa3e3474e8ffd04ba4bfc7c446499f1a193c3248fb31fc6392c77ec7871f3d392e2ae865508c60cd42e387910b9a3fec77e9269110e201cb5e85811e3215bca52874b1c955af601f95168c9300fc19a86750c921e0c7dd96bd223a3c74a8b9886ad7b0cd4447933124d258867818ffb0f123e9a767c32d0ace3b3aac2c64f1e75510e3c986952d794f367d98efd1f72158c44092d92736510c33886950d1a3e047f08065278a4f3c2b393cd0edd510e3c9876b0eda159c1a693c51f014f3619682430e06395a644ccb119561d3c6444ffb807e0c540df8fed934a05627c6c66b30d53c063ca93cc96db0124ac2464fb12a198421d87912f764e8c356944b0ce21a1c780986b1fda1ae45b6864f1ff63efc7fe8f8d0aba3ef41078e552f3e2202327c6510c9e3eea7fdc5c708c61734343857f0ada39827f6cfef0ef2475a5b6c66130d66254bdd93a30d5a1a1c78086712896624421d86b916da3eec7bc8fbf0c9e083ca2187272c412db633086ad0d0e) (ReplayFast.packedGroup 6 0x17524b3c4152d291d062dc81ec8d57003c00b847b013a110422186ab0e8224a624684a3093249b240ec47f091641c2355c62d0c6a11ec22186ab08fe2072355c62d0c6a11ec220844320da122c3559070922b125c83d481d892e1aac83d42a58bfe101c40e41eb868a1e5c31d862d125207ac2f685f10dde259c4ba86d1238614844b641eb92521e5c1a28915144e18ec31a861927c21c243038e4b03d60a9450091dc83d718ec31a87090886110425d91b903d6143c50590e483d718ec3168443143625b450a8717183e46dc7ce81ea854b2aac2b68a1483d707ac15281ec955714342858a0b21d9289e22191b30c32181c72591c90ada28da505c0172e2928062858a20925324a448ac91513ed24a62a28a0b0f2e0d1449485450c7618b43778a010da2291a508c63b0c6a1c242218017088a111c00e892b0baa46fc8ef86090a2204048784a01a3b23cfc495492983a618b431f980b0eaa3d1248ac443088224545008e8b125128062218f3309021d0479d4929925224ac2218741155524ae22284470c2618542ea4929922a110c23f91be922b39b42218441090a46921a2c345088611043a08915234a122c8d44915868a11fc1a287410886125c8da474188f618d431686aa8dff382448345fbb00e3fda280c3932fcd10de204983e868b10dc495834513ee14042fd8a00868b35341a245fb92522dec5134563882a081a21bce1b0bd617ec1a28e1b118e232440992c70ac623cc78992e32d9e0e3c32a8881144e1b245138a11122a10dc3a087c50dfe5b7a737c0c32bf10d1670d8e6d068a1e5c3db45fb8bf61842736ce6d068a110430986151e5e3cb497c4e6d8882469a725c6350c7e1daa280c5450a01386e4fb851d144b110422184b913a718d431686ac925724ac9c68a248a0317b4280492b9256044c4e945fb8bf217fc2fd96ad08865fc40c9899a8bf717f42fd8a149c134c1cb67456390264b1c483856325c535de39f81312e65140622284412d4e140436380b72e8135362ae855f2e650d1622091b0867f0d1419f4d498c4e18c43794d3f827604dc5d04b9799162e5c09c8b16997b01aca54408d80a6043c250808c995b01546564cb78c9a1aa2656c02b0352097c0474cab814e042c07c4ca98c12186a3cfc3e50da617743cf4c7380824b721c7c651071d307e60f913f0ae246f260fc56f0ada452a5e8d1c90f02465a555caab2382122c8d94aab893a12148da49a388fa50ec8c549098e2e1ae4484491f896a548a393c72719b61a8465647278d461a9c70444bd8072114a19ac5ef23cd082e34988be8127082c19a809330ae2d243938f9b062e3f643c1877909791c9e3c08789097b3f6c3438fd4866b024c5a48727062e2aac19a98650d66268a19ac0930e4e2d2418b95ab30ae0cd425984b1094a12f404984b11556619448f4aab866a024c5a487272b560c5c5559365094a12c42599857097a1e2479d44bd9dea3e7c7448f97309e1a547ba850904ba12f2555c5c70b7e2816104861a93473eb448fc7891fd51c9e04998252b3212c479d87910f061edc7ff47139d4215b474746db9dfa3f8a346c3e72c5d1926254950e8a871e047f344bd8fc260c4a1f420b81261474c4595a68127024c28e820b00fa307cc4484bd09864d4225eccab183e6224105807d01261474c2e8335042a12f47d98f81005a194426a820f00ae4e7c440888b0fce150c04682591f3e4d047f186db1fc21a3433e86488db7110c3ca87930d1e4c54321468d9db63e041e683c31fc20b2c157850f1a9919267d986510872147403986491fc21ae43e287271fce1a4cc414649858e616a2a1cc1f3112082c049851d30ba043c0888edb30e63ae225eccab0416024c28e985d066a1e5438d8647097a3de412e94330e86235415492d90a861364758952730e6189c76993230e25150e60f9889041601f4049851d30ba0cd42618ca8897b024c655871b183e082c19a98812662235ca19987a8417082c25e98891d1e574c1408faf0cc2024c28e985d066a1e5410a8d772a4e3f1c759865109aa0e3c44288df0a861c5c65b45438f2a1e4ca3f8fcb0d0a2814321420b897a3ccc105854301261474c2e8f8d0f0635dc7f745438416024c28e985d1aee3f72105c20b0a863cec7978f430126135438d82150f261e54221868f0c8619ac34645438416110c3ca8793042a3a5474c868f0c92190a105c093066a1ae438b820b1d2a3a34323867309aa247c737914f291e220444288df10da1b6c2a18e7313463a144fec2bf2ac9268e7468439041e096c3e28e890e8261e22a1c7170a85247ea9386498cd61e0c74e420b84161924335891f28b9150e2878542923f1924335809309aa082c38b868d81261474c2e8e1b0aba157cb104649841600fc1188299097a0854639803f04620a042e38443042a16fc3ca85d1079e4e9c323809309aa1b744708889291e1df4760420b807e024c38b86b9066a3ecc32884d5041608c4a9382810c923ae2105c66b1fc6024c7d984d50ca210e435c851d30ba0cd42ae985513fa220410587c50cfa19e43c38f811fce53947cf420b8aba1e443a08e1c812712f45e880930d1a082c7e28c891d29082e33098891d1e12dc461820b1f951a360498cab097a0cd43468faf1f8a10e43288661123e561c9a08ef71f9a3ee444086ad0ce21a14343868b1f96)) (q (ReplayFast.packedGroup 6 0x3bfa77bc4151ded3c0e32e93369e030fb42f895df03da60e476d8f929dff0f6cb1684209dfb04c440989069df35bf408e4ef78c12502400782069deb4b049b84ef187b25b52774d4cb17d53b9e015825500ae4b6c12047398d0e1ce43214ee5812e02540114edb8152010c0074ed78932563a769d6ed2d153b362f7860907f607b4aef96ab2812081c054800e897b19642af84bc9d834724877810f207128061ed97ca91df0f6cb0088ef14011d1e32a84391cfe08943a386d68d231a44160833f04953afe32586730e2a136caab4ebd808e13f423086690f651af635e80ad0999003e00792ce9d73003cbf74eb5801e5b9274fc00f2fb539b600797429b4f003cb804d9f801e5e3a0a9c00f02a5360600797b49aff003ca7b475d801e1d7237cc00f0df135ee00797088fe3003c3f84d3f801e5c32699c00f1ea90646007819099eb003c95e4cf3801e4f62321c00f0c85008e0078022990f12548c54c3b8cee015c12f802b18760904643837b011d321e32694e30fc530ee02b864d04be00ac41a883926c60d941128387011d2e5e1508772962f015cae5897e948f1edc0a04a3f821e35ea51bc0492a7128beb7195ba944b1a0c0329453226e32da510ca21205a11fc8154a21893212348d249f78082116a4f9cdf906c209224f2c02b00aa023a4eec0931e450d6e04985670ada15bc7b6835b1e2127363c985c70b9a4bfcc2749c7824a06e401e8ee6938357cc2c049ad8b8e17347749860933f267c4a4986c934f269c4d68ceb0da233ca4d6c6d90da635fa4d3cd8119ea1b546cf499f8d663cea4cdc1b52005263632d86f091074c744418866930711fcc1a497f80ae5b5a4bac25700563bbc04082a926f125c6049825d04c63d5a4acc2af00ba3a7a4a4c34d1ea524ee71d8d610e063982499c7930d0e1daa497c03d2a4110962958424922f100c1ec85df11535c7c0f047e58a7a13923bac3c5076e0c8207cc0a701f118fe10f828a8c7744ec81481a5223d18d631a8b1b07022c5a31ac3870716321a316cd3f172d07ae27e97630f650086005941c801f003c010899b03d628fc49d8a2f0bb260f4510444387b260ea010c1eb147e00842218932801f003c4f9458984be1f92220c5bf0b8e1872007c00f12750d16042811a801f003c010c1eb088100762058774802f0e449bd400f868a0b340078635002e093400e862d0d5a26b401084332a1225fa010c6350c7618fc3168a390d5a39b49b9401d8ec23dcc2c489e4801f22a41a282cd0042005c007801d29f122a6454892f068a0b3448b89cc925f18d431f8f730ed5245e1a282cd0c7618d4316863f1472245c5238c3b125e43b248bc91701d62632497c703144122a61a286350c5a0b3435688a9133e271c35191d29247463c8ee82af21dd22a631a862d0d5a22a48e986a3135922a64d388a90b12248c8c748a9868a0b3431d86350c5a18fc51c892f21dd1dd61c89578868b07ac1a284408d575dbc12a8263246911164ee91808883252451f4345868a3dcc007862d046218d400b863f088203949c7969928ce1dd44f289ad22fe463c12982552342545c81c4441868a3dcc007862d04621aac31a863f08821dac222858913ca45fc8c789ad04aa095c81c982b23a516261ca817f06c5111631a80172f8a519a220cf730c6a005c31f801d02065a643ba89e521dd0d16355851d03d628fc2c488a9068a10341f78959086a18d431686ad147e14741a28d33088a110447a87a3257615224acc6350c5a1ab41ca84330c6a005ca33800f0c5a08c48c091d52322095c4d6458983d618d431686ad0c7e0fb44b885890f6e57744a9c76d0eed0d164a989750bfe0d144ac497f8c6a18ec31f862d147224bc878497187da1aac007801d173a17dcb3e80df09ee369c3d949338b2628da454c97112fe24ea1a2c5df068a22a4499497f92fe270473692b4923306f42c246ab944a1aac4fb4917922e24640768982922f03d407789169483100cbc24777a3ca47543bb91e292eb25d41a28a409d67100421049e593ca1d9451b485987c62162758c6a3219d39ce36a9428925f39cc497497988064eda4acc95908ba25e2757c16722813aae2ef83d9308126f62ee83db308125c62ef85d912e126563a69648926724ccb4d89bc929316a42ce894892a726544a94ea584aa45da750c391086926561a289949d3b1024be945898c5a18fc3aa44438886182c0c096a30b113a6629096469d1f23bcb5a4e8d87f607c2745d51d0da2243444e84e09d131efc0a047f785b20dbc3b287f69cef1a041214a4d87b658d250dc3e12c3d284630597a494030f6cbb649fb85be0e44205835c93bb40ec12a919093a75e6c8c149938abe464a4b6c0f5222524ae2e4861a90b7216c75f4923847227720f5c9d303d5111e303857e83d71aac4fb844703d62932223c441088612e422284470f2217bc491892f143624ac4c981d5140124ae00b801d03e603b40808ec71421248e31d8441088612e431a87090bde1e442a284bf124624ec50881d52da23b1c076899a924727ec4918791001e39dc49581d327ba25b47534e7793f618ec316970f0de60a849ca90b312db030c4b64e73932603ac4e34e6d933603ac4e64e4ba4c61e2494e4e1b8866187a704c2d91815353630385809557103cad74a278f221ee250ac609141717c430d4a018c12) (q (ReplayFast.packedGroup 6 0x1fec4bd479b8c1217bc3cd8618928307543c889408f37147430481d5131e17bc3c882190436186c3da89c50f360fe498683d112f60ff44f787fb87b2108443a88132ea6281a3cdc7b503aa1e441688f1d082a039498883d307ea20cc4f7897b137e1e6c06087fa938b07543c88219043608543d187a5054e4b5c1e8498f8bde1e44006801b01b608ac06e83f90dda1ed44c789c50412151431b801526b2003404e8a20938b08ac006801b01ba036c37687910bde1ed41fc898f0c32171430997d8931f58c4006801b01ba18dc10c80150c82086c27a898f0b92182430383d1020227bc3b583fd138a005431b93432392471487391b30ada144450949c5802a18dc9a1801b020258c44e290ed21de4394875856d0e2e28c24e2cea513770f6421089b990e64b047d9498f801a006c06e84f50c31261e791840f05520b4a4c2c6ed054d25be21587be90973f6c075884a92b725cc4ad895119d225a249ed05104ae41ea498c1bd0b0524961ec85e903bd1a362f793e085f70f9c2ee906905f659da1d4c3a90d1a25ec4928a4912de24f44988fef137d24c6498894387160dd44a14931842e085451a83b32eb624c44e2493d94920ea449e897a92df29241d4897b127a29244928d1d12f524c61ff8fcb03262782492c369075225ec4c3842287531a346bb897b07520e4c4b7836907b218bc3208755126228a42f5841f10ea204c96381df02623ba44dc92b7124924c631786410eaa1a346bb897b07520e4c4b7836907b2179420f88751026077c0988ee9130a26ec95b8930930b25ec3468d7707520da41c9930112df0ff4b4a896e87530da44d483d9075228a44ed83fd08065a544c743a987b226144ea8c5d102a204c1d495a4930b0f644ed938d07fa100cb4a89849aef35dc3468efd12f5273e1c08375139d3bf65248efd07fa100cb4a89969dfb17ac4d496769aef292410b868d18860eccbf3969512de25ec10a89c58bd60f642108d772ced26d606080c31369246e4e2898901d6246a68ec3f1146924f668e893d2e653ba610d8215294524ae2e0892a9aef1cfc43a8efd064d28d610d8215064635dc190468d92f61a3432086370ed6292451a8fe1042e086c1b4838106be3ba44eb4fe18bd6086410a8fef137e3fd440992c71e265b3c45580b70d8e3f844eb4ff587b221d4b5a89972c12166c4a74fef8bd63b4c49b468d8c8218dc3b5897b07b2086c10a8a49146a27847f785eb07fe1d94221980d0d1a276c43a873f0e96204c4eb890702620ca41f889bf050e45fa7f7c37513c1249649895fd12493f861f882a69d0b095c7424ee98766310a747c3db07023a3c45549df85b24faa3cec5dd0f39276eb1e841e93a30f64774498790ea204c4a796d3145525be20183ff130d25764ed930113bd251e2ee9676927b257449e894692bb25744b789d09d1b17dc7464fdb8bfe5cda68ec74b1a393f6624995569283103c1f79310927b250409e893c92df04dc4b74fb39f66265a7ebc5ed2c253f1ec219025231209548bc4fb78c6e18bc10b82152302464412b825523aa60ac81d42f5a302468c17a8fc68f37275c7db879b13c13f56369898092ef25dc36989569f9b03b4baf4fcb8806265a7e3c2f72e65257609c813b12b93f064ab80c512c53eee2a286168457003400d80db1e0a08aa7dbc9ef06d627827d9c9372d4a28727d7c5450c3d3e9eb1882ca9e47074c3c883fb26213aa623d9400935326a468e89d493531d2c52449a1935e1d2c4dd493f83a624fa419c9ab134220cc10b800d0436085400d89a901b6037c0e985f505aa102c1f6948306ba4c443bf979b1e5526a610b8215213a427c12990a0934320cc4d08ea91d4e3f0416a49a1801a006c06d82d503a618bc10b800d04320054320821b042a102c1f6839507220f4404c87911e463c9c73e875704aa3d1c4d0874b13513e56085903a906720cc4d54f17a0c6108a752c95101da25a268ec74913a120ce7d78832927f102c1f69310906724fc31b82170c82086c68e96a308263a947db88329d4b085c00680150436085478b4d1d927e3e9c419839505a925167529186906703140068015013220cc1d0840b085a25140428e7d1cf64c424a2c0b71a3a4ca44a2493f801a00547d989811f4e3eec04c893f010a39f473d8fc11f2a26ca7e0c40b085a4c427ddc393072a26bc4d9840307aa106c43992c12d4a26da7d9c217001a005410d82151f663c5e8c18f1701313ece20996a30c6e085c320821b1f663ede0bf876b06cd3ece0ea800d002a026449f80851cfa4c4421682d49f5f085c0068015043608541b4979b01323c5c0068015042a085cbcd809d016e006c7d7800d002a085410b979b013a006c1298261231212dc8c3810d020243827d7d16f04b645e425b91770202542a7d6c41105953e9e05b8217001a005410a801b1296460c04e84b7020248727cac41905a93e364ce80c112a9347649e80c1127d0cf616c833c8a33148428c4ad58a7a14ac68e4aa5818a030c5d94aa38f021de49314a9d95aa2a7455186d115493e262a4854b0962141a5b4cb690a7a14a452e4b6994ca14ac5b44f7d8a7a14ac62b4f79903a41b27bac011000e03727aac16f06de1d9420392e49e8b5b340fc4f438bd2030cc064f378f1a178c4214f2d88065c74b9b4f1d882a502278cc27d2af53c462ed84030db2) (ReplayFast.packedGroup 6 0x3d2c7a784a10fc2219c04790b1034627a40f290bb033a104c98844a1808e474c0e8903904aa00ac14284a7237a53bc8a5849f25b24e6c8a891731f9e4f3c05481a30552142c85891dd27fa2a3c8eb4405808e474c0e8903904aa015c32f94bb0fc24e6c9e7850b27464772142c04723a6074481c8255093e197c54681112fda42c20e8c0672965011e4e190b1015207448eb871b050a40e424e8067008e095c33b864d0d522354aaa8b6f23790a164e190b1015207448eb871b04ae19340728f491e9a00ac25094330e86235c46a82a926c64b640408225050a0a0c2028eb7237a01cc9f749c381ca3d247a689c32072015c25081112b2e2c5a4e1c2570c9a270c8de8065277e47741638789234228c66da91e494571e148f049c38082095ca2d84a923ba270cb1b91d6945347244c491dc94431a0c03289c7106a223c1208ecf27890c6e510878323c23f24af8831b0616468460c826520712886ad595e723c20c543c291a086273d2c7a787890f0647948d091e1014645fc12b918f143a4f443d283130d6928762198a1d21de54648ee91af08f646f4a4f888f2b264cc49b1828110fe263c89382eb2791287615f82d2942f1e243c191e52342478421980a305aa0b4c8bf8281057e284e9798e7f231e163c414939b278928363c491a0940f220c2c490b11db6449a4f5c06f00e6307a4f4c1b10356449c76d914a93cf0fecbfa47ab8cba196c3d549db872a1dba4ecc02d295d275601684992b8d273e24c95c8938b002c003819c9387136432982232dce611a4ddc0932a6d26e60498a36903b123440e46dd8c8e1b724dbc49130a926d6049958c9363024cab5473984361ce23bfc03d0efd26a67918ecc802f102c00b464f890e193a4c8c65b3125263e32c97d092870efc4a146bd81265512277c4ef0d79262e37295d4931312b4a78498781263d5a4c2c0931ec926060498f5e92e7024c740496f81263d8a4b4c0931ed9258e0498f708df352c437c495f87de597a4aec40117b5256e1f98eb8878f0f1cbeb49578126558a4aac0932ad12546049903e92870f3469f473d85ce1cf24a0c3811e2d058e1fd930d0dda03640b195ab28f124fe2ec8cd292370fecb5f964a8ff714ac29e8cc88f373bd4462475385ca05e4884470d875227ba157c7912ed1065e154863d0c6e1c3415791de803f27bc10b919107fa0ecc31b862f002a007c320821b042a0f6c4e4841508221db48f2875523c626a4621832906d204c420f88751026241c4bd814f032e453419d895c87a707ac3dc43718bd26032157c703143907ae49b894303d62502115c36b05b25eb20f5c2af173a02dc79181eb06e20f5c1578f2307f607ac1e9852b12de08aa1e9c2af1e4607ac4db896f27290dc61fe842110e64b041b883d3142e262c29e98410bb228321e9c3fd2d4a265a1b8c8790ff210543a942af92f60abc10c87910ff60dc420a821b03aa0f441fc8833001a006c06d83d31282085c2ef893f0df6427c0f0881310ea231c2118421084a0cc44ec46fb8bbe03043cd89b715aa0ffc2fe84e486e3250c4a0891b12a217fc4b4837112ae3a949624371816e25042ff89730a7a1fec10c821512b6258c1fc85db1ede0a9cb9e88c9119e1b1c07288f310fa1c7c4aa86fb06e227144af495792860f5c4ab83d303d61e4431b862f042e0854782896f26221ab47ae895492d3246c4b9894312a2100ca9289689237250c4a085df07b2246c48b81e11322204c46392af1315246e4a189410432085405b80c30182253c48d8988929f0f6420185ff1d561084086971892870abc4a0859d13d5246e4c083f913091fee15781eb0ff6607416847fb855e1fec48d89ee8ff71fec4f7494183d628ea157c9411e461034157422b973a18f4317822b272a5afc3794941855e1e44166800d0036036c1f7840d262218dc3178217042a3c847538f8d0d5a3d6a157c941132e250415789c92df203ac21590f0855f2504b7c83ef0f2218f431b821726221c2c4e48f251d8e0abc7a0422bac9608aa3a9ca3b143a27242958752927f25844d9969113d11e6e4af80c11361105e1ef84f883d724fc3cd8f2303d6253c20a841112860ff420b494f8f36253c4c389c8929f24fc0f5879b1e460ff44a7838b082f26e421141eb927e10643cd8f23131e07ac20a971b05a107ae49f879b131e07ac7918419082e5c6c41941eb8f363c8c208879b2cfe275c515893f0f3659fc32083fb131e17bc3d986c72cf62e7405b81eb1e460ff43a683d52cfe273c32086370eda04c410b8215233e46b48f0917d231a107c0df81bb0cb21a0443a903722920cecb218ee6927f24fc3da89ee927f27bc3cd83fb1e461e4431e86370c8224fc4a0840d0eda1c2cb7c89c2931f18bc320967f0eb5256e4da8fc0923710044e446fd8a6e1bf4ba9479b8f36263c3c8800d0432005410d89bb1236102c1f7966d07a2026442d491b802a006c0809631138a086410a883312b60fe415386ed1235271610b82191f59246e00a801b0202246c84880c3138a279a48dd631042e246c061909f215a0abc4e449bb8c8218dc3b69631002a006c3cd8101042e08644ea82cb07fa10344f789bb12f52756b18801500361e6c0808791138a27bc3da83ef1387085c7a890f123ca477c8c89311055e109cbc989c2938b58c400a801b02023f2c4dd895a8ff7)))) (q (q (ReplayFast.packedGroup 6 0x11c8de807726d5011e014800123a6011c8bf958723423d2c02581e5229626c48c7825900ae083c0da821502623d247a6843b091a0a148778edb001e42c4052802710a21f244cd95d70fc61f842b487eb25b25124198832f0f9a5664ad384b1099e472408880c901960f8c13683b0850b011c8bf800123a63d2c014804b03ca452c4d8918f0d061234ac391a104b2244c8ee86852dee4ce485891c9004e0a120f2c0290002474c023917f2b0e46840da807d1e96057c0e481e5237a24048c789b900e210120f2c0290002474c023917f2b0e4684253958b011b1e1c8f040478002474c02394652379011e015800123a601f4246804704aa097c8c791a128f61a2ca2390ef2672452c8e48ec1035612844da40478002474c246805908c600ac046918f008e452c60f81ab011e1f849cd846528f643bc28688672391011e046918f005200048e9848d005601f4a238075234206d402391e12b1612c48e4947b21de3b044da408d805200048e9865f009602348e484b108bd023601594ef0d06452c14290ef00de0792023c65700564ffc17b825f2b61000601482ef008e463c04691bd021211ec03e802908aa13c48e4850922fe0d2c5b6807100ea46848778ec12296193c44680008a13011c8c7808d237a19d4131802b050a43bc038834a89e3042423d802909ea13cc85891d709e245fc13193fd034606ac3c2914a89e313c427a810908aa011c8c7807d0052012c1a58b6d002601d40e492e702a9011e084866d08aa1424014804716da45fa023c0470fc24b6477782a90fc64d8c284825d0056020414091e508660b42336c2ef0051011e02b825d021211ec03e80290cda45fc015897f011e068c02381ab22960bbc3c2c125009613d427892e72715011e8e480471d8119b628480290cda2db2284c10908f600a48d08c3b22fe1e1428490b105325aa4515478580521f8496c94850f0a452c8f081251dc65aa46ff96c08a13009c754408d80f202321a5c02900963d2c1a5826504c646844aa917e86970d2c9f291dc869702348de867500fa042423d869b0052012c7a584c10f1246844aa917f0a1242c41a5914b0356447444689e48697085c014804b024a3eac1a58249055235ec65590ee8a1300a427a82ef9dc61362106d49f21dd0236084847b1e9612948e493e523ba19cc38c89bb22fe098c0158cb711b20d9404689fd21dd04fe76d90b0821300a4ac584d8817b0a04026d1d7285e479201ac4f52b5100a608491d3027e4684026810923a602f48de813f234205cc01a9039224e00a47a48f4d0c9a098c106918f00ae142417787e30fc2057c9b192d90386089412082eb065a0e6c21991e4841b04248e980352072098c32680bd237a04fc8d08173224e06c42518029265e01e48a581c327ca2c74ab2805523ba129415f91c91d82236a0b9c6770ce6463c8ee807927c904fe084878923a502f608491d3141a04248e99127006a40e405e804da2fe0134acd84d8817b0da402c867508c606c425180291e923d343268263011e1f8c3f091e526c64e6c21982252d8644741758c1f05de463c1a58398806b04248e991270082230c8bf864d11d623a48de86750f1246848f289c30866223c4498897100a4d8c406883b006a452c0de94bf073e463c1968257289100d601a820d0242018c0d3856f02e6533c19680a507320bac113813f050202f40ed80db2161270e08491d30cea010488e9517229524269a8918e91d3010425488e891d7010408491d308f6122c8de88e980da0272461c1091186474a0ffc10303fe5fca461ca0d0fa3028c26cc78323c112269a891bc850b122451f4109821243bc32f9127050a40e476c8041096a230c8de91dd0876017c33d851109b223aca1b90b1231e027401780a7041e01a48a58c1f02421f4226cd0ef1db246f432f84b51186477428891c9090a527c44888e909b242c40868ac889b34774877947316f2475c4918908850b0424893802903621364877865f050a23ac25888c328ca42c48ee91bd091a557a142d0ef00fa4724760849f050a26d6029808b0fc24e6ca80955b231e51048ee44d9a24e06c4014810921de014c03e84d9229601dc03a91bd231e123443391c91d825564a8048678cbe23ac25888c32162557c8ee44d9a24e06c4014810900fa057c0e1807d080a45fc250918f00f6095434484a7163a4ce424f91c8894343bc029807d0d1601e499c91bd183e4724760848d0a1a61fc0454405a1de5bdc858810b080a161460f8a60880b129cacc4109a24e0424003806700e601c481c91bd231e00a4202917f2a86331c4f5848d0e8622349e241099e9e3d2c250917f26d646f44da918f009a449c0e89039005206c42468f772dee550c66391d721620a0414b82910e861f8c3f087eb27364f1460f88672392044499f84d923ba032c16380a5021207fc6d3486789621aca3a1cf4b28024684ab0895689431284a3d918e894312848de956d03ca4722250c1d12072095432f81e5239223ac25890b10942475c111882925b23f3c15481030012117a250c4b126cd10160e8903904aa00ac0378073229653bc8de4285a6d646f20f2c04723a6074481c825500ae127c14284a7237a07942b393c5112e20ec3f38fcf10ce0aa49f790b083cb011c8e981d1207209540158285094e46f4a77914b093e1014893812500ae) (q (ReplayFast.packedGroup 6 0x3d3c32c8a2f224e027c8e480bd21624ed4877956d28e246f4a77914b037603cc140939910524e6c07c40f380de0b3c16a82a9058610b411f83d1107245d444a982c817b0a8402182d509ee0b3c3b9840d2df6037a04fc029231e015c00091af0cb228bc893867d110642c415080bd2dc20b3a026c029231e00048d7802d009a027c41c836528010136026917f000246bc23d8483237a1a24559409f8052463c00091af005a027c079888a81f34f142b39172813f01348bf8001235e00b404f91bd01f2452c03b93611f7a47248f080ff0ca2475cc24831f224e113cb7b84d7216103fe00091af273e49a426a84d7224e475cc3e90b081f301348bf8029231e096402b8001235e0cccaa8823b0cfa0aa48ee8a8f23ae0e3cb7b90b0813f00a48c78001235e00b404f889701e71f9ca0040a580de07fc07f409f8052463c12c9449065e3f3c15488bd009a45fc9e293cf013e475c54791dd0e06338a04fc057000246bc016820f0ca260dc9cf809f0fc6500204fc6012296085400091af08723d247a6844b24d2449c07c80490f8e0294079800f21dd0136014918f04b2015c00091af005a3d247a68659009a1624893809f0fc61f84998936325b24e6c7f28ed11cfe0894abf85e105020bb417980bd23920424ab691bd1f9e51249e293cf04da0cc42a78601098a5062084d1e10cba0a0400091af1fca133c768939b25b200a48c78659041e10e47a48f4d21de032c04891d7071e0a0c36690b11b864d848de86831f9e4f143e282ab0a9e21bc39740f98aa6048c78d40cba31e47744919574817b00048d78fe5099e00a48c78057005a220c64390b123ae010ca508b9723ba55c4877409f8052463c00091af009a00b4a004063905e2224a5a8fe4809b000424c91ae805300048d78029224e013481c80bd22fe51ec877805300c64684abb858880c702f48bf809f009a40e40149127288e018ca26914b110e47840908807028502f605e804d207251ecb7b90ef021642c205ec09f009a40e400091af0052449c01b947b21de014c05e87e32662018a05ed5770115027e02690390052449c0d781a52342511c8a5404d800246bc0149127006e3d2c35e806b22fe4e14154804d216251ec87780a7312e472426b810d2a32477404f80cb050e475c762847b095e03e48de409f89ae19643f787ed11c22214c23931d23ae11ec762404d80d6027ca3d804c813f12dca15404da1de01ac8e4804d013e52648de409fa296016c00091af1e961af48bf86590d165df41968029224e118c23e8c1f1011013601d8001235e3d2c35e917f0cb21a2cbbe806b0052449c04f91bd08fa49a4440939b293e011ea8c91dc805300a42b3804720724c4c3bf8c1e808f011c8e48001235e3d2c03e802d092a01348a58055017a45fcac389b92b56468403891e103523b0432a808b0fc64cc49cf80c989aa135c8eb83c1216102f6026914b008e472405e91a128f643bc0e88a30817b00048d78659092a00b412f80c9195a47843f1933126c6321c05e9398809b00a42b3868b00ea01349a191bc809b3d2c03a89b922fe511c8d0868b2e4a044400091af008e472424a807d042e118c02c8a0721de12ec084404780521a2c00091af008e40e402684ab237a307c02c94472e4a468408889cf27064782064ccad04be20aa026c047207200048d780290ace3dfc8de84830d165b1c8eb82171e96307ca2380752e4a46844dc804d022206d48bf90ef27fa04fa023c0290ace12dc9899495183d00a60238029019240e425b8cbc819300048d794472296018c44388b7289a478424c81ab0aba16b430791e52b2610cc3e0930d0a91018e00091af289a3ef48f04029800246bc023958722fe47240319819270a5594877805100d646f42869039090611944479331190e00a2031d1c9000246bc023958722fe00e4a23914b019240e465e847b095e46f4031947b21de1434232888f2662161ca2691e08193011cac3917f019247240e8c10f000246bc24a82c123ba143c01484d523161c5c8f94109a392043c00091af092a2a32023c0470d6501368d0811109121a2c00091af005a120c1608ab323ba1abc8bf949f0cba223cbc691e0808f011c81c91a11e9611ec08491bd095601e4ab289b9022245fca3d8001235e573c8f09039239243bc76080531dae4ee43f182812662321c0264109808e40e48d0868b08c60424c0c93852e4a092c877914b2d2606a40e48585166e2c3c07a8b64821351ec08490ee82233d2c7a7825f22fe0124aa18cc7057a0c2495f4109808e40e402c847b234200048d7810908ca223c44b93310fce3ef49ff91e12b5645fa084c51105824772023c77f1e961af48bf914b125e11ec25b84af239246f40318047019351ec8774047800246bc2868465111e4cc48c580299842475a000c001207203248e9802928c6463a014c0290192474c0009039096a011c8de823700ca1a0ca4a914b183e074448f90ef23ba248c0508511037e11ac8d0889706666232064c001207200a43bf80c903ca463a064c047000240e40848c1f2296044444b883b019245fc23d91bd0052095ca4294910f06468419691e1037e0c641ce41e5800240e4014804b29da06fc5064111800240e4084847b008e46f433a8029223a1dfc8a540c980521e0cad591e0808f00044749038800300048e981e52296) (ReplayFast.packedGroup 6 0x1c60458001235e000c8e9864b1e9601c49f291dd0e2a255402290b1071e136c44288df28fe0a0418d408b800628348e940718006474c00091af1e963d3c008800700e201ac03c90ef207246f413291a12ace027c14c829121621a44045838e813f559c11682310606189c314935d049609fc19f40638cce0a6c7bb822f0012001c1878303049e4d74318827f067e0922014c001235e027c0149039017a478403193310192475c1c790b1195e000c8e9826504c6468446e917e819302f48f0800323a600048d78029207200b403193311006133c04691e4817b00a481c8001235e618c031409f8006474c00091af005240e401680632662200c267849b26c6192c351809f2392135c38c9209216247748eb91e505421aec47d86f323c2199c3a6822522fd027e014903900c6000c8e98001235e00b499894b5100502363d18ec280c700a481c800323a63d2c7a78835111e0234132825d04c646848c7917f26a246f404f91dd27ca018c00880072c46559c360833e813f3d2ca4f90ef057e01c4a688954811b20d43f18029207200048d7800323a6192c77d87830f1246f48f091a123ca05cc21980552b4628bc0d181ab224e452c18c932f0736463c196824080ab015c02a918f265e452a031c00323a60aa41608eef231d00ce99893631fca39fc26782810ded00a6031800323a600a48c78001235e54645bc91dd216200cc75f91d70f0647843c491a11ce24792031c029231e000c8e9808d22fe09848d08cbd224e018c8de8675000246bc43f8881273644748a581bd21a502360148af5231d018e014890880bb0b94b394029805245fc00191d300ba096c3e891a080bb00a48bf805d16e2475a02ec02922fe01748fd91bc80bb00048d7800323a619dc325805d0d52235c998838f216223549cd92d900ca3f3ca79955521de03bc546405d805245fc01f800323a600048d7871b23923224050973b237a2a3404e90ef00ba4cc41c790b10532370cc0094b1045901760328835111e3f3c07794f28053000c8e98677000246bc12b8029237a017446b949d00c6475c38d87151451018e00191d304ae018c8f086c70f1246848f287a3086632c4650842307b65cb2031c0030f06474a02ec029237a01b400091af0072000c8e982570c964cc49b188031da2020411284cf0502018c46a92d9011a475c6a4805d2392523ca1590b080bb08dc4c4832b21de0174065408d8006474c12b8001235e192c01c9363044a02049988ed1100619dc107807d0872482436b84db0daa1d1c2a882db0e5e1ff408e8acc80c70bac14084cf0006474c33b8001235e527436a874d23ae56f48f0404d8c721bca014c065000246bc01c800323a6095c03e8f491e9a00a48e48a8d009a53cc9e2808d106a3f3c15482cf00c63a6a046c6010072192c998936310063b4404084c50bc2153c228977b0b6d013601c8257111e225c9b1883b01023f3c140952e805300048d780390006474c12b864b144a2a32001c00320720234893809f037e0284014918f009a45fc0019039011a449c01e809f037e232c8779577000246bc25b84af239246f4a80850d111e268c99891d71fca4c7426795312161027e0469127009a45fcabb8003207200a48c78001235e4684129809f095e46f4c1a8a212295027e026917f0052463c8d08253011a449cabb800320725254649914a811b00a48c7804d22fe55dc00091af011a4684129953e811b00a48c7804d22fe55dc0019039000246bc25e888127361acc25b84af239246f4a8093c5279e43bc2b38c1f0a16019c0de91dd2a2e2694a6a8199058e00241a382012d91022e5ba91dc809b01348939587011501360019039009a571434291dd000640e4a5c91bd2aee00a48c78001235e142c9e7888f26620324227408ba34256ac046404db12e4722001c001235e1264014918f000246bc001804d224e022cad9917e8117015c32c8255145d0136001804d234200a48c7958722fe570404584d323ad022e12a8001235e196402b802d23c215747de89d525e6222c0d181ab050e1f4c8a590b1044a049402194e6800701348d08029231e015c00091af013e475c001808b2b0e18bc32e917f23c209542ae8fbd13aa4bcc44081ab050e4b648a590b11db6032a045d1dd013e475c35c8001235e1944014918f0cfa01348d08057005a083c21c8f491e9a000cac3917f04aa022c8f0855d1f7a27549798881111606ac96c87c50fa608fc1208729044a0ab4bbc88610679022e02691a100064d1c9e94003809a46848ee809f23ae1ae400091af0ca200a48c7867d00ae083c21c9127145e56ec12a8881110a45fc3e288df2dee1c9485884db0006478418b8fc916460a043cb86de800700a48c78001235e027c8eb8651224e56ec4408057145e09548bf96f72162222c3f384db110e201c44288df23ba1ae433e8439041e1f142af80032bc60a0436f87451b21000eb7b90b10052463c02b8001235e00b40d8808b021643bc2af804d23420bac3a180bd0005027e02691a10052463c02b8001235e00b404f825522fe561c1e098490536449c85882eb062e157c0d891e11f72221c44588070fce000c04580bd81822cb41cb82d4813f01348d08029231e015c00091af013e45fcac39127145e19548f083173091027e014918f23ba19f402691a100ae00048d7802d1e96))) (q (ReplayFast.packedGroup 6 0xc4e18d831306630cc41ab8a030a5a24721abc5230a4224b2198c9f9143214dc4904313839e10fc21e833113f20cbc1898f37114d0cc63c681cf087210fc21e85e710ae226c26e84df0da202dc4f695e106610cfe19f861f087210ec8df84a523610d460618e8a869717b49a4433f88321ee219ec3d928a90cc619885eb0bce2592198c78d039e10fc21e85b710d6206c3ec832f13f22484bba896a865f10ec21e851501da24e218dc605143d0c4e3c681cf087e10ec21e89ff141e249c2f3860501da5794435430f8da25b3a184c3e927810c0e18180ef01d6315a181cd5901da309a17dc33b1dcd0bde32c849913b10bd692f908b04b248d2179d7dd1c5d0bbe65c8c770daa335a176c6e1027d0b6e1ba837b06de2d02163c5ef0f650556021953502a908063048201040d0ab630885ff0b3a318a155c3fb1ecd0a162b8856d22b10a0e025845e84ff0124663424d87ee07ba125c275059508f61de9316847315b48dc4237a2b215b48af400d801a3b6a117c00d1dc908b60068ef684370034780420b801a082a007c00d001d08660068de6842f00344ad4215801a3a7a107c00d1945054e0068152841b0034c374201801a36020ffc00d1afd07ae006875c83cb003437c41d1801a35ea0d4c00d151106460068190834b003467a4197801a34ca0b9c00d117d04fe006864280470034011412380c25142088d46d0f5d04262dc820681ff17c4a0a40f98eca0002079cb2901e648b412a908681e7098c12b905681971c0c4b640c9a3fe419c12a9220817b1ebc2f986f28147412c912920304aa41aa04fc2532469023e92f922504ae480a045c6ab2ede47d412e921481031b4c965401f8bba109200dc0ed27bd005629e845c801b290c00681eb149100360f580810f720034040893703d6005438681410a7a27bc8e58fb7042a46047a98f51042e464431b862f0c82086c4bd8197003e4c44a1e8eb5053e42cc4eb91d904460bd417d882906d20ffc96c8423047a21e433b867d2c2d00560f58081001a074c1fb8197003e5d3a006c08103d60b44045808f0552003410c80150036027c36980a3003e3d4c6cf40a38c5e19043ab89a123c5027e317863d0de24762047c08107a5022e04081eb126e003400d80db01161f041d489b329822582045c08f07b60ea4045408f8c5e18f437889b312c21b4c06090d0811718bc31e86f1028220cc8ec90b30da625dc37d89b2810307ac04083eb07da0fa4218842d0c5e18f4378821523b21b4c4bb82f5135d0206045808f2622171c040809f00365b244cb408f813e07544cb4081813e07ac31e862f059a1bc404081d51faa3cf2040c1eb0c5e18f416686f10116085c98880811356023c4c28f8304a63e82040c1eb0c5e18f416686f1086602047f886d31339027e04f808b03e6005400d8101042e08647d3409f83e6022c49b863d0c6e18bc3208a39139203ac7638ec92621023e36989be81171904317863d081e18dc2068a39081610ac49b821713c2265c4e489ab01d608e487940818c6e18bc10b8f9112c6095c3568fea80e30e045264063882a0aba02ad0f11f2a42ca029d4972ffd00ce2f987b2805b08a4736402986ae0d441e8400380ee4d0a000c00323a600048d78497000600b40008033097e00a2016c00323a605cc00091af006640e401680630006474c029883510724cc41b2849b0f1216948d08055011d014e00191d300c600cc81c878323c2014c877807300e202048588851034606d40d581b12342452c8938319265e04948c78eef0552040c0048158810300cc81c800323a63fcc9f78df5231d01c600091af006640e401680630006474c3f1836526622364401949d099e479404691d7071e1c54858939323b9014e00191d300c600048d78033207200b43c191e100a64f5c89380711006133c04587e306ca4d8c46c949d0f1247948d0808d23ae0e3c36a90b10102010cacd917e811700cc81c80630006474c00091af00a64f5c89394bd2b4642c40d181b50356010c8d09439229501c6019903900c6000c8e98001235e014c9eb91270f06478444587e70fa652f4ad190b1036a06ac02191a122964794acd932f086645fc4ba918e808f1d04103403380c600048d7800323a6192c01991d700e2472438d84d5008e1aa47ec914f11ae00dc01c90b12662449c8bf8299089a5aa42ae91e0808f000c8e986770ce6011c8c7407180c600a400191d3000246bc25691bd0f121e0c8d091e123ca10cc05182d522fe0a0450e8a1280672dc48bf803323ba000c8e984d90d7600048d780630cc647943d18b550dde0a042678e74806700048d78b7122fe00e4031800323a6192c33980332aae1aa426788d711aa4cc49b1939b1dc239fc14080712392453c858803b28ee370c06f90ef0036527c4ac850f237a463c34b977d29da0934208878324d20aa48f091270e0a198c0df89c70d6e190c39a836080e3018c014800323a600048d784ad237a285c10640338006474c00091af16e245fc03180290e3247248f284ad237a1e0c50b91e121de1e8ca4f8033111d018e03891d700c6027c81c40638116463c00191d31e963d3c13282632342018c8bf409f8052000c8e980010625022e00191d304ba095c81c8b7122fd01c601480010006474c038918f04ba022a038c0290002000c8e9807122fe098c045c3132071) (q (ReplayFast.packedGroup 6 0x17acb0487470e0919b6b04874727663892320cde90442007c3488aed0c8219b45fa8aed2cfe38ec63386ab1b2d19b63048415259a081c07d81ff056a2fd2320c6410e8a2fd4b3f866d0caa59da320c641045a2fd2366ce3b25da319a35ecc53189a586460b46ab81da18144a046919bd21af443a92c71e2a3932336c5e30bce385a22ec3752741043629b86cc803f007c20c845c803f397c6f483db04422bb42ee801f30121d142728947084214d443992c118ce389432a81fb2962043448b8bf4803f007c0ea8de915da17741ed87bd0c863d4c34691cb1c7619b446388cf0a9217f440992c710fa37fc2728bf5120e1e74211874705f21aaa32acd970e9e393200fce5f1bd22bb435e887b1142007a327c3f7218d16de1f685b68c8338ec69796191c4916de97087b12d31159606a932888bb1a446f48aed08ba0b342db445d859a1594576864f0caa11722b2caed0c86159231bc59d1c91159616687cf04422bb43a09329296202dc2b285ff0c6d15962ee85650c22231c46492c70ff2190407681188e830b343a047cf84422bb43e686430e8111762fe8bf308ba2eaa3e6c5f526520ad4a4180cf028e07fc21f47418dea15248e187411c461b6469647cb8e4a09ca3e4c5dd0c224cac2d847c79b7e0dbc6cb46e18dc2308c0778c528f8b099467e47c185220a5c1e847b18b725bba3c2c5ff0fba3f6a348c7b70d211d0637a874123851d760a781c48eaf14f471047418da21b4c68846c18a920d96709870f06c91ae60a680d330990d9649d91c48443398c5bb836504422bb435c87451a5e1d5cbc246b98c961b041b2874104422bb469786b91e6a21d440994c717e91ae630481d503ca1ae443a92c71cc21b4c72685e32f391b061b2822115da389447f8d2e8d731ae4211436586ca37fc360474787fe36fa3a1c79327010d9611087430e8a2bb4633874706c91d5e4398c670e8f4b04b528e3a8e8b100c63347438e820884576864b045a2fd43868e24845b17c4116474184423584200838b26023932397c41905a10ace15987c88e530acc3e5400585660012312c2b30c491c9615987ce8e1b5c4cba94705acee1d2472643a581de1c0c1d2422184422dda37dc0c30d99088611086c197ea40f472643a58da214dc3d8871f074a0e8c9684587a5663c4a110c6c11bd2192c2c38aed18ce3984af08dff016e34bc71d95251f9a0eac11087f48b0f1bc45768e251c7658642c346f983564532378caed18ce0414387893b21da1b8607580ed1aa91b5e25c869329d11b3607581190fe61fd496088992bfe5cda360c64b043637a235ed2971ac11ae61bf8d968d6f10046b046af83a22082355d2ef1b2d1a46387893b23bd1a362128e3a8d0b19545fa464b8c96397a341cdbd0ede19ce68380008c9f193c5f2466d9c7634bc73085fd0029195671d96911a5d193e71c94c11a31192e2d48b768c8714ac71d46419156361231ec53d0a6a388a00fc01f1c7518de2fe8c528c5f253c48b45b79cba044c6c98e5b1a560a2466a4589886645c22c3c2cd1a5d159660b801518c901c63a580708aa7599c1248075271d154600e9805002d145e20a8f1d040e05dc0e842018be2577c0f680430826080405494088a2b181438180f526e24d5428c4513a6061b540638ff707565cac6e0445d8a521172287c813258e0acc1f385eb120e0784a8e8121005e1fa2284c4572d3913c62f98504892b19a422c42b3892a0aca26fc40330191136207860b089a2aaa26ec57124e5136697e822a89af0f54c1d44bd8d0e120e24d86ac88a30fec2418f6108a23a32250c095173a035606780d50045126e32e865b13cd12562ce8a2c891302a40e1974d0076008a241c04b2b1658dc4f3445189fa279a227c60b1556103c5ce967b089b0034103444b8aae062c0a593ac887f10540e88202887b0fec2fb8ebd1d1a012c77184610cca279a084c40f0212520a159c2b3147910ee3da8f0488730ceca0b44058bde1ed430d43d38bda281430c43ad933e1752116c3f7257203340f680d304590ea622d8459000e552a1a8c76f00010ace15985a114590ace15989f486631484289431ba82a4fec30f431386e62742159ca451272287c18983ad06360d44198851d087610f44be89a907fa104c20a89e313960dd407787030a2e22b443e885505664e82198c31b06261514198435186261514504831b14960f6c2f383a886270c4c4cc868d06a10cc6198840514110d461a88a4a87631dbc07c43a9887210f429b86d12c5254721a8c351075a53fc4be431b875227c4525831b06a30eb4304834b06a10eb6189899886370c4c18d8998875327c41898999065f1ed42f78ca88637086c4be4313887e151428e8313076224e42f781cf08720f4c4f88a090636287c1d68f87065e1b1c45383a9113225f427080b7264d10fe18983b113e21ed430f4405887210f4ba985e91cdd0f4e21d843d0a3a0c6c50f893901da4d5cb5243b1943e0c6c201843b087a291449c80ed2d4a14b49ab43a9887e10f42f480c32b110e3e0768f1686cb21cc1c583db2d690d862f383578da23bfa19fc5ed1f750c4e525833f039e0c4c1a585f906ae0d84afd8131145a1e3421c843f087a178c3a4856486c31e340e7843f087a25f42f58857120a57f4516435794960cfc189854528090d4650483e70872291449c853706a1) (ReplayFast.packedGroup 6 0x5ec0a381c48b2b33cc1e8455b804608bcb4044fd88de1602277c51f158512863818b6a86db0b641b5961c86cb033405a85bd04990b9e1b689de854707542fb8b9d2c963e1427786e92c09049e00f80570f6a5f7c72f4091803e0a8c7c280570bee59ac04892e9024e2bb4173836508a319b4ade4365803e0a8c9ca42e79f0a17dcb35866325d25a7cb3d83ef264e13f40a082e72b7a59e41b2840d086a1ab40df84c30b6e246a1b2c0b70d990b9e2fb9327016e1652151caed003e015c1f780910bee4ba499387b50c46114420583950de25aac151967b028e02dc2fb81d30f220b9c06a8023015602b43a185590baa17e41b28d9319aa4c6c69542e7830658fca968245078a0b9ca6c82cb00ce1ada1b2c3650ab6184446487f9023a01f425089d32822091c24144a18b3a3332228c623003e015c3da85f701224c9c05b92e9024e0fbc57686cd081a18f42fb92e9264e02dc3da86cd2d560a8c3418e610a7a10cc3b780011cc259ec0a385f7264e03541f792e903a61e44386969f1de64d7466c86a313a606e4250806d08a24b7c8da894b231245e48d4898322851c364f384f7232e1dec8e3463dacf617dc0e987912de202ac026c3d11de657344f3862b0099188e00f80570bee4c9c3da80b7024e2bb42cac2cd0d99024600f85f700ae4c9c1f78aed0c7a1c34b358f850cc65f34311839d059e16540a0866d0bee074c3c880908b2b18f43868057003e0fbcbe68623073a0b3c2fb966b1f0a198c99381d30f222bb42ca853d1236024615596f1012202acaec470d80ae007c3da864a8b130e1410f85888de3015c00f87b50bee4c9c05b812715da1b3672f8c671ac2398429e884a8c7b007c9ca801f00ae37fc2fb9327024e2bb43da8365059a18f472f46c18026001c0ac463d816e18f442585a9166d190e01e8fec8c7b16a458745b78a7a14e470243658eae18f472d42a3ad060a8c4f3412780ae0d9409385b70f9a0b3a2dbc057003e049c576821b0bee520c3218365264e0aac6e185490b6e4e3c3b7937717a1190e32187cf1cb51ade4e98cd8824f007c02b85f70436520cb558aed024e05648228112824f007c2fb8057264e520c20781d307de1e440098125024e4e3ca408d4486cb015c10d8aed1bfe152416683651cc119b6b3c861e80af39846f48aed0d82015c5fa83d90d990cf6060952481c718143e840578d8237a4576833d01c6007c5fa8e4d00ae34bc2f292b70e8e58241108b7680af1bb498683f917ea393430481d500ae105413a82af0e6a08845bb96091e3a081c07d817703fe4bdc1744221871604d6b7696d280af38ec2968a3307b239342f2893b0d6e3584210866d01de21cc43a8879017202fc42788130ff223cc1588beb03be046c390805704ba04d4110466d97ea39341ec85e511510cf67308de901c62bb43608e250de20cf45fa866d16ed1bc63868bf48d8337a457680e3003e0b4c34e87451c76319cbe495248d3b10544d4433d97ea1d14633833d1c751a361ec88a881c7038c72f468581a6008a1d3c69d0e0e2394ad140e39cc20e9c00f8aed0a7a038c342981d0de238945fa97531026231c34640e3874e007c5768bcb2d425a3c68280e3303a3742071c3a717962bb40718dd8874f3984576801f0f7e0e9c29e891a874f2bb41d38de91a5e1f1c71243a79cc2007c0b183a70ab7176c71243a7803e192c1d38de90f7e1b04b25855b029e0a8474646c18566319a2adcaed05661d14c0487e5307a0f546c243a785a239845768dff0d81038e2ef8425118a231c40988990bfa177c0e680c309f2077407184c5074e215c2ad8ddc8fa71a8cb0d8e650f151f461eb95808f9f14b471b47c787ae14f42ed80c50daa1f3c7b785b509c6228c43e884d0f8d1f3e1eb88c7119e211c43e87c7851a0eacbc2428d818a1b5414647bd8e06500a3d8c737025a15623cec5490f7e472a378c5df0bb62f62355c8cf0d3f21f4bb346558dd21b8c09f46418d3e1b3c39145198e061462177c2d906de2052159c41504ea0fdc3278047087e07440ff97a92599011e0bb8147008d088635082b283c30f7c0f0401f9cc6007c32082ef0d562bb411086550f3a377c69642e18c56540a110c22107d20e5c17043258bda184c2a283ac85c30c9439f92e3121e206448381310396306416f82e0864b1bc44878819120e04c4b1d832505c30b840e281cb0e8301a40d046f18e8257f472446bd8082072a355c641059a1aaa348cf7527b5007e730801f0c820bbc35586910c120d2c16686bd15d91aae35586f08f3b530469746ab803e1a441778aed0c121aac730834b0d791d06afe88b11a411af66978e0711621a84369853b25e91aae110801f0c821a44304834b133e582417786ab1b2e36fc3e38e091c991aae30485ed1f260fac20781d52d9202c405783c707a11a4673082ef07ce2bb4712890b19b10bbe00f82210c820bbc5fa967f2bf637fc32a81310d2236547248d2d19ae0f8442e96008d23365c697828919b10bbe5fa801f0c821aac57682210d2217c4b3f83ed05de0b34b7742ef8d6a195416686bd05de03b46c28d191c720a2466242ef8dea445c8868433134e0bbc1c290fa8e771754382c73b0ab11aae00f86410d222fd400f82212cfe1ad4b3f865515da0414370870f1276443a348c21b17e9190600f822115da37a41ed86410d9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10cc21584f102e60414a69860b200e5a8c124893f0f6d05ce2a4842b08662aac4ad870f0f6e262c4b0956504a205cc0358df90b0905ce98685850d2a522c0b94251aaca1bb43f6825101ae115cba39487257525862a4930d127e12dc4a7809f000e01a4bad954e92b710cc3db933d0a921bb449f84b3095a12dca0f809f05325d1cbb292ba927f15242f9930d0dda274c5a8829927123e24a459488920b24fc482494f896e374c04f48a18be64c3437684ab0962522c0a294890b0a141c0bd88a092135a7c35648dd8b3a2c343c28b3489e316a459040278546183c4a781050c16103c7b994d32d925c9c10396a30162599c21980271212274c46e829b09e21eda013c7fb205e465c8539187004e159c0da95d70f0246cc2be800092b311b43438584929f0a8c3f2894e92ab16e4a1a494fa1ce2aac470494b878a04bc67949478b7616e42c049058ff624124a0c4c10976197c9d148dd8a6a14f45af88dd2e5e36ba49cd5a730051f5631587d4926f0a8c30784330d66152c3f791970f124702497c76906c524b62aa876c924f09dc05a473d8aaa1cf2491c2510b012486237807a831b4d44af9836280bb063402e473d8ece1cf2235d39d08d5247e2ef89018bb22fc2472c0eb1201238647280eb11c1239662d80ef1855160e1e888e510c6160a48ec1cb1dc612fa48dd1771236418412a921a9237097c8294917820a243e878890f23951f163e289171236094c827855d20b1246e824855d2081245e12f825923e215748f447c5a3ee1f1412a905c8f8b488c2ae9216813f252c04f825b2f15027e8bc82532311023e047809f04b609848fa42f585ea1f14835825d2449244e8bb891304c2094c9154913a49a095c90d48fba02623ec835409f813e48520cfc19f201a06cc814490f8a7a0c0a41ec6271079242e2e788e49213465c8178259230d24166078785190924060768d5a9063075c41848fb836244ba475c069200923962e6965d07a123860768d5c86cb09dc1b248dd8a7a14d46a748db81260fac14895b691b3128c24b906e91af1cfcbd648bf81ea2172151c2a30de11e6e3cd92ae915b12e402084c0914f0fc497b47ed832a06343f142a38546206220bc3ff08022aa2151c2a3082e1674453479d87fe30f220bc79d0d6e14ac2ef8425119e21f44638813255a1fb420b83f103aa105413a902702620f6430787bf23961524782842108460ffc1b496b705be0e2464f47ed8f3a0f642ef86b7084a233c43e8eb3118e204cba992c70c1e1efc6a88f050fd922ae18b94788f3b1e7445682a30c1e1efc78297c3084a231c42ad2c718023c545f8479d915a14ac307879c882f105c40c47119026317457544d78b3a29c220bc85509ae183c3e788ab0bbe10944638813258e317420b8711303a378a455c2a309ae2f3a42acd7509af0a8c26b88bf11ae177c31788ab10a9235e2ef862f07b230bc21288c7119e204c43e92ad088604c46168c3117d62c2caa98ed4917f22fc1ea83811186235cb5a8b9291af21cc960859d2e962e32461c59d17c522fe5dc8b87307a17645dd44d789ae177c35b8425118e204cba9860f117a317445f981d1c3d22fe4098c5d258e1c4472c48bd8b3a364226bc8bd115a0a8c5f885d9084a233c43e84d72d462f1a45ec2a3178122b61518be891571aac21248a98bbe17645e448a797e218bc63148a181ae1f8a449c8131bca35d462e8bce911f1d2c6c8406384ea018a446c41107360b6c8d14417882e606c09e8dce91171004bd0488582f606143418cf32e41220e0eb97889103010402581c28fc71f8c068802290df5664b1b82a690d7100cbd0486795c6147c56b486180de4d2a42ec5ff2e4510de6418c0919a210dc667485781d603b46a9484b8dc6567c4f348338162133216dc84b05b620ca42ac59d18a1212e16d884a90a306540c68022909b11bc25f484b87160e0459f4833968e0e1c6b5437b86f63242174c2e90c66519a151c2a3103120ae2dd954c9053167456248198b3a2baa40ac59d1501201e313868708c212fa375c59d0b52297a1b3c2df06cd1b9637586e5027d05ce0b984be8fc71f8c01148038bba176457447c58f8a0bd2377d73f0ddd1ff667982ae81a7033406947e78fce2d2c1b58b448fdf14e42958dfc8fdb357c78a8d688fd714ac3a347e9a2c206ac83547e786e60dfc6b847e58a7a14ac72247e399e65432069c0d303211f8601e8e8c8fbb09e415347d98032155caf747d1819a1a0e0c286828d0b033434247cf8b3a375a3e6c5db0d9b16a45b042a39bfe1b3415147c7830a160403681c285470a8c378983d0d6d1dee2d4859d16c51d5e17282ae849b0fdc2dd8557049a07b406981588e8f14d470a42a385461d162d487358b3a2dca386c4cd0c7218c43b646f18b3a3792244c3bf200e33ca0c5c60b082a4b34103818b03a1112e29585351b990a8e6ff860f054614f43ce42b38b3a3102151cdff054631146278c630a6a176c15688c7119e4bec963887d1e2a31c4b3d967d026230dc1c083d513290a8e6ff860b03025a5c37888cf10fa1c34244844b05660a8c69d92971b451226b4b81811aea112e225814f09125982386cdff0de2233c43e969507fa5e846f846f18d6e1094366c59d0bb6387a35bc59d1c690a8e30787bf054514a62948a7e8d0705ec011463d95b2188e28f8ae48b6f) (ReplayFast.packedGroup 6 0x4eca028c52f0bde014425b84b1132e1ab4a258687000209d41fc8791164a0c2c363829b004a1f244e9430b8f221ecc18583a10f920c5c6a0430b93a61e04a93956f23350146297861304ea0fe42f7879100a2075478e88b90f92039415f830b129e2d42185ca5115f61bf458d405184ea0fe43c88b250d463ce43e4899b07f21ecc59282750f221f244cc805125de1a8c4bb919880a31e441fc82750f922c9402884ad292e2d42028c79107f209d43e4847b097e5ca4a0f82a7007e374caa795ab29da014418582af058a15342b3888c8a9b15348e686a316491536367854d2242450c8cc91b52352462440483791d9515363c4854c933b00043bc877d23a1266e3d188f493330fe475e95a7054d265e1fc86e90cba1eca4cacb3d16a62c24b5c8a668a5f1acc2978b590d42151c8e04989a4ea126484047c987421f241cf488d8ede307a183c10d272a0c1a297c52f0a6e29623abc27508221d5a183c3070f531c3c8ef84a189422cf2183c10d07f217bc99986e30f5e0a0444686331312265c4cc82a1053604342f789971ea21b1c3318791132a0c1c20887a893330aa477184b1096644a44ca91d52076091c9dd9190932f472c290853714b9265630d86090c0e015c3b7819b000215c48a649898bde0fe4999829b23021acc05091d52076098c3508b1c911b09d47a883f926661b8c3d787910caa06944468110930724a47bc43078a3a0c1c5808a5716362d342f480c32c361314b05430792fe108c43c88f30e461d6c1758307061a42f4901923f225e4e94992887e92ff0e24592497d89861a2425d4977870a503237dc5e90df504365be8b6112ee2e0c0868b3314ce58645b5497b92f603140618afc92f7293c0638a52821b2d845c0810d12f6086c58a497b92f62e0a086c2cd17061b442f3897d2bc202dc59e810d14cd25f65848b7b14aa145452e497b94ce2dec584497792ee2df45a98b6117022e0c1ed951d122221f494b8b3d06c2100c58a822d14ce23fc599497796c22c245c08b8316f6299a4bac3e91d4125b61c88f0a92d70e8c27c496594e23fdc54f48bfb05239523bac2910ee9147e28f88be92c709ec3e4492f87ae0f5467b48c7906205623f7c765193d1deeb5593f12cf503e63b780f91b51105e29e968e83171fbc2d48417118e062c3bd8a672d22586458496ab1705231e0138b328fdf2c342ff85a90bb6009c3f78611118e2e045338b3311321b54062960316d5232654e91c28f9310449e0463594d2031c53b45338a3e14ca1c1c3a1234618d41c1940c8a6714cc62b46eb9106008a366c6d517f9188e10f8b248b6b1b6473545b18bfa347a271c51516d5105e36684170a6a188a20bc92f082e138c37580c50b3e16a459d459f8bb61f22271c417004e16a459344178bb6105c49786eb0f0a009c4b19675018a2594305905501ca04643fa87f911324b1c46486110b6a138c36a85b10b3e39524b2c5a91625258e01389618b3a34a24adc0c517091b0e36184cc8b632cc42d88b7e928b1b4436a8c1a927f1b4436a8cfe9247248c2bf492f8c7a24ba49bcaa514e6031c553492f8c1e152449781050d02439a497c60f082e1524013844f01c21c3c49789371acd24be49f91c5214e24bc0628d36927f29cc553885915ed24de6ae8bb51ce6339a497c70317d2216468f46c38d860f423f7c5330a6a2992277c5210fdd112e22584ee8d032384340475d872e1d72184c40b06111e76201879c922f009cbef490f80ce2332442c4031e8918b60d1862c83cb074c0f247eb8802100c6154417910a105a31ec7eb0c79105e70a84170a5618f2442c4170a6a18f220bc417110923762fe8c5a882f16a446e8b53082e2c54b9e80f516d524162fe8c5684f309dc13c84cc917f102445f432986521b1ca4647c98f9216c436c85b52bd923762ed85d916b522162d48b3c90c71004bc247ef8e061fba20bd6a3082d1fbe36a871e840b0f5c9d04191832208123e6cd370da234e220bc0270f9a18f456384170fde17f4bf484e50c220f5c467952b14a51fbe2d48a5c8f9b1fac0138b4f0f9a60543bd85fd084a139446783d710fa2ccc9538d0089df13bc5604235846a01240228e8c8fc300ec3f0468195622a1c07a8ae485f74b0417d8ab08b2b06f47e34027804e2062222c40b1d4110de020846085f72b949b88a868547055c892424990c61652052c68105f5009e15182cd004e241478280a50492041448790f1312e0c0ca848436849302941518f7329a62aaa052c7ef08f60a8c013890507d602947b98105049201540e482990542035c44242499ee6133c1408395121e015499e829909ea1112052c027120a029448b851d1e0a37fcbe18248814b1fbc23d82a3004e241478284cf07d6183c2078dff155623748e58435081e182c0ea83eb05025c9c7a982072d46599c052839d2caa255c9b68445888a5a3246ec52b0a7a2da47218be7207a38c23f7c7ef0c1e152c46e492d925a1612482c7eb0c1e152446ec027239522864a2902e8fdb102c3a144f1837a06ec0278682804f0a8c166802682f7091c49741738e9a3182013c2a302e63dcc49b80270c1e1edc4828f73020a1524450930d086605ec0e481c5095a0254ad585851bf2027a0bdc549030e06140bd933d0fc6025c49f44378b3a10da128c0ef180d09262d488dc82e7009c49b82a30c1e)) (q (ReplayFast.packedGroup 6 0xe5c1c982a5083e0bd4203967d11521f3a20fc44b0bfe1d14152967d00160da4201878513360f5c20f888510ea057c40981c302624ab426b478588961d14152967d0c5e24043a282a52cfa112c317885888971d14152967d00160e5c1b488b91312167a152c74500160e4c1cb836911721e140a792e92962070c2eb815f102a217417a844b054921762ff888507b60f5c4d0481598965e04159899511fe20523c2c7850e8a002c1c9839706d25f0c42e82f5080e20a43e7c6370f9d2176be185ff17625f3c442887502be204c0e18131255a135c42cd83d11851e163a2800b072e0da445c89990b3f603c15989951da6205229ac5350b3d18de29580ed10b90bd62ce8da4829305bc442400b91721d1430781c9039605240a8863705ea1edc3c883f511b2002c0c2885928ce189c345970528210bd631b8745039605440e4903b23460bd44ba82650f0918de45c87450396053c31b89b292eb10440c389750e0d26cec08859d153231fcb478ba0935716746044905a92e2414a3348d985be43544b1821280eb4cdcb83400b8342002c03a88d88f0b1e148ea496383b2258a4c1d7bf0462508a4b2d66129625fdc6e181a0801750445a880750342519c0059548928b2e641ba8b9a925b0c74a7a492992ca2b4245cc8b9082a1d14b4a870691731d147b984151171247e2038b4a922b525cbbe89058d2a1612464d3af2529216646c8b5090a71b4474c481d930624a440e89148ff716ecb15479f921e2f123cdc03f2cb51e1603a93868ec75f8cb834637a7561fec54b42f585ea550c05145fb85be0fa49ae89fa8bb724b42c0453d84f65432013c593004d11161f484448a67024c3e097be8a3f1e7c4d94027922e1cbc3b1802718ce18dc28f85df0a7a2bb228fc09117e62eac4298be48317135c2fd88c8804f1d8c299879b004e133c0c585db0f09062e01384cf031659f42ed89ab0a3e2b84553885914e514ce3cd87630e5e14cc0138b93120a29dc42c8a82920b307429a968f10b22412299c79b099e062c397967d122e59849f684cf0dea183c29985492386439c4a28303153923262ce8ae88f3726d43a287631192247c2ce8e570a7a1e6c56d48c9804e4ba4a58967d0bae1e1637a860f0c7a15243c288c8936b1cbc4da89b89377316c3818c6e936b312c01394b1136926e63978b0c936b307454388dd1efa5a3c5c949b38b3a317a4d8c59d1a2d26be2ce8ad0935714d43c249a381ea03ac57149a18b3a349a4cdc59d153d26662ee85df172126562ce8c149313177c2ec8b8c92f71764631453d8a7a1e124bbc59d17d914a67be8529150525761c981870ed20d8c34b8584929f27cc4fd48bd8c662d5a397c72f117923de06180c119d523b6bd3938e914f1b1c45348d9aa86274a397c7450e5e2362473c765157d2366378840f1ee622e6b348593024d22663b28db690e31c0c6ed444d8bea520c22681ee90131d946e447ff96d61f4e81e8e348f931dbc0008d430eca35823d9cd2f0eca34023d4ce250eca36ca3c7ce470e0639aa3b1c59d1abd1cbe48b872e8e571064383c59300ad11e61eb8bb287bb0b641ee887508f24becb2644798f1a21cc43a8869258e11e2180d60f0e9e04f418046f382f2437a367c5eb304503c638d919880b703c402d850e825f0ed409746cb8016001c0d046bf8d7e1b2c130825324591b2e906825b23dd1afe92b91fd04ae487a33cc6790d7e096c13290568d7f48b412c90868d771aec46c89888d77124424e849f20e11a3681981b1224519e692b906504ba487a339d11903564032325d081091641e2320c125277918fe4f9835c89c3068c270462584f2175230ec1c90632070a2a6c075039114beb8e937086270ffc18941918c160642277c39105be5f8c356944b0d0e005a271d7951ac90c5e1bc831689c3166c32543af8ede19cc6e241fd81ea1c0c0fe83af280508d61fd85f72c9e08d21d8d2fb10ea08121d3c5e90d190c5e3518f28842705240a88022842308441098868861717bc3da861c860f08a40114071880201c2137c8710f3102ee05d8b24849f0edc13d96f0813737b404d415d90e64b04ba58b6a821b586c47b863e81cf17a436a80c71fee57d474c405196fa0434073805081d31c3c87640e79702039c16680e881cf039c5c040e98f6a1ea2073c7910bde0fbc3da8f871a920cd433186f30d761afc07480e101ce296c5958b0301821ab47588b1e81cf1e442f783ef0f6a3e1c6a483350cc61bcc35d86bf01ce03a6af087a903a6103421a8dc32dde093c1654051821a01445c08b5316c22ccc074815d0a262bfc431887911e613bc582415d81d21b545ce80b712ba2cf2074cb5302ba2d8434e82a916662c5453386d507ae29042018537018a21d443c9525108e22643fc88f3051a138408c811d0e46586c38f826f01d20e9a0aecb611666144c58440e792f6057205dc08916b101465c08b6100a204345a9899507f22cf4533853709c62c541008b4b25720dd405b905b01ca545406983b1012101465c08b61021a01445a981d3045a17bc15483f905021e444a68b1514ce2c944bf97450d46073c201853710e621d443c8877258223cc3eb974b2c361c8432087d30d9619e438388e711da18943c787630e562d2c9778b4507aa20043ff80e70176416a028c10d060e17bc02893e116a62c2458a8a670806) (q (ReplayFast.packedGroup 6 0x21cc68942b184562be2120c6031e5908ae2a7822b04821fac1fd95df016e359c5588c2b2a4a3572120c00b07aa30945568603258a03b46ab422b8a9e0ac4b3d8131150e10041ea8c6318de222c3a6887310f208ac42788a511e6090462d42b187aa180c79682718b1e2baa120c6010e0603bc29687bd0a321c7c158930b0e4209c428d87010c8e1b7c03288e30481153e2a7859f05ea169c3da866c8a4f14b42938e0e8b4f002c2c78e528b3f153c2cecdff05a1162e0058e408a9f14f42c5859d020a18046388d691c5e39ac72c86810e1e073c3c7854e8b3b0bac082859d0f6a3e1c19a93952b791676005870f0a92399c57993f51ac9164e0058dee8b1704143008c451a8e37946ea8df10d021c3c0e788710a9f153c2f084c50a323b7cae1453d8b1e38d21d2c3a51c6914e63c883e5060d14d61668b328a570b340b1400b8b52002c39a452999c61c0c665430787e20e4c4b1842505be3c2c86a83068a3f2a1428f8c2889cb239427242ad88060ab2005c9170015147e07780eb18b113beb75974b1b510ace1598bf489cb268c55744d981da135e08c95db03ed078695981e0889b01a40cc437d87aa0df420d444b8eca36a221fc181038510961c988d886030f7c180441f87d213ba20bc0930f81062e201818a87e70fb422643e583ae1d5a031c1d500c50f5e0eb87d886d71a4c40341118f2604420a4cbb50e062fa2023c22f25aa008a00acaa323ad002e4b088190b3a011c005860f06d61ad420f85ff084a005472a874b07ad0056005859d10320dac023814907ca107c2ff8425002a0fb4a558cd1082e0fca212cd8f002a363220fcc3118be31841448c0886d705242ce83e5001608d41b58cd3083e0fce2c4918086d716741b543e5808e16741f988190bfe0f921f9c3f31501107e6c8821f19a5105e6c7821f19a10fce5c6969118a10f965f884171cad0f5e3db91e2876326ec615436d8d16120a1b5c00b1b210bd62c78e5885c70e1410f86a32402578c92d42b59c2a03b456c422b89b208aa156c401185108ae1ff981e840b1564306412f9b4604bc6e441eb8da638ba0a7c58f18c5052637881eb040a011c40c814f029221cc960974b13610526435800b0291053e60a85d9029d081640c81eb008e2314467887d183a4b04201974b03d6002cbd08cec83d707ac40c8a4110e64b04ba586b683d7011c0058a87040a07ac005804711ba30dc4bd86ab0c2108167be85d9055a233c34f8c3683d714ac628418b8812351a0b0c15b038105262ce8cee825f0dac0a4407182b6075ca61404d926e2b62023c04d008e1cbc0b08e591abe17742c9807105c501360c58b9d016e59ec09880470e5e05846af859301220b8cb51822a808f05840c58047001601345758e591a5238d4b0c8e1e809b0134023c2b5008e05dc35781fe808f105421f8207028e011c2e1812e82c3062c102816103d63dccb4b89671baa2b1c6848d47055659d46f941eb8316162c048404d882a07543c8967b0bee07ac1fd96f104f601320b0c2050316002c497858b01225a5cb4a89672d46039415583fd0e5e0584210887510f24b1c3fc863d0232583c69c80c51c5d058657c8ab102c22afa102c2052fbe3dcc3784205831617d42ec800b0c1e1064bef969512ce5a8c1d983fd0e5e07b40f78131016e081435a87bb05ea0ec48f185fd0e9e391a17acaf9157e1d3c1b6420585ea0ec42fe85b11aba08146db43b1801624bc3f284e485eb2a9c5588205157d08ae6948dbb040b09b41ea836b0762081411588750e7e211cb3189e68317062c2ce88191a525a4471a42e39bca3dcc72642b38eca2f1a040ce792dba056c0e2402787ca0202005c2eb0016009a0f8c7cd1a29062e2ce8bf081ab1e74210400b90321d1406a967d0e8a002c06a879107ea062c0f8807d0b3a0acc46189772f8e2f0a159c59d0566177c29e42b380fa135c69297c71a2d07c6005807d11722654c0780c12d36205c3fc85290239062e16f83930315035606a8818829f109460940d581aa002c45c87450c1e07c41f9814f07ae107c15982f5072e103497494b1309a1d7460c85bb0b72509401d896500a60f1417189830596346c978863d0a92495217ad7e105e90ace3a2814f05665e04a58984d189602dc29a441f8e8a002c0f883d7117226544d084d70bba147a0f8c41f089607c429c97c30b3a14f671a86372d22101c5e14539af86135c28fc4070c6e26c226bc59d19f507c63a2800b0c1e07c4c328f528897035437842f585ea101c3e7441f91725e044ca980f2d36206c488851e87af053c1f982df072630620f8c39707d20b7c0c5c8d91831035645c818b01aa2a1c20185ff2d661064005874513362b2c4019841084221cc96081fb01ca1c1caa3822f104226bc788886681ab107c3a2818b029e0fcc0058593003e551c1eb85d70bba1764b7f81f101aa169c04a8e0087af1d14aa385ff080618dc22589a107ae2904c2088730a724b040fd80e50e8e20841178dfa88971d144de94b10e8d107e20c88b903161d14a5888148317002c3a2844b083e1cacaa384030bfe60845d884d713362b2c0c5822f135e108443988752582204c0fd97eb01ca02dc29e444b9762107c201862f084221cc960974b1185107e45c8999083226ac1c4859e854b256c5c58c1080171d140058397083e20a422587450016) (ReplayFast.packedGroup 6 0x7aa1f9c5b51c590c865d486d317bd0b9e5d786cd17b9086e54e8f87055907bea498c1883d310cc30d418f8792024c19041538fc253b2007c21b055a086c0c783ed081e003c305820701a607bc2df81e91ee60fcc02890071556113cb5185a90bfe1e3c17385df02a640142d98085059a154cbc382b0875f10cc2b2418f801e086c1f9844f0a2e17f42c596190bfd054e0e98153015e0c42007c00f075d042621980d982820ab2007c0d91bfe0b3c0c7938f081e081c2dc93270152042402181d10572003a06cc18f271e103c10385b9264e02a4084804307da5bbc06c81d104ea003a06cc21b081e081c2a483ed271e16e4b7793270e1e002c06c87d10f9a19b429091c48acb466c81981af2245063e0c78091022606242b28051043613821d7c21b075d003e20783ed03a6213c82a82070256003c1e885bf2905213e20783ed0b72171c418948281b3036431e8549059a1a7e387800b238918f6709869f0a4618f20f0c0c30bd214dc0f047458bb21d12426c5d9055920a630281f88f971f2c4344821896e151a40cc4b5102b010422f4807892e21fc8ed85ac900715bc8da400b801636e2271c00b09c501460058050875f002c1d747f78016291a3f5c00b1b3105060058140866f002c19b47e580162cba3ecc00b1849150600585408fa3002c57747cf80162fe23e6c00b15a516b600585ac8f83002c6b747bb801638623dbc00b1ca11e3e0058e528f0b002c619475d801633c23abc00b1af91d1e0058ab68e8b002c5a14735801635ca399c00b1b351cbe0058b7c8e57002c583472780162a82390c00b1a611c7e0058d228e17002c63c470780163372380c00b17591be60058bcc8de3002c5de46df80162e8a35cc00b19751ade0058cda8d5f002c54a453f801614fa355c00b1c7d1a7e0058e3c8cdb002c56f464f8016298a323c00b15e118f60058e268c6f002c5fb462f8016393a308c00b18a9183e0058d868c1b002c70545dd8016399a28bc00b1c55126e24d851704ae45742b792428a5f098412d91f08a3348c4908825324b5145e90c856f22a9126e78791f880cf019cb7944518df240ea1fdc5f125d205121f0c60706950e3e3c98795027d0dbe1b78b95018a2e7a1b7c0c1018631d21b2c5f128bd016e02d81f885ff002c5fd42f588060f64297417382e630c43a48c3482e71d2c0b9420f8c0a0e3a0cbc1971f1e496c3c0929e832f1cfc3bc8f8f0f0e49720a2c01305a904be0058e0c8027083c166820f0d7237fc08980911ee604bc2f89415032e004c2a3407b80f633443a58c8a80f71d243a68c8c8027044c0488185002600440a2846f012a156c082807a825f09b4005812f05ea044c048884b097a1c9c17f8d632e350bfe00587690e160dba097c2f5041e1ae46ff8113012204bc3ea846105fe09b6005826c85ff59ec5ce84bd028e0334342822f109904be35c83f7072a57742db855b025e1eda17ac20f0d72044c0488f7305ea051c1b2800b07c21ad496481130122051417f43e18016044c0488b9d2cf6051c34281450e4e1acc6dc870f239d0dbe6dc91ce86cb008c082836485ff002c39386b323a10bd632783f703da07a43e8882a80f7533403d420f8b3e083c2f881130122181c42f420f822602442cf819707ee17c43278dff257250543038ebd10961e4400881130122074c2a384cd028a11bc04a836b097e126c107412f819a2e72089c00b025e59fc089812f2cfe0fea097c12f0bb90ba6304851684570f44ae682e9263208f2097c12f0456169c22895fb0262086c28c82f507c21d2c2c78dbb18c60b641b782ff1ea911463da8f87066a0b342284519acda0b341ca86b505ea1d2c2c78e5719a60b8c694412f8b4e04bc3cb87b9142a146c306860f0eca30f428c8dba8c1f159c3068350825f146c30685a70c1e1ee40978a1518e104be1ea8603025d183e115869d029e1fdc5ce80b704561a743ce8dc7157e54946db460d8c1a169cb04814e8c1b146c1c083d50c1a2bdcb5a887325825d2c722460d8a360b5411584110b4e17c40e983f704ea065c6ff81ed048a04c4307874d0c1a0b5c15783d10f721ad47ff460f8c060e041ea8aeb258a108c0728e1f19a621e416585370d4623ccb13460d88060e041ea874d2c6517fe0058e688b67002c66f441d801631b21eec3e1083a29342d983dc8bfb002c69a459f80163a24156422b8b3e59fc11585dd8b1e36422cfc00b0456167c2c785dc8bbf002c6ce45dd8016362cb3e8e508bb3002c08945d780162b9a2d8d8290da61b4468745a9801637122cfc79704db291c579422b84da167c115821b0f7228522cfc22b04361674115821b05a259ec0a38b9d0be21e442b3860905d6074c42580cd099a17542ac87332e35153e0058e8884db002c138822b0ace050452387bf075e2e740bf839511da0722115c54f04da08ac3f583811436318a2a7c60304da1fac11583e10702153c79693011abd153e115826d0fd60e0450d8aea8a33178c74743a5801603b40758d5684db09b42c78d5e84db09c428c851b0a9e08ac1d295e1016e163c694826d0e96501a1d2c3a50a9f163c72b43a59bfe163c1d28e1e8a37163c6f24519801608ac3cb8a4707f7002c2c78ae68563002c6b242ad80162bca115c2ad0456153c614860307aa139496242ad845631c4158854f07aa08ac15695b52582)))) (q (q (ReplayFast.packedGroup 6 0x352a1b0cacf1c0e04bc16e8bd3074a582462486031b960f6496280ed1bf90b7670382dd05e3166c5ac416d82da37da16ec1131c0d0a965368aa5176d09ce47b8a9a84830a9431a8a7c84472a945eb80c11a1d084626d822283eb069c02841cf8b8a186a0b6c16d08060d84306840327662f4c20c854f07f601441c5842310f21fe40288cb3010a14dc0fa416d8832100c9d98bd307f601441c5842310e64b04b528dfc82d719b415c95731389029e2b791ba805f5664c0940058bd6180c20181cf07b61e3410283610842120c77f967710e621d436492c10422204c0fc8f1302da05ac053802f000a143c3928729048203b413984c71002210c39682f105b90c4e6d58b591b962f4c1898e028bbf0ffc6d545a9855202f21d2c3511c0e1d946d5422384ae088c143882d11be1b72074c0eb0d460414874400b874a002c07442ff85be102c4a742ef85fe16a415685d90bbe0bbc3c7461187d225b21efc6af1b410f561ea873507b21bc21eac3d507be1be21d2c3a50fb203bc308448981660f420c4c4132ae6081c0c4848882d3059c0b48c388d731d345f746b78c566162358c8bd289d1abe3a5874d1ca91aae1c787f08cf319e43558c7d197d1aae36986d118e919e67168c7b0db233820f8c28103e20132339c5a51c05199ea6f861a8cbb19748ac81ab20bd19760d681b52035193e2af880685db1b9c176464ba3b23b0c8f1432987e259dc77f873f0651191e356897d0d6518f6927863d24c21c6c92c463da49e18f438c92568c7b1c5c9274637a2b606ac830425d84ba48a412a920a84bb098c12e91ea8c5f18bc24f849d090a41ea317c64b094612349404625889638b2305c29f07a10f2e1e58df08bff40d40d591468bfb451c0d6919c8be716ecaa0437b87160dea142c2852495175e2b6856f22d916d698687b88b13488c12b851887670eccbac454d8bde265a27fc76f0002132e3f78cd8805b00b420b41a78ce606c40d39014897b519403b969c89070f6cb9c444b9aa21c0c70a43cb90e2351a1d7c3f90dc61f721c2c29f0ddd0db61e58624806758dc22d92dd00650cde2de951a860320aca0a42f98c4e5f920acc55702b10b8e303840485631c0c6db427d889637a2136c61f27f6186210fc5790e1a1752102c40326090746a3883d083830b340e082cd1a6d07060e081d102c234e20e8c6a3233e31ac8cc41c1870a33da0b0c74b0e9233ba0a9d77d0a9a519a0a0c5b11a4d042e38c9146817b09b415882ad02a616cc10f810b02c202f4084814108621e441c281c10bbd058608583850e89042e10f8109017a0b34171872f02120be4180827d017a04243598161012e274c81490a1057e042c871416182821acc206810908621e4419b80bd03820db40b0827b03a10586011822f030605820e8c791081a07643f683d10ad608f40e880b1075e17cc2418f190dce1ce41b181870409120e7c494dc875f18f4bb0436d857e3084a2582b7048a19749a68022866f075c3a994590de50c0608482f9059a09f4a3a81410d660b3407085f30f2210c408480bd081a0c0419b80db03b209ec265836d312e12d427f8c210d610db60e08161005215ac1654337808600ec0e54301817a042415f80a9045e274a17cc109022602440c3817b090609f63519198843f0b3405e81090282176410f83850eba16241bc87c0843f45c410f85fc82a70ac41568109017a0b340a9827d0bf90b8e2ec87eb22e109f60d185b3066e17648b8821f843e177a0a9c2b1055a042416681530b6602140ed81a3071a40a4bd790a1018217f20a9c2b1055a17640d18141021202f416685b302a61bc42c4870082a7054c4e9836d2821054eb3d81530efe027c25e836284cb0f243c887951f425f0419141c1884a3c2a05ec2cd081a024c0e08433085a3f240a087d10d5e099401282e3104a199c3d08951000e0ae415d827d017a16d2171c7ad0c8e0b8c1cb864f0b4a175a171c7270d5e0a243a342658d8e1aaa0e0c2cd109a2094a0795e32bce541caf882f9028210c4a5581c1075e099439086371b4203042ff813d0c5d099641295f1075e541caf395e3043a0b8c36987010eba1c7c180874f202204f4132913285c72094af883af2bc60b8c3ae96110e3d0b8e41295f1075e541caf395e3281e1b5417187330f9e03043db813d0bff426484b826520010b8e01987570f761d3417143af8d6e1c2c36a86d30d7200cc38341c1859a2134a8395e3104a19e435b82f902820b34426940f104a10c4af39507075e0704af186792be217fc38380330c161ae233cd033233609948e641c1904a3cf4a8395e72bc6024c38587e50cf20704c0b82b7005117fe3cb94ab2a0e578c412821d0d9a19e42ff86de8d9b209479e94ab2a0e579c0499817056e00a4a6081c10e550be6166884d2be2209417c86ab8e4e1f4410d86d30c8e0fbc01942f9909a1d1c35782cd2be2541caf395e3104a024c33c9817056e1aac932913505f24a8a355cf3d08620ebc01481c10c9d19b60ea82b921b60742305c537099e1b54062883e8bff03041458847109223c448688b10e0e5c0c35545b5881a0b841f9894305960c24a334565a5ea5b3a2a9c9d3270a50422a4c5372fa9145e1d587da889f40cc855810b21d50fce31397b683670fcc0da81b320150fce80b81b1223507c649b80c117c107ae0f883f30daa) (q (ReplayFast.packedGroup 6 0x193c851464787f21954a3c463b8922470231bd1b1092e475231ac48b092e4692301d6150b7b16ec41595f31a99077e1b985bd179e0dcc0ef81f90b7a2ffc0de840300ae0da4211820f10e64b0431a953a8b7b16f41ec81df03f2015c30181bd06d223f4442887325825d2c722863580ae15c4000862f0d6e332ca3486a30b1516f62de8df08c5f12b425484af0dad16f60ef8057037a329c2de8c1f000212bc35186238ae2450a2decca703be025404b876f0d6e0d0c1a494690d463ce48ea82d305aa1ee41f287fc83f309c402b41df86e604241b481df03f22f3c1078be883f30f8403e81f91baa376c08ac0c301da148c08a87f30fea4b0440985b392d65a9218bc6070c3e186c256975083f3100c1f088fd1e8621cc960974b1c29077e54c8ac715d6100c57b83690b660f6420d88770fae21d44098873258206f4084809518ba17940ef8abb15ca0e4c302831b120a2afc0fc84b70d460c5c19d91888b670dcc53945ad8c0e54cc25485ac80bb025c04a81bf00ba33cc11781d9037a1e442f783f9282a4fe425685848b5b17cc2c045a78b4e121423f92768b4f49c424892828b27181c2f989c10601073e2de81ce87b75eaca8f839887ab175c2708c0c86e70fec0844207837a04243048207082a39e4a8a410982120e541b996a30b4e015a1b9c36902120e4c1ca814507aa0ab41b987350f0a100c1ed841a86e704241ca83730b25162e401914286fb0b2c13a82d486e716cc20e82ad08060df443992c12e96162a084c1090b260ab420c837288f711ec354454188f6150229fc47b0b59114e23d845288d311ec234446788f6119a232c47b08c9126623d853e81d31264074460f8d4a03a224bc49701d1022604480e88a6314c407445258a4a03a22d0c5a101d114ee29d80e88927124c074449f893e03a22ccc59901d1165e2cb80e88b1b1634074448f891e03a2246c48d01d1122e24580e8890f121c0744485890a03a2240c48101d111fe23f80e888fb11f407444a3894603a224ec49d01d1175e35380e889b3181426c45ab8bae16aa0f8c93703e10bfe1c882fe86db0f341b6421b8d8e086a127c275049d0b76a3082dc8bcf179c42944838832051210ac483042918362bc87b0831f0eec0c745f58cbe20622f1c4832ff50e0e0d183828a13001c284451faa1e11c426144e589ca147a248c49101d1177e6ff80508983130431b40f1a32e03c48cd45a38b4603a22ecc12700ae59ac00f45aba2ce15c4946426b8b562bda128c6c30ba908d625f83130a8a3b8a0fec1fd04a2300a0fec0eb01da32020e8c6070ccd021e04380e882df2e040b78a670a5a2daa0b7c235065a003c58a891f00a237fc5998a670be20fb4afd81d304d61e447c387b5066a59e4b228ef317022dac048819b01da05bc0fe90d9167a0b0c0e8426b97062c945b985e300a237fc599874917021b4c3e1423580a237fc5c08b6b14ce2ccc296823517061b4c592961b11e24b1cbbb8b72846b2d2c2058b8116d60144533852d1bfe2ccc3da826b046a59e45a2862322ed0a96310941480f31a5c03c8607268507c60f88d1484e709cc15245ab95ca1c0c558419980d25e0ca0d81988a1f072c0cf8050836718ec0d681b283eb070c0fa44e18d4203a2263c647098513060da84c089871aec26180e8898306b480e44838bde2132200c5cb0aae249c011405b80b628021edc87325825d2c30743d3826e04e467743a58e92223a1bfc8e715d90dee35a862d00f644b2177c00f05dd0dce2ec839886c30d841c6838906f22d1a1b0c37b16310c4e260862f01d10c2e270872e860f207407442dda64e05120b6c5ab01d305b40748dca84135cd418340458126011414c80db03b202ac18440e981d219cc5ac412f818637aa074c12f041203a417196150bda0b741cb830b0e7e37dc7088e0f0da2192a185c6b311e90b76074812f05c6082435a932123c50826104812f0f6a37dc70882dd17a6383c5bd8ace841304bc2f68209282a03a216ec2dd0bea0c4c1f6812f06c20c2c08995dd2cda007c104941486172d641b98313025e0b740748e110c0e0c2a1b9c2dd062604bc1b995e1016e37fc5678d0b1c06383c6fe8749280e0eaca9243738626003c2d28c4686c30b7409783a50c0e0f4a185c7b52cf20c2a16ece0f025e0c4c16e83611bee38442f383730f321d2470143738bce578405b890d113a3a646fe436186c20b7616e87b506250d8670886d11bed0c4e0b68dca85bb17c407485472c89016e20186cf10e621d4960805a82db0b74567816d1a96383c0978dfd31321c3c077852d06260d846858f05041247121b0c40110c651ac3de43139c1e2b3c6fe852d02da1c3c6a598990a8e471216ec16d1a96384470184012de905b616e816d1bfa038c56742dd81d2312420a969516b20b7470896a31c0623bc6d542dd825e312434e8bd301d21054b4a82dc82db0c4c624812f01d2181c5678e0f07a605b216ec2dd16b1016e302840300b656b2189c3611a162f4c20a81d501d25a545ac83731c22018c16b83131af25dc409b837f0bd2108c6fb8875261a4bec46b4313933e1064977831286e7267c2f597711af24bbc6d585df06e627447014361825e08b468542f18a6e1bea16ec2211c0503a670382f106c20b745e983a5159e04bcb368e112c12312470794c11a160b3465986b301d2) (ReplayFast.packedGroup 6 0x2dac250870f0a5a4712077cb8100362c543978f1d167a299c5b584a10e1e03bc876410390ea4b1c78a8b728037009c5a98a6700362c240ae89788037006c5c1802702062ccc0b180508037009c5a98b6b0c0a006c5334117804e25fc5a9410396d6009c5a980e314cd009e5338b6b02062c540138b33022e2e02013c2cd004d077e17e8b44804f2dac0138b150c0a2cf4397805117021c3c5338105164a4fd42a281de822f1cbc0b78b0907c614b407680c10b0e54947e68b8307561fd47148f8682071cbc0b78b09065e2e0c5c08a671f26009c5b5852d02061594b67890d10921fe407282cd1666030408b828b04c62c92081c72f065e2e0c5c086d30a69009e39780511702299c0b78b09065e2e0c1f385eb081e18248038f9303aa17b459e80272e222dac2509727020614b43ef92cb015e2ccc36383eb27d2141c04983091691009e013872f081e1824803983929ae3e4a013c72f0c120754028840f17025c442f683e1065e2e0c4cf85d514ce14ec0b78b0907ce17ac8038f9309425c9c0818e79015e009c9658b330d8e0fac43797468a1b142c28690f886f7055c1bd45ad8b5a15c42b690d68b874d3c48245ada20215bc86e41b386ee06ca2b0d08b092e41da2a0c4972055149e845848b20fd1496816847f205513fe02e803b2a09119635a8196885f442cbc890cc885310a43c0877921f510a688a878721f90f6e85f849721890dce3ea819686e35a140cb434980020d1e3bc8781233d044e0898090868742bc3c190a8853f1d946e342898c6a012c35e428580be1434133846484d30414081806f3071099e45785408493001c22f4241868e0c4211fce2d1c5e0a2466042378c7646a2119c4e10a4a4aaa03ac6b700e908462139396841308dc2b78284840f40a40d5913a83bf02240ef41bd8be206f20efc5271d3906f60899615012106a61f483972f9905c62088208827b18e4b57412193a657dca0841118e1e0aa40328675047e20e444a84690ace509a084c3eb2bb90176084805d024206f409e81108287161425683008223042402e81210222276c57b8397037a60e40a187b5066a3e1c7d7861f2b7a12dc166810506065ba20a1c6b50866187c25b87768223042402e812102221a8c1cb81bd3072050c4ed8e1b0a8a12b425b85ab15da007c19a8f8712be5a7c9a982cd020a24ec37091068287042402e8121037a04f62198316822306fc084805d2bf62e9c09e810900ba04840598095012e0e5c0de8395037e0da40a187b507de0cd42f78f87080a3ebcb4f95bd0b8619544a584270221050e6728c9f05b2302c669413d80ba0e5c6d0813d0d46323a09ec05d072e3684090805d072e06f40849839072a01f409e814302e2386c4ed84ad0a8a0e540de89ad0166025404b8397037e57ec30382e3062e35342ed8429085e155c485883d045e09240558273134e43220b8c12100ba0e5c0de810902e212b42d585851b2d05c630f83010b1e049a0a1d8971c3504f66188d6d156a5f1c6c1412180ba0e5c09085a11b210486084805d0d6604840a1813d0c1e0b8c1cb86b50b4239643a591d0827b042402e812105c60e5c0df95fb072a0da403d8ce5174e323c64f85eb2c4a04f46694143821201741cb812105c61acc35a83df19c6175c8e84121824201744ed81bd0d66543c2d585a11c99048627085d70b2e335a02ec109037a01740909515040e5cea090c05d0c8e077c0de81bf06d2068c1ea9121228604841ea807d03523104604974510f221dc42087d705a609a413382a900c2050c2cb817082870184090880b101e201441c81430f160cec73b41a98ac2157c8e88c732351029e415961480bb025c084805d05d20b4a02ec0a70212181c0de81bf06e6077c32383e1012a0c5c13684ad0b02155c11785cb0a3a1ee42d68567012e0da40d1807d035201746798211016e31143ce823314fa0dc453442339df2108a108c56707c2192c05a80e5042229ec5c480c3187d0846b448a8683530904070864a814f191c0ef8109037a015c0538001183e188c25684a904da1824a7481a907265a7c4ce41a989fe1a8c63740a78212029cb04876e814f18bc053876e816707640eb822e814f015c0ef8109037a0e4c0d480b30422186c2f780a6842304240d480b31256191c1a48393037a015c2c594e5012a025c0df85c30b8e0f6ca1386b7045e08cca89867327b602bc9fc82d5053e1a842b7821083530d241a194e5012a04240de81bf096606a42f983db045e5014a138673015e1a9615782d48167191c08484b90c261854a1380b28423451c84d9139227a08448a246a1a34a42948c291b7042246e2339d6fb05a502ce1c9805703be06f405980a782e61ad405340b386920d0ca7280b32cae0b4c1f282d481671e440de81bf07b608bc0ec85d5016202cc16582af05a1191e08481bd0d6612bc25b85f31a9a015c60f837d8d6e51a2053c0a72291077e339804103be54840de81df0c8e543c02b8c1f03e64c241698647284e1dbc1a4837c8b6b16d416a46738ce6077c35946738c8e077ca8786348c8f077c0848607037a06fc2c985bd2c2a19cc02089f709ea54cc3e3845f304a155431382d50c8e1ee2339c1090c0e077c35986352be624c40de85931dda16f4b0a85472e8e1ee4738930d05a918d631a91b508fe46a2333c497093a469a325d0952152))) (q (ReplayFast.packedGroup 6 0xc74a2b842507261c3cbbf81e3aeb627ec1df87b90d8a0692063caf715b21b440ed820d154e038437a80c715d6078c55d8031072e2afc85c83791531083657b8ad9061e243447986d1059a2a64351826b0e39082eb3f848281ab2a9c1568abf088621e4479837507fe3da43038ad915ee03544b38ae5069608cc55840d5954e106415683fb150e2afc1ff844310ea204c57585e52ffa04c4572860501aa057c0e2805d0385080e28287fb0a060a3c264820b1a9907be2f7961483af2a9468680c117a903d655e80f5155106de3da83fa82ff59fc00940818b3e003c209884d036e05fc1ca8203017a0aa404041b7ad460c2a05fc589240102e610d86f523ad01ae3b7837f000100c601895a7008b0b7c1c883e92f661842018c2ad036e181c22287b505be0e441f48031008a0b3420f80b92aca248c25f855500d609e4b5b40b988160e441f4975b002e14040ca857d097e1dfc6e98f0a808b107c15684450f6a1bd454e8f3d036e00c416f839107d2011405c935d012609943c48fdc81730b7c205839107d25d6c00b8501032a15f40f784be808b1c3c135929b0f124982018c2ad088a1ed416f83e9133e1acc01886f5153a122479e80bf26ba5592018c6b3133e06dcb51856704de011457b82df08160e441f482eb05020b3427081d7041a12041e8973f082e0a5405c80312eb65254183403185924f2c1c2920724fa49b486090ff0ca600c4113867b08d50e161c290cb216a430c849867b131e11ae02f851108d50e1626d8ad8841b559405f41d7888a0b7c1c883e91e163ce446d41b785be0e441f481b7070a08320dbc1b707221114287839107d23c2c0c782df007e30643ba88db2ae6075c059844d29da27ea106c41f041a18d20dbc2df07220fa40db8385090d122637a8a9d0171121e10686b3060e59bca4a806b13f512067e1847f1f610e169b29812841b3dfc05f41b7855a09bc22280450f6a0b7c205839107d206dc10685c10c2a0f4449c841f098612e40368279059e1dfc2fd4279859a1dfc17f420d855a1114106841f059a0fa4137839108160b7c3da8045036e2bdc387826b04f207542e785c90ba63f7c0828edd0d462a2c54880f514e909e6222841f059a0b7c205839107d20f4420b827704f25c2c1348ee328120e142ea88652b410e1630984c30dae3e7400e420d87d209bc1c8840b05be0ab422287b5008a06dc37a8a9d1e7a0f441c2820d2e0d094614f8250841b1adc106438585be0fa420583d107220e1431386b7003a0d7c64c9724870b0b7c1f4840b07a211143da8391266e083664c82ce836f0f3c1e68093064606dc37a8a9d03e23aea0dbc2a70cc60e12022c2df08160e441f48f7501c254f40db8045004633cc16693dd0c220c8c0568309083e0bfcb9f8ee30b7e171c4cf877f097e559400b857d0d6e083223ec1d307d2102c16f8309287a02acb78426f855a578405b8ad915d62b942f0847d0f6a2bdc57c85e70da21d24137447d855a2bac2f896150b1e024211bc6810b5902e605c8237091649ba23cc53b0a6238b220dd70b06110f9e29280e9091a46921f2c85718c50f761ee906f091a49aa1eec0e908fe41e21d6d3b12c0d0ca630a83ac864355f403b81a681ab077c06a42fda2a6407c12a915685cf1ae45df40538c0e525c0298d4c85b3371c49f8db10da633e216bc2d720e6125c84342d781d2128c93d40d5a586035214fc4890ba90a2e2878811098508de05c927a843b0a7c73041e585ce2ecc36a832083bf0f6423c416397de04dc09ccd8f02722efa0aec48b205904ce0999279093e41da099c49101d2421208bc5412061040e42685ed01fa05b402840fd909a061c1c985bd039103ee31b86150cce08da077c39305be0fa44fd96bb03920544a9040bf93f652b400b40bb8b7216ec05d402d805a02fc8d4847d236902fe2498487234902ee9f1857e8173125c23f928680ff18e4ae6973e805b46cc8d384812381009e13a841125de231a00dc02700362e0c5a98b2502065d1200dc0ef00362c5405f8b3d017201fc0138b5314ce00b43c880e503aa03ec59992ef168a0e0405d968881f701fc077801b162a299c01684130e5e26a458480e5256a17945b940bf804e2d4c05c807f00362c5401684130e5e26a458483d91d6621e44798b6b05fa2e0205cc07f0e5e01442a28b8101721c3c25091c48173009c5a98a6700fe006c58a802d08261cbc4d48b0901de039402880fb01fa045c82d80b701822ccc13a86ed07f20f94a05936f054d01fe5338b6b0a5a2e02016cb8100362c540ae802716a62d2c1ff872f0c1201440168b091bfe1a740f28b3317062d143f383dd0e9e2dca016ca6701de006c58a815d16d614b40138b5301fa03ec1548b4b07fe03944a681cd07b2058c5c1878d0d9e17ac2c3842116663bfc05b80bf017221cc43a88790d92204c3fc8907023604c403f802d168a0b6409987ca805b10540ea802d0651058e0138b5307b22d2c1ff816306ea106a0b1c02716a60f6453380ef00362c540ae8b6b0a5a03f407d8415169603940ea805110ea21e497d87f9023202dc0608b3300c609d4376930d07f20b5c153873f043a00b41ba81de82bb2d2c533802716a62cf40ae8b810a76058c58483d9051621e44798b6b05fb1384955428b804e11745a94163804e1674028415d97021cbc028854514ce) (q (ReplayFast.packedGroup 6 0x9cb3d80a881d712fc18340dfa64a114a06cd2b900fd033e24d826104a6455a05ec9731d0a3a52054cdff00fe0b340bf80510f720e0a040c83d118101fe156807f083a153c04082ee80ff153c05e81f30bba0aa4075870f09c62342005c00b01b2008c0b7800d00fe166400f407f801a036401180a9001e033c05086b300fe02840b780a9202a059406f8dff08f2151c81740df814202a473e95fb2bc2010c2f8800b02021bd406f9033015a056416c410181421acc303861909ea045a067c00d01b257eca4a95e10c0e17c405486b30c3200d408b407f87aa40c2006c0d9004605bc2f880a907da003c03a82cd001a01fc303861b0e1e0ec421985fd11d640d203fc00d01b2578403a8293059a008c0b795fb008602a41f6800f03a6051c21984271416171c18888c6801b0364011816f2bc201d414c8293019a0b346ff80b70be257ec054800b07da003c0e9800d042e01fca0a860708de147430d842b0866033c08785cd125a044408084b711e904460af88eb09b20484665410f8c0e17c40e98d4d0afe23ac73e821e819f17c4af0847d032a17346a6407f803e04443e4855105be0e4435b942c801b036403a82cd2bc202dc054800b019e003400f81110f91003606c80232bc201d406682cd1bfe17c4afd83ed001e074c303824d0c360034215807f099a238476485d4819f0364011816f2bc201d406695fb008617c4054800b019e5054303824d10a2186c6a68433095a0402067c043003e059c321817a80eb0364011816f2bc257ec054800b019e007c087817302ce01d4321804302f74fc480a407587da003c2a882df072201d20b9c0d90016033c00f802302de003c2c88c62828f1c3c08283b10bfa04940cc9034822303acbae95b4821f0b3c20680d92bf6578402185f107da074c08796511f5e282c3b997f71b86093c2e383110455043e0678023001e066c005801f01b205bc05483ed08661dbc080900500da307a067c0d9004657ecaf080430be202a41f6800f03a6505430383e109d2186c3b980df1b8610ac21980ab019e05642ea83d12696155477982cf120a0b2c98a92f12746065a080d015035a081a067d4131cf9008e06c95fb2bc2010c2f8800b07da074c0bf81bd2cfe044ca0a8147085610cc30384e900460f842ad87730156033c0b98187028612dc25984ad0ae617340c386b50e7a1bd4219842b059e503c0bd866f0d56516411e8101017e19e491b929d02224a42080c2cf0dea10cc03d83df03821afc4d386d5047d033e08980430202242c0dc85728047181c219842b065200cc01a890b01561a0c01181c900da625c31a40a9801602a43fb407380e64d6a054c0a902de06f421980ce82031ad427481d32de21bd42a380ab0201033e054816f00fa044c2f89415037a05cc30995e12bf6010c0bf967f00160fb40e981c90d06033c05586f50d6a010c274807d0a8e10ac080c90b0baa0f24049810f0afe12ac23684a50cde0e3a054c5f12bf6578400781d30346021404380a90202181c1f0861b086610ac0c68861269600446e18233287a0b3410f8ef303fa10a2087c7d506d60e3c3b6873704a10406054808500161dbc00f87ef000102a608785f10016099430381e8801b02a4080800d09f909962cd801e821f063411995fb2bc200341f6840b086a021c0d181b521c6043c8cb854504ca166c0934265abc257ec0218851015a0562119c1b51e55056630395e12bf6010c2f881d30baa11f40ac418d80fa06d4103417382260e54a3740d98fee002e005964b173a03640b984f70c3d05ce0058b9d02e617dc3c883ed03a60aacb7895910156063420596512bb20b3a0c6c00b2cf62e740b985f707da5bc405587af0f22074c779967107a105ce9ca800b80161ed405e82a9001e0412005c7b50b521ed4007800a819f4ca426888bb019e04949f88023030a044a081c26708cd03f6332843681df155c6a6401381de03f43dc8033030e102c0e48ed5012a025c17f863f05ca0b3c009815a81fb0e543dc40ef8066061c06c82d3072a0c5c0e440bf817e14bc28c40338066152c081403381fa267c0818033030e181c30a817300ba063476a8d4d007a03bc2e5807105ba00d4359863482e7040c2a380fd030e07241ca80330b6903f6081818702e6152c0de9615014e070c0e480bb01fa1da4b20935882e7040c0c386030a9504560b98ab9074a0b9c08a8d890e9a38ca08ac1151c5d089e25180e924fd040e08181ef8c3e0362081c10303de1acc189420d893e1214248906c83df061c2c982ad00ba00cc2ee86b30a76494a081c187020601740c64103830e4d440818363072a0c043df4103933e061c2bd85750d66130c08181c903860e5440884eb09f63f5c3df410382063f4c2518e908207127c24e8e92806707bc019966d020500ce019810383de267c0c3820d0d6900ce0f783fb0c0e040c0c385ef0f461e9430c8547046600cc11382652d3e11d46a64033808200ca132c557044e5d1c01d815b09fd08ce0c381c30c3a1accac596412d3e4d64183422783de267c0c3820d8c3a0834b6541ef855a07bc2a780bd0a960aa434f41ef855a14ec2ee410381b2040c1c981ef0d69040ea3781870c0503be0819615030e0e4c0c68103282a16143b3895d0a8e089c07787b8844f0bb42f1420d830e181c1c9818d0b02172c2c2860312ba) (ReplayFast.packedGroup 6 0xcb4a10931525b2491c46a823a879b12b403f822f06ba173418b858500ba071410b82ef096e02cc48a977f04f6234c19c866f0f4e1bd416687b886730c7456e423b8e2a11ea0b2c09d095a12dc8da4061895a01fc117835d0aaa17342c283c9096e02cc02e83cd02ca49b492191670cb200e40309229122a5dfc1ac827b116608963c3928a80c3094c0308333044a554411d867d05521c3c9444225906a4d8c112957f05d61d6c9454165862e12b41ae85550b0a085c17783c900ba0f541f0878922b2486412b87832492515c99b93f307ae49140db8263248e0ce438a816487c312b41ae855507920174196878907af193491c9159243200e412b94210f0620d492493632b7e1d6a1eac4ad00fe08bc1ae85550b9a1614059805d122a5dfc1ac827b11661e241e743cd895a12dc02e951087930f241e643cf8f0649221e6c8e900ba46521e4c5f511d21e248da43c38d4a1ee206dc0db01c202b419b43bf8b0a1a1c1cdc2170bb50e3685e8789219d0a9632f82a4870b14b4716430182de0764987412f825e226c45192c1103616ca0dfc4032de903f6137817302de020413780fd070a07bc26181bf03720c04a2b88f482cb2bdc7168ca527662e9207ec0fd0cc60e6c1c6805d04de05bc0b981652d0e1bda0b2cb71071903f61c6805d038a09bc0b780fd02e602041c984b902c90e6e137816f02e602041cd416582ca1e1c2d3439b84de05cc35a838d00ba07140b780fd01f612e41c9c57d032d0e360e581ef08660bda1c2c04b26d10e0e0f783190956251a1b8c033073105961b8848502c90dc691d847f24810dae96e819681df1a4c1b8407f81de01fa105c20b00fd080e101807e86cb153403f41b7836e01fa0bfc17f00fd014e029807e81f703ec03f4317862e01fa0dec1bd00fd050e0a1807e814f029c03f435d9a9a01fa134c26900fd0d6e21d807e80f301e403f4235846a01fa1a6c3e100fd06660cc807e8697164c03f433fa66a01fa19bd52900fd073e0e7807e866b24ac03f432f867e01fa0e8c1d100fd03fe07f807e86530cbc03f4301860201fa171c2e300fd0a96152807e864b17cc03f431b866e01fa136c26d00fd0c66b0a807e861f0d9403f42e985d201fa185c3fb00fd0c1e34e807e8403080403f42ff880a01fa17bc31b00fd0b1e163807e85df0d2c03f42ed9fae01fa172cfaf00fd0b7678e807e85b7285403f42d9888201fa164d5fb00fd0ab6c1c807e85570cd403f4293b04a01fa147cf9300fd09e6b3f807e84df505403f4267acda01fa131cf8700fd097eaf0807e84b3502403f424fa80a01fa126d60900fd08fea8a807e8467188403f422da81601fa115d3e100fd087e99d807e842f181c03f42078c1201fa0f6c7b500fd07a62a2807e8383186c03f41b58c3201fa0d8c61700fd06b630a807e832b184c03f417b8be201fa0b9c5ef00fd05be2f6807e82cb124491c4159a36612748da4147890a122c8e041378a1619ec0814121888e01fa087c62708bd01d61f888ab0bc500ae03f85bf0b8e186c3c887b900fe16fc2e3861b086601fc01585c7079e17442e685bf0c360ca4192810f00ea05fc02881370e1e0484006826b071a3e9209bc075059a048203ac07f021e16fc01585c7079e17442e6861b06520c943c886f50f7201d454e89851f42098412f8fdd096e3a5a087c07f0b8e16fc30d85d1079e1734194802b021e048603f87910b8e16fc42f410f801a2a62015c07f0b8e0f3c2e885cd0b7e186c194832501260f343c987910056068c3dc810f096e12c44c884ab069a07240e58125026e107c0c38b23024e24cc00a815b0e2604440218121054e19e209bc5c70b9a5e5c2bf81270e26044409084cb12d23f447df858f00b20bda090c25f04b226041ad898682233e5c2b68fa8821f01fc3c885c70b7e186c1e785d10b9a0ca43dc8325021e044403e8433123a621c36d411180fe043c3c885c70b7e186c1e785d10b9a0ca43dc83250866044409b8f9f0f26171c1e18791079217343c387811fc63f9c97f8120826f0f0c3c883c9310e613c4e6812182420d740c381b9031e1ac2090c7912f21044648e98871d29043e03f85c7079e17442e685bf0c360ca4256834d0392041cc2785431f3d03667e2856d1fcd00ae03f85c7079e17442e685bf0c360ca419280d9005612b44a48051031e00f4a768f331e4e240c795402b80fe17441e785cd0b8e16fc30d832500a2036403f810f1dd60bac2e383cf0ba217342df861b065239f44ee823303560c647848f470056098c12a8f3b288e3c9a015c9dd0cae00ac112882f11123ef479784b10f063cea06cc07f0ba20f3c2e685c70b7e186c192805101b2043c0ab8eea821f06c473e40d980fe17441e785cd0b8e16fc30d832500a20ca43c98791096e055c79d80d9021e16bcc43807f0b8e16fca70861a821f01fc2e383cf0ba217342df861b064a024c1e69729054d03663c886f51e7e269c0f281371dd502a634280d8804f01fc0bf85df00fe05fc01382cd0736043c11680a911f60444360934a81530b3405487b882231fa40da81ad2045043e03f817f07ee17c432181ec820344ec2b79194815302a403f817f134a5dca054c07f02fe009c166839b05b614ac0288791045a17c4054860710960f5cbb940a980fe05fc0cd8206804f02a4b55807f015205fc1fb879103a6))))) (q (q (q (ReplayFast.packedGroup 6 0xaac16b8e4485cf2b64716852d1c290b5e29b8ae481ff03fc08942ab8a42148c57b42118ade46ca0b1c93d208504e609c82eb0276058a063c15d206102ee80c8497203d003616582cd27ee07bc1f58211271202ec006801f0556031c2cd805102125994bcb858f07ca44443bc910e818f163c2cd805115d2031c53842ab87d607bc10893890176007c0bf82aa801b1acc135800d05ad02ee10b81d103825e5c20580bb08690b5e31283b104d6007c17397970f92000420482d685cf5774155c59b00a108460f78335312e0fac01582cd27ee0b2c0b982ff272a1eac1558263042e512ca18829b052a084421a83fd08160b9c181837f25490c0e4e981fd21d90b9e135893b0762189416b8000829305245ff42d78566087444c80c32a49084610888c1107a5a7c15542cb859a0412125cb8f264a263a124c2d504960b4a10cc2bf05b9075e0488bf4809b075c026412382621a32079c0f320661acc8db848f239903ce07984490d660b5a079c31705960864181935123560924091959901e5048e9a8922d02de3cf424f929309ce0b9c8eb812308e617642b8916a82473cf42b382170baa15dc8b5833b024620dc406947d0ef244c4ac5929c849309248d54317875246aa10ccfdd1f6a197c10c4303859641cc84382498cbe09249af42cb9e7a1a6c25190731d2e12748418783211a562c807849502de139c173935123ae415c1658567042e56642ea80f30aee10e4810400785ce1a4c9ac800708b50b9e0b784e707590b2e2ec84730ae24082087c10f06550aa6154907d09164222154c48d09464a32144c3a106ce0e7a119c23320fe12148424233893e12349424227874a0b9a112c48b1e610836113856082cb27ec5a4402d8d6600b4bd885470142130a016d7b10a8e00b407e851e822f045c2b6856f22c9045e26e916281d3045c25180e923510576251815c8287020c22c89f708b6189c756831281eb08341ee40b9842e0bbc04e403181f6085c17f80131ee6017457b81050e1e09ac54c86a324b2441c1bc80f514f1008e07d821705fe0bbc02e8095059a1bd40118af70436050c0188a990d46059492b8781017105962e187d52ba21afa0a1c6b51572392a011c02300e2050c10b805d004603ec17f803d08c6090c0e84143828603ec04b868304f6017416681b9042e103417f80b3086200ac1e881652ba2209c1b9416582ca5e443ac4165832e0c9c47c407180e2050a011c05d0166025c01e8463030e3b54011807f06ba056c2e685fa828703ec04b803d08c6085c1928581030e08ca038c05d0166025c04a803d08c6085c18b807f06ba07140d6822f0b96173413d8143120a0c240118070828701740e280970286008c0b24143844a050a121d79111e900de0dc809d012e1a0c01e846301f608cc2598f73042e0bfc02e81a3051215fc2aa8037262a1d540cb403788c6085c2bf855529120b2417f82ef0ace0b2c15482cd04f6038405a80e1032e1d54ace86450cd64484181867b048600dc91e4243a6fa0194234889710763f3c1bc824286074964865920f245e094c1b742cb8d0204148854289813a089610b82ff2f22089212bc40d035a0b2c9ad843100561752112c0fb044908ce10b81b5064a12e411987d50afd03ee01e8463042e12dc19285810afe061cbcb409d8d66027401e84630c6903c610b86830af20c0204ec04108be4b742fa8033007a118c3ea8919032d01861818af6807b0f24030803d013a03c407d423b8afa1d62078c69b063603f419b805d0f12465c078919b09aa38b207dc09d079201743c49192813b0f2404e80fb2351045602e81c5122a1094bbf40fb80c200f4192821701f652e411d857e81f752e410b8061007a06d40b98325079201742bf8581247248149a78f030372489c938832704a601ea04ec21700c200f40da817306360f2407e8337064a03fc02e807d013a03ec257857f1422160478181b904760c9c08a91ba84771984a3440fb81f612e404b8217036a05cc2e085bf03de017411d9757038a1a0c2be8257032e19acaa788272ba24b4c95f4257863604141678299124d08ee07d95ab044b017447a40fb897211b404b8217036a05cc2e085bf01fa03fc02e80fb030e3b54009814308221d9c136816506a6089420d831d084908960f786b50cde10c4355416588221d4c280815a81f703f40b284b9042e06d40b9831b066e0c9402e85670346014c112857d047603ec2ae853f116a4cc422989b70072483211dd293249a244c91591690666326c64a86d1193903ee12b80fb04761afc8f6915309aa0ccc56c8e2d0a5a36b212bd25724b613549f9863d1c5908ee07d82530d7e146426a93f31c5a1c5c91740fb81f62b64716852d1969089607e8165042e06d42b381a3105606e489080378abe00dc2298887116e14fa0b2c6590ca2483207dc4d523990276030803d0792085c0da8033013a52e407d409d864a085c2bf94a70c6901861e4806900da025401983bf0c6900f602e8061007a071404e857d29721d6204ed89700ba025c1444061813a12b425b8061236a068c2b3805d079206e43c492392486193c8954061813a12dc256805d038a0184ad58165079e490a0b2c7890449018604e84b7095a0174a8883c9013a01841e68627062e12b42c2805d02ca1e2490c82570f064924a2b92452936486433b91590c8a) (ReplayFast.packedGroup 6 0xaa404584ca80470054219801313b6000c3bb40158022000c00981c908e603ac0e5958b11e9004600981130006005418980eb03d2008c2198431032a06b448e81cb0392012c092815b0026569c2308323008a18a41e38833099a0a3c00881a08047000c00a831303d203ac01183972cd2569c48e97f88047000c0098023049a0ca435a876f0eed008e0e78003002a0c4c0f480eb0026044c01183950212577448e81cb039203847bd83b7009605e402380b5020a0afc5ae8327216d008e009876f0006005418981e901d6004c01181c30d964f9c3bb4023800608d43bb40158026044c001801505ca00a41cb803703ea008c00989da804700c40114037872e004c0018077020e4d0c018d69f0eed00be05782b904d100a600a8013298a000c0e581c9024a01dc08393430052068419480ee8053102c1af83b52bb9005600994c5022610cc0e581c9024a01dc083801502de07a411585090342005c0ad4015802610cc0e48077268618c43198107039604940f694c500060054261802b032a06b401481a103aa0a3c41997a28053000c00b88bd032d005621981c905ae041c00184a524a900363159346800700bc006839503961acc20f80130226102c379800303d214240ad4003801a0e54001802f04ce072400981130306072c35980372cca00a4a7d841f04fe10c420586f30102005401882a70086056a014c431270a3084a2582b7059a197c25d802b03d200a4070801510b6086a01bc02f001a0e5435980130226099c20581092bba0b941da80e10dea0d7ca3d80552cca086c00a400d8006004c08986b3001a0bbc0f482e5040e12ec28484330862197c0e581c9289604940d0815b039201bc18b802f128259941b982cd047a1d8a006c01300d600bc3598013022600dc0f784b100e2012400681a900aa37b49d7809d02b65d3204ec013022637b49d7815b2b710126009811300e2081c19482ad051e103c0be83792cca0204a3d9669013a0b3417495e3009e06ec02491d7014619e204ec2cf1cf20fac66393e880e303847ba82cd001a4fbc14740378866072c09881ed0026049c0018113005e01c4166803680e300bc2b58013075208e4000402f80260df2001c0030026044a001c689002600bc00181c8809308742658809208e1f143688e1e806f049c000880903d61bfc159402f8d6612ac00984bd0d66129c255831b0d12230419b8397002607d4011d6412685004e00986b300260d341d68f7300460e5c0178cc7086610b4213833507060744006803711f25d24167402f8026008c1cb8009005e578c2198037869a06f40f7838301c212c4278402f8026008c1a68f7308660032011c01301f60d341718f730396008c2589665010200dc343868b00e201246f6801500620b340174071802600dc343868b05c60d3404080fb2cca01c4aa18031002901c600980370d0e0b8cb328f73059a0b2c1b9403785c6004c07d96650392061c7b986ad0c5600dc16682cb0eda0dca01bc0130d5a198431580fb0392061c0a982e3069a0204b3280310eda0052018c9d30cf100be0178af715b22a6436887c51cb100be387830313a60532011c01301f607240c3834d03960b5c19282a50d12008c2be80fd05c63dcc2b596651532005433c82cd059607f40a6910280471ab402986611235004e017809d005e008c0de83ed02fe05ec05c96f104be02ac16481b900ba16dc13c81d3075a085c009842b0b05004e1718012804700bc17180310066004e009818700e2008a018c02f014e00dc011c023006100de017805d007a118c05c82e31ee603fc78680e105320b3499e842f09ca01841f281fd0e921a8c05f80372f22161207fc02f014e025c04a805d007a118c1718f7301fe0b3408284010486048207fc02f00460b3a053c09d005f00bc1cb80a716920e541718433063216ec02980ff1f8e01ea07fc2e3005e0e5c2199798814f00bc17180ff03865834053843323c505363128ce30a521b446b440a7805e0e5c171807b01fe070c017839501d6525c1cb8fc70866109caf38335014e594c20b40ff805e03ac1cb82e30afa1ad4219877681e3161407587d5050500be1d68217039607240c280ff07d2084c0a6816f069a0c0418c857701e203ac1de802e829b053407f8151039608d407595a72ff203c4c13414d8476072207fc1c9039604941d682e3042e1ad4145825f01fe05fc0a684e903ce18340cb428b8d6a04940ad804b072603aa0a8c547051503c60e581c9030a084c0a883e9030e0eb414f83bb069a03c41b5429f83b2085c07584c30aee15f40d681971de60a7a1ddc1c9030e072c771819700961f5423043ad8b7e00ac137427184e22bb21d4c76f056200020e8c1ef03a2560c05342b192761d9410e82b11a8507d60fa816980ba07120aec15d206212348da411f82d2047a1d2c7d31c8d0e1689d81010ae252e432486d700010de602b82ff003d0dce340842880570eec015436f989e030c5c9436586ca2424986436782e6098c4cb82d486774dd4b6c43338a16144487a43118622055a06fc65901be263a12ec681221502ee05d84a305f9058e12e8162865b0f6c24e8491218105660e580412a09051e0a38158865725540da432786de29aa152c3130976012c15241bf837e38d218ec17304dd0aae155838515b10c5e0f681ee85cf087400042d785ce)) (q (ReplayFast.packedGroup 6 0x1740119504807b01ac01e80730bea000c16a8071054201de18d833e80d701dc0f78013007a01dc024865f289651a400182d50f720d9417b800305aa0b4c3dc879102e2000c02b88a100d6000410e852d113101de01e807383d21aca01ec013007a01cc18984f501d501ce01e800302de00ec02e8023002201a427f81e901660bbc11585c72f7a0b4c16a829d0fc604ac9ae809e80db126c03b8072807b004c01e805d00da027a03bc26104b605d48f5407380e6033c129856f245101ce905856f22a501b6036801303d212e422a803d0166025445680030172015c02e82d305aa0adc15e82bf0fc6022c07b869500ee0984104811100e501de00180b900ae16ac06c80738256182c176406d802600f4011805d02b218d201ec31303d200f457b8089018d00f6001831301d613cc16a947907720ed401e831303d2183c00182d3057a475400182d505a609d41e1403d862607a407584f30006058c16a947907e20fe401e8003062607a45ae8371003d00f62458b5d0ade165417e401382de004c0f4803d00da01e4001822b01561a3c34b82d500ee14141d98073049101de00981e900f2000c16a86ed00ed02ae03c8003002602ac22a806d03d2022c16a4079802602ac22a88e900da07a403c808b05aa097c177821726860c8400d40a3886607ba03cc01300da028c05588e90d2e01e2058c7b9065d02ae009806d015502be0b7826e815707a418d821e81471a2425388c1045901e601e8fc680db01b405182d480db000c03c806d119901e6055803d00260b94177807908662d72055c0130d121ab425381e90cb602aa051c0a3002607a415080ab92aa0bba053c0bd12e225bc12a8f80814723a401e8013094e05bc0f480d701a21154276808d298a3f1a04ec003012f166c00d408d842e31a4237838f0dd5022e0b7813f0dca60ca03bc003049d01c60b7832a807b004c01e81e902de1a242538661027e132495483c1067d00f6009846300e201b4254803f1ba600f49a18627009608c2038c01303d2130c22a84572a4e3ddc176404b85360a641164013802647ec038401380961acc009846300e200f4050407180961acc0744013a6a2543cb03847300e2004c02b4071800605b400d40138176004c2b88497094641d2025d4650095015621981c0809756649a888e91f8d012625d80f4808f000c02885a51c3d010e37a8e1d044616c485540378a3a00dc0218af7043624a440b88f32c362a4a021c037000601440708223008638b468794c1008e3872021ce5716f6010c693804783da42ca021c3e301ce15240428cc2806f00dc6f08dcf1a06039c6eb403783be00dc11180430a3a205c40987f910ea0464be5842101ca318c1fe8258808713e470f403795ee2b6454f85131589008e0dc801080270bf42b890892466095490940118006008c04a809700ba004405c81e900ae0e14009875929b6307a009d3450d6e51a43c4858a8023011c00980030046025c16b803700ba071447a95ab0eb202cc0088043008b000c3dc93910f4a51e2021c7312b423b8c001830b01ba02b43dc876b0f2205cc34985d5032a12e2009c0030046025c16b803700ba071447a8ee3008656ac3ac830b0026004403e83ad007a118c19c808d06ba01fc2e5815b061a045465380450ed22a643ce804728f202dc08e87f910f2108c21083d91289011e00182d4808b526c884870f03c5010e011805d038a23d4ad587590e6202cc04a80110006027cbbf869528ce0d4c1ac8043042e0ce413683cd0d55010e011805d0eb2071447a95ab013e1a540018057008612b4080858b04c2544a021d4e9004500de25b94db064a45041ae821100ad00c629b80c325620772011c02308c600f4a8740238022267c0018023032a06b42a380b900ae1acc2c58c1f0c6a08940b484e72cb21752011c34b0d66008a014c6ed0f71004e103856300250046018801103de12b4001802900ad00c6001801100ae543c014d1bf0ade4532009c00305a5004601e831908c6251a001c0130006004418b805d005259941a3837d000100a600883170006017400988f50eb25a14a274023aa1e051a00cc2d7002b05bc0da40118022000c02e807d0a3a00540f682ff04ce098c1f783290bf22dc421a83fd081a0414be696b106b6208400c870f013e5dac0fe83b121d9006604f81fd180e5c5c64b40158026000c089805d002a07a425b801900460fac0f880e10719008e00c8003002a12dc001805d16725f3416695dd002604143b7825c803300540f48003016600ac02e842b086206540d6802904a20f1400c822f106204ac0e24019832a00ac0018015016610ac21881e9035a00a412883c5095a025c009801f0226006401181b902b60c244464023832a00ac0018015016610ac21881e9035a00a412883c500460a3c25b801300ba07143a0830906aa1192014c003016601740098031045e156401493a8806304a409681c4805309dc13d82ce804706b40ca84310856000c00a8097016602540158013005e0f4401181052db24ebc15f870504ad008e00982ad02ee07fc058873a802b1acc00a80130006543c31a80130d6619a435b800300ba065a00ac6b30006004ca8788150c69004600982708007000c0088015086608340098015002210cc0f7854713b60e541cb800309e62d2413180232b1622f40e1847726fe) (q (ReplayFast.packedGroup 6 0x3dac41187f9068a16446694021842e011c0eb401d840e001410b801d06a201dc00185c90b8e002c167808307d217ec16f839100425572023c005042e16e400f85d906b61b1c0978e24803b01dc3b0852d042e0014012800b008e020c00e82b30f660304bdc84d902ce36fa041c217000a0094041859b03ad020e29680830a5a085c00280250b72166c69785d919b20304363810c8107085c002802519ee365c060816709b1011e002800b00ee03b43b08217040e0b34082870f21da052438182b1008e007469d404781da085c002802503c2011c1ad826480ef085c103814f18cd0076002840b0006085c10385c9003a154416f83e9072200842998f0a800b081c0028217029e015a022c1cd0bd213140228569108900160028207042e01dc089818b0bf21a040fd92c110e6020c387810521da25e40a44083840e1a0438781050105001610b80770226015c0028af71c8a37c45ff80ed07b20812002c0050806085c28d8056800b085c03b80570b8e02240028ac71bb60cf4684808b02e203e2045c21700ee044c5638ddb2d4a224c40f4005800a085c0fc404b8b2e015a002c08907b2081c10b80570bf225e49d992c510e621d407682b52582204c5b380051a3e3d6402540059b6e10442e4828104ea00146658e4700260fe43a14089842e01dc08980570b1e2fc2041c3cb21d901e604b805680ef006c10b80738b36015a038c6fd01ca0b74b5c8d4280db12c404140619cf2043a02fc1c31102056a006c1e90019016618382d08097318c57580e31c6901162628330807f1dbc173403d88063bc201ac035007a068c050403d806a004400d4035806a08cc099803d007e4a6424f908a807f128c24e9084807b11c410b81b102de020a01ac6b3006a00f429384a3091a4a3a01ec03d041a267c003403d9d46128c7f4403582da1acc106914d007a15c4014858505264d9c01a80f326a200fc3be908a807f128c90a90cf246a194c14380a4807b423c25192a08053015c012c0030035005610b832e801b005401280130c56131c22b800d06261e4c31c863302de0b4c16a8275049e0fe49868f050e121d4402284ed01a20234a6294b71e0e2d74aec8398804b004c31584c708ae18e43198f8b16920b4c7bb952705220854b1c802925a60cba00ac0150026003416982d5057a0adc014803f07e2409c01288a721ee3a1c122839e805318ac0b7804b2a4e288c14b8b490a0a174c81340158026003431582d51f8e549c038804a8027004c014805e802705bc02f81e9045600f4030805f002a004c0f4804908ae0164172801b128201b4024865f0d5a18c4a259469014600042ff81ed06c61974260818d043a0ac438b850b059a047c4c6902080db006c0cd841f27e20196051819e80c30d3402fc6b300b300f400d801500260c4c0f4816c807f0e84a084029807a00a41cf83a103d205bc16982d5007e016400a816f0ba600943638e7b0a0a0a6469e405985a60b5413a841105be53ac15785c70f7206c2014c01503d200a416982d5007e016422a80611d06017a030c2d308220b54356868726f60d94127405f96ba029c9778b4880b3005400981e9009100fe0f4801500260b04123898b027e115402440298052004c00a81e9128100a616a803d06c207a400a80130052417c9209247007e006c0428af6807f1c6438b9243248a0a6c61091f904aa4862014c03d06c20054014803f003500a616a82d303d2133c83090670a1619ec02c8467112221b424c871720ca00a4835405980ca017c82682bf201100fe01e836103d2133c02c8085007e4944030850d21f2040c14286710cfe159c3b8926680c300f41b08fa31f4a0b541698015057e0b0c06482970096105c22b8b4900e6612c3368377034d00fe042805905aa0b4c01e8361002a07a426781371f363e6401f8333057e0b0c48d82970096105c22b8b4900e6612c33681b2807f2b0c56d81351bfe29ba00ac16f007a01ac00a89a500f2534c1378199047d005601e801500f2004c01f8061134a1134035870f03de049c00d859118c6059c2c5810b2281018601e8015134a113403c8061007e0284009806b115a53b4a6984b905a60b3c051835b003e16b403681650edd00fe01e803f00d601dc009803d00f20054035890f03de0224a3489a5024e113411b4089807a00fc035816f0cb60caa00ac217007a01ac00a4079807a01ac0b7826f00f200f4035816f045501e601e8f1f007a02840358089007e01e40458503067e0b5437685c50161022e0b794c9065501e601e803f00f2028403582cd081a0c6c10f833700765ebc32d834f09a653b41f69651047a1aac0f683f2811300f44d2844d00f202840358013097222b4a768089059a3e2c0368127011d02260098079007a2694226806b014212e445694ed08aa015c0368b712a4e0bb203cc03d00d6028c16a803d00d605bc115803d1e3e01e403580ae80f300f44d2844d00d6028c0098079058a5464a6c828880f301ac051805705020284267898b00f200fc025839f074203dc20882eb04960924a72811680f301ac05180a1097222b422a94ed027e092434c84110edd01ce0498b492e6a3e2a035c1e9014100fe25a80a0807b004c01e803f03d201ac25c80490096574a035c03f03d200f4035807194460bb2035d82f007900fe01e9599002600f435980eb007e) (ReplayFast.packedGroup 6 0x40f400a8dce8067001c05e90f0803f000c003801103e600cc06180151a2a0b340828d510e1e032a00ac007016200840d180bd0c0a07cc00f81f7229a208c3fc80c1010e07a400a88c9220900ce0038021016202f430280111c5e007c0fb88230ff203ac672401f8042057c0b38035003d009e0088003000e098c0138d148053008400a859b1a5d009e363810a8043001c01080e7258221cc4bc8002804300840128df08043009400180070022008400d808b02de1ee401d84e10b2e00a401980b91b52101c0848d09261a02940f98027006237b496e403b8022006c04581e9004a37942c780970051009e00380bd0d6643a2010c01b0022043404540118006001c05a80df019e1fd41d180488007009c01080110036000c5e740278022001c07a8389174d008600880198b4a2fc2008c0190106001c05e8605003600440058df10042342401d80271ba900ee00380bd01fa02ec3fa80cf108e0eac1d180e4804f00ec041801b000e02f43028b9d016e03bc0b380a701210086005803b0f2200840058df10106006c00380bd0a2a351c01380f310461fe40758ca68077020c00d800b000e02f401d80eb194e00f600380bd0c0a004201dc7b90106006c00380bd0c0a1fcc3fa92c1258e039c06380ed03ee37c46f983a30122057ca8e80351ba9007646083670d59001e00385a51c6900461c58f16800f001c5f480830035001e003801103b6043c0f6801d01c20134859401d800e000c00e801b0b4638d200ec1e9063a001c012859b1c75001e00380a301b200f40038011003a07a4028802d8b4a076c01b401d803a00440ed802d009a0b5c853402d8146001a00ec01103b60384003834d00f1001e00e854702de267c00380aa803b00b400881db00be0274281980101b600ec00e409d81c20134359832c80bf02940b78142805b004402f802d133e001a02fc0ab02de05cc37a401180220374028809d08060e2c02f409d81a200447228e151bb6098c16686c7013903460088e471c8a034470a409d813a357206ec03d0022036620180dd1c29017e06c8e14807b000c6ed4011814604440898a27000f1acc0b685970b42049c0b780a5022a00c427380e902ba38c45b184e11e72001c01e899d0022017a08ac0b916c5044e1ad83a500490446782810f9c8e06fc6ed80030ffd04360b780aa82170f8c05f81090a2e037a07dc173015503161f180fa8093204c062401d80924d7c261400d803a0032084c33d001901c6038800c820f0dbc0064005800a0cea021c0430019015600280548017002c0064103889e0032080c00504a1021e043800c81ff00140c440fdabd6003207dc549001903e6002836c81ef001413640f5841e0032079c4ef001903be26b800c81db3dac00640eb868a0032074c0051105039eba5800c81cb0a3400640e3800a0bfa06fcfcd001903769d9800c81b33d0c00640d790b6003206ad753001903465bd800c819f549400640c9800a401a063d6a50019031627c800c8187530400640c18236003205fc0c1001902f6076800c8177031400640b581860032059c0050ba902c6296800c815f00140d840ab800a0702052c00503690276178800c804f074c0134019800a147400c405b800a0a3c1f4802f2ae60bbc4cf403d800a05bc0da899f02ba03a42bb959480630f9c9c480e8801b0034575803d000600c201ec03d158d009e9778026808b1ee416d403d95d6016c01e824d157e106401e804500ae259c1694045807a02ac1ec824d15ee003456c856711ce1dbc04e8ab108ba21ec572870f04d618047fc8044813b02bc01ec419061629cc0068ad915ee2a1c4bc887510262494052803d0a262a9c05980b1016a2aec29c8a99013a2baa05ac419061629cc54389790e2221d2059c00d15b229cc2f48af706ae2be2058c0ab07b2106401e842105f621ca057c96704e1029600680b715b202941d380ab88320c2c53940a588320ffc01e824d157d027657b974510ee1f5c43c88f30d460e241fc8419001a3ca41bf809d00ea51e4ad38992813b2bdc36380fd0a3a1c8a02dc00d00631694028400d801a2bac0b780a50455003657580af01561064018805b14e6027400d80b901aa00cc0068a98813b29cc20c803d1de1016e055820b016500c654380ab083200f457580af016a29cc2f2805b0f224c3437683f90062006c05c8ae505ea2ac4058882902be029404e80b709be0da41ba8381038e2afc2128aba80b72bac05a8a73150e02ac57c8ae5126a016c57b40b582fe02ce2d2801a81634b044398978815f028c576858d15d502ae56382710006006c053c34d02d902960f485a0806b005401a40a3800a0bba022c89f0089027e0d1837a80bf020c02f409d82de080a04bc00305ed01d6131807480d701ac3cf40398072037a008c0110c390216042877a80bb0174a704095810a5dca011c0232e61023e0f68e6a811b0174466408b80063752044c02b05b102160db81bc810709e4001814480ef10540b54047882a19b201eca8708062b1a018ca8714e600f457540219bfe375200ec02105d6007409c86b50006055c3a6912480430bac00e81391c3a39545f78cd1010a00c200ecb1117e21d3c09d82eb0d6a000c1514005803a085c730809d0009007600e8217000a00942cd8aec803b085c00e853d1c75007600280250a5a01dc076801d0042)))) (q (q (ReplayFast.packedGroup 5 0x2403e8011000a0ca400785a503ca22fc02180c50281004600283290dea00448d5917b2156169405f803880230014007801880130024002828f059a09a2002c003004200441c5801d000a007c211885510e9004600f801080470fc4049822901fd007e022801d803a005421e8027003e0fd41008b9d2d56008c187814b015203342cd816d01220644069846f00ce25641cd4023803a0164013401f8006008400e8307010a0254b6e823e803b001400c4015814605b2008c005179d001e43a881301a90016039816d0022005400289590039001600a80110f2205cc0ed81a3000a02ac05284ad06ba01fc2e780230ebe017416a944505a500160038015014e00440b981db034602940d3800502aa17fc00f823508da16940ab81db063e06941d78036803f000c0ed815502e602ac47a8157062a0c142f1802d016a00a43128063057e3f1c6024007802a029c008879103b6068c00f81a70066055400382c505820aec49080d7006a0c4447a4035925a055a003c003002205cc0ed80ab000e00d4083802c806b17fc0818715206206ac8a1403380061c3c1d885fe803f08fc00ac011063a005400f402d8f460d0a014c0b5017e345200fc0a70059005600f8015005200440ed81a30066067c0ab83f9058e0c7ca3c403380ea0e82014c01f002a00440ed81a30dd200a43d1803307420e7c1a087a30536528c14a87912afa035c120839e806723d41a39469000100a607d8010803f12dc0348015002205cc0d180ab003e017416a8099073e0fd416f80750f461e6a00fc01102e602ac0d180691ba6005405388f50eb21e943d1857905aa03e41534015814e00443c8817303b63dd400a801f096e5b6c04681d9015a1d642bc80b2803f007c013c00300431694631401f814e076c0d1819302aa0e7c0cf4015863a00460b687b905ca00441c5842310ea204c06a81351c3d00466f9903d1bc9001e6f882211cad000e0038003002237c2003c03d0041000e00380110042000c047903d1cad001e00181db03e6005400381e900661a440088e2d016a42ca003c007017a009c873801f05ad009e00f81f3000e004400181db055638b434880b5214d007e0b780ae802b00840438007034602f40f9903b013643c2008c02102da007c00a8003000e00d413186c70216004478280288023005400f8007002202f40f98027059a0414225870f222500d600f8007004200f400880b1239607a46ea401f802a008401e801103da00ec6ea834d00e5005600380b10042068c05e81f3002a007c01a803b82da008201ac1e9069a439c09388c91d5d007e001801105e6008200ac003004200f4008801f1be6) (q (ReplayFast.packedGroup 4 0x2c16482270186058200ec6b5000a002c164919f044e0f7c88f83d3018604e200cc6b5000a002c164862d00f6449200bc00508160324b5182ad051e07540d18433085a45d40449481059d004e00280270816032415696a3051e07540d18093002610b48ba83d1082e0ae41674013801600240cf400f800a009cb5182ad051e0ca40ea800b03460fa41c8861105be063c1848077004604f4b5b400b8006008400281a3001e055c00282ad051e003c0d1800b1cf24e2a005c005055a068c092828f00de004c0ce82df07220fa400581ed059a01dc10c82f90f261dac00b4013800a0fa40b682ad051e103c00781d5001600240d196a30c82004cbcb8019054a00ac219802f125a0d2200cc0050d1200049c18433068d004e1a684bf098615f42bb81ad00560404182830d032d002e0d1801302ae002c0024013800a002c00283e9034655f40098019167211149a54019834655f4002839126960754147840f011200bc188401388a200260018021000a0024194800f001a068c002828f29a6232c004838705d60ca4007816f00d602ac16682e10026017404f4009800a0ab414783290346002405088cb069a01aca6a94d300b60b341708013191d00460028329001e1bd44d3827321550026002828f001e3c340d180a11196103c0648dd30082) (ReplayFast.packedGroup 3 0xb24006800907d20fac07080108013001407180090016067c007843300263b0caf4883d0102254a009c005081e032414781d50012002c0cf800f0346004c166839d12ae4fa2009c0090016067c00780130b76069c002840f0192068c00b802b03aa0a3c01783d122ea014c07182c9001a03840088951059e011c027806d1f8e0c9c33c81232129005e002800900160192009c00b0012001402a819e801f003c002802708160324b5182ad051e0ca40ea81a30026005c1f582cd003210cc8ba8089005e0f4200cc0090aa6006200bc005004e0ca400786b50016002400b801d070e36846d1801f206e06bc892401f800a))) (q (ReplayFast.packedGroup 2 0x1c00796970302259c21f86b300c203c2007c009001a07a40254007800a00340f48030800b0024002800d03d2165c02b80b90035000e006801103d20024001800b010631145c98c4f000e003a008c0030b42318a007c0032e8a303a006c00901ed002e002801a80130094002c0030042005400280e30016) (q (ReplayFast.packedGroup 1 0x2c4b38002800300240038005001a000c3b78057007e000413e82b30eca01c43d4400d8016093400140078106002a002c003001a07a4002800b049a) (ReplayFast.packedGroup 0 0x482d30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34373 : (runProg 6 (evenMask 217) (s34373,get4 s34373 0) p34373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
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
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h44 h60 h63 h64 h72 h80 h84 h88 h103 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34373 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3410,Z6714,(R u1 Z3 1)⟩,⟨Z768,(R Z4596 u106 106),Z7519,Z768⟩,⟨(R u29 Z1555 29),(R (R Z5192 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2393 45),(R Z5772 u106 106),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z147,Z3632,Z6857,Z147⟩,⟨Z1095,(R (R Z4777 u72 72) u106 106),Z7770,Z1095⟩,⟨Z1821,(R (R Z5332 u84 84) u103 103),Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z5976,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3866,Z7143,(R (R Z348 u72 72) u103 103)⟩,⟨Z1333,Z4910,Z1333,Z1333⟩,⟨Z1972,(R (R Z5453 u63 63) u127 127),Z1972,Z1972⟩,⟨Z2794,Z6220,Z2794,Z2794⟩⟩,⟨⟨Z545,Z4194,(R (R (R Z7410 u16 16) u64 64) u80 80),Z545⟩,⟨(R u60 Z1426 60),(R (R (R Z5053 u63 63) u120 120) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2237 u108 108),Z5623,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z6428,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3463,Z6774,(R u65 Z32 65)⟩,⟨Z898,(R (R (R Z4648 u63 63) u103 103) u127 127),Z7584,Z898⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5227 u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2487 u80 80) u108 108),Z5802,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3677,(R (R Z6935 u16 16) u80 80),(R (R Z192 u72 72) u84 84)⟩,⟨(R u88 Z1137 88),(R Z4808 u72 72),(R Z7842 u64 64),(R u88 Z1137 88)⟩,⟨Z1837,(R Z5363 u84 84),Z1837,Z1837⟩,⟨(R u60 Z2645 60),Z6024,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4019 u72 72) u103 103),(R (R Z7196 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1354,(R (R Z4945 u84 84) u106 106),Z1354,Z1354⟩,⟨Z2033,(R Z5488 u106 106),Z2033,Z2033⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6294 u16 16) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z564,(R Z4262 u84 84),(R (R Z7442 u16 16) u80 80),Z564⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5081 u84 84) u106 106),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u60 (R u44 Z2256 44) 60),(R (R (R Z5649 u63 63) u120 120) u127 127),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3183,Z6516,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3512,Z6796,(R u65 Z65 65)⟩,⟨Z960,(R Z4716 u120 120),Z7697,Z960⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5261 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z261,Z3741,Z6995,Z261⟩,⟨(R u88 Z1181 88),(R Z4850 u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z1869 u108 108),(R (R (R Z5389 u63 63) u84 84) u127 127),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2720 113),Z6096,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z482,Z4070,(R (R Z7299 u16 16) u80 80),Z482⟩,⟨Z1389,Z4980,Z1389,Z1389⟩,⟨Z2052,Z5527,Z2052,Z2052⟩,⟨(R u60 Z2947 60),(R (R Z6334 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4368 u63 63) u127 127),(R (R Z7462 u16 16) u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z5126 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),(R Z5698 u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3316 u120 120) u124 124),Z6572,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3574,Z6831,(R u1 Z102 1)⟩,⟨Z1004,(R Z4745 u72 72),Z7723,Z1004⟩,⟨(R Z1763 u106 106),(R Z5296 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2552 113),(R (R (R Z5859 u63 63) u120 120) u127 127),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3816,(R (R Z7069 u16 16) u80 80),(R Z297 u72 72)⟩,⟨(R u93 Z1286 93),(R (R (R Z4879 u72 72) u103 103) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1947,(R (R Z5413 u84 84) u120 120),Z1947,Z1947⟩,⟨Z2768,Z6156,Z2768,Z2768⟩⟩,⟨⟨Z513,Z4146,(R Z7352 u64 64),Z513⟩,⟨Z1409,(R (R Z5028 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u44 Z2152 44),(R (R Z5576 u63 63) u127 127),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2999,Z6378,Z2999,Z2999⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4510 u63 63) u127 127),(R (R Z7486 u16 16) u80 80),(R Z695 u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z5164 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2334 45),(R (R Z5734 u106 106) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3351,Z6660,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,Z6737,(R u65 Z20 65)⟩,⟨(R Z774 u80 80),(R (R Z4619 u63 63) u127 127),Z7529,(R Z774 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5201 u84 84) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),(R Z5779 u120 120),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z160,Z3639,Z6872,Z160⟩,⟨(R Z1117 u24 24),(R (R Z4784 u72 72) u84 84),Z7783,(R Z1117 u24 24)⟩,⟨Z1825,(R Z5342 u84 84),Z1825,Z1825⟩,⟨(R u113 Z2604 113),Z5988,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3875,Z7160,(R Z352 u103 103)⟩,⟨Z1341,(R (R Z4920 u63 63) u127 127),Z1341,Z1341⟩,⟨Z1976,(R (R Z5463 u63 63) u127 127),Z1976,Z1976⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z6236 u16 16) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z550,Z4218,(R (R Z7417 u16 16) u80 80),Z550⟩,⟨(R u60 Z1431 60),Z5062,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2241,(R Z5630 u103 103),Z2241,Z2241⟩,⟨(R u60 (R u44 Z3072 44) 60),Z6440,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,(R (R Z6782 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z926,(R Z4666 u106 106),Z7599,Z926⟩,⟨Z1639,Z5233,Z1639,Z1639⟩,⟨(R u113 Z2507 113),Z5809,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3684,(R (R Z6940 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1148,(R Z4814 u72 72),Z1148,Z1148⟩,⟨Z1848,(R Z5373 u84 84),Z1848,Z1848⟩,⟨Z2651,(R (R Z6044 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4024 u72 72) u106 106),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z441 65)⟩,⟨Z1358,Z4956,Z1358,Z1358⟩,⟨Z2038,(R (R (R Z5493 u63 63) u106 106) u127 127),Z2038,Z2038⟩,⟨(R u49 Z2902 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z573,(R Z4306 u84 84),(R (R Z7447 u16 16) u80 80),Z573⟩,⟨(R u29 Z1473 29),Z5093,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 (R u44 Z2261 44) 60),(R (R Z5662 u63 63) u127 127),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3202,Z6528,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3531,Z6803,(R u65 Z69 65)⟩,⟨(R Z983 u84 84),(R (R Z4730 u63 63) u127 127),Z7702,(R Z983 u84 84)⟩,⟨Z1712,(R (R Z5276 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R (R Z5839 u106 106) u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z269,Z3761,Z7022,Z269⟩,⟨Z1186,(R (R Z4860 u72 72) u103 103),Z1186,Z1186⟩,⟨(R u109 Z1905 109),(R (R (R Z5393 u84 84) u103 103) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2736,(R (R Z6112 u16 16) u80 80),Z2736,Z2736⟩⟩,⟨⟨Z488,(R Z4096 u106 106),(R (R Z7304 u16 16) u80 80),Z488⟩,⟨Z1393,Z4997,Z1393,Z1393⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5543 u103 103),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u60 Z2958 60),(R (R Z6341 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4418 u63 63) u127 127),(R (R Z7466 u16 16) u80 80),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1495 93),(R Z5141 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),(R (R Z5707 u63 63) u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3320,Z6586,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,Z6836,(R u65 Z116 65)⟩,⟨(R Z1015 u24 24),(R Z4751 u72 72),Z7730,(R Z1015 u24 24)⟩,⟨Z1789,(R Z5303 u120 120),Z1789,Z1789⟩,⟨(R u113 Z2556 113),(R (R Z5868 u63 63) u127 127),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z305,Z3821,(R (R Z7076 u16 16) u80 80),Z305⟩,⟨Z1304,(R (R Z4887 u72 72) u106 106),Z1304,Z1304⟩,⟨Z1954,Z5433,Z1954,Z1954⟩,⟨Z2778,(R (R Z6174 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z522,(R Z4158 u103 103),Z7371,Z522⟩,⟨Z1413,(R (R Z5032 u103 103) u120 120),Z1413,Z1413⟩,⟨(R u44 Z2191 44),(R (R Z5586 u63 63) u127 127),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3045,Z6390,Z3045,Z3045⟩⟩,⟨⟨(R Z718 u80 80),(R Z4522 u103 103),Z7491,(R Z718 u80 80)⟩,⟨(R u93 Z1527 93),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2338 45),(R (R Z5742 u63 63) u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3372,(R Z6670 u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,Z6761,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4624 u103 103) u106 106),Z7554,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1590 93),Z5213,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5788 u63 63) u127 127),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z166,Z3645,(R (R Z6886 u16 16) u80 80),Z166⟩,⟨(R u88 Z1122 88),(R (R (R Z4791 u72 72) u84 84) u103 103),Z7788,(R u88 Z1122 88)⟩,⟨(R u44 Z1829 44),(R Z5352 u84 84),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2614 113),Z5998,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z366,Z3879,Z7168,Z366⟩,⟨Z1345,Z4932,Z1345,Z1345⟩,⟨Z1996,Z5475,Z1996,Z1996⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6240,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z556,(R Z4238 u120 120),(R (R (R Z7422 u16 16) u64 64) u80 80),Z556⟩,⟨Z1440,Z5071,Z1440,Z1440⟩,⟨(R u44 Z2246 44),(R (R (R Z5637 u63 63) u106 106) u127 127),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6448 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,(R (R Z6787 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z932 u84 84),(R Z4678 u120 120),Z7620,(R Z932 u84 84)⟩,⟨(R u88 Z1647 88),(R Z5240 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2511 113),(R (R (R Z5819 u103 103) u106 106) u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3691,(R (R Z6944 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R Z1171 u24 24),(R (R (R Z4825 u63 63) u72 72) u127 127),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1856,(R Z5380 u84 84),Z1856,Z1856⟩,⟨(R (R Z2678 u84 84) u124 124),Z6064,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z459,(R Z4042 u72 72),Z7278,Z459⟩,⟨Z1365,(R Z4962 u120 120),Z1365,Z1365⟩,⟨Z2043,(R Z5499 u120 120),Z2043,Z2043⟩,⟨(R u113 Z2921 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u44 Z580 44),Z4322,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u44 Z580 44)⟩,⟨(R u29 Z1483 29),Z5100,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2299 45),Z5678,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3208,Z6546,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z88,Z3538,Z6809,Z88⟩,⟨Z988,(R (R Z4735 u72 72) u84 84),Z7708,Z988⟩,⟨Z1735,(R (R Z5285 u103 103) u106 106),Z1735,Z1735⟩,⟨(R u49 Z2528 49),(R Z5845 u106 106),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z283,Z3765,(R Z7030 u64 64),Z283⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R Z4869 u72 72) u106 106),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1925,(R (R Z5401 u84 84) u106 106),Z1925,Z1925⟩,⟨Z2748,Z6130,Z2748,Z2748⟩⟩,⟨⟨Z499,Z4122,Z7309,Z499⟩,⟨Z1400,Z5007,Z1400,Z1400⟩,⟨(R u45 Z2089 45),(R (R Z5558 u63 63) u127 127),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2979,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4442 u106 106),(R (R Z7476 u16 16) u80 80),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1499 93),(R Z5153 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),Z5719,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3327,Z6596,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,Z6842,(R u65 Z126 65)⟩,⟨(R u29 Z1057 29),(R (R Z4761 u72 72) u106 106),Z7738,(R u29 Z1057 29)⟩,⟨(R Z1812 u103 103),(R (R Z5312 u63 63) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2575,Z5958,Z2575,Z2575⟩⟩,⟨⟨Z315,Z3827,(R (R (R Z7081 u16 16) u64 64) u80 80),Z315⟩,⟨Z1317,(R Z4896 u72 72),Z1317,Z1317⟩,⟨Z1961,Z5438,Z1961,Z1961⟩,⟨(R Z2782 u120 120),Z6184,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z534,(R Z4164 u106 106),(R (R Z7400 u16 16) u80 80),Z534⟩,⟨Z1418,(R (R Z5038 u106 106) u120 120),Z1418,Z1418⟩,⟨(R u44 Z2199 44),(R (R Z5597 u63 63) u127 127),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3049 u124 124),(R Z6400 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z722,(R (R Z4551 u63 63) u127 127),Z7498,Z722⟩,⟨(R u93 Z1531 93),(R (R (R Z5177 u63 63) u106 106) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),(R (R (R Z5749 u63 63) u120 120) u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3385,(R Z6688 u64 64),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3456,Z6769,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4635 u103 103) u120 120),Z7579,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,Z5217,Z1606,Z1606⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z5797 u106 106),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3665,Z6911,(R (R Z188 u72 72) u84 84)⟩,⟨(R u88 Z1133 88),(R (R (R (R Z4798 u63 63) u72 72) u84 84) u127 127),(R Z7807 u64 64),(R u88 Z1133 88)⟩,⟨(R u44 Z1833 44),(R Z5358 u84 84),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2626,Z6016,Z2626,Z2626⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z3996 u72 72),(R (R Z7173 u16 16) u80 80),(R (R Z377 u16 16) u24 24)⟩,⟨Z1349,(R Z4940 u84 84),Z1349,Z1349⟩,⟨Z2001,(R Z5482 u103 103),Z2001,Z2001⟩,⟨Z2846,Z6272,Z2846,Z2846⟩⟩,⟨⟨Z560,(R (R Z4251 u63 63) u127 127),(R (R Z7438 u16 16) u80 80),Z560⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5076 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u44 Z2251 44),(R Z5643 u120 120),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R Z3179 u64 64),Z6502,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,(R (R Z6791 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z941,(R (R Z4705 u63 63) u127 127),Z7688,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5250 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z5824 u103 103) u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z249,Z3733,Z6987,Z249⟩,⟨(R u88 Z1177 88),(R Z4836 u72 72),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1865 u108 108),(R Z5384 u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2682 49),Z6080,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z472,(R (R (R Z4047 u63 63) u72 72) u127 127),(R (R Z7294 u16 16) u80 80),Z472⟩,⟨Z1377,Z4974,Z1377,Z1377⟩,⟨Z2048,(R (R Z5508 u63 63) u127 127),Z2048,Z2048⟩,⟨(R u113 Z2934 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z593,(R Z4342 u106 106),(R (R Z7457 u16 16) u80 80),Z593⟩,⟨(R u93 Z1487 93),(R Z5119 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),(R Z5688 u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z6558,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3563,Z6815,(R u1 Z92 1)⟩,⟨Z997,(R Z4741 u72 72),Z7719,Z997⟩,⟨(R Z1759 u106 106),(R Z5290 u103 103),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2532 49),(R (R (R Z5852 u63 63) u106 106) u127 127),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z293,Z3799,Z7060,Z293⟩,⟨(R u29 Z1255 29),(R (R (R Z4875 u63 63) u72 72) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1940,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1940,Z1940⟩,⟨Z2754,Z6146,Z2754,Z2754⟩⟩,⟨⟨(R Z509 u106 106),Z4132,Z7344,(R Z509 u106 106)⟩,⟨Z1404,(R (R Z5020 u63 63) u127 127),Z1404,Z1404⟩,⟨(R Z2133 u106 106),(R (R Z5562 u103 103) u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2995 u106 106) u124 124),Z6358,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4482 u103 103),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),Z5159,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2330 45),(R Z5726 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3335,Z6620,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3617,Z6848,(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),(R Z4772 u72 72),(R Z7747 u64 64),(R u93 Z1077 93)⟩,⟨(R Z1817 u103 103),(R Z5322 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2586 49),Z5966,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z323,Z3841,Z7124,Z323⟩,⟨Z1323,(R (R (R Z4903 u63 63) u72 72) u127 127),Z1323,Z1323⟩,⟨Z1967,Z5445,Z1967,Z1967⟩,⟨(R Z2786 u120 120),Z6204,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z541,Z4184,(R (R Z7405 u16 16) u80 80),Z541⟩,⟨(R u60 Z1422 60),(R Z5047 u120 120),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2231,(R (R Z5616 u63 63) u127 127),Z2231,Z2231⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6412,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4591 u103 103),Z7513,(R Z747 u16 16)⟩,⟨(R u93 Z1535 93),Z5185,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2382,(R Z5762 u103 103),Z2382,Z2382⟩,⟨Z3395,Z6695,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R (R Z6716 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R Z771 u80 80),(R Z4607 u120 120),(R Z7521 u64 64),(R Z771 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5194 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2395 45),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z148,Z3633,Z6858,Z148⟩,⟨Z1102,(R (R Z4780 u72 72) u120 120),Z7773,Z1102⟩,⟨Z1822,(R (R Z5333 u84 84) u106 106),Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z5978,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3868,Z7148,(R (R Z349 u72 72) u103 103)⟩,⟨Z1335,Z4912,Z1335,Z1335⟩,⟨Z1973,(R Z5457 u106 106),Z1973,Z1973⟩,⟨Z2797,Z6224,Z2797,Z2797⟩⟩,⟨⟨Z546,Z4200,(R (R Z7412 u16 16) u80 80),Z546⟩,⟨Z1427,(R (R Z5056 u63 63) u127 127),Z1427,Z1427⟩,⟨(R Z2238 u108 108),(R (R Z5625 u103 103) u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z6432,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3464,(R Z6778 u64 64),(R u65 Z34 65)⟩,⟨Z906,(R Z4649 u106 106),Z7585,Z906⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5229,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2495 49),(R Z5803 u120 120),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3679,(R (R Z6936 u16 16) u80 80),(R (R Z193 u72 72) u84 84)⟩,⟨Z1140,(R (R Z4809 u72 72) u120 120),(R Z7847 u64 64),Z1140⟩,⟨(R u44 Z1838 44),(R Z5368 u84 84),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u60 Z2646 60),(R Z6026 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z429,(R (R Z4020 u72 72) u103 103),(R (R Z7197 u16 16) u80 80),Z429⟩,⟨Z1355,(R Z4947 u84 84),Z1355,Z1355⟩,⟨Z2034,(R Z5489 u106 106),Z2034,Z2034⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6296 u16 16) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z565,(R Z4280 u84 84),(R (R (R Z7443 u16 16) u64 64) u80 80),Z565⟩,⟨(R u29 Z1468 29),(R Z5083 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 Z2257 44),(R (R Z5652 u63 63) u127 127),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3195,Z6518,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3524,Z6797,(R u65 Z66 65)⟩,⟨Z962,(R (R (R Z4718 u63 63) u120 120) u127 127),Z7699,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5263,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z5833 u103 103) u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z262,Z3756,Z7003,Z262⟩,⟨(R u88 Z1182 88),(R (R Z4851 u72 72) u103 103),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R Z1870 u108 108),(R (R (R Z5390 u84 84) u103 103) u106 106),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2726 113),Z6102,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z483,Z4074,(R (R Z7301 u16 16) u80 80),Z483⟩,⟨Z1390,Z4986,Z1390,Z1390⟩,⟨Z2053,(R (R Z5531 u63 63) u127 127),Z2053,Z2053⟩,⟨(R u60 Z2949 60),(R (R Z6336 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4374,(R (R Z7463 u16 16) u80 80),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1492 93),(R Z5131 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),Z5700,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3317,Z6578,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,Z6833,(R u1 Z103 1)⟩,⟨Z1005,(R Z4746 u72 72),Z7724,Z1005⟩,⟨Z1765,(R (R (R Z5297 u63 63) u106 106) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2553 113),(R (R Z5862 u63 63) u127 127),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3817,(R (R Z7071 u16 16) u80 80),(R Z299 u72 72)⟩,⟨(R u93 Z1287 93),(R (R Z4881 u72 72) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1948,(R (R (R (R Z5414 u63 63) u84 84) u120 120) u127 127),Z1948,Z1948⟩,⟨Z2769,Z6158,Z2769,Z2769⟩⟩,⟨⟨Z517,Z4154,Z7353,Z517⟩,⟨Z1410,(R (R Z5029 u103 103) u106 106),Z1410,Z1410⟩,⟨Z2156,(R Z5577 u120 120),Z2156,Z2156⟩,⟨(R u60 Z3003 60),Z6380,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z696,(R (R Z4511 u63 63) u127 127),(R (R (R Z7487 u16 16) u64 64) u80 80),Z696⟩,⟨(R u29 Z1508 29),(R (R Z5165 u103 103) u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2335 45),(R Z5736 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3352,Z6664,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,Z6748,(R u65 Z21 65)⟩,⟨Z776,(R (R Z4620 u63 63) u127 127),Z7533,Z776⟩,⟨(R u93 Z1580 93),(R Z5203 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),Z5781,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z163,Z3641,(R Z6873 u64 64),Z163⟩,⟨(R Z1118 u24 24),(R (R Z4785 u72 72) u84 84),Z7784,(R Z1118 u24 24)⟩,⟨(R u44 Z1826 44),(R (R Z5345 u84 84) u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2605 113),Z5990,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z354,Z3876,Z7161,Z354⟩,⟨Z1342,Z4924,Z1342,Z1342⟩,⟨Z1983,(R (R Z5472 u63 63) u127 127),Z1983,Z1983⟩,⟨(R (R Z2835 u120 120) u127 127),Z6237,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z551,(R Z4222 u103 103),(R (R Z7419 u16 16) u80 80),Z551⟩,⟨(R u60 Z1432 60),Z5064,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u44 Z2243 44),(R Z5633 u106 106),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6442,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R (R Z6783 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z927,(R (R (R Z4670 u63 63) u106 106) u127 127),Z7606,Z927⟩,⟨(R u88 Z1641 88),(R (R Z5234 u63 63) u127 127),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2508 113),(R (R Z5810 u63 63) u127 127),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3686,(R (R Z6941 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1165,(R Z4816 u72 72),Z1165,Z1165⟩,⟨Z1850,(R (R Z5375 u84 84) u106 106),Z1850,Z1850⟩,⟨(R (R Z2675 u120 120) u124 124),Z6052,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4032 u72 72),Z7239,(R u65 Z446 65)⟩,⟨Z1359,Z4957,Z1359,Z1359⟩,⟨Z2039,Z5494,Z2039,Z2039⟩,⟨(R u49 Z2908 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4310 u63 63) u84 84) u127 127),(R (R Z7448 u16 16) u80 80),(R u44 Z574 44)⟩,⟨(R u29 Z1474 29),Z5096,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 (R u44 Z2262 44) 60),(R (R Z5671 u63 63) u127 127),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3205,(R Z6530 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3533,(R Z6805 u64 64),(R u65 Z70 65)⟩,⟨(R Z984 u84 84),(R (R Z4731 u63 63) u127 127),Z7703,(R Z984 u84 84)⟩,⟨Z1729,(R Z5278 u106 106),Z1729,Z1729⟩,⟨(R u49 Z2525 49),(R Z5841 u106 106),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z270,Z3762,Z7023,Z270⟩,⟨Z1200,(R (R Z4861 u72 72) u106 106),Z1200,Z1200⟩,⟨(R u109 Z1906 109),(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2737,Z6114,Z2737,Z2737⟩⟩,⟨⟨Z491,Z4104,(R (R Z7305 u16 16) u80 80),Z491⟩,⟨Z1394,(R (R Z5001 u63 63) u127 127),Z1394,Z1394⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5550 u63 63) u127 127),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u60 Z2959 60),(R (R Z6342 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4419 u63 63) u127 127),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1496 93),Z5142,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),(R (R Z5716 u63 63) u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3321,Z6588,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R Z6838 u64 64),(R u65 Z117 65)⟩,⟨Z1042,(R (R Z4752 u72 72) u84 84),Z7733,Z1042⟩,⟨Z1791,Z5305,Z1791,Z1791⟩,⟨(R u113 Z2557 113),(R (R (R Z5871 u63 63) u120 120) u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z308,Z3823,(R (R Z7077 u16 16) u80 80),Z308⟩,⟨Z1307,(R (R (R (R Z4888 u63 63) u72 72) u106 106) u127 127),Z1307,Z1307⟩,⟨Z1956,Z5434,Z1956,Z1956⟩,⟨Z2779,(R (R Z6176 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z525,(R Z4159 u103 103),Z7383,Z525⟩,⟨Z1414,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1414,Z1414⟩,⟨(R u44 Z2194 44),Z5587,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6394,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4526 u106 106),Z7492,(R Z719 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5173 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2339 45),(R Z5743 u120 120),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3373,(R Z6672 u64 64),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,(R Z6763 u64 64),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4626 u103 103),Z7555,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1591 93),(R Z5214 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2469,(R Z5791 u103 103),Z2469,Z2469⟩⟩,⟨⟨Z167,Z3647,Z6895,Z167⟩,⟨(R u88 Z1124 88),(R (R (R Z4792 u72 72) u84 84) u106 106),Z7803,(R u88 Z1124 88)⟩,⟨Z1830,(R Z5353 u84 84),Z1830,Z1830⟩,⟨(R u113 Z2615 113),Z6006,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3881,(R Z7169 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨Z1346,Z4935,Z1346,Z1346⟩,⟨Z1998,Z5476,Z1998,Z1998⟩,⟨(R (R Z2839 u103 103) u127 127),Z6242,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z557,(R Z4240 u120 120),(R (R Z7434 u16 16) u80 80),Z557⟩,⟨Z1442,(R (R Z5072 u63 63) u127 127),Z1442,Z1442⟩,⟨(R u60 (R u44 Z2248 44) 60),Z5638,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6494,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R (R Z6788 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z933 u84 84),(R (R Z4689 u63 63) u127 127),Z7621,(R Z933 u84 84)⟩,⟨(R u88 Z1650 88),Z5242,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2512 113),(R (R Z5821 u103 103) u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3707,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z239 65)⟩,⟨(R Z1172 u24 24),(R Z4829 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1857,(R (R (R Z5381 u63 63) u84 84) u127 127),Z1857,Z1857⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6068,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z465,(R Z4044 u72 72),Z7280,Z465⟩,⟨Z1368,(R (R Z4965 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2044,Z5501,Z2044,Z2044⟩,⟨(R u113 Z2927 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u44 Z581 44),Z4326,(R (R Z7453 u16 16) u80 80),(R u44 Z581 44)⟩,⟨(R u93 Z1484 93),(R (R Z5101 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2301 45),(R (R Z5679 u63 63) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3209,Z6548,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3542,Z6810,(R u1 Z89 1)⟩,⟨Z991,(R Z4736 u72 72),Z7709,Z991⟩,⟨Z1736,(R Z5286 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2529 49),(R (R (R Z5846 u63 63) u106 106) u127 127),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z290,Z3767,(R (R Z7053 u16 16) u80 80),Z290⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R Z4871 u72 72),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120)⟩,⟨Z1935,(R (R (R (R Z5402 u63 63) u84 84) u106 106) u127 127),Z1935,Z1935⟩,⟨Z2749,Z6132,Z2749,Z2749⟩⟩,⟨⟨Z502,Z4124,Z7314,Z502⟩,⟨Z1401,(R (R Z5011 u63 63) u127 127),Z1401,Z1401⟩,⟨(R u45 Z2090 45),(R (R Z5559 u103 103) u106 106),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2990,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4452,(R (R Z7477 u16 16) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1500,(R (R Z5156 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u109 Z2326 109),Z5720,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3328,Z6606,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,Z6843,(R u65 Z127 65)⟩,⟨Z1065,(R (R (R Z4767 u63 63) u72 72) u127 127),Z7739,Z1065⟩,⟨(R Z1813 u103 103),(R Z5317 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2576 49),Z5960,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z316,Z3829,(R Z7106 u64 64),Z316⟩,⟨Z1318,(R (R (R Z4897 u63 63) u72 72) u127 127),Z1318,Z1318⟩,⟨Z1962,(R Z5439 u120 120),Z1962,Z1962⟩,⟨(R Z2783 u120 120),Z6190,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z536,(R Z4174 u120 120),(R (R Z7401 u16 16) u80 80),Z536⟩,⟨Z1419,(R (R (R Z5041 u63 63) u106 106) u127 127),Z1419,Z1419⟩,⟨Z2209,Z5603,Z2209,Z2209⟩,⟨(R (R Z3050 u124 124) u127 127),Z6406,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z724,(R (R Z4552 u63 63) u127 127),Z7499,Z724⟩,⟨(R u93 Z1532 93),(R Z5179 u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2363 109),(R (R Z5752 u63 63) u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3392,Z6690,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3458,Z6770,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4636 u103 103) u120 120),Z7580,(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5220,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z5798 u106 106) u120 120),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z189 u72 72),Z3671,(R (R Z6917 u16 16) u80 80),(R Z189 u72 72)⟩,⟨(R u88 Z1134 88),(R Z4800 u72 72),Z7833,(R u88 Z1134 88)⟩,⟨Z1834,(R (R Z5359 u84 84) u120 120),Z1834,Z1834⟩,⟨Z2628,Z6018,Z2628,Z2628⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4014 u72 72),Z7177,(R (R Z378 u16 16) u24 24)⟩,⟨Z1351,(R Z4941 u84 84),Z1351,Z1351⟩,⟨Z2002,(R Z5483 u103 103),Z2002,Z2002⟩,⟨Z2852,Z6278,Z2852,Z2852⟩⟩,⟨⟨Z561,(R (R Z4252 u63 63) u127 127),(R (R Z7439 u16 16) u80 80),Z561⟩,⟨(R Z1462 u124 124),(R Z5077 u84 84),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 (R u44 Z2252 44) 60),Z5645,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨(R Z3180 u64 64),Z6504,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,(R (R (R Z6792 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨Z957,(R (R Z4706 u63 63) u127 127),Z7689,Z957⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5253,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z251,Z3735,Z6989,Z251⟩,⟨(R u88 Z1178 88),(R (R (R Z4837 u63 63) u72 72) u127 127),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z1866 u108 108),(R Z5385 u84 84),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2708 113),Z6084,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z475,(R (R (R Z4048 u63 63) u72 72) u127 127),(R (R Z7296 u16 16) u80 80),Z475⟩,⟨Z1380,Z4977,Z1380,Z1380⟩,⟨Z2049,(R (R Z5520 u63 63) u127 127),Z2049,Z2049⟩,⟨(R u113 Z2939 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z594,Z4362,(R (R Z7458 u16 16) u80 80),Z594⟩,⟨(R u93 Z1488 93),(R Z5120 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),(R (R (R Z5692 u63 63) u106 106) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6560,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3564,(R Z6817 u64 64),(R u1 Z99 1)⟩,⟨Z998,(R Z4742 u72 72),Z7720,Z998⟩,⟨(R Z1760 u106 106),(R (R (R Z5291 u63 63) u103 103) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2549 113),(R Z5853 u120 120),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3800,Z7062,(R Z294 u72 72)⟩,⟨(R u29 Z1261 29),(R (R (R Z4876 u72 72) u103 103) u106 106),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1943,(R (R Z5408 u84 84) u120 120),Z1943,Z1943⟩,⟨Z2755,Z6148,Z2755,Z2755⟩⟩,⟨⟨(R Z510 u106 106),Z4134,Z7345,(R Z510 u106 106)⟩,⟨Z1406,(R Z5022 u106 106),Z1406,Z1406⟩,⟨Z2145,(R Z5564 u103 103),Z2145,Z2145⟩,⟨(R (R Z2996 u106 106) u124 124),Z6362,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z671,(R Z4486 u106 106),(R (R Z7483 u16 16) u80 80),Z671⟩,⟨(R u29 Z1504 29),Z5160,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2331 45),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3337,Z6624,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z139,Z3618,Z6850,Z139⟩,⟨(R u93 Z1082 93),(R Z4773 u72 72),Z7754,(R u93 Z1082 93)⟩,⟨Z1818,(R (R Z5323 u84 84) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2587 49),(R (R Z5970 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z340,Z3854,Z7125,Z340⟩,⟨Z1327,(R Z4905 u84 84),Z1327,Z1327⟩,⟨Z1968,(R Z5447 u106 106),Z1968,Z1968⟩,⟨Z2787,Z6210,Z2787,Z2787⟩⟩,⟨⟨Z542,(R (R Z4186 u63 63) u127 127),(R (R Z7406 u16 16) u80 80),Z542⟩,⟨(R u60 Z1423 60),Z5049,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2232,(R Z5618 u106 106),Z2232,Z2232⟩,⟨(R u60 Z3056 60),Z6414,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4592 u103 103),Z7516,(R Z748 u16 16)⟩,⟨(R u93 Z1536 93),(R (R Z5186 u63 63) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2383 45),(R Z5766 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3397,Z6696,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3413,Z6732,(R u1 Z18 1)⟩,⟨(R Z772 u80 80),(R Z4608 u120 120),Z7522,(R Z772 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5199 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2397 45),(R Z5775 u120 120),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z158,Z3635,(R Z6862 u64 64),Z158⟩,⟨Z1113,(R Z4782 u72 72),(R Z7775 u64 64),Z1113⟩,⟨(R u44 Z1823 44),(R (R (R Z5339 u63 63) u84 84) u127 127),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2602 113),Z5980,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3873,(R Z7151 u64 64),(R (R Z350 u72 72) u103 103)⟩,⟨Z1336,(R Z4913 u103 103),Z1336,Z1336⟩,⟨Z1974,Z5458,Z1974,Z1974⟩,⟨Z2810,Z6226,Z2810,Z2810⟩⟩,⟨⟨Z547,Z4202,(R (R Z7414 u16 16) u80 80),Z547⟩,⟨(R u60 Z1428 60),Z5058,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2239 u108 108),(R Z5626 u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 Z3067 60),Z6434,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨Z35,Z3465,(R (R Z6779 u16 16) u80 80),Z35⟩,⟨Z907,(R Z4656 u106 106),(R Z7587 u64 64),Z907⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5230,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z5806 u63 63) u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,Z3680,(R (R Z6937 u16 16) u80 80),Z194⟩,⟨Z1141,(R Z4811 u72 72),(R Z7851 u64 64),Z1141⟩,⟨Z1845,(R (R Z5369 u84 84) u120 120),Z1845,Z1845⟩,⟨Z2647,Z6036,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4022 u72 72) u106 106),(R (R Z7199 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1356,(R (R (R Z4951 u63 63) u84 84) u127 127),Z1356,Z1356⟩,⟨Z2036,(R (R Z5490 u106 106) u120 120),Z2036,Z2036⟩,⟨Z2893,(R (R Z6298 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z567,(R Z4296 u84 84),(R (R Z7444 u16 16) u80 80),Z567⟩,⟨(R u29 Z1470 29),(R (R Z5084 u84 84) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 (R u44 Z2258 44) 60),(R Z5656 u106 106),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3197,Z6520,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3525,Z6800,(R u65 Z67 65)⟩,⟨Z979,(R (R (R Z4719 u63 63) u120 120) u127 127),Z7700,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5267 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),Z2522,Z2522⟩⟩,⟨⟨Z263,Z3758,Z7010,Z263⟩,⟨(R u88 Z1183 88),(R (R Z4852 u72 72) u106 106),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u45 Z1873 45),(R (R Z5391 u84 84) u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2731,Z6106,Z2731,Z2731⟩⟩,⟨⟨Z485,Z4086,(R (R Z7302 u16 16) u80 80),Z485⟩,⟨Z1391,(R (R Z4990 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2067,Z5537,Z2067,Z2067⟩,⟨Z2953,(R (R Z6338 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4386,(R (R Z7464 u16 16) u80 80),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),Z5133,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),(R (R Z5701 u63 63) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,Z6580,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3581,Z6834,(R u1 Z104 1)⟩,⟨Z1009,(R (R Z4747 u72 72) u120 120),(R Z7726 u64 64),Z1009⟩,⟨Z1787,(R Z5299 u120 120),Z1787,Z1787⟩,⟨(R u113 Z2554 113),(R Z5864 u120 120),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z3818,(R (R Z7073 u16 16) u80 80),Z300⟩,⟨(R u93 Z1292 93),(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1950,(R (R (R Z5417 u63 63) u84 84) u127 127),Z1950,Z1950⟩,⟨Z2770,Z6160,Z2770,Z2770⟩⟩,⟨⟨Z518,Z4155,Z7360,Z518⟩,⟨Z1411,(R Z5030 u103 103),Z1411,Z1411⟩,⟨Z2161,(R (R Z5580 u63 63) u127 127),Z2161,Z2161⟩,⟨(R u60 Z3009 60),Z6384,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z714,(R (R Z4512 u63 63) u127 127),(R (R (R Z7488 u16 16) u64 64) u80 80),Z714⟩,⟨(R u29 Z1509 29),(R Z5166 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2336 45),(R (R (R Z5737 u63 63) u106 106) u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3357,Z6666,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R (R Z6749 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4622 u103 103) u106 106),Z7552,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),(R (R Z5204 u84 84) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z5782 u63 63) u127 127),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z164,Z3642,Z6875,Z164⟩,⟨(R Z1119 u24 24),(R (R Z4789 u72 72) u84 84),Z7785,(R Z1119 u24 24)⟩,⟨(R u44 Z1827 44),(R Z5350 u84 84),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2612 113),Z5992,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z357,Z3877,Z7164,Z357⟩,⟨Z1343,(R Z4930 u106 106),Z1343,Z1343⟩,⟨Z1984,(R Z5473 u103 103),Z1984,Z1984⟩,⟨(R (R Z2836 u103 103) u120 120),Z6238,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z554,(R Z4224 u103 103),(R (R Z7420 u16 16) u80 80),Z554⟩,⟨(R u60 Z1433 60),(R Z5066 u106 106),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u44 Z2244 44),(R (R Z5634 u106 106) u120 120),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6444,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,(R (R Z6784 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z930 u84 84),(R (R (R Z4671 u63 63) u106 106) u127 127),Z7618,(R Z930 u84 84)⟩,⟨(R u88 Z1643 88),Z5235,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2509 113),(R (R (R Z5813 u63 63) u120 120) u127 127),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3688,(R (R Z6942 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1166,(R Z4821 u72 72),Z1166,Z1166⟩,⟨Z1851,(R Z5377 u84 84),Z1851,Z1851⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6058,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4035 u72 72) u120 120),Z7245,(R u65 Z447 65)⟩,⟨Z1360,(R Z4959 u106 106),Z1360,Z1360⟩,⟨Z2040,(R Z5495 u120 120),Z2040,Z2040⟩,⟨(R u49 Z2913 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u44 Z575 44),(R (R (R Z4312 u63 63) u84 84) u127 127),(R (R Z7450 u16 16) u80 80),(R u44 Z575 44)⟩,⟨(R u29 Z1476 29),Z5097,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u44 Z2264 44),(R Z5672 u103 103),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3206,(R Z6532 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3534,Z6807,(R u65 Z71 65)⟩,⟨(R Z985 u84 84),(R (R Z4732 u63 63) u127 127),Z7706,(R Z985 u84 84)⟩,⟨Z1733,Z5279,Z1733,Z1733⟩,⟨(R u49 Z2526 49),(R (R (R Z5842 u63 63) u106 106) u127 127),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z281,Z3763,Z7024,Z281⟩,⟨(R u88 Z1229 88),(R (R Z4864 u72 72) u120 120),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z1920 u103 103),(R (R Z5397 u84 84) u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2744,Z6120,Z2744,Z2744⟩⟩,⟨⟨Z496,(R (R Z4117 u63 63) u127 127),(R (R (R Z7306 u16 16) u64 64) u80 80),Z496⟩,⟨Z1395,(R Z5004 u103 103),Z1395,Z1395⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5551 u103 103),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u60 Z2962 60),(R (R Z6343 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4420 u63 63) u127 127),(R (R Z7474 u16 16) u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),Z5143,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),(R Z5717 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3323,Z6592,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3595,Z6839,(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),(R Z4755 u72 72),Z7735,(R u29 Z1044 29)⟩,⟨Z1799,(R (R Z5306 u63 63) u127 127),Z1799,Z1799⟩,⟨(R u113 Z2558 113),Z5954,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z309,Z3825,(R (R Z7078 u16 16) u80 80),Z309⟩,⟨Z1309,(R (R (R Z4893 u63 63) u72 72) u127 127),Z1309,Z1309⟩,⟨Z1957,(R Z5435 u103 103),Z1957,Z1957⟩,⟨Z2780,Z6178,Z2780,Z2780⟩⟩,⟨⟨Z530,(R Z4160 u103 103),Z7386,Z530⟩,⟨Z1416,(R Z5036 u106 106),Z1416,Z1416⟩,⟨(R u44 Z2197 44),(R Z5591 u106 106),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6396,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4539 u120 120),Z7495,(R Z720 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5174 u106 106) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),Z5745,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3375,Z6676,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3454,(R (R Z6764 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4628 u103 103),(R Z7556 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5215 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2475,(R (R (R Z5795 u63 63) u103 103) u127 127),Z2475,Z2475⟩⟩,⟨⟨Z176,Z3649,(R (R Z6902 u16 16) u80 80),Z176⟩,⟨(R u88 Z1125 88),(R (R Z4794 u72 72) u84 84),Z7805,(R u88 Z1125 88)⟩,⟨Z1831,(R Z5354 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2616 113),Z6008,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z3946 u106 106),Z7170,(R Z375 u16 16)⟩,⟨Z1347,(R (R Z4936 u63 63) u127 127),Z1347,Z1347⟩,⟨Z1999,(R (R Z5480 u63 63) u127 127),Z1999,Z1999⟩,⟨Z2841,Z6258,Z2841,Z2841⟩⟩,⟨⟨Z558,Z4248,(R (R Z7435 u16 16) u80 80),Z558⟩,⟨Z1445,(R Z5073 u84 84),Z1445,Z1445⟩,⟨(R u44 Z2249 44),(R Z5639 u120 120),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6496,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,(R (R Z6789 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z934,(R (R Z4690 u63 63) u127 127),(R Z7622 u64 64),Z934⟩,⟨(R Z1655 u80 80),Z5245,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),(R (R (R (R Z5822 u63 63) u103 103) u106 106) u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z244,Z3726,Z6953,Z244⟩,⟨(R Z1173 u24 24),(R (R Z4831 u72 72) u106 106),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1860,(R (R Z5382 u84 84) u103 103),Z1860,Z1860⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6072,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z466,(R (R (R Z4045 u63 63) u72 72) u127 127),(R Z7286 u64 64),Z466⟩,⟨Z1369,(R Z4972 u106 106),Z1369,Z1369⟩,⟨Z2045,(R (R Z5502 u63 63) u127 127),Z2045,Z2045⟩,⟨(R u113 Z2928 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u44 Z585 44),Z4334,(R (R Z7455 u16 16) u80 80),(R u44 Z585 44)⟩,⟨(R u93 Z1485 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),(R Z5681 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3306,Z6552,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3543,Z6812,(R u1 Z90 1)⟩,⟨Z992,(R Z4737 u72 72),Z7710,Z992⟩,⟨Z1750,(R Z5287 u103 103),Z1750,Z1750⟩,⟨(R u49 Z2530 49),(R (R Z5848 u106 106) u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z291,Z3793,Z7057,Z291⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R Z4872 u72 72) u120 120),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120)⟩,⟨Z1936,(R Z5403 u84 84),Z1936,Z1936⟩,⟨Z2750,Z6134,Z2750,Z2750⟩⟩,⟨⟨(R Z507 u106 106),(R Z4126 u84 84),Z7321,(R Z507 u106 106)⟩,⟨Z1402,(R Z5017 u120 120),Z1402,Z1402⟩,⟨(R u109 Z2121 109),(R Z5560 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2993 u106 106) u124 124),Z6350,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4462,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),(R Z5157 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),(R (R Z5724 u63 63) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3331,Z6608,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,Z6846,(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),(R (R Z4768 u72 72) u84 84),Z7742,(R u93 Z1070 93)⟩,⟨(R Z1814 u103 103),(R Z5318 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2578 49),Z5962,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z320,Z3830,Z7120,Z320⟩,⟨Z1321,(R (R Z4899 u72 72) u120 120),Z1321,Z1321⟩,⟨Z1963,Z5441,Z1963,Z1963⟩,⟨(R Z2784 u120 120),Z6192,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z537,(R Z4176 u120 120),(R (R Z7402 u16 16) u80 80),Z537⟩,⟨(R u60 Z1420 60),(R Z5043 u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2229,(R (R Z5607 u63 63) u127 127),Z2229,Z2229⟩,⟨(R Z3051 u127 127),Z6408,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4587 u63 63) u127 127),(R Z7500 u64 64),(R Z745 u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z5182 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2364 109),(R Z5757 u120 120),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3393,Z6692,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3460,Z6771,(R u65 Z30 65)⟩,⟨Z883,(R (R (R Z4646 u63 63) u103 103) u127 127),Z7582,Z883⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5221 u63 63) u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2485 u80 80),(R Z5800 u106 106),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3672,(R (R Z6932 u16 16) u80 80),(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 Z1135 88),(R Z4804 u72 72),Z7834,(R u88 Z1135 88)⟩,⟨(R u44 Z1835 44),(R Z5361 u84 84),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u60 Z2633 60),Z6020,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4015 u72 72),(R (R Z7188 u16 16) u80 80),(R (R Z379 u16 16) u24 24)⟩,⟨Z1352,(R Z4942 u84 84),Z1352,Z1352⟩,⟨Z2030,(R (R Z5484 u103 103) u120 120),Z2030,Z2030⟩,⟨(R (R Z2862 u24 24) u64 64),Z6284,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z562,(R Z4254 u84 84),(R (R Z7440 u16 16) u80 80),Z562⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5078 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u60 (R u44 Z2254 44) 60),(R (R Z5646 u63 63) u127 127),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R Z3181 u64 64),Z6510,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3508,Z6793,(R u65 Z63 65)⟩,⟨Z958,(R (R Z4707 u63 63) u127 127),Z7691,Z958⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5257 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z5828 u103 103) u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z255,Z3738,(R Z6991 u64 64),Z255⟩,⟨(R u88 Z1179 88),(R (R Z4841 u72 72) u103 103),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1867,(R (R Z5386 u84 84) u120 120),Z1867,Z1867⟩,⟨(R u113 Z2713 113),Z6092,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z478,Z4050,(R (R Z7297 u16 16) u80 80),Z478⟩,⟨Z1383,(R (R Z4978 u63 63) u127 127),Z1383,Z1383⟩,⟨Z2050,(R Z5524 u103 103),Z2050,Z2050⟩,⟨Z2942,(R (R Z6330 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z599,Z4364,(R (R Z7459 u16 16) u80 80),Z599⟩,⟨(R u93 Z1489 93),Z5122,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),Z5693,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3314 u120 120) u127 127),Z6562,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3566,Z6829,(R u1 Z100 1)⟩,⟨Z999,(R (R Z4743 u72 72) u103 103),Z7721,Z999⟩,⟨Z1761,(R Z5293 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2550 113),Z5855,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3811,Z7066,(R Z295 u72 72)⟩,⟨Z1278,(R (R Z4877 u72 72) u103 103),Z1278,Z1278⟩,⟨Z1945,(R Z5410 u84 84),Z1945,Z1945⟩,⟨Z2757,Z6154,Z2757,Z2757⟩⟩,⟨⟨(R Z511 u106 106),Z4138,Z7347,(R Z511 u106 106)⟩,⟨Z1407,Z5024,Z1407,Z1407⟩,⟨(R u44 Z2150 44),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2997 u106 106),Z6366,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4500 u120 120),(R (R Z7484 u16 16) u80 80),(R Z693 u16 16)⟩,⟨(R u29 Z1505 29),(R Z5161 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),(R Z5732 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3339,Z6656,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z141,Z3619,Z6854,Z141⟩,⟨(R u93 Z1083 93),(R Z4775 u72 72),Z7755,(R u93 Z1083 93)⟩,⟨Z1819,(R Z5325 u84 84),Z1819,Z1819⟩,⟨(R u49 Z2588 49),(R (R Z5972 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z343,Z3860,Z7126,Z343⟩,⟨Z1329,Z4906,Z1329,Z1329⟩,⟨Z1969,Z5449,Z1969,Z1969⟩,⟨Z2791,Z6212,Z2791,Z2791⟩⟩,⟨⟨Z543,(R (R Z4187 u63 63) u127 127),(R (R Z7408 u16 16) u80 80),Z543⟩,⟨Z1424,(R (R Z5050 u63 63) u127 127),Z1424,Z1424⟩,⟨Z2235,Z5620,Z2235,Z2235⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6416,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z750,(R Z4593 u106 106),Z7517,Z750⟩,⟨Z1553,(R Z5188 u120 120),Z1553,Z1553⟩,⟨(R u45 Z2384 45),(R (R (R Z5767 u63 63) u103 103) u127 127),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3399,Z6704,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R (R Z6733 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z773 u80 80),(R (R Z4618 u63 63) u127 127),Z7525,(R Z773 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5200 u84 84) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),(R (R Z5778 u63 63) u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z159,Z3637,Z6869,Z159⟩,⟨Z1114,(R (R (R Z4783 u63 63) u72 72) u127 127),Z7782,Z1114⟩,⟨Z1824,(R Z5341 u84 84),Z1824,Z1824⟩,⟨(R u113 Z2603 113),Z5986,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3874,Z7159,(R (R Z351 u72 72) u103 103)⟩,⟨Z1337,Z4916,Z1337,Z1337⟩,⟨Z1975,Z5459,Z1975,Z1975⟩,⟨(R Z2813 u63 63),(R (R Z6234 u16 16) u80 80),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z548,Z4206,(R (R Z7415 u16 16) u80 80),Z548⟩,⟨(R u60 Z1429 60),Z5060,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2240 u108 108),(R Z5627 u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z6438,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3467,(R (R Z6780 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z908,(R (R Z4660 u106 106) u120 120),Z7588,Z908⟩,⟨(R u88 Z1637 88),(R Z5231 u120 120),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2506 113),(R Z5807 u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3682,(R (R Z6938 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1146,(R (R (R Z4812 u63 63) u72 72) u127 127),Z1146,Z1146⟩,⟨Z1847,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1847,Z1847⟩,⟨(R u60 Z2648 60),(R (R Z6042 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4023 u72 72) u106 106),(R (R Z7200 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1357,Z4952,Z1357,Z1357⟩,⟨Z2037,(R Z5492 u106 106),Z2037,Z2037⟩,⟨(R u49 Z2895 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4300 u84 84) u120 120),(R (R Z7445 u16 16) u80 80),(R u44 Z569 44)⟩,⟨(R u29 Z1472 29),(R (R (R Z5087 u63 63) u84 84) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z5658,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3199,Z6524,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3528,Z6801,(R u65 Z68 65)⟩,⟨Z980,(R (R (R Z4720 u63 63) u120 120) u127 127),Z7701,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5270 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z267,Z3759,Z7011,Z267⟩,⟨(R u88 Z1184 88),(R (R (R Z4858 u63 63) u72 72) u127 127),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1894,(R (R Z5392 u84 84) u103 103),Z1894,Z1894⟩,⟨Z2734,(R (R Z6110 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z486,(R Z4094 u106 106),(R (R Z7303 u16 16) u80 80),Z486⟩,⟨Z1392,Z4991,Z1392,Z1392⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5541 u63 63) u127 127),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2956,(R (R Z6340 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨(R Z615 u108 108),(R Z4408 u120 120),(R (R Z7465 u16 16) u80 80),(R Z615 u108 108)⟩,⟨(R u93 Z1494 93),(R (R Z5137 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3319,Z6584,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3585,Z6835,(R u65 Z115 65)⟩,⟨(R Z1014 u24 24),(R (R (R Z4750 u63 63) u72 72) u127 127),Z7728,(R Z1014 u24 24)⟩,⟨Z1788,(R (R Z5302 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u113 Z2555 113),(R (R (R Z5865 u63 63) u120 120) u127 127),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z302,Z3820,(R (R Z7074 u16 16) u80 80),Z302⟩,⟨(R u93 Z1293 93),(R (R Z4884 u72 72) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1951,(R (R Z5430 u63 63) u127 127),Z1951,Z1951⟩,⟨Z2777,Z6162,Z2777,Z2777⟩⟩,⟨⟨Z519,Z4156,Z7364,Z519⟩,⟨Z1412,(R Z5031 u103 103),Z1412,Z1412⟩,⟨Z2189,(R (R (R Z5583 u63 63) u120 120) u127 127),Z2189,Z2189⟩,⟨Z3041,Z6386,Z3041,Z3041⟩⟩,⟨⟨Z715,Z4518,Z7490,Z715⟩,⟨(R u29 Z1510 29),(R (R Z5168 u103 103) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2337 45),Z5738,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3359,Z6668,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3428,Z6759,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4623 u103 103) u106 106),Z7553,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),(R (R (R Z5207 u63 63) u84 84) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,(R (R (R Z5785 u63 63) u120 120) u127 127),Z2435,Z2435⟩⟩,⟨⟨Z165,Z3644,(R Z6883 u64 64),Z165⟩,⟨(R Z1121 u24 24),(R (R Z4790 u72 72) u84 84),(R Z7786 u64 64),(R Z1121 u24 24)⟩,⟨Z1828,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1828,Z1828⟩,⟨(R u113 Z2613 113),Z5996,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z360,Z3878,Z7167,Z360⟩,⟨Z1344,Z4931,Z1344,Z1344⟩,⟨Z1987,(R Z5474 u106 106),Z1987,Z1987⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6239,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z555,(R Z4226 u106 106),(R (R Z7421 u16 16) u80 80),Z555⟩,⟨Z1434,Z5068,Z1434,Z1434⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z5636 u106 106),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6446 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,(R (R Z6785 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z931 u84 84),(R (R (R Z4672 u63 63) u106 106) u127 127),Z7619,(R Z931 u84 84)⟩,⟨Z1645,(R Z5239 u103 103),Z1645,Z1645⟩,⟨(R u113 Z2510 113),(R (R Z5816 u63 63) u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3689,(R (R Z6943 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1167,(R Z4824 u72 72),Z1167,Z1167⟩,⟨Z1854,(R (R Z5378 u84 84) u120 120),Z1854,Z1854⟩,⟨(R (R Z2677 u84 84) u120 120),Z6060,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z455,(R (R Z4036 u72 72) u120 120),(R Z7247 u64 64),Z455⟩,⟨Z1362,Z4961,Z1362,Z1362⟩,⟨Z2042,(R (R Z5498 u63 63) u127 127),Z2042,Z2042⟩,⟨Z2916,(R (R Z6312 u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨Z579,Z4318,(R (R Z7451 u16 16) u80 80),Z579⟩,⟨(R u29 Z1477 29),(R Z5098 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),(R Z5676 u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3207,Z6536,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z87,Z3536,Z6808,Z87⟩,⟨(R Z986 u84 84),(R Z4733 u72 72),Z7707,(R Z986 u84 84)⟩,⟨Z1734,(R (R Z5284 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u49 Z2527 49),(R (R Z5843 u106 106) u120 120),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z282,Z3764,(R Z7026 u64 64),Z282⟩,⟨(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R (R Z4867 u63 63) u72 72) u127 127),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120)⟩,⟨Z1924,(R (R (R Z5399 u84 84) u106 106) u120 120),Z1924,Z1924⟩,⟨Z2746,Z6126,Z2746,Z2746⟩⟩,⟨⟨Z497,(R (R Z4118 u63 63) u127 127),Z7307,Z497⟩,⟨Z1396,(R Z5005 u106 106),Z1396,Z1396⟩,⟨(R u45 Z2084 45),(R Z5555 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2965,(R (R Z6344 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4422,(R (R Z7475 u16 16) u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1498 93),(R (R Z5147 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),(R Z5718 u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3325,Z6594,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3596,Z6840,(R u65 Z125 65)⟩,⟨(R u29 Z1051 29),(R (R Z4760 u72 72) u103 103),Z7736,(R u29 Z1051 29)⟩,⟨Z1800,(R (R (R Z5309 u63 63) u120 120) u127 127),Z1800,Z1800⟩,⟨Z2574,Z5956,Z2574,Z2574⟩⟩,⟨⟨Z310,Z3826,(R (R Z7080 u16 16) u80 80),Z310⟩,⟨Z1315,(R (R Z4894 u72 72) u120 120),Z1315,Z1315⟩,⟨Z1960,(R Z5436 u106 106),Z1960,Z1960⟩,⟨(R Z2781 u120 120),Z6182,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z531,(R Z4162 u106 106),(R (R Z7398 u16 16) u80 80),Z531⟩,⟨(R u60 Z1417 60),(R Z5037 u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u44 Z2198 44),Z5593,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6398 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4550 u63 63) u127 127),Z7496,(R Z721 u80 80)⟩,⟨(R u93 Z1530 93),(R Z5176 u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),(R (R Z5746 u63 63) u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3378,Z6680,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3455,Z6768,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4634 u103 103) u120 120),Z7578,(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1604 u127 127),Z5216,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2482 u108 108),(R Z5796 u106 106),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z182,Z3651,Z6906,Z182⟩,⟨(R u88 Z1132 88),(R (R (R Z4795 u72 72) u84 84) u120 120),Z7806,(R u88 Z1132 88)⟩,⟨(R u44 Z1832 44),(R (R Z5355 u84 84) u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2617 113),Z6012,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z376 u24 24),(R Z3984 u72 72),(R Z7171 u64 64),(R Z376 u24 24)⟩,⟨Z1348,(R Z4939 u84 84),Z1348,Z1348⟩,⟨Z2000,(R (R Z5481 u103 103) u106 106),Z2000,Z2000⟩,⟨Z2843,Z6270,Z2843,Z2843⟩⟩,⟨⟨Z559,(R (R Z4250 u63 63) u127 127),(R (R Z7436 u16 16) u80 80),Z559⟩,⟨Z1451,(R Z5075 u84 84),Z1451,Z1451⟩,⟨(R u60 (R u44 Z2250 44) 60),(R (R Z5642 u63 63) u127 127),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3158,Z6500,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3503,(R (R Z6790 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z936,(R (R Z4692 u63 63) u127 127),Z7624,Z936⟩,⟨Z1659,(R (R Z5246 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u113 Z2514 113),(R Z5823 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3729,Z6986,Z247⟩,⟨(R u88 Z1175 88),(R Z4833 u72 72),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1863,(R (R Z5383 u84 84) u106 106),Z1863,Z1863⟩,⟨Z2681,Z6078,Z2681,Z2681⟩⟩,⟨⟨Z471,(R (R (R Z4046 u63 63) u72 72) u127 127),(R (R Z7293 u16 16) u80 80),Z471⟩,⟨Z1370,Z4973,Z1370,Z1370⟩,⟨Z2046,(R (R (R Z5505 u63 63) u120 120) u127 127),Z2046,Z2046⟩,⟨(R u113 Z2933 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4338 u103 103),(R (R Z7456 u16 16) u80 80),(R Z586 u16 16)⟩,⟨(R u93 Z1486 93),Z5118,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2312 45),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6556,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3559,Z6813,(R u1 Z91 1)⟩,⟨Z993,(R Z4740 u72 72),Z7718,Z993⟩,⟨Z1751,(R (R Z5288 u103 103) u120 120),Z1751,Z1751⟩,⟨(R u49 Z2531 49),(R (R (R (R Z5849 u63 63) u106 106) u120 120) u127 127),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z292,Z3794,Z7059,Z292⟩,⟨Z1254,(R Z4874 u72 72),Z1254,Z1254⟩,⟨Z1937,(R (R Z5404 u84 84) u120 120),Z1937,Z1937⟩,⟨Z2753,Z6136,Z2753,Z2753⟩⟩,⟨⟨(R Z508 u106 106),Z4130,Z7326,(R Z508 u106 106)⟩,⟨Z1403,Z5019,Z1403,Z1403⟩,⟨(R u109 Z2122 109),(R Z5561 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2994 u124 124),Z6352,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4466 u63 63) u127 127),(R (R Z7481 u16 16) u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),(R Z5158 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,(R (R Z5725 u103 103) u106 106),Z2329,Z2329⟩,⟨Z3333,Z6612,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,(R Z6847 u64 64),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),(R Z4769 u72 72),Z7745,(R u93 Z1076 93)⟩,⟨Z1815,(R Z5321 u84 84),Z1815,Z1815⟩,⟨(R u49 Z2579 49),Z5964,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z322,Z3832,Z7122,Z322⟩,⟨Z1322,(R (R (R (R Z4900 u63 63) u72 72) u120 120) u127 127),Z1322,Z1322⟩,⟨Z1966,(R (R Z5442 u63 63) u127 127),Z1966,Z1966⟩,⟨Z2785,Z6200,Z2785,Z2785⟩⟩,⟨⟨Z539,Z4182,(R (R Z7403 u16 16) u80 80),Z539⟩,⟨Z1421,(R (R Z5046 u63 63) u127 127),Z1421,Z1421⟩,⟨Z2230,(R Z5610 u106 106),Z2230,Z2230⟩,⟨(R u60 Z3054 60),Z6410,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4588 u63 63) u127 127),Z7512,(R Z746 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5183 u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2365 109),(R (R Z5760 u63 63) u127 127),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3394,Z6694,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3462,Z6773,(R u65 Z31 65)⟩,⟨Z894,(R (R (R Z4647 u63 63) u103 103) u127 127),Z7583,Z894⟩,⟨(R (R Z1629 u16 16) u64 64),Z5225,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R (R Z5801 u63 63) u106 106) u127 127),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R Z191 u84 84),Z3675,(R (R Z6933 u16 16) u80 80),(R Z191 u84 84)⟩,⟨(R u88 Z1136 88),(R (R Z4806 u72 72) u106 106),Z7840,(R u88 Z1136 88)⟩,⟨(R u44 Z1836 44),(R (R (R Z5362 u63 63) u84 84) u127 127),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u60 Z2639 60),Z6022,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z406,(R Z4016 u72 72),(R (R Z7191 u16 16) u80 80),Z406⟩,⟨Z1353,(R Z4943 u84 84),Z1353,Z1353⟩,⟨Z2032,(R (R (R Z5487 u63 63) u103 103) u127 127),Z2032,Z2032⟩,⟨(R (R Z2864 u24 24) u64 64),Z6286,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z563,(R Z4260 u84 84),(R (R Z7441 u16 16) u80 80),Z563⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5079 u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u44 Z2255 44),(R Z5648 u120 120),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3182 u64 64),Z6512,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3510,Z6795,(R u65 Z64 65)⟩,⟨Z959,(R (R Z4708 u63 63) u127 127),(R Z7696 u64 64),Z959⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5259,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),(R Z5830 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z258,Z3739,Z6993,Z258⟩,⟨(R u88 Z1180 88),(R (R (R Z4848 u63 63) u72 72) u127 127),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1868 u108 108),(R Z5388 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2714 113),Z6094,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z480,Z4062,(R (R Z7298 u16 16) u80 80),Z480⟩,⟨Z1388,Z4979,Z1388,Z1388⟩,⟨Z2051,Z5526,Z2051,Z2051⟩,⟨Z2946,(R (R Z6332 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z605,(R (R Z4366 u63 63) u127 127),(R (R (R Z7460 u16 16) u64 64) u80 80),Z605⟩,⟨(R u93 Z1490 93),Z5125,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),(R (R Z5697 u63 63) u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6564,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3572,Z6830,(R u1 Z101 1)⟩,⟨Z1003,(R (R Z4744 u72 72) u106 106),(R Z7722 u64 64),Z1003⟩,⟨(R Z1762 u106 106),(R (R Z5294 u106 106) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2551 113),(R (R Z5856 u63 63) u127 127),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3813,(R (R Z7068 u16 16) u80 80),(R Z296 u72 72)⟩,⟨(R u93 Z1281 93),(R (R Z4878 u72 72) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1946,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1946,Z1946⟩,⟨Z2759,Z6155,Z2759,Z2759⟩⟩,⟨⟨Z512,Z4142,Z7351,Z512⟩,⟨Z1408,(R Z5025 u120 120),Z1408,Z1408⟩,⟨(R u44 Z2151 44),(R (R (R Z5571 u63 63) u106 106) u127 127),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6368,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4506,(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z694 u16 16)⟩,⟨(R u29 Z1506 29),Z5163,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2333 45),(R Z5733 u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3341,Z6658,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z146,Z3620,(R Z6855 u64 64),Z146⟩,⟨Z1091,(R (R Z4776 u72 72) u103 103),(R Z7758 u64 64),Z1091⟩,⟨(R u44 Z1820 44),(R (R (R Z5326 u63 63) u84 84) u127 127),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2589 49),Z5974,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3861,Z7131,(R Z347 u72 72)⟩,⟨Z1330,Z4907,Z1330,Z1330⟩,⟨Z1971,Z5452,Z1971,Z1971⟩,⟨Z2793,Z6216,Z2793,Z2793⟩⟩,⟨⟨Z544,(R (R Z4188 u63 63) u127 127),(R (R Z7409 u16 16) u80 80),Z544⟩,⟨Z1425,(R Z5052 u120 120),Z1425,Z1425⟩,⟨(R Z2236 u108 108),(R Z5621 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 Z3061 60),Z6426,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z767,(R Z4595 u106 106),Z7518,Z767⟩,⟨(R u29 Z1554 29),(R (R (R Z5189 u63 63) u120 120) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2386 45),(R (R Z5770 u106 106) u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3408,(R Z6708 u64 64),Z3408,Z3408⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34373 ok34373)
