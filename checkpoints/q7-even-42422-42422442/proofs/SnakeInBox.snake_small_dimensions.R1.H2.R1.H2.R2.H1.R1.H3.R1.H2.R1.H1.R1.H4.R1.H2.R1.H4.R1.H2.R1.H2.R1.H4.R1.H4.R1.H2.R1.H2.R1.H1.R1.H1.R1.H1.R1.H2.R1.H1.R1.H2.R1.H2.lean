import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s37829 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260771) (lf 57349) (lf 57349)) (node (lf 96218610196615) (lf 7822203199355556839452) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111478853765) (lf 8265042163909842763828) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 118757322850326) (lf 7047274567) (lf 7047274567))) (node (node (lf 92918464454791) (lf 13087506460) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062952877763674276) (lf 7895981169550786134046) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 129755929673868) (lf 1080969472141819968) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980484325) (lf 134154915053656) (lf 16980484325) (lf 16980484325))) (node (node (lf 79724190736521) (lf 13422362691) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424645268) (lf 9297942731852075089960) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215052822) (lf 9076473698983914684424) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135805928259798) (lf 9076689898154307928120) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 5973155849) (lf 95667175669776) (lf 5973155849) (lf 5973155849)) (node (lf 4362575917) (lf 954857687458938924) (lf 4362575917) (lf 4362575917)) (node (lf 16980353181) (lf 81373390077966) (lf 16980353181) (lf 16980353181)) (lf 3162407))) (node (node (node (lf 1335435) (lf 3211639) (lf 1335435) (lf 1335435)) (node (lf 31338833174537) (lf 7379517370382741323804) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 131953475846196) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 7969822184643240591382) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 1080956280485314600) (lf 13624270987) (lf 13624270987)) (node (lf 131404458746023) (lf 810734802801426462) (lf 131404458746023) (lf 131404458746023)) (node (lf 925793) (lf 138551887888456) (lf 925793) (lf 925793)) (node (lf 1080995317913796782) (lf 8560118002699601379364) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 29139004465171) (lf 15033720928) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015777091751) (lf 8855301938875533361192) (lf 105015777091751) (lf 105015777091751)) (node (lf 8191327264458147414166) (lf 7969732104954111623176) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1720444884563509310) (lf 9076770970644182138950) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 120958896808084) (lf 9298059812248247402512) (lf 120958896808084) (lf 120958896808084)) (node (lf 12684992669) (lf 8264961095818015064110) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 134149948997646) (lf 1843297) (lf 1843297)) (lf 3424567))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 9298059818845317169180) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 7896161326730020814902) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461640) (lf 127554489745446) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11611021453) (lf 1135002774548742190) (lf 11611021453) (lf 11611021453)) (node (lf 12282388627) (lf 7822320294045380313118) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 131955757547606) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 108863999754296) (lf 16577896691) (lf 16577896691))) (node (node (lf 954848892909928580) (lf 138546921832515) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772813353) (lf 9298239969427482083368) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622493385) (lf 7231952413996934955016) (lf 123709622493385) (lf 123709622493385)) (lf 3416479)) (node (node (lf 1335331) (lf 6641539521041959993372) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 7896161322331974303790) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 9076770939857856561166) (lf 1925351) (lf 1925351)) (lf 3342661))) (node (node (node (lf 10134560903) (lf 13087408144) (lf 10134560903) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 131951865233436) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296258756) (lf 109964048269376) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13429788193594314408036) (lf 130854232637496) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 87420906365063) (lf 12214255651) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322573477) (lf 1008893186406088734) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470204565) (lf 78074452492296) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664330421) (lf 127557845188696) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782210711) (lf 6715371526736136437776) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565532897448) (lf 98967589650476) (lf 105565532897448) (lf 105565532897448)) (node (lf 1810525) (lf 8781713103371979554824) (lf 1810525) (lf 1810525)) (lf 3391773)) (node (node (lf 125905692598437) (lf 8264898035527627112476) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 138550143057966) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 127553281785876) (lf 7852564549) (lf 7852564549)) (lf 3424599)))) (node (node (node (node (lf 548883) (lf 3211625) (lf 548883) (lf 548883)) (node (lf 100617059360903) (lf 9297942725255005323292) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 7896161325630509187124) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 135249997512726) (lf 7986798663) (lf 7986798663))) (node (node (lf 110510650499205) (lf 900827138461597726) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062952877763625100) (lf 8264925058224903012382) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 614471) (lf 8265096218100487585864) (lf 614471) (lf 614471)) (node (lf 9298240007368016167084) (lf 91270471270436) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731948684) (lf 963886874261880899) (lf 9731948684) (lf 9731948684)) (node (lf 65424767508503) (lf 7896017203845363302440) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881943) (lf 101164197019656) (lf 122610110881943) (lf 122610110881943)) (node (lf 1112522164304265398) (lf 8707908139066776682552) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10330573028832359645192) (lf 810727106220032016) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 4094074909) (lf 8855446056262632734764) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 7969669057857863204878) (lf 8523620447) (lf 8523620447)) (lf 3457321))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 9297978754052024352796) (lf 57728185999397) (lf 57728185999397)) (node (lf 40136939708425) (lf 12080627764) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 7969885235038023893014) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9887652990688889487364) (lf 864785690951942188) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176664260774) (lf 8264961087021922041886) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510157841) (lf 117661971955796) (lf 6510157841) (lf 6510157841)) (node (lf 1974385) (lf 101166210285606) (lf 1974385) (lf 1974385))) (node (node (lf 5704687637) (lf 16107462768) (lf 5704687637) (lf 5704687637)) (node (lf 135802102669479) (lf 7896161319033439420456) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 6789149491433807593480) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980517057) (lf 9076870059731589120088) (lf 16980517057) (lf 16980517057))) (node (node (lf 1288063580368977934) (lf 9298113855443775946768) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362592311) (lf 7822284274044454305838) (lf 4362592311) (lf 4362592311)) (node (lf 15101305049) (lf 91268994875406) (lf 15101305049) (lf 15101305049)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3539327) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 8855392004271011168284) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745161) (lf 954863185017077814) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992018976014504) (lf 1622086) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11611119757) (lf 954862087988478004) (lf 11611119757) (lf 11611119757)) (node (lf 1482805) (lf 9298059819944828796958) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 14362329174) (lf 48933972254741) (lf 48933972254741)) (node (lf 16309182643) (lf 134152767569976) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 7822122127965194256400) (lf 1237015) (lf 1237015)) (node (lf 3825655849) (lf 6641611587432091074604) (lf 3825655849) (lf 3825655849)) (node (lf 123159866671304) (lf 7305793433487435923464) (lf 123159866671304) (lf 123159866671304)) (lf 3547567)) (node (node (lf 417827) (lf 7822131141761518780444) (lf 417827) (lf 417827)) (node (lf 864796144030826654) (lf 9298113871936450363438) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990891) (lf 1212436) (lf 1990891) (lf 1990891)) (lf 3375433))) (node (node (node (lf 11208351879) (lf 774708756574732316) (lf 11208351879) (lf 11208351879)) (node (lf 11068316684945203691532) (lf 10470015004) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044953874296258696) (lf 116561118134336) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104396091627) (lf 129755526299716) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 96217938911367) (lf 100064014393398) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859493557) (lf 10604232734) (lf 134702859493557) (lf 134702859493557)) (node (lf 9002984002601856041108) (lf 81372987424776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135041812513849524) (lf 130857453863016) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 963870386419851410) (lf 8264898028930557345808) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516147) (lf 7822239236948668891180) (lf 516147) (lf 516147)) (node (lf 8389369941) (lf 7231790286609372577804) (lf 8389369941) (lf 8389369941)) (lf 3522845)) (node (node (lf 125906229436549) (lf 756690507761254428) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630403) (lf 100067638165556) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 8707691946493453205524) (lf 16443580645) (lf 16443580645)) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1204357) (lf 1204357)) (node (lf 8486322024707362447522) (lf 7379508363183486566428) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 118210990497927) (lf 954862085505450036) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 91269531746326) (lf 16577798375) (lf 16577798375))) (node (node (lf 900799099506311300) (lf 1080953531370700830) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11142112669538808283150) (lf 7084360459103108497438) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 581647) (lf 117661166649416) (lf 581647) (lf 581647)) (node (lf 7584210991) (lf 101166076067876) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 14227767363) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 9297969753449839362088) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 127552476479496) (lf 135804116164807) (lf 135804116164807)) (node (lf 1711436585126035516) (lf 7969885260326791331908) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1279055281468375052) (lf 9297978747454954586128) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 8389107741) (lf 138550008840236) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 91268994875406) (lf 6376054815) (lf 6376054815)) (lf 3408175))) (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335525) (lf 7896071240443822080028) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745223) (lf 8265006136212335362102) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282160193960214593576) (lf 1343524) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 95118293049483) (lf 11544059948) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 819742002056183838) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 123159530176596) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171752) (lf 127554489745446) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 99516339626131) (lf 1135039060579942512) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 8855401018067335692328) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288983) (lf 107761266884616) (lf 6510288983) (lf 6510288983)) (lf 16913400000)) (node (node (lf 10551960982613777367054) (lf 123154966773776) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228309039) (lf 105564793733166) (lf 4228309039) (lf 4228309039)) (node (lf 843843) (lf 130851414065166) (lf 843843) (lf 843843)) (lf 3473729))) (node (node (node (lf 1105927) (lf 864770297789153296) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 8265105201110486532124) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 963870384271835190) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 1949806) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080514063) (lf 12080930868) (lf 2080514063) (lf 2080514063)) (node (lf 64325255864341) (lf 9298113863140357341214) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 138553498501216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329300565) (lf 130855037943876) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5838725143) (lf 702640715162943504) (lf 5838725143) (lf 5838725143)) (node (lf 4362543145) (lf 95669054717996) (lf 4362543145) (lf 4362543145)) (node (lf 1558297154291384394) (lf 8781532959386884407304) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3457297)) (node (node (lf 1466531) (lf 86871887822876) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 117659421818926) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 118757188632596) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293523))) (node (node (node (lf 13356032135) (lf 900827138327379996) (lf 13356032135) (lf 13356032135)) (node (lf 11068532865973856010252) (lf 7895963155152276619294) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15906463941) (lf 8855401031261475225664) (lf 15906463941) (lf 15906463941)) (node (lf 139104127639725) (lf 127556637229126) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 783713206245908618) (lf 12886237248) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 103915996881045) (lf 94569274638376) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254343) (lf 9002677715489687502856) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975260759) (lf 135255903092846) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3825393685) (lf 756683910691487760) (lf 3825393685) (lf 3825393685)) (node (lf 1548467) (lf 7896071249239915102252) (lf 1548467) (lf 1548467)) (node (lf 1843421) (lf 101164465455116) (lf 1843421) (lf 1843421)) (lf 3473695)) (node (node (lf 8412526037914533249156) (lf 7895981168451274506268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940565910847266882) (lf 7822284277342989189172) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15906676933) (lf 9002983966861419020308) (lf 15906676933) (lf 15906676933)) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 98966515908636) (lf 1384489) (lf 1384489)) (node (lf 963880284776317062) (lf 963869284760207412) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911047) (lf 127553416003606) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 1134996726899245086) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 8264952079822667284510) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449665551) (lf 9298167929425630068808) (lf 7449665551) (lf 7449665551)) (node (lf 132507192090799) (lf 129753378816036) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161207443) (lf 116559172321364) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 819747499614322728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122609976533143) (lf 6125057697579801018376) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980484285) (lf 8781623064364780814404) (lf 16980484285) (lf 16980484285))) (node (node (lf 10478164998020038557708) (lf 864770301748576272) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 16980123837) (lf 98967723868206) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 108861181181966) (lf 15101321431) (lf 15101321431)) (lf 3375413))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160359) (lf 864776898818342940) (lf 128105521160359) (lf 128105521160359)) (node (lf 7047028805) (lf 7896107283534492270646) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388489) (lf 129753378816036) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95117487743109) (lf 1008913530592428078) (lf 95117487743109) (lf 95117487743109)) (node (lf 92487031301390908245950482) (lf 8855301933377975222302) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309199059) (lf 138552693194836) (lf 16309199059) (lf 16309199059)) (node (lf 16175177961) (lf 135251071254566) (lf 16175177961) (lf 16175177961))) (node (node (lf 117108525670533) (lf 16913031292) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 8855446054063609479208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288969) (lf 129751499767816) (lf 6510288969) (lf 6510288969)) (lf 3162371)) (node (node (lf 122056462221454) (lf 138548129792016) (lf 122056462221454) (lf 122056462221454)) (node (lf 8523341871) (lf 8855337970971087274030) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 7969885230639977381902) (lf 1925349) (lf 1925349)) (lf 3178821))) (node (node (node (lf 2617434119) (lf 1080943082922860560) (lf 2617434119) (lf 2617434119)) (node (lf 11611234443) (lf 963856090620674076) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906181) (lf 131953610063926) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 108863999754296) (lf 1941613) (lf 1941613))) (node (node (lf 2080497671) (lf 864791194952532022) (lf 2080497671) (lf 2080497671)) (node (lf 101716973740197) (lf 117658348077086) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510599237781) (lf 16912466044) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664576181) (lf 127556637229126) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118208171532435) (lf 8855148803294062952464) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288703145) (lf 7822230229749414133804) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827027) (lf 8707836055084459556872) (lf 1827027) (lf 1827027)) (lf 3424537)) (node (node (lf 88255274414891845003001860) (lf 6420223628153316507676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575609) (lf 123156980039726) (lf 12953575609) (lf 12953575609)) (node (lf 7047258149) (lf 7305649324896429572116) (lf 7047258149) (lf 7047258149)) (lf 3424597))) (node (node (node (lf 2751602697) (lf 1080953531236483100) (lf 2751602697) (lf 2751602697)) (node (lf 103915460010125) (lf 9297915704756752678942) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832672909) (lf 123158187999296) (lf 14832672909) (lf 14832672909)) (node (lf 132507057823917) (lf 135253218738246) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1140973581) (lf 105561572532288) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759972) (lf 7895990182247599030312) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 6789077433839769534472) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 9002893914660080746552) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5973155863) (lf 94567664025616) (lf 5973155863) (lf 5973155863)) (node (lf 1466539) (lf 109962706092076) (lf 1466539) (lf 1466539)) (node (lf 16980353237) (lf 129751768203276) (lf 16980353237) (lf 16980353237)) (lf 3195173)) (node (node (lf 88859811120685952419553314) (lf 774704906270769180) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14295834821) (lf 105565196386356) (lf 14295834821) (lf 14295834821)) (node (lf 15369543845) (lf 91269531746326) (lf 15369543845) (lf 15369543845)) (lf 3539297))))) (node (node (node (node (node (lf 548869) (lf 3309923) (lf 548869) (lf 548869)) (node (lf 127005338443943) (lf 7895990175650529263644) (lf 127005338443943) (lf 127005338443943)) (node (lf 15369674949) (lf 109963242962996) (lf 15369674949) (lf 15369674949)) (node (lf 7047274535) (lf 127553416003606) (lf 7047274535) (lf 7047274535))) (node (node (lf 110510650499207) (lf 89620667678748) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062944631225090188) (lf 8264916051025648255006) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 129757137682572) (lf 138551351017536) (lf 129757137682572) (lf 129757137682572)) (node (lf 139104127590573) (lf 129757942218856) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 79724123619464) (lf 13423370312) (lf 79724123619464) (lf 79724123619464)) (node (lf 1499191) (lf 783718702595293224) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 90169080578056) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805928259766) (lf 8560262128882793775160) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1261038683465875464) (lf 783705508455759888) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362575901) (lf 8855401020266358947884) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 82472901722126) (lf 1826911) (lf 1826911)) (lf 3211559))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 57728185999399) (lf 7896026204447548293148) (lf 57728185999399) (lf 57728185999399)) (node (lf 4899528773) (lf 9298239976024551850036) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266164902) (lf 8560117995003019984918) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 909820592747806859) (lf 11275624488) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 131403384938639) (lf 7084369466302363254814) (lf 131403384938639) (lf 131403384938639)) (node (lf 794641) (lf 13422805064) (lf 794641) (lf 794641)) (node (lf 131957436268718) (lf 9002839860469435924516) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1946329093) (lf 15033172035) (lf 1946329093) (lf 1946329093)) (node (lf 105015777091735) (lf 105564391079976) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 8560027915313891016712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720444884026638398) (lf 9076843028238220197958) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 120958896808076) (lf 900799098767605776) (lf 120958896808076) (lf 120958896808076)) (node (lf 16980091053) (lf 8855256906177794457646) (lf 16980091053) (lf 16980091053)) (node (lf 6510321753) (lf 90169483231246) (lf 6510321753) (lf 6510321753)) (lf 3506487))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160329) (lf 900805695837372444) (lf 128105521160329) (lf 128105521160329)) (node (lf 7047159881) (lf 8265096208204882935862) (lf 7047159881) (lf 7047159881)) (node (lf 1080992019110461608) (lf 130853024677926) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 95118293049477) (lf 95668451393582) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308953267) (lf 7896107270340352737310) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 9298239994716249522262) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 127555697705016) (lf 16443662547) (lf 16443662547))) (node (node (lf 954862087519248530) (lf 6420169578360718196752) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3825655861) (lf 1080956278002286632) (lf 3825655861) (lf 3825655861)) (node (lf 123159866687700) (lf 7305739390291907379208) (lf 123159866687700) (lf 123159866687700)) (lf 3449251)) (node (node (lf 303139) (lf 6715326497336932417564) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 8265096203806836424750) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 82473304375316) (lf 1990887) (lf 1990887)) (lf 3211591))) (node (node (node (lf 11208302727) (lf 1134986279256612880) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 9298239962830412316700) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 900825487046672448) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13429734148749317144620) (lf 108864805060676) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 96216999387271) (lf 12215148598) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322573461) (lf 131951999451166) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406084) (lf 7969633025762309292040) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134705544077493) (lf 130856380121176) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118209782145159) (lf 7084306408210998558736) (lf 118209782145159) (lf 118209782145159)) (node (lf 105565532881064) (lf 9297969755648862617644) (lf 105565532881064) (lf 105565532881064)) (node (lf 6510321749) (lf 9003074032256896827400) (lf 6510321749) (lf 6510321749)) (lf 3440925)) (node (node (lf 99517145063557) (lf 8855193845887406506012) (lf 99517145063557) (lf 99517145063557)) (node (lf 614467) (lf 11677974574) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 130851816718356) (lf 7852564517) (lf 7852564517)) (lf 3490135)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 783712105525526556) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839069255) (lf 8265096207105371308084) (lf 5839069255) (lf 5839069255)) (node (lf 7986798631) (lf 90170020102166) (lf 7986798631) (lf 7986798631))) (node (node (lf 110512261111941) (lf 954852741804097566) (lf 110512261111941) (lf 110512261111941)) (node (lf 1433647) (lf 8855220868584682405918) (lf 1433647) (lf 1433647)) (node (lf 909387) (lf 116561655005256) (lf 909387) (lf 909387)) (node (lf 1957999) (lf 6789149506826970382372) (lf 1957999) (lf 1957999))) (node (node (lf 9731948680) (lf 1008922875703066708) (lf 9731948680) (lf 9731948680)) (node (lf 30239992635415) (lf 8264952085320225423400) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 107761266884616) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 8781695115361749106744) (lf 2072701) (lf 2072701))) (node (node (lf 1261056277933637640) (lf 7084369458605781860368) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 8389107765) (lf 123156845821996) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 8781325797102559870990) (lf 6510338079) (lf 6510338079)) (lf 3391789))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 819740902544556060) (lf 57727112224777) (lf 57727112224777)) (node (lf 5973286983) (lf 1135006070600597556) (lf 5973286983) (lf 5973286983)) (node (lf 13282160193960349040680) (lf 9076870023447705403414) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 86321394720907) (lf 900814488306475052) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071952929991475342) (lf 8855256897381701435422) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7583899665) (lf 9298122900026426048596) (lf 7583899665) (lf 7583899665)) (node (lf 7584211053) (lf 107763280150566) (lf 7584211053) (lf 7584211053))) (node (node (lf 29139004465157) (lf 16107044931) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669463) (lf 8855392010868080934952) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 8560036922513145774088) (lf 1777753) (lf 1777753)) (lf 16980385985)) (node (node (lf 1288081172555022350) (lf 954842294296150032) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4362592303) (lf 7896071250339426730030) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095064) (lf 101164599672846) (lf 123709958095064) (lf 123709958095064)) (lf 3375425))) (node (node (node (lf 13221666949) (lf 1335363) (lf 13221666949) (lf 13221666949)) (node (lf 8560118005452542083208) (lf 116558702215196) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527523827993837576) (lf 8265105215404137693238) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449976939) (lf 1769560) (lf 7449976939) (lf 7449976939))) (node (node (lf 6346382602072256233604) (lf 954862082686738484) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 29140480991253) (lf 7896161313535881281566) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610133) (lf 1135024762298269782) (lf 64327403610133) (lf 64327403610133)) (node (lf 1108019665060905138) (lf 135252279214136) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 2080563219) (lf 8855139796094808195088) (lf 2080563219) (lf 2080563219)) (node (lf 35737953542185) (lf 6715398563727063498796) (lf 35737953542185) (lf 35737953542185)) (node (lf 778333) (lf 7969876220142187741192) (lf 778333) (lf 778333)) (lf 3211529)) (node (node (lf 1351843) (lf 7895918118056491204636) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 954858786970566702) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 101165002326036) (lf 1925315) (lf 1925315)) (lf 3244369))) (node (node (node (lf 13355835527) (lf 783715955829489692) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865973856059428) (lf 1134992876461064220) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044953874296242312) (lf 9298113881832055013440) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175177963) (lf 130855037943876) (lf 16175177963) (lf 16175177963))) (node (node (lf 6420178585566483398790) (lf 954868679756505152) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973625493) (lf 1134993975972691998) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 81372987424776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1103514964915290292) (lf 134155988795496) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 963870385950048390) (lf 8855193839290336739344) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516139) (lf 100067101294636) (lf 516139) (lf 516139)) (node (lf 6241820701) (lf 90169349013516) (lf 6241820701) (lf 6241820701)) (lf 3359007)) (node (node (lf 6641602578041397330052) (lf 6641602571436743295004) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663171) (lf 9297978767246163886132) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 9002839851673342902292) (lf 15638241477) (lf 15638241477)) (lf 3539291)))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 7822230220953321111580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007083520135) (lf 8855401024664405458996) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638257863) (lf 101165136543766) (lf 15638257863) (lf 15638257863))) (node (node (lf 900812293645844612) (lf 10603487262) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11142328850567594852390) (lf 7379508364282998194206) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 909327) (lf 963880279876485192) (lf 909327) (lf 909327)) (node (lf 8523735147) (lf 108862657576996) (lf 8523735147) (lf 8523735147))) (node (node (lf 12013707411) (lf 14228676692) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 810740300359565352) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 129751499767816) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088509751603462204) (lf 8560181070686570725444) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1279072873654419468) (lf 7822284257551779889168) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953559221) (lf 11543756844) (lf 12953559221) (lf 12953559221)) (node (lf 1040479) (lf 1163278) (lf 1040479) (lf 1040479)) (lf 3457327))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 8265006121918684200988) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964745) (lf 105565330604086) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789404873) (lf 101166076067876) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10537246859) (lf 11543273516) (lf 10537246859) (lf 10537246859)) (node (lf 1466419) (lf 7822284265248361283614) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 1008922873220038740) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 129753513033766) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108525670547) (lf 131952335110256) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 117659019165736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401673) (lf 108860778528776) (lf 5973401673) (lf 5973401673)) (lf 16913268928)) (node (node (lf 105014031999119) (lf 1008885489824694288) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309023) (lf 9298023799943902789678) (lf 4228309023) (lf 4228309023)) (node (lf 942147) (lf 135249460641806) (lf 942147) (lf 942147)) (lf 3506497))) (node (node (node (lf 2617319431) (lf 900799095143686160) (lf 2617319431) (lf 2617319431)) (node (lf 3154485291) (lf 8855401011470265925660) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906183) (lf 8855446061760190873654) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943819) (lf 1998964) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154255887) (lf 12080144436) (lf 3154255887) (lf 3154255887)) (node (lf 64324987297813) (lf 954849990877544478) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 15033417824) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329169461) (lf 134153572876356) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838921751) (lf 6198817656675055681552) (lf 5838921751) (lf 5838921751)) (node (lf 106115288719541) (lf 9297942734051098345516) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 7969885227341442498568) (lf 1827037) (lf 1827037)) (lf 3178773)) (node (node (lf 1351717) (lf 9297870667660967264284) (lf 1351717) (lf 1351717)) (node (lf 175926223028284) (lf 9298122879135705120814) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315726437) (lf 127553281785876) (lf 7315726437) (lf 7315726437)) (lf 3342675))) (node (node (node (lf 7305658333200028598407) (lf 954852741669879836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119232770189) (lf 8264898036627138740254) (lf 95119232770189) (lf 95119232770189)) (node (lf 13624713357) (lf 117660629778496) (lf 13624713357) (lf 13624713357)) (node (lf 15906726061) (lf 129755660517446) (lf 15906726061) (lf 15906726061))) (node (node (lf 783713206245908614) (lf 12885450816) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702859460757) (lf 774711503340535848) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106488855) (lf 82472499068936) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975260727) (lf 7305793459875714990136) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5972877333) (lf 7822194185559232315408) (lf 5972877333) (lf 5972877333)) (node (lf 1548459) (lf 105564659515436) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 107761535320076) (lf 16980386013) (lf 16980386013)) (lf 3490079)) (node (node (lf 8412526040113556504708) (lf 8264916049926136627228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 7896071253637961613364) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676901) (lf 9003074038853966594068) (lf 15906676901) (lf 15906676901)) (lf 3440993)))) (node (node (node (node (lf 1335431) (lf 3195253) (lf 1335431) (lf 1335431)) (node (lf 31338833174565) (lf 9297969746852769595420) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035937878814244998) (lf 123157382692916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911015) (lf 129752439291926) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 89620801896478) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 8855247890182446678046) (lf 131403384971431) (lf 131403384971431)) (node (lf 794697) (lf 1008916276150272072) (lf 794697) (lf 794697)) (node (lf 132507192058031) (lf 130852890460196) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 945853788350218387) (lf 116556688949315) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101717107957927) (lf 7822284270745919422504) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068439) (lf 90169080578056) (lf 135804653068439) (lf 135804653068439)) (node (lf 1139544861982818492) (lf 9076843027138708570180) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 103914386137229) (lf 8265042144118633463824) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058221) (lf 810743598894448686) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 118756785979406) (lf 15101321375) (lf 15101321375)) (lf 3391797))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 7896107269240841109532) (lf 128104447402121) (lf 128104447402121)) (node (lf 4899512329) (lf 8265042165009354391606) (lf 4899512329) (lf 4899512329)) (node (lf 132506789388457) (lf 1359910) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731940485) (lf 1080959579020197934) (lf 9731940485) (lf 9731940485)) (node (lf 12282405043) (lf 105563719991326) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 14228111444) (lf 14295916691) (lf 14295916691)) (node (lf 132507124990184) (lf 8560118003799113007142) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117110136348821) (lf 1335422) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 123156577386536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 130851011411976) (lf 123709622509781) (lf 123709622509781)) (lf 3187075)) (node (node (lf 122058542669974) (lf 9664708624) (lf 122058542669974) (lf 122058542669974)) (node (lf 8523341855) (lf 109962840309806) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 8781541969884674048014) (lf 1990885) (lf 1990885)) (lf 3195205))) (node (node (node (lf 4764917767) (lf 1080971122617221136) (lf 4764917767) (lf 4764917767)) (node (lf 15772000427) (lf 8855446047466539712540) (lf 15772000427) (lf 15772000427)) (node (lf 119310502109321) (lf 138550679928886) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792478765) (lf 118759604551736) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3154370575) (lf 954863187500105782) (lf 3154370575) (lf 3154370575)) (node (lf 101716973740181) (lf 9298122870339612098590) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771141) (lf 76974940848136) (lf 134704738771141) (lf 134704738771141)) (node (lf 134706483601589) (lf 129755660517446) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118209782145171) (lf 86871082516496) (lf 118209782145171) (lf 118209782145171)) (node (lf 864792845495992488) (lf 7896017206044386557996) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827019) (lf 8781623031379431981064) (lf 1827019) (lf 1827019)) (lf 3490073)) (node (node (lf 88255274414894044026257412) (lf 6641584557038233780252) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559225) (lf 1008901982499110958) (lf 12953559225) (lf 12953559225)) (node (lf 7852630117) (lf 8707601874500905631764) (lf 7852630117) (lf 7852630117)) (lf 3539285))) (node (node (node (lf 4899086345) (lf 1080971123422527516) (lf 4899086345) (lf 4899086345)) (node (lf 130304812884133) (lf 756691607272882206) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906414733) (lf 9298167925027583557696) (lf 15906414733) (lf 15906414733)) (node (lf 16980517101) (lf 127557845188696) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140973577) (lf 1080973874818842696) (lf 1140973577) (lf 1140973577)) (node (lf 9002857885867424759956) (lf 8264925063722461151272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103366625961301253300994070) (lf 7305586267904576503816) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13798700558169410289718) (lf 7969885253729721565240) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 3825377289) (lf 9297933711458680799248) (lf 3825377289) (lf 3825377289)) (node (lf 104466222563498) (lf 7896161321232462676012) (lf 104466222563498) (lf 104466222563498)) (node (lf 14832803997) (lf 108861046964236) (lf 14832803997) (lf 14832803997)) (lf 3227941)) (node (node (lf 88859811120682653817520134) (lf 6715398554930970476572) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369576645) (lf 9298023803242437673012) (lf 15369576645) (lf 15369576645)) (node (lf 9003074085041038983332) (lf 1228822) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162467))))) (node (node (node (node (node (lf 286727) (lf 3342691) (lf 286727) (lf 286727)) (node (lf 100616656707719) (lf 8855220867485170778140) (lf 100616656707719) (lf 100616656707719)) (node (lf 14295801989) (lf 9298059832039456702516) (lf 14295801989) (lf 14295801989)) (node (lf 7986864231) (lf 130851950936086) (lf 7986864231) (lf 7986864231))) (node (node (lf 110512261111943) (lf 783715955963707422) (lf 110512261111943) (lf 110512261111943)) (node (lf 1062952877763674252) (lf 94568603549726) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970471896088716) (lf 12885934144) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15906676909) (lf 134155988795496) (lf 15906676909) (lf 15906676909))) (node (node (lf 79724123619464) (lf 1135017065582231619) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772698647) (lf 7379508369780556333096) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 91268592222216) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805928128694) (lf 8781623057767711047736) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1261056275651919880) (lf 7822230214356251344912) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8389140541) (lf 117659287601196) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 82472901722126) (lf 6510338135) (lf 6510338135)) (lf 3309863))) (node (node (node (lf 1335443) (lf 3277175) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 8264961085922410414108) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964805) (lf 1080962875072053300) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 9002839852772854530070) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 11274838056) (lf 1155085) (lf 1155085)) (node (lf 131404458745999) (lf 7379517371482252951582) (lf 131404458745999) (lf 131404458745999)) (node (lf 925713) (lf 1135017065716875336) (lf 925713) (lf 925713)) (node (lf 131957436235950) (lf 8781541981979301953572) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3557007381) (lf 15033983072) (lf 3557007381) (lf 3557007381)) (node (lf 135802505339063) (lf 864783495888109608) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076770979996205891734) (lf 8707601867903835865096) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884494345342271550) (lf 8781695132953935151192) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 990895282651824268) (lf 8855391997673941401616) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 16980091037) (lf 100067235512366) (lf 16980091037) (lf 16980091037)) (node (lf 1585320401457348696) (lf 7305649321597894688782) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (node (lf 828755251310133384) (lf 7896161312436369653788) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5973286921) (lf 116560447045686) (lf 5973286921) (lf 5973286921)) (node (lf 1049465172316979368) (lf 1507384) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10537246853) (lf 819754099167117364) (lf 10537246853) (lf 10537246853)) (node (lf 16308920467) (lf 8265042151815214858270) (lf 16308920467) (lf 16308920467)) (node (lf 1744981) (lf 1080981566769725526) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 129754720993336) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087049461892) (lf 6641530507245635469328) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953558569) (lf 138549740404776) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311374647496) (lf 7969822176946659196936) (lf 119311374647496) (lf 119311374647496)) (lf 3482023)) (node (node (lf 319523) (lf 7084261378811794538524) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 8855392014166615818286) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 6789077440436839301140) (lf 1892547) (lf 1892547)) (lf 3293511))) (node (node (node (lf 13355786375) (lf 89619862372368) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964941) (lf 1080949680932519964) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044945627757707400) (lf 7896161332227578953792) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429788193594314407980) (lf 118760409858116) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 96217938927759) (lf 12214362166) (lf 96217938927759) (lf 96217938927759)) (node (lf 103916265447589) (lf 1080950780444147742) (lf 103916265447589) (lf 103916265447589)) (node (lf 8117540287063797563540) (lf 8707502788712033533960) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513980628) (lf 135254426697816) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 819742003734659206) (lf 7379454313390888255504) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516157) (lf 810742499382820908) (lf 516157) (lf 516157)) (node (lf 8389402717) (lf 78074720927756) (lf 8389402717) (lf 8389402717)) (lf 3473693)) (node (node (lf 99517413499013) (lf 92369446043676) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 1135002772065714222) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 134150351650836) (lf 6778560549) (lf 6778560549)) (lf 3539287)))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 1106053) (lf 1106053)) (node (lf 127005338427527) (lf 6715425576528734748700) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217821732469624815622) (lf 116560312827956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 6789140491931134230550) (lf 6912794663) (lf 6912794663))) (node (node (lf 110512261177481) (lf 963857187447791646) (lf 110512261177481) (lf 110512261177481)) (node (lf 61026049810471) (lf 95668115193886) (lf 61026049810471) (lf 61026049810471)) (node (lf 778311) (lf 8265105225299742343240) (lf 778311) (lf 778311)) (node (lf 8523751535) (lf 8560036937906308562980) (lf 8523751535) (lf 8523751535))) (node (node (lf 9731932296) (lf 14227767331) (lf 9731932296) (lf 9731932296)) (node (lf 65424633258023) (lf 8855247895680004816936) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441649815) (lf 108860778528776) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436585663037500) (lf 9003056044246666379320) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1261056277933621256) (lf 7822239221555506102288) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4094009373) (lf 1008900882987483180) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 9076473702282449567758) (lf 778327) (lf 778327)) (lf 3457325))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 7379562406379015110684) (lf 57728185999369) (lf 57728185999369)) (node (lf 7047028807) (lf 7822284278442500816950) (lf 7047028807) (lf 7047028807)) (node (lf 108807456308923179341512744) (lf 9076897045045469675542) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 95117487743115) (lf 954857689941966892) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260750) (lf 100066161770526) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7584096273) (lf 963886876946251860) (lf 7584096273) (lf 7584096273)) (node (lf 7584211049) (lf 108862791794726) (lf 7584211049) (lf 7584211049))) (node (node (lf 46732801187861) (lf 16107724912) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 116559507521576) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 8707610875103090622472) (lf 53332287348821) (lf 53332287348821)) (lf 16175079617)) (node (node (lf 1288081174635470870) (lf 117657408552976) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362592287) (lf 8265006131814288850990) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 108861181181966) (lf 843877) (lf 843877)) (lf 3408193))) (node (node (node (lf 13221798021) (lf 810727102260609040) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962468488) (lf 9298113862040845713436) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119310502125765) (lf 8855401025763917086774) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040960235) (lf 1900648) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 1008905283517022260) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 8855392005370522796062) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 131956428636256) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 118760409858116) (lf 2007157) (lf 2007157))) (node (node (lf 3691175955) (lf 85771570872336) (lf 3691175955) (lf 3691175955)) (node (lf 4362543157) (lf 7379481350381815316524) (lf 4362543157) (lf 4362543157)) (node (lf 761939) (lf 8560172030501967134728) (lf 761939) (lf 761939)) (lf 3326217)) (node (node (lf 1368227) (lf 8264852999531353325596) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 8265105211006091182126) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 107762072190996) (lf 1925283) (lf 1925283)) (lf 3293521))) (node (node (node (lf 11208417415) (lf 810737553593761820) (lf 11208417415) (lf 11208417415)) (node (lf 11068532857727317475340) (lf 6715371534432717832222) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1925323) (lf 954868682575216704) (lf 1925323) (lf 1925323)) (node (lf 132507057873069) (lf 134153572876356) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 711647915559436422) (lf 963875879145463872) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702591025317) (lf 7822194198753371848744) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834291348) (lf 6789068426640514777096) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041811574325428) (lf 130857722298476) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 963870386419851398) (lf 92368640737296) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1414164371881738282) (lf 9297978762848117375020) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 8389369885) (lf 91268860657676) (lf 8389369885) (lf 8389369885)) (lf 3408159)) (node (node (lf 8412526040113757855906) (lf 6715389547731715719196) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 819754096684089396) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 7969876226739257507860) (lf 15638241445) (lf 15638241445)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 7896017197248293535772) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023044231) (lf 117659824472116) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257831) (lf 108861718052886) (lf 15638257831) (lf 15638257831))) (node (node (lf 900812294115631238) (lf 10940039198) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11142328850567594852366) (lf 7822230222052832739358) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5033746447) (lf 8855446071655795523656) (lf 5033746447) (lf 5033746447)) (node (lf 8523735143) (lf 118758262374436) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161191059) (lf 1135023665269669972) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 8264961092519480180776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 130851011411976) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980549869) (lf 9076689904751377694788) (lf 16980549869) (lf 16980549869))) (node (node (lf 1279072875734867988) (lf 105562780467216) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 12953559213) (lf 6715425586424339398702) (lf 12953559213) (lf 12953559213)) (node (lf 778271) (lf 101164599672846) (lf 778271) (lf 778271)) (lf 3506479))) (node (node (node (lf 2483200005) (lf 3441021) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 105563585773596) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 9298023804341949300790) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404841) (lf 118758262374436) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11610988683) (lf 13087637548) (lf 11610988683) (lf 11610988683)) (node (lf 3691421747) (lf 7896071241543333707806) (lf 3691421747) (lf 3691421747)) (node (lf 102158438002440724053245970) (lf 131955623329876) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194349) (lf 130853024677926) (lf 16175194349) (lf 16175194349))) (node (node (lf 117110136283283) (lf 16912769148) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 9298122875837170237480) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 118756383326216) (lf 6510288981) (lf 6510288981)) (lf 16107962560)) (node (node (lf 122606218043535) (lf 131951059927056) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341879) (lf 864786794422992942) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 7305739393590442262542) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522881))) (node (node (node (lf 4764803079) (lf 954842291477438480) (lf 4764803079) (lf 4764803079)) (node (lf 3020251147) (lf 117658213859356) (lf 3020251147) (lf 3020251147)) (node (lf 119310502125705) (lf 123157516910646) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943787) (lf 2015350) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603750411) (lf 98964502765620) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337364) (lf 8265105202209998159902) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530389) (lf 138554572243056) (lf 119311307530389) (lf 119311307530389)) (node (lf 13724904574675183108148) (lf 135253084520516) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 47832447049751) (lf 6715326490739862650896) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107974313) (lf 6715425585324827770924) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810643) (lf 8560181037701221892104) (lf 1810643) (lf 1810643)) (lf 3375385)) (node (node (lf 29140078370853) (lf 711654511487467548) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028280) (lf 963865986225324078) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852597349) (lf 134150351650836) (lf 7852597349) (lf 7852597349)) (lf 3375445))) (node (node (node (lf 1122313) (lf 954848888547205148) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 8855193846986918133790) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906463885) (lf 963875881829974080) (lf 15906463885) (lf 15906463885)) (node (lf 139104396091621) (lf 130855172161606) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 783713206178758790) (lf 1135012667535679552) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322458773) (lf 7084333443002902364200) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254295) (lf 6051207670890045292552) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975162455) (lf 7969876246530466807864) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 3825393673) (lf 8264916043329066860560) (lf 3825393673) (lf 3825393673)) (node (lf 1564851) (lf 9298023798844391161900) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 108861046964236) (lf 15101304989) (lf 15101304989)) (lf 3522847)) (node (node (lf 1368103) (lf 94568469331996) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 8265006135112823734324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 9076897043945958047764) (lf 16443547845) (lf 16443547845)) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3277173) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 810733703289798684) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 9298167918430513791028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 135249997512726) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624254603) (lf 963862685005709347) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971407) (lf 98966650126366) (lf 131403384971407) (lf 131403384971407)) (node (lf 925769) (lf 131954818023496) (lf 925769) (lf 925769)) (node (lf 131957436268774) (lf 134151425392676) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1220629) (lf 14362632278) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 7896071247040891846696) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 6789140484234552836104) (lf 135804116066455) (lf 135804116066455)) (node (lf 1720444884563640414) (lf 8560262136579375169606) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 103364630315148) (lf 8855337954478412857360) (lf 103364630315148) (lf 103364630315148)) (node (lf 12685058205) (lf 7084369475098456277038) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 127552879132686) (lf 14967038111) (lf 14967038111)) (lf 3424565))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 101716168319113) (lf 8265042150715703230492) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745221) (lf 109963377180726) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108474212521) (lf 101166210285606) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95118293082253) (lf 11678277678) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148170899) (lf 9298023791147809767454) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 1135023662786642004) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 8707908129171172032550) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136283269) (lf 1032259) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515577) (lf 1008898683964227624) (lf 1515577) (lf 1515577)) (node (lf 119311441764553) (lf 134149546344456) (lf 119311441764553) (lf 119311441764553)) (lf 3326211)) (node (node (lf 122058542669966) (lf 1134986279391297552) (lf 122058542669966) (lf 122058542669966)) (node (lf 12953575607) (lf 9298059828740921819182) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 9076689875064563744782) (lf 1876163) (lf 1876163)) (lf 3227973))) (node (node (node (lf 4765048839) (lf 10939924496) (lf 4765048839) (lf 4765048839)) (node (lf 11745452171) (lf 123155772080156) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 12214845494) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930605) (lf 127555697705016) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 87420906365067) (lf 1008913531129298998) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702591025331) (lf 963857190132301854) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307415701) (lf 8707493781512778776584) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461525) (lf 130855172161606) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 100615985488007) (lf 711647914417700880) (lf 100615985488007) (lf 100615985488007)) (node (lf 105565532897460) (lf 8264952087519248678956) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728715) (lf 9076770936559321677832) (lf 1728715) (lf 1728715)) (lf 3522841)) (node (node (lf 99517413531813) (lf 7822176177757792567324) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115624304824) (lf 131953073193006) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 107762072190996) (lf 7315693637) (lf 7315693637)) (lf 3359063))) (node (node (node (lf 4899282953) (lf 10940022812) (lf 4899282953) (lf 4899282953)) (node (lf 130303739076749) (lf 6641602572536254922782) (lf 130303739076749) (lf 130303739076749)) (node (lf 129757137682628) (lf 1008911878103760960) (lf 129757137682628) (lf 129757137682628)) (node (lf 139104396091565) (lf 129756868477016) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1140957193) (lf 13422362659) (lf 1140957193) (lf 1140957193)) (node (lf 9002839869819446395028) (lf 8855220874082240544808) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 7969669054559328321544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805995245751) (lf 8560181064089500958776) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5972860937) (lf 8264925050528321617936) (lf 5972860937) (lf 5972860937)) (node (lf 1548349) (lf 116559775957036) (lf 1548349) (lf 1548349)) (node (lf 2072797) (lf 134149814779916) (lf 2072797) (lf 2072797)) (lf 3309861)) (node (node (lf 88859811120685952352403462) (lf 7084333436405832597532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495621) (lf 864790092957876276) (lf 13490495621) (lf 13490495621)) (node (lf 1892455) (lf 101165136543766) (lf 1892455) (lf 1892455)) (lf 3195235))))) (node (node (node (node (node (lf 548871) (lf 3178857) (lf 548871) (lf 548871)) (node (lf 127005875314855) (lf 95667980976156) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670170696942895236) (lf 900818889976905780) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 134150485868566) (lf 7449927719) (lf 7449927719))) (node (node (lf 92918464454789) (lf 864780749256523806) (lf 92918464454789) (lf 92918464454789)) (node (lf 8707709974640019669132) (lf 774706005782396958) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 129757137633420) (lf 1135012667670364224) (lf 129757137633420) (lf 129757137633420)) (node (lf 16980484269) (lf 135255768875116) (lf 16980484269) (lf 16980484269))) (node (node (lf 79724123619464) (lf 109964250038344) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424767508519) (lf 7822230227550390878248) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610110881991) (lf 1114120) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805122822326) (lf 9076770962947600744504) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1261056277933637652) (lf 98965710602256) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4094074925) (lf 963864886713696300) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 7305586271203111387150) (lf 794719) (lf 794719)) (lf 3326247))) (node (node (node (lf 1597587) (lf 3342711) (lf 1597587) (lf 1597587)) (node (lf 31338833158153) (lf 100066027552796) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259987013) (lf 138550545711156) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 9076626829067826954262) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 24740957921293) (lf 810742501865848876) (lf 24740957921293) (lf 24740957921293)) (node (lf 855780147877691534) (lf 7896026205547059920926) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7584096329) (lf 8855401042256591503444) (lf 7584096329) (lf 7584096329)) (node (lf 131407344877742) (lf 8707908128071660404772) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5704491029) (lf 123158389571680) (lf 5704491029) (lf 5704491029)) (node (lf 101717107859607) (lf 109962437656616) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 91268592222216) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980517089) (lf 9076843038133824847960) (lf 16980517089) (lf 16980517089))) (node (node (lf 1302559) (lf 116557896908816) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 819750798149206062) (lf 1564735) (lf 1564735)) (node (lf 15101321433) (lf 8781388847497343172622) (lf 15101321433) (lf 15101321433)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468516) (lf 8265096193911231774748) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7047028745) (lf 9298113876334496874550) (lf 7047028745) (lf 7047028745)) (node (lf 1080992019110232232) (lf 1605700) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11610988677) (lf 864790095440904244) (lf 11610988677) (lf 11610988677)) (node (lf 8929043885775664726162) (lf 109961766567966) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610181) (lf 138552827412566) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 130854232637496) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087519248516) (lf 7379400270195359711248) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362543159) (lf 11275321384) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687688) (lf 8560117987306438590472) (lf 123159866687688) (lf 123159866687688)) (lf 3514795)) (node (node (lf 352291) (lf 7379409283991684235292) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 116559910174766) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 7969669061156398088212) (lf 1892515) (lf 1892515)) (lf 3342663))) (node (node (node (lf 10134610055) (lf 734173611149213724) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 138548935098396) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262138234951729288) (lf 8265096213702441074752) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429788193594314358828) (lf 127556503011396) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 96217938911371) (lf 100066497904694) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447573) (lf 138549069316126) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834406036) (lf 5534689829625983565832) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513980596) (lf 129757942218856) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 963857191810515078) (lf 7822176171160722800656) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499755) (lf 7084369473998944649260) (lf 499755) (lf 499755)) (node (lf 6510321693) (lf 81373255860236) (lf 6510321693) (lf 6510321693)) (lf 3490077)) (node (node (lf 125906229502117) (lf 9297915703657241051164) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 8264961099116549947444) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 7969822183543728963604) (lf 15906709733) (lf 15906709733)) (lf 3359067)))) (node (node (node (node (lf 1138821) (lf 3195245) (lf 1138821) (lf 1138821)) (node (lf 6715398561535624495238) (lf 7084360458003596869660) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023060679) (lf 9298113875234985246772) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 7969732112650693017622) (lf 16040927463) (lf 16040927463))) (node (node (lf 756683911430455428) (lf 1008913529518686238) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 61026049777679) (lf 783713205037154334) (lf 61026049777679) (lf 61026049777679)) (node (lf 909383) (lf 8855401035659521736776) (lf 909383) (lf 909383)) (node (lf 69826572574767) (lf 8707610890496253411364) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1543675923) (lf 14228414548) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258007) (lf 98967321215016) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415255) (lf 118756383326216) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436585662906428) (lf 8781713129760258621496) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1286173) (lf 100065222246416) (lf 1286173) (lf 1286173)) (node (lf 8389107757) (lf 131952938975276) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 90169483231246) (lf 8523604055) (lf 8523604055)) (lf 3359023))) (node (node (node (lf 1409392645) (lf 3375485) (lf 1409392645) (lf 1409392645)) (node (lf 10920940896786378440712) (lf 7822284264148849655836) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 4899528713) (lf 7896071254737473241142) (lf 4899528713) (lf 4899528713)) (node (lf 13282160193960348811304) (lf 91270471270436) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 9731940491) (lf 1080958476085649452) (lf 9731940491) (lf 9731940491)) (node (lf 1071961176664227982) (lf 9297978755151535980574) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513271053890682896) (lf 8855446078252865290324) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 7584194665) (lf 118758396592166) (lf 7584194665) (lf 7584194665))) (node (node (lf 83418980840616371454885892) (lf 1135039055815114819) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135801968320663) (lf 954855488435683368) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401685) (lf 101164197019656) (lf 5973401685) (lf 5973401685)) (lf 16913400032)) (node (node (lf 1288081174635470862) (lf 8855446040869469945872) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8523358271) (lf 8855301942174068244526) (lf 8523358271) (lf 8523358271)) (node (lf 876645) (lf 127552879132686) (lf 876645) (lf 876645)) (lf 3440961))) (node (node (node (lf 7231862348606289805445) (lf 864780748316999696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044936279962452104) (lf 954848891365916700) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595147973) (lf 117659958689846) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 1933420) (lf 15906726091) (lf 15906726091))) (node (node (lf 25840603766799) (lf 12080021539) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864357) (lf 116558836432926) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762089264516544363790356) (lf 1080987064327864416) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329415253) (lf 127556503011396) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3691241495) (lf 9297861653864642740240) (lf 3691241495) (lf 3691241495)) (node (lf 3825639465) (lf 7895990184446622285868) (lf 3825639465) (lf 3825639465)) (node (lf 778323) (lf 8707745983091911983112) (lf 778323) (lf 778323)) (lf 3178765)) (node (node (lf 1400995) (lf 8855148809891132719132) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 8855401021365870575662) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 108861583835156) (lf 1990819) (lf 1990819)) (lf 3195219))) (node (node (node (lf 13355901063) (lf 864776894858919964) (lf 13355901063) (lf 13355901063)) (node (lf 11068532865973856059404) (lf 7084306415907579953182) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1663115) (lf 8265105220901695832128) (lf 1663115) (lf 1663115)) (node (lf 16980484331) (lf 118760544075846) (lf 16980484331) (lf 16980484331))) (node (node (lf 783705509597364358) (lf 1080969474624847936) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702591025301) (lf 8855211866882985787432) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 7969660047360073564168) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 134156257230956) (lf 2023543) (lf 2023543))) (node (node (lf 1543675913) (lf 9297915697060171284496) (lf 1543675913) (lf 1543675913)) (node (lf 1564861) (lf 7822284272944942678060) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 1146892) (lf 15101305045) (lf 15101305045)) (lf 3440927)) (node (node (lf 8412490009117514285188) (lf 7822194192156302082076) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 7379562419573154644020) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 7969885233938512265236) (lf 16443613413) (lf 16443613413)) (lf 3375457)))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 8264952078723155656732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575462789314) (lf 9298122882434240004148) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577847527) (lf 118757322850326) (lf 16577847527) (lf 16577847527))) (node (node (lf 900812294115631236) (lf 10603749406) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 91277957943849737030778894) (lf 7896017198347805163550) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7449698319) (lf 123158724870216) (lf 7449698319) (lf 7449698319)) (node (lf 8523735087) (lf 127554355527716) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 1135023662652096579) (lf 12013723795) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 100066832859176) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804653068487) (lf 134149546344456) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980549821) (lf 8560262135479863541828) (lf 16980549821) (lf 16980549821))) (node (node (lf 1279072875734867980) (lf 9298023783451228373008) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12953559197) (lf 7896017207143898185774) (lf 12953559197) (lf 12953559197)) (node (lf 8523603999) (lf 107761669537806) (lf 8523603999) (lf 8523603999)) (lf 3277107))) (node (node (node (lf 4630683653) (lf 3473789) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335497) (lf 9298023790048298139676) (lf 101716168335497) (lf 101716168335497)) (node (lf 5973286981) (lf 864791192469504054) (lf 5973286981) (lf 5973286981)) (node (lf 128108608430249) (lf 127554355527716) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 86321394720901) (lf 864786796906020910) (lf 86321394720901) (lf 86321394720901)) (node (lf 7717953587) (lf 8265006123018195828766) (lf 7717953587) (lf 7717953587)) (node (lf 14430150867) (lf 1080980467258097748) (lf 14430150867) (lf 14430150867)) (node (lf 16175194345) (lf 134151559610406) (lf 16175194345) (lf 16175194345))) (node (node (lf 99516339626117) (lf 16912449603) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 963862687690440744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 127552476479496) (lf 5973385289) (lf 5973385289)) (lf 138554573062336)) (node (node (lf 104464276177038) (lf 1080943083862753296) (lf 104464276177038) (lf 104464276177038)) (node (lf 4228243487) (lf 7896107279136445759534) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 8781478919489890746382) (lf 1892581) (lf 1892581)) (lf 3547567))) (node (node (node (lf 1543626759) (lf 963849490866397200) (lf 1543626759) (lf 1543626759)) (node (lf 11745468587) (lf 9298122869240100470812) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 1008906380545622070) (lf 128106595147913) (lf 128106595147913)) (node (lf 1071986469458493610) (lf 107764488110136) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 2080497675) (lf 864791188308672547) (lf 2080497675) (lf 2080497675)) (node (lf 93091568025198314593222676) (lf 8855401012569777553438) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 117112149942421) (lf 16107159664) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576213) (lf 118760544075846) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100615985488019) (lf 7084261372214724771856) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719529) (lf 7084360466799689891884) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810635) (lf 8560262102494514708488) (lf 1810635) (lf 1810635)) (lf 3408153)) (node (node (lf 88255274378863047984037892) (lf 6346436651858344083484) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223011896) (lf 8855446057362144362542) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047258181) (lf 90169885884436) (lf 7047258181) (lf 7047258181)) (lf 3391829))) (node (node (node (lf 1140924421) (lf 963856087936163868) (lf 1140924421) (lf 1140924421)) (node (lf 130303739125901) (lf 92369580261406) (lf 130303739125901) (lf 130303739125901)) (node (lf 15906611397) (lf 8855446067257749012544) (lf 15906611397) (lf 15906611397)) (node (lf 16175177957) (lf 134153707094086) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 105564056043584) (lf 1187857) (lf 1187857)) (node (lf 6936804533563976614036) (lf 7822203205952626606120) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426781003799) (lf 82472499068936) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975162423) (lf 8560172056890246201400) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 5972877321) (lf 8855211853688846254096) (lf 5972877321) (lf 5972877321)) (node (lf 1564843) (lf 7896107278036934131756) (lf 1564843) (lf 1564843)) (node (lf 1810645) (lf 118756651761676) (lf 1810645) (lf 1810645)) (lf 3178789)) (node (node (lf 30239724216359) (lf 9297933718055750565916) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940565910645915652) (lf 8855301945472603127860) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547813) (lf 90170020102166) (lf 16443547813) (lf 16443547813)) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 3162487) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 7084369465202851627036) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575395639430) (lf 1008905281033994292) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 7305739397988488773654) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 1008913530189774888) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 9297969747952281223198) (lf 105015105872015) (lf 105015105872015)) (node (lf 598033) (lf 1080973870188331080) (lf 598033) (lf 598033)) (node (lf 1080995317913796782) (lf 7969822192339821985828) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1946329107) (lf 14362001475) (lf 1946329107) (lf 1946329107)) (node (lf 135802102669491) (lf 8265006128515753967656) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571270) (lf 7305649318299359805448) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1720444884563640382) (lf 8781623065464292442182) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 120956816359564) (lf 109960827043856) (lf 120956816359564) (lf 120956816359564)) (node (lf 16980091061) (lf 7896026214343152943150) (lf 16980091061) (lf 16980091061)) (node (lf 123160269340830) (lf 130851414065166) (lf 123160269340830) (lf 123160269340830)) (lf 3408183))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160357) (lf 109961632350236) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166948361) (lf 900819989488533558) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789159081) (lf 107763280150566) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10537279629) (lf 11677491246) (lf 10537279629) (lf 10537279629)) (node (lf 16308936883) (lf 864777998329970718) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 123159664394326) (lf 14430134419) (lf 14430134419)) (node (lf 7986896979) (lf 107764488110136) (lf 7986896979) (lf 7986896979))) (node (node (lf 810733704834072708) (lf 138549404876924) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558581) (lf 131952670539816) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509769) (lf 135249057988616) (lf 123709622509769) (lf 123709622509769)) (lf 3350935)) (node (node (lf 999903581552427150) (lf 6198817663272125448220) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575599) (lf 900815591442022446) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 8781623034677966864398) (lf 1876131) (lf 1876131)) (lf 3293509))) (node (node (node (lf 9597689991) (lf 9664225296) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 1008892086894460956) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906121) (lf 8265042170506912530496) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792429613) (lf 129754720993336) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 96216999387275) (lf 1080963977066709046) (lf 96216999387275) (lf 96216999387275)) (node (lf 99517816152213) (lf 123155906297886) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771093) (lf 78074452492296) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461493) (lf 134153707094086) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118208171532423) (lf 6346436645261274316816) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717040857256) (lf 8855247897879028072492) (lf 101717040857256) (lf 101717040857256)) (node (lf 122060556353738) (lf 8707908112678497615880) (lf 122060556353738) (lf 122060556353738)) (lf 3375389)) (node (node (lf 95119098552453) (lf 7895963154052764991516) (lf 95119098552453) (lf 95119098552453)) (node (lf 565315) (lf 1080959576537169966) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 108861583835156) (lf 7315693605) (lf 7315693605)) (lf 3408215))) (node (node (node (lf 79791760605864921497911300) (lf 10469531676) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 846771849111306380) (lf 7084324430306089467934) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120959836651660) (lf 131954281152576) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175177901) (lf 130856380121176) (lf 16175177901) (lf 16175177901))) (node (node (lf 1224988445433233416) (lf 13423108168) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002857884217955877012) (lf 95668786282536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511405016791359471638) (lf 8707538817509052563464) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 135805189939383) (lf 8781541992974418231352) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5973155861) (lf 8855220860888101011472) (lf 5973155861) (lf 5973155861)) (node (lf 4362575925) (lf 9298113870836938735660) (lf 4362575925) (lf 4362575925)) (node (lf 1810589) (lf 9002839847275296391180) (lf 1810589) (lf 1810589)) (lf 3326245)) (node (node (lf 100617059377319) (lf 7379481341585722294300) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377215173) (lf 7896107282434980642868) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986815079) (lf 108861718052886) (lf 7986815079) (lf 7986815079)) (lf 3228003))))))
set_option maxRecDepth 524288 in
private def p37829 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11f2865c5c90d3d43262e486a6a18f1424862c5050abd430e34485c90dc9430638c837aa08726d434689ba8a4f0fa422890428a4b14942ac85269fe301c47f850bf896e148a85ec6c10bea174285dc5f509b641123c0c3e70f0142e6030809286731874032841c866f0cdc1ba8338a16f17a432250b5802200340b250b3801a059a20bc3e9082d42c6121845f01290c06035841a85fb0c041b882fca15f16241dd90ad8e4242ae7a381aca15315bc853c5990b553f360388fcca14b142c20b50a3a1462fec1c78b56a1470e141bf838116c505b60b68dcb02fa396a0b6c17b030237420b4c16d003205a2850c34b212d427e84f90a11c6e089c72e50a1845608b4719509f9a2234241148d02a13b33a468b82d31a05426e0e5804503d542661d6858b2041425e1a88bf8a12b42546e88e5b02e2380284ad0951b9605e46e1509582fe05cc6fe5093822204fa848c6d314951bb62b785410b551ba637685bb0dd1423e00f80b31ed11e3640c878ca11b094c14a48318bf207ca3c8c295106220cc3c8508b8c9a1a7a844c0990195421e36086e6a10b1a9c35d508386de42062cd81bca0ff0c9418f837a842f0f141e38216a0fb0f0c198507b8222059a83cc5b70b721a7a7afcf5f052920363d4880ca0ef17c47dc507582220512839c13b05f541c604c80ee8e0f026407547058e0a170c3834f7f9efe157a836c13320d941be1df8fe0862b0c5442187a190521e82836c57b034141ae1df869ea0d3166c2d5506789721b2a40dc809105a206a832c09901d9418e16d813ea0c3073c12c8028a0bf3d0409f505d877e0f7282dc01b0ba1207640a881ca0b30aec1bd50578096050282ac1cd0c361742829c1190a0a130a828c2370c36018c109504f89a64112826c82d0e951f363f687cca097006400f80eca093095c1535047872a3ffa3ecc8290fb141161f3845b2087010420350418c1e190a81fc4a113c11cde2a08736a07b0eac1e7474190621d0481dc7f10b490fce1ef83f29ad300c401c8d68a07338c4726821f1c75075e0e181d6a06f018404850358c1e1902819c1cd0c36174400e8214a0630b741bd502f87be175c21c83f28d871b0c2af502d84ae027c075502b82220502810d0210b4940a62bb83f908fd409e1d9814f035940961db80db035d40261d59008a0471b7436b85d0a0430f4c80fc7f50fee1eca80ec4fd028f1d0c3b74143828600440a34097839600fc2fb82ed047a07c204ac097001a025280dc01f00321674076441f80de107a80cc83d0fdd1d664148758883f0fa428e861d083d405e0e683270472085280ac6150429404e2f48642a0230b0c1bd500f8aee120a806c2bb0665402e0258144a0130e141e95007803e059a802c11102d5400e1f381cb009a00a2800c4b70abd3ffe12b827e8f7f1fb43df4779905a1de27fec6131ff51dfe089837a8e7f1cfc3bf47e3814203b23b5c7e30ed510661f484189ff70fa420d4ff98c3218841544ff187d23fc27fbc1df00513f9e7f3876a9feb1a2c1564ff38c9a1a727f8c62108353fbe30f82149fdb073410b4feb822e05927f4c11102c93cce2ba8f329fcf20fc3f74fe5827204cc0144fe38b921b9a7f0c25705593f7e2bb84e49fbb18747edc3e9083d3f661f48621083d3f5e0e68621042d3f5625b84ea9023208c4084fd38d821b927e8c57108fd3f3e41687ba9f9b188410a47dd907e1f727e5c7610fe11e2e419878a8fc720fc41747e18fee1f8a3a1c7430fc13f262bf8007872e068a002c007000a00042f283f303b23f1e3df87ed0ef93f162be84849f870e547c94f358afe3cd27e0c79d10521d8a7dec5811f793e0e12b8f829f7f1eec41688089f7b0e940d14fbb9f523ee632686889f6f1e7441488349f6b185c34e4fb384ae0aa27d8c6110c813ebe12b868503c20a027d6c5e90dce170c32046498b6e1c0a323c6470b6e19227d5c5c30b921a727d4c5b70b721a727d3c3d710713e9605286591f253e8e30b87029f4301e4683481787762a923a2c745102d3dce1c68f729f3f20f44174f9d8b261a3438e4f9b872a0f727ccc33b05630de41584f97818a068a7cac1cf03a20dea7c9c25705093cee3468f3a9f2311bc2af4f8f86e60aa27c6c3a30d0e1c6a7c5c06701d93e263d6876190661d827c3cf6b079d3e161ae8e449f0707741cd827e9f0303a40de4f7f823206ea7bec2d50f5a1e6e419879a9ef70fac1f6855e9ef312cc27e4f7785b23dba7bac11d0d9a139a7b9c56d0cba1c427b8c2bb1edf095c1cd837a9edb15b40ca4f6b9eae1eb27b4c1a3033e0e740a24f6783ee38ea7b2c56d0e1d1e062fa84068d4b20ac3c046a38d4617043524f63819e364a079c0d11e9503c6078801701e53d8642487b5879e1d263a487b48ff7164c391473b8e761fec2da4f5f8e4621143c9c8190f251e3e41f878e9ebb04440144f5b896e139a7acc1e304953d5e41988309eab017c0764f53875a0f4c7a8c1af1e9f1eac7a6c83f0ed53d2e2ca868d07761c8c7a4c1af1e8f211c3b9c7f70ee520f641f883c9e8b02941424f4387ba0dc41994f4186b23cfe1c983dc9e7b0e6c1404f3b875e164c3918f3987a63cde41e883f0f553cd60648f338742068a798c3ab0ecf0e0c1e980a70f661d1e0cb83d78e8e1d9a1eac3d706ca0f52797c56707060652796c58b075a06b2795c46d08f9) (ReplayFast.packedGroup 6 0x145e30084350056176428b51d184c20dea32ac65504c1473e2e485b90dd5473602684068a2f145c03f51cb8a0e140c2af478180961e028d0c2352341472617581f0a38b0b3c8e251c780de3ff28e2c5e303b1470e2f283f2a38311b432b51bf85760cd28dec613060146ee10c8646a373114c32251b780da46828dac621042509e617282788e9f018c04940a980161d3c05451b3806e0b340ec51b18bee07c28d7c2bb07860cd28d6c39b1f2546ae0608480a35317b40f751a7877e3d028d2c56f09ca1f062ac85aa8e7f1f0439f81d884f309e40f551a389e610ac20651518c1e45428d0c6150bda467e873821303e23dc40f7519d8bf207c28cdc39507ba0ddc14251998bf207ba8cbc061011d465601f81ea8837019420d5193873a46462bf81a08c5b18b4243c8091f9e0fca240c4810aae121a8c7c67f0d754636151861b1fd9462e1518800a31300a40ab80ea8c5718ac0195187878a0cd226cc4c10d8e046a26ac4d909a93efe2eb8fbf006509de13b865122e946162d287a70fe1460e3568e9aa3030aec17b517f8c3e084a8bec531135945ee1619066a2f3097c2e851778caa45d604d82609f7f3efc31451738a6233028b8cfa9208145be30785e70d66190a8b6c57f22b145ae2f38642a2d31d84797516786e6068a8b2c6191fb5458e2b8847ca2c304d408d4033806640ba8afc6c1225945762f083f498734574561814f187145760a981511549456e1b7833aa2b30e5c0d05157878206da8aac3c5036d454e15e811aa2a31adc320514f8c22443a401c8031d2145362bf819e8f8700cc300902f0f86103289fc5770f9713943dec55d08fd18c62ad85aa8c5f1f2c3de45ad8c6216b431750bd8b3606e23c0c4e10f0142860328418a0c701943ff4969893625a281ac46f01453e661e18f989f2f0de419d4f818ab611fa315cfbf1d4917562ea862a9d4b175c3164da7a19e435a6d2c72d0c8d20fe35b8646902b20546d284931d4920ce0558028905b3ea481a482b9f5644b2414c8411eae3dca412c3c52101208e3078ff2903315d40cf48158922123c6d348039d2e088c74448018c36084a20ec62108391ffe309841c8e6f17bc39b47f780da44fa3fac3e721791fb61e590a08fd7044c83147e98afe3e5a0edc1c303b507660e181d887e30f7c1f843f787be0fda0fec1c503f910361f0840c83f307140fc47b7878e3e023bac7b70ee91da63db87688ebb1edc3ae47a98fee1fd23adc7f70eb51cf63d4873c8e731fb439c47c58fda1f123c4c8190f111d4640c87508f3b20a43ce47a790661e9a1b6c83306d91f3e41f87ce8573205415c47e7902a20923e5c8230f951e5e4168796801720ac00545b5900616d23e9c8010b691f463ff85b48aa31fac2a847cf8fce15423d3c7e90aa112d63e984b48f2f1f3c25a47398fa212d21b6c7a706d90ae63cb82b880171ce4005473d8e7a002a861c7150bde430a8a5c5c90d11452630c8416a28f15d483450a98a7642a286bc05d21ad0c061f48300842f073410b4831839620c2829c3ed20a535a601a8d68a04b16548125145877e3e6a130c1cf04c1084e0e682128423073410841f3839607ca0f8c1cb03e107b60e581ec83df072c0f7420f839a083a20ec3e908390b1e0e882c689870fb426141eb839607aa7b2c3911ec93fbe0368feea22f187488b501780da405a7ebc0711fad3e362be8f8ca2870de41bb8332a2830d7c1c98360a27f07340b480e5041d3f3611b8fcc85130b8c1bd428385060dcc144513d88a23fea89dc0651fb544e609f9137803e032a89ac6191ff50ce622a83e90a160ce2828c1f7144d3dc61e18f70842b08dc03181cd20a2186c14d82a104291d3603182370e991e1e3d48786a26704448158029017e15fc898c46f0905085610a912f86360dea896c6170e0144ae020845b217144a605080eea24f023c00780ee9fdf07341978feea24b0ca41b05123839a0ca430f8210a11f15fc847474d839a1d32852c61d214944863f887d790661f5a88fcf8907993f660388fd887eb0f7c1fa41fb838a07ea88ec39f06f53f360e68fcca23718844064fcd864e3f3286fc09d0abd20360358fda8e9b187c86f45178e9a203431645118a2e1442402c7870b6a1ea440244d589aa157a88cc06b20c9445e1f4806f0a3a107288ac57709cd203e416880ea22700f404950d58bd6137486a47a5907e1e941b650e18c264382888c0c90281443e3608700a21b0e7c17b510b807a024220dc3e90c26115c20d5109839a3f32413c6fb104e1e1a883c4df0a9140560e6901489db00f404744e989d215542765105872a09fa203c3e7080d440e2bd819ea20317a487fc6110c8543f62ae855b0a3d43ee1bc82a6a1f30dcc15350f78b761c0287ac3bd06620dc41ee50f385ce0b6c1bd50f18c96198a877c31d06f5433e86787c4a1db11e4239855ea1c317ac87045118a22157a875c7150e61209e3d488268ffb20b43fe85b4a1d31a4466b47378e2a1cdc37250e7839a085240fc82b103d4396309844f21c717ac32250e1889e190286fc32904294376359860f0d4143561f390d4a1b71d843b6504d84be0dea3ddd04d0f7543660e2860b062207ea86ac04b21a9435e0e2860d03f5405e30a9016a1ab116420350d3801a00742fa84db080d1f0e7e787c2a1a3137c1778144a19f1fb43c250cd8ab6)) (q (ReplayFast.packedGroup 6 0x1e5a25ac3e509690ae60e482b8a6db165c9b65211876a48429a7c391269d470e01c91c2a5ef17dc97b526f8ad249ba8e9c61923a54dde030907aa4030e8490052178af6485a8edc5ed23b509e60228278a14b0fa48525375878242029a1c5f32685476617191d8a33301348cc441d80e21072418c04d10614dce1dd8f4d107a165c9b681ad0dde052429153718342068c04c8fe4a6df20ec3a49008a6db0eec3905235872215b43b08f57032a48d47b2536b8ad2049c1c88194a6d307fc83e52118b1e48429b3c47d0902157405284eb023a06429b2c38107994afe2bf92bea6c715ac95c53618b2e3d3441e81ad06121c829afc5890b494d7602f82aaa6b74d642e882bf1edd4d66101869b1f654d5e3f785a4a6ab16142b385a4a03b40740d6430d907a1c7c18687a4a6a716440a881ac902f0ed440b50198b4a406439051f3878647ca9a8c37906e20774140534f8ada065a9a6c67f05094d2e2788d88a69315fc0d1534783ba093a9a2c6f919214d0e022827d03e50c6623884770abd0c5e18c8369062d4d063108fdb0b3a085e10b81baa3b3044c8ec533f8be609ec0f7533d80c2401299dcce11b5e08946d453399b4636a410e8ce0a2bb05440a98aac8e7f019c07a42d3a2ba0b4c39f505b803a416a99bc07502194cd611c931aa3671ae486149458bca46ca2ebc129024e2512243c5d7090d4cc60229330a637179c98d533380860412998c5f304fa07ba983d307232d4cbe2cb81aea65b003407a532b8c5e0fca994c06901e94c9e2b683910e214c9681293239e9e0f428dac07123694c863c687b0a63f0d6404a531d9f8e0fca98dc6b90c85437632690dca633185432153178c2a4c5a7f1cfe30d114c5e11c8642855f01241575315846a190a28bc0550a2d4c4e35a86171fe54c4630c8ff2a61f012c849530d8c9a4152985c1e504fd4c2616988d08b5b10842d647bb87e61eec03f5307864e42d2982c58b1fcd4c0e30a8212a6030e0c97fc3ad07a14bf60468248a5f705440d552f98c4201c48cf52f785da07b297ac66b0cee1742979c56524ad4bc61018622a5df0ea418983d10f421eba976c1cf039a0a9a975c57b0142157a974c567243d4b9e7de804325314b961fe846aa5c705640af8028a5c319ec2be84b70a7a0fe496084e31e56408a96fc5890ace1e9a96ec5250a5212dc2a452db896e14f427242af85ea0aba96cc25d05594b5e1f383eb08f94b5636c86df0ba14b4e12980d325954b461e2859d02c206ea967c5c30b6e1baa966c46b08c6184c7ed52cb87721a5c7af52c9878a05740db52c78d6e0aa2962c56725723f2c2d252c3834a1e0424052c18c66103c23052bf8bea1e0420392bd818a069295dc55d0ab6148a7f3c1af04e33f9c2d2426d84e20d9c13652b9871a029c0cb52b7884610ec6a152b583fe0aaa959c0cd02114ac626e847ea55f020408552ad896614bc26841b1877606c294cc58125313a9e1c092a89d1f349475382251d1d4aae0358528855f17dc0f942ab855e0ddc15552a984a609ba953c67b08f94a9625987cea54707fc19b52a187864a7e0ff929da2860aa294dc0bf1f794a661d281a0a52f1a5c14a5295817e067a949c78f05214a4630f8210a51f12fc08d528d85660dea945c069041d49de93b8834a5131a3c943c3bb0b2e1c8a942c5f303dd1ac62b6865d0d621c4291ac11d24694a0e100820906bd06c67a381b09feb03347fa47958f2a0a52940c5f303d91e563b987948e8b07fc15446b184a620bc41b878f0f1a1d14149826b043e1ac293fc1ed24fb17dc2f9871aa4f702fc7e45279907a490a93bc7d909a149d6104907ca4e719e433685d0a4e30ebc39052438b26490a937c38b0da61c3a27ec7e109f949b61ab83dca4d715c42d540ad817202b2934c5950776490a933c1dd05ed499630a8640a4c71a3c39140ad815a00a2930c2bb05f5497e0608687246549762ad8482a4b717c42035259840a0cc292bc3cf24ab3dac38852538aba120a928c0c102193ede1c58fb70e1d493e3d0876ea49b186c108524187424902925c83d0e45492625d811aa48f087475852458412038c15347db8ed21f6a921c68d0e4549062ba9200a47f17cc0f8523d872215b432c8710a477077491c8715050148e60ee82f8a46f12dc29040bd817a3ef291ac6cd05f548ce3188482a463017c07a5205847a4812917c67f245b0304142522b85de1ba2906c3c7241948a61dd8f490e41489e30e8416a44b1cac66a52238d2e1c8a910c6f91981487e09281949f6f3edc16a521d896e138a90dc3dd06ee0a0290cc0a50331485e09d81a0a42b0efc15652138aea4562908c6f90e41483e2ac84e2a41b0394840520b81ca0ab2904c6150421481e8ff8182a40b00fc04947e18fc2211a901c5f703d9480605e81a2a3ff1d843ab51fd877a0d4c79f51fb89be1ba28fcc04903d547de1dd81b10e4247d60a486ef066947ce0ff82a6a3e315d400351ef81b62bf28f6c575034547ae0378418a3d300fc0f7506388ae418a7aec0671eb9447637586e5057644728c6c0692319479e2ce81baa3cb01ac89a515d899a45728c5c0692315478e1cb83dca197170c86551e1808a07ba8e6c5f92399477e2ce81bca3bb17b482051db846a07c28ecc6c5058d467e2fc804d233d475e036832721cd475602485f705ea07c28e9c5191fb5) (q (ReplayFast.packedGroup 6 0x227ca5793d305b24ebaa57c0f7295d4f4e030806717b22cec7b393d326714ebe1cd837b06b203dc13993af295f528ca15cfa116754ebe03393c8a0e306ec03381bc9173023c9da803d0339227e1cd80f7113e22e40db88dd275e09fa45cc89f29520d641a988b920e15066417883d242141c671d8d071c62087459d48b9873603dc04793b5002209fc0b5859d282d227e45c94a906b20d4c44f839b03ca0bac1bd906120e2046c2ac81baa0e322e41cd837b04e641c49e4428f9c76364c1478e50a0e306d407b88b90736506245cd4a906a60e6c07b8379057a0b6413f88b911bb41c40db48b981ee05ac2ce9420913f22e446e8f67113d4ed601d808ea52307d41089291041e4a2c30a806d1b5e2c5457d8d8528560c246d94dafa76a36baa56c6e505f136be670942b045a36baa55c06102c952a6a42839b07ba31e2a53c03b01214e1e2bd938698a7314c5d04e2f8986157a0aac591077648440aa90aa98a7314c5548c57076e5222681cd03044e08847174d039a0a086c68154a5a94a088c1108d10a94b39041168d048fb71f6c95652078722481c7b642df85be0deaa51c1b7224f017c89354a187ae4d3aa4fd48518f15276030816aa9371e8418b5499807609faa43c257054e3ecc066868b290e4cbaa4bc3c107b95256031917ea9270ab4153861b2923018c873548fa6fa1a6434d93eea91b083c945806d036d522e01e82fca9131a3c9b094879e8e4a1a92cc15d24b152161e58732a907163c9315481a16a465aa3fc3c71edd4df633c937c9ef314bc7bc547d831605240dd547b8192516a29bcc970a6e32c29ccc57b273151e60a4833aa8ef165c8135475801a083aa39d2911fae083c0368524a8e30ea41a383d0a8df053c6fd53e5823a4f92a36c1530df20c5aa35c15f037151a61a883471629519e1ea83d307060d1c512546586f20bfaa31c3850e1d51861a88b3a93e71bbc9b6466787060e044f9466594ba32c42b581948c53108431445af8cce16bc33253518cfa4d42a28d45119611c2630b8708a8bf1bbc3458724a8bb0294a2d428787360a1c17b545b83ba0a0aa2cc67f05050a461b382909d4f4c847535457814e35baa2ac1e305ed514e72f8e3304ce35c2657cb8926c632ba9dbd28b276d51462b58196a447164c9114afb95f6033c539544f875a4e8aa26cff10a49512e8848524a71f2a0c2ca938ea3eb4db48fa81aca8934ad4154825d01d9511e0e893f08f6b0ebc3da4ff5a50e3fd4997544583ba510e33f8280a8833e9c9a7543f9eae1d842b6934f0e22029432c91aca4bb154c92e53bd84b60dea9b0c59727790c3618682928f6b20bc41d93610f6950f6064819ca877502c7b654398d9a48e2386c6590e1950de0788d92a86b029480754338ada1c42a18c3b7035d50be7ab8710a85b0af47b754278ada0e44a138194a7f703a49fd5385826e4af233bc677270950ae6d5928b1d5150a61238063049d509e7d38f64a84b07dc59d542387f24b6aa10c1bd01324eb2a0fc335283b01b410952938756402412992930f55506e65f852f196150661bd9417837a027c9d654158dca0beaa09c131026e00a2a07caa90b2a503aa08c6e505f9503e55493d9035d50361a38c5483533d3c0d4540b9f120f4a9d3c577274d50267a783d2a80f0fe42405073873a41ca9c7d38f1505501697181baa80711bc9d6511180864442a00c0a5269d4ffe1fd913aa7fb0de41b99178a7f7039c01453f983763dfc0b553f784be4f72625cc4b02a22aa29fac2bf0d954fce17c82fb009207ba3adc75b0f654fc615e8028a7df0e6c7b78f95057e17429f6c50f08c14fae2bb83f92712138a3cad025076e1e529aec06326b94fa61c7856d25723e9c38853e7a6620bfa9f2c6cd05fd4f8e10080e90555485e2bf839d242e1fa40d087b7211e4f860988028a7bf44ec00680411fb611a29eec2a9279a0ab26cec46d08de09826c8cd911b1e087c6ce53db808e11aa8bccf9522f20dea9ecc0d115514f5e1d683a9155146a602291a8a7ab011484453d381a62e829e2c3ab27894f467b38bd8a71f0eb49c753cf80d6119a117c1f5045d4f3603490e6a7973e241ea524fa49e0c5a9e4cd6f278f03e46c953c587522e829e1c0fd1add4f0615f837aa77f0f9c1f48460a77b033c0d753bb850e0bfa9dcc37b1f2a096c2e8539f87364e7a9dbcd93276b034c0688a88a767079c14153b1a646409a9d7c25901dd4eb60dd81bd00ce03ba9d5c01f02d544ee235913b08c14ea6031820e9eef095c1cd8f7704fd4e9e1fc847ca74b027c13053a381a216540d753a183ca0a0a9cfc281273b0b641bd539b8daa20743e95399827606929b8c57b26e14e5e12d91c0a72b0ea47c35393874203241425391819a06f29c7c0d1035d4e361e2837aa7170e7490b53898aba11f29c3c39b027603240d252b98ada4ae29c2c3fb0bf54e0e7b9856d1f4e4ae29c0c35107a90a1e1bc82868ffb1b3c3fe51878576461a9bfc39d03414df61cd81e726f7095c14053798d321a6c2e852c38afe4b0a169c5e305a54bce1c292f2a4bf15cc92f51b7846a46da315c4390c551f0e21687c2a11f003c84752638772498a9a0c07126814c1e11b9306a55f038c95752d38b264b4a97dc59125f548a62cb9228a43f0e2490f5239873648e28d1c05b2345145e11585168e730f9439c479787ca) (ReplayFast.packedGroup 6 0x1b842bc871aa65f0eec997550f880a04f47ef53d98e66543ca5a93d901ee0e4c1ac9521285654761e3951caa43543c1ac802701ee2cec03c8d072996533aa8fc577090a15742754c95894a325279fc3c71e7d547645c80e900c206daa76d4ed007e0bdaa8dc42123854f6639991fd27b1546603d8d0ea7b34f6439955179f124d92a64cf8929314f66a8783590726009c07b8b8b2a2e532468395191172017c9ec8d92aa33532468380f7144a532ca2b551786b22b7c59d80f7029e01e46fd94811a0d5456722940da81a31e2a89c5c30c85543ea878732aa230f447a79476a76f4edc722550fa96a54361c9905caa17103c234550989261c8aa83c25d016640d259cc079167154162f685e905f9540e15482ab04ba3d5256ac153029e2b52a80c68b019a0aaaa7fc7590edd53f629e84b729f70fe47ef4c95893e3252a7cc5ef0d1153de03682aaa9eb3d8439154f3839e0734154544983fe5122a78c20924ea019c1554f49a50e0eec2cb8f48a5db03b497654ef8bea1212a76c2f7296607baa75c5f30d1153a610182aa8e4b1be439254e7896e14f4a72c57729c70fe427154e18bce190ca6fc5c10d110c3e41e830f0d164a1a187c3b31e9a20f4997830f019a1e9412882aca9bb05740ab8028a9b3536403682a6a9b70ecc9d1430f876a165c9b6830f0359536615682a729af186c87354cfa99e35ba98ec02b0afa1c6c729847b0bc6391c21d931d03b140062bb9000a9ab003407754d385de528aa68c00f011d195604f8654a99f2e2c0538a5ca99b01e458f54cba76a00ec00b80caa99301e458a4ea79d4e53029c2c57f073a4e12a63c4b7298b11ec27554c3897e157aa2ac39d026e51520c2c309030953061c083d2a97f1dbca5ec759030d4f869c5839d0afe1fa484793e126fd52ee366811d255952e62c786f9242214bc259815309f952de4178710a96b009c5ec8b8b25a6334a8fac59707763d3441e91f4a9670bdc2fb82faa9631bbc29454af878a0cca92cc3c524b14e3615d938c9b47094c6d153f385f217cc9f954a99b3a0deaa52c03d0281528e2be867b0e3552862be871a861b0ee43c7830ca93f0584a375499875e0f4aa4bc06702c9523e1298268a91b017c0475485808e4222a34c59d037d51467b583d2a8533dac7b252978772034c94b53c587721a3c14a53af878206f29a8c57708f9491e2ce8161037d3ac61e08f3e9b471a443ca4d2b87ae211a694c2291d612bee3b48afa99c333846d582271b452e3652f80a7171934666948d19045234aa888ca83014e2732819c2530f1a09a244fd4a51a1238f41128e5c8b5f05240c340ff816250a401440279e6a009c7c680fe804f03fc343839b0b5e07749bd9033004e0d549e2833d01fe1b84a2d80a50ce329741c183d10f5a1d84a28402781fe16bc07b86710e6a1b7c36c86e103ba0e6c9a8945b05ee0a040639111039e096c013801925aa227c31a9055231d40762c8901c9d133a2451951ffa3fe06327bbc56b275d16be07f86870b5d1dee2c0929905de1c6a2d7c0ff1f1a19c47bb8e4f01fe1c2c13182c905de0bb46e48e31006a177c0ed877b102216bc35487348b5f393c13185ae9d13049c6334d1b9a363a5c9238d369a37346c112822b1d11519631986baa76f51a49db8b1ea8c315ac1c193af824e065291dc05f00c60a9a819c67118f10b861bc82e105013dde3388a739c8a1a0ea308c788ce30e6c07f867106b21a0c1ee489f848e091431b80908d070d641cd837506ee48ea338cb3b01fe227c53983bf04ae4e7c33886830e520d4c7b78a89057e3ddc820903320713dde44f8a73077e095c7bb80f7055241bc03493b51f4129ce59d889f06a652149d7889f290a03fc1cd8fa1291a29cc38a8a89007a5194a22548da90a3e8453981e500760a0a539c89f06a603dc8cb808f294629ca544c39b05b22a2268dcd1b043e349aa42c3d9113f451444f544587360794a4c53d19962049c52e53b7869231526d7c0791a75227e1cd9497113d314e00b820e913f227c6d791fd18a54d362cb83bb05760ccca3790ad8dde05248564daf8e5203fa44fcb3b06064f440fa821125164ea430a8dae81ff521444f80ff077e31e2948d3d30edd1d461c88f6c81ff521463c889f077a0f043a88359276e1d441ac80fe8ea31cbc44f83770736511444f83bd0ea20f049d492908ea3227c1bb839b0e5e03fc0ee82810d72091a07fc72f113e0f041de83a727a22e845548c57019e4d843b88751162a0ddc1cd807901fe02949a653d1a7a22cea855c3bb0b2e42ac943489fa93e52341ac94a1113e095c07b948f041a52a4a15548f913e52341a983592942095c87393dd003a523c39754a987364ed4a545279876a49e2a43c3bb290d50fe1c8943ea9534c2c04754a1a91a227c7d9872f04ae1ad49cf548da28a227aa37c2bb0661227ea4294a9113e31e41ac8353275f4ea4945948d275d4f4e3ac818a913f521444f8c78a05b0294a504f679e9a51da57dc83b0e252a2613a837a913f52a41a98359113e40b4539d3d314e62e84a378a8894e729cc02f8d9315f6033c7b38aa8a7a7018403393aea05b0e6c1ac80f727a652bc13f902d279152be07b8707276a4eba9e9c35906a64f4c07b81e5011e29ce7d08b1528de29ca9e9c0f7216a0594047801f01d64ebe7d08afb1b25227ea54835306b2)))) (q (q (ReplayFast.packedGroup 6 0x51baad7c39d27e33e549f8837aab5b019408555ab8b8616dc37254ad83960744a565451870a5144a3155a98a6a2b3aad3c0bf269152b62e785bf2959569629a8c68ab474c8c0d754b3876e4c127f3c58b075a3f9aa0ad4b32829568629885351951567e2988c72a757005c9d5559d875e0eb4570559b8f1609aa149c2530525375e0ea8dd68d631a3c1c686b0aa9f4664940909b090150ce1c887611eae4d3ca1980a52a9d56667cf8710911f15b44478f72aad31b34ab45597856a55b2acad09b23f20672ac9c37b06360a9a625c15125212b5656a8c4aab23179c7dc558f8bee1b9aac6c57b0345562e1ab8359058d416eaab905b0ba156260338166a92f17cc0f94b1f906207cc2f9847c962b38f41888dfc96175604a4b434186822c54585833f163d534602f94d101d9535600794d4ab0f003c00680ecab0b19c4a4e5583807e023aac0c01f003203aa82dd05b004603aaa02c59d280950f61d0943ca2230e541df91108e4b0ed4392536187724d82523c125148d55fe2ce90bea2bf0f0c8af557da4064a0484d88312a3f47e4a8f557b9e9a4d4aabcc1d51c6120161bf82d48e3f0dfc1c08b5c8c0f181c305871e838b071440281f8aaef0e143885575a8921b045f355739a6a55c669b84311a65500e2ad9402aadf0ecc1dd8c56aadb094c1c3836caad719fc9c9471387161c4a864c5c3219155a608e82d4aacf0d0c16a5565801e007c0a25563a5324b9c0a254b5819a52d2856c3c303fe0eec2cb9369215a0ccaab0c34d2796487aa67d4cf1835557e118827eaa9704941a68dca83bf077caa552ed8042006c976555d8d16551aaadc3a306f555662fa86eaaaaf008400d80eaaaab007c00c80eeaaa715dc2af955188e613aaaa7c6590505553636286e69f833f0490f554b818e09fa364c6c9097e0b1a137c3a30d0e09bc7c6551187765442aa4c1ff0786521aaa3c1ff2a8b0f0c7d95543875e53d2aa0c4c10d954bbe15a92eeaa7f0f1c2e385cd0d3a53ca0e1c1c318a94bbe19f92eeaa7b0b141bd553b8b8e173434e4c959e9a20f464a4fb78da615a40948fb6aa7304940c8526d877a49b2392c58f0e4954de32c86cd0e25291e0948a46aa6b3a247d3926eaa670d3488f921eaa53072c0e68246a48f54a49238bdaaa5b077c0638282aa531a5c3468bd6aa2b050c0938dca862b054c18a54f185820cd2903d2070f55534e1d483af18ad50ae7a6942aa99f0d3463c54cd81a24beaa5ac1490dde1a2c7cc5467877e49b2a24c6c10e05491e3488cce85970f149234269859609a2a15c7ab26c9503e1e181ff06ae503c3b9884726da4a1c377868b2539503e1ab83bb0b2e4cbc0d680cd02924f668f9837926d14f5ea5e8762a273010c89c42d187220b4232ac29d0ca93d0e0ff83c11e850c561da86f9062a48427f1c5ef1fc5470e2f991c2a7a30cb415353b784ae3e4c140938f808a4c762f681f0a40f3d3499751c3807e07c28afcf4d107a47d41bc8c94a223095c5c688410eda32527fac0791f4b04949034f6d8cb21202168c7611eae3db41688f649ecf18549e64e89871215ac0968194995f0ea41e84b8d872215b43b08f57171932561dd8ff498ef00f409f4be78b6e1b9a5c6d34f1f4a1c4259cc3b524852bee41e86ef24e129ce3b0819494b701348ce4345807a006409f434186822f9c1a58c3086830d041a28bf4911f20e41eb921e8ce3004400c808e85a715b41c88afb269d09be1428281004f01148d84005a7b20e7c0028027253209bc1a982ef0cc909be9ec839f004e1604a5a800507860aec1bd825d253204c48268f9525ce09bc8fe82d30ccb528c39a42d387860aec0ff83330e2a4b5ca94426f800a47f45394027804e00140a6d1fd0e69009e01394cf27b20e7c07b802729461b843948005029a0d54a6582ef04de199c19e83d50f5a1d84332426f9d125334674414da7b252d400283c305760e7c07b94a30cf61b6436f814d03fe0ccc7ca826f25a2453c8af86ba84df07fc1e182bb111e4de4a789448829b4f643948a72800b053439a814d27b20b4ca5a8005073e03dc13783592a3a2ce20a6c2d327b21ca4a06814c85a70b4c01394ce85a70b4c39a82d301ee009c00a94b5000a0f1c9ec839f1f2a528c33d86d90dbe4de4338836105ba54b48bc4671aa2a0b4e07b802704de0d64a65942a84df52d49ec839f000a0f1c1ee426d98aa095666981c38df232fa002d5350e6a4f640028fbd004e19c4a9b9111171a4f5c5c59467014e1eac7b38a24800b54d439a9535281a4f64002814da5320e7ca698e44801703ec6834005aa6a0294013867127b215f41cf8a5b0e3611ec32c940d276e08641648e531c8e0f7c63b866727ae519c3d587ad0f5e3d343c58759281e4e3c64a826d04de10840e1931d0072470c169800504aa060c3dc814d001531dea9a95328ccb4f443324a5b804e54d4a0680a50ce24f6437084a518ee296c657866727ae447a338d535281a4f641cf94a30dc254dc9eb8670aa6f54d463c53b7aa6a0d849db5535a7b21ca42528ccc9673341c2528b38aa67129463b5531875e490aa97c63f049d54b631a86baaa57193430d869ca69b4194035805f08c9249e0068140911f223c9a68926aa530aec01492d50c2e53c2a93c2fb00920be2a92c2ad055201a483240158046005406555238b2e0eec0d65521873e) (q (ReplayFast.packedGroup 6 0xf9c9534907920e1c9c00ec01d1271241e8ef89070b8a16f41f483e71226190290dc0d11b3d477e49684a510c10fb61f689389227244c23150498b32147a483d3bf120d385e70b8ed69e2716642904907920e240a749c3c123bd35ee76d8e9304ce35ea788c395243535561df9048920f241c21583e72cf60fa4731490787ce241c1f48e6e920f108c76648fba242133a444cf110866112421f8f12886310942188d4c887b10f46aa48819cca39bc2148d0e90e3118c489846087db0b4c4404023878e06f200ec5711ef6571c16983ed0b9617142d590690d3a166400e83e91c910076248848f1b3e0074011966d01d90fb6b3e88710aea0fb448388fb0b9617141f4869d0d1a39d21f6d67d07d60fb42af859b120e2224248848f1e91571eb3e890305a63dec1f483e708c21ae444083eb07ce571ab3fc57120d159f6b3e83eb07da59ec2d385a90abd59ee1f4967aacfb0fa41f38e6308563dec732567b886e108c7375679acf2398c2168e66acf3108c21c8e70acd759ac3a8526785760e6c9335677838e07241b6567581a24cbab39c3c7037559b62e285bd003a0f9c89d891325993dee2d485a71ef54b5e3b187d9099d0b4eb3687f125ae0b4c295856d124a59c62c385a485a74b5c169566f875e0f42169c2d312494b5e2b892d6acdb0f9cb3642d387ce161c16987f12cdb1d847ab934f1eda4c9a489c08d0c850b4e2b685a505a614d4489566b9f4e4c9ab34c6cd023a509a96bc3eb07ce4b5c23f8659288302949edd441264d0b4e1f583e707da15dc271935108fe1b3432c80a505a544be01d93da9c2f3b9427c8e1686430c8489756678c9a19441564b07825204944ee49db960e049c4ed566580c6444a73cc38f0cba15943884e09acca39ec2168e6e899313246ff84f51cf1132627984f11c11131e2648dcd098e3752264c4cb099239b2b32c443085639c2b31c56f0b5559861ee83990e5d597e72682291c893e1e1c88f87264d597622890a0acb711ec35d56598df22d1ab2bcd2b24453efe3008fbea39301248e456558eb2062264fc6910d2e327a407c03f00ca024a3fec80f0ffa1982b29c61f0e014d0e9a1810caca330f41a38c608363165c0d8564f977e1a345dc564d98b20d1c63f564b8a1a47aab24c5b70e01591e30b86a6a657177499584ae842f0c9c10b5645872e0672b21c60f0c3609223dec5770f7a13aa999c03d26654f461bc93d0ac83049c9eb8f769b47036c6d1563f8b360f040dd563d829e409c1a194be804f0bb40134813817e12021fbc3f7102558ee2368482ac73017c0484e3d9c6638f410e8d0883b700e40ed540ba8163cbaac6c3972b1958de2ae855709c558d61138e9887ef1efc1fb56338aee138ab18c0630425249e00c8926ac5f030414151c5807247147e383f6a80b0f04a02562d829e0ecc1384f5b8ade14ec7ad53bb873607749dd4f6d814a3db2b15c75121b606b2b14d21f21b64d4a18ac2b50629481e90383d4ac4f0e1432e9255298158962b3894cac47184c20b51c18cde470236ec6810dba1c6a93bd26f0da649dab10c0692605208641086fa9e870d5c7a155f5870657d2911c3b924454ba61c492e8aa830b14aa051d380de474a8fbc59723ed46260339188ac3f0e74a09944705fd2e761da8b9cac1b0e0cb06561da04e2c62925c589249616926abc3af07560ea45d34d4b9a9610e46ab561b85f21e0417b5619871e1c3ab0bc01f028158561c68196ac2734ac79756118b12162c53d560f86de0cd2afac38d2be950be1c2942ea68b4d1461e560da23e065aaf5c5eb2bd552ce06794b2ac1716242c5895cac130eb49a9560780da41ea7a2d235269e0de47a25431819e50c2b02c017001a032ab01c53919453fbe7f7851eabcb3c446a595e51aad58062ae855709cd57fe1c68194abfb0e7c38d524ba4961fbaafdc1150281579e0e595e6abf3160438d409f813e0deaafbc37905764f72afac39116e94e661ce9398abe714e44cf516189764582af8cd071c9a089471d5067857e419aaf7c67d2a4157b6a0981a0abd7011c20355e98e0614a278ec383032d3c467888f1708523c72af3c1cf050157962138d529e2310d42208f10a9330e14a4c55e3a39a1202752c1490a49121e2438ea4abc317a42f682f8abbf17ac20355dd873e1deaaedc3590e6557662b2856318d5575e37c8c72abab0e0c1c089f4aba70ebca2842e187360b82ae8c39f25aa1c6a80cc5892031573e3f084faab9b3a54757821d1a69572e2be847cab930e74a2382fb05f2072ca0955c78afe11f275dc1cb1d75571605d8028a2c30af48b055c38be647a2ae0c3ad07a5419e36d9066ab7f14c429c8c90ab7b04f404755bba332139417a84e281d7003c00680eaab730bf417d839b03dd4ee61cd93b8949b15942b3856314994e76046810a9ea30e0c1c28a669d7707341224ea186aa093a746c37506de0bfa745c03d05fd35961c18381070a27da66fc36f05ed03e666f80f901f6336a66fcd6501fa337a005c00b1b2509c62c582710359348e1d68f5085cb0b949ce4d199a463a34745821f04563462746cd23045a088c68c4e8b9a3a08947454d239a463a3410d82271a313a3675d821d1a8d348e7508e8d0442348aadbc539164d17d62fa86e4ab6b0de41b982fe8a3b14740dd53c3a786341aad9c5350a72322aad8c06700d2) (ReplayFast.packedGroup 6 0x5cc41fc8e3b1c923934723860d0c555ce60a88d82ae6f348c1ea57359c9e5cce1338e30ae63004c012857f1ed15cbe31f9528ae530294b94572d9a2a5cae2478d0cae53086407b80130036023c9e15727839a38ec0e58e310432004c00d821d011e341ab92c87d014e22c2b91c6131019267624d84a113395c860ff900cae3f0ab498682a6ae3b1a1c397571b800a266a6a4c4311a9153ce15694f327f55c669eb8750a6474c8c0d65717857649d2b8ac56f07f23f442a0855d09c908ce1199490a7271a1c9c957138ad21e9ab88c3ad281250c2b87c3c721015c361d683831e71470612f91c0ae1705442988270ae130f1c07281b6ae0f0f1cb7957059e9e4092b81c5310b495c061cb857523da4af40d056ff837a41c49b856fd8b0a5b5ab7dc4bf02b2148ab7cc53126a95bde80f85a4addb152c0d752bdac7e5b949ba5255870a49541e952ad874a160409c92bc8e8316242b1874124dd448695696ed26a5134689084d0a3bf095c1538f9323be09fa57dcafb0f555bd61c1967b10b54c3e273930f09c51d6e0c6875b07a11ede2cd87b6900f3d3479641fb875e075e1bf856d2a65000640488070ef21a940eb800103f55bce2cd9081002a06eab78c3ad297f52fc0d64f758ec23d5c3a88f750e1d5bbe1d79018addb1f643b756eba02e3f3423056e9864e4ea2b73c27504f60dea182c309060a3ae23ddce1d060f0c1c7084053805a10ec02987baadcb02640218014adc706f4b70c36f0345531e37094c72a415b7e8cc95c309015b762b9859b074a06848f692e7210206ec04c8014adb70d8c72256d980d61062ae0c3852b815b5e2b185a49ebb0ff4062847e802b00547ae5405802a5012af6c0152bd9572600a95c8ac3f0054b0f53b9802a4ee2ae8c0152ba1511e00a9446a7e300549f855af802a56baa09c0152825537600a94dca7c300549f040ff802a03fa90bc015242d4fee00a93faa7df00549f75179802a45e29fec01527f94dc600a9370a6b700549ad530d802a4c32939c01524e54de600a9378a5c7005497152e1802a4b8297ac01525e94b5600a92d49fcb00547f240ad802a02b28c4c015231144ce00a9132a0c300548305055802a4152811c0152045174600a85d080530054014513d8a32144c18c4dbfa27a36fc2488f1ea27b123c2498db88bff019489e45d58bfe175221fc43f1a1a1094685443f887e10cc73156d589ba402ab5bc5650b125adab69d2d10a8949de2b49276a2ff45fc19a820eada30cfc6575511868e5442b67c03d00c204440b590a902895b262f396c8ad9b018c11d9112ad97185411d9490ad931ae434456c7a50e1aac993474f846e1d3ab62c56d2c195b0e0208092ac9f593c5e7868d17a9593e34b86911989327e64f964ead83184438056bf8622313ab5ec03d206d43162ba9147218a06eab5dc34d2d395ab625b853b09c5064e0938192ad3f0e942c0878108e21c6ab45d0091e9e4d827fbc015050a0a0404c8ff6acdf0de41b982f6a33b01348cc91ad2339571600a80af2b8920ce00a80b7106558d66fe8d0902de372a583cb0f069a2c8a4edcb0713b5482e23d95590e35477e00a85f3261942ce00890b29e8f488c7a39024a2d30cf48af5099867a0f52810c2bb23e93f161d7858920413dee1d785891c7b1594b4f4d298d0e548249cc56726be407c42d492da2d21fc2492c0e5078e3f82483c37f120d244e7a6883d1e5a477c9384907869a0f42481c493249522d61e3920a90e30e1484c48618b3a5a9a42dc3832cdd0056430801510b61cd2430cf7b120d216e00a89130e650fa62d0873487cf0e440cc42d3819a0a3a00ec4f91c9100561f383e9002a0074492927b1f8a128416945bd877a16f2401c3532019172e2c492628b8b0efc7d943e9802a24e41f445bd86a646fa1f6cec52c6a34e21f5c3bb26a5086e40196ad043634a21f4c72907d9005645a801507cf00744308924802b0054496872924f60fb200ac6a9003a249400a968b10b5005635483eb1206005405286a90b8a16f41f483e710e214ac00e89250d5238f42b3838d032e1d843f8967087d70fac1f3847f0b961202b5cc38d1eed240e481801d09362492b5bc7410e210076395801cad6b124c73a56b3818211fab58c569096604a493b56af878a06eab56cea9043e3b0a7dfc4231f7d08561ca8214ad57039416556a98e463cdca4c56a781ca008aaccd599250d5a8e0528108926319ecae5487b875a53022e5c5cb0b7a5a8a169c87b05a624c2b52c3ab07a508566aa8215228900562e585bd07d60f9c00a847f09025a8e2be8688ad430eb41c183d29b8f05ec6e3569f870a4082b4ed6091e9e4bfab4dc3832c81216e250885aad330d1c6fe56979eee049c8ff5695a03e0f42b49cfcb1eed58f6094963cad2315dc275486189462182b47c125030d3a460ea8e90922715f4489568d80fa063249cc3eb07ce19fc49c479584a6036c3ca568b87d60f9c2bf80bf08fd5a2605f9398ad0f131c6e856858cfa4deab41c57f017e0692b40c3a5034959b61c9966ca52b15fc94a42fb873e0beab3ece591a1210d472e4429885234427e2c3eb07ce1a1c0608fc4acf73e240ca566d85760d4c17d55c7870a51c29dfc3b924954a9e7408e5b059e38d28efc1490dde149271ec4a110f5340e6818e3c90b7128c42d49398afe0324242491387d6))) (q (ReplayFast.packedGroup 6 0x545e1aa9720a7cb0be4b3482f6923b0ebc48e539b8752545c95c491d870607440e5856d28524f94b7a484b8b3606ea0e0c87d0706171c0e085cf0e025bdc49d83af109624d448e858f2e5254040fd885b1f0e50a43d585db107a1c8c938864b0dea1bc49cd5729839a0cf46c78336adef21f449d972710b61eac41e96f6ae4f0d1c47156f7923a484447156f18ade14ec83451c58f563d3441e94ae91ff23fc19e81d10396047417f839f1c620f543d687611eae21f449a934f264e099c45848ff83a2072c17c839f2de2171ca948ebb011a072c17e91c521aa17fc7258e49085623fa8e2d5290b8e16fc32086b903960bf401280210026006cae48141098a08647188e451ca6393c72385df2389483eb31856f241d5bc675d952905a6004c00d80910c7e1cc2b56c6b909015a063b092e89af35cd46bc9619ae6635ba7dbc94506d23edaae5c2b51f6d555e2c59026aa671594a315429a8520f42a80c383223e518248cd461123152be9979501250d50ae0a79640a78f1ae4124505f823a3d6a754d2ff0f561eb47a6876128c2236c2ca90269be707340e783c720bd23262c48722918b029c0c848738a6a5b5a436c463048611823ddc86d10e623223bec5812d010c163be88c5069a2362169cdf3077a4f1c16983bf0782006c012830506b205940e688a3112a22f40fb814f1c210c162e78df3077a171c38193c707820734a1594af060a1eec709430586220c1475454af9d960c1470e542b803600940b253c79be60ef447152ed8aca5862169cdf305a60f0444a42d385a637cc1de88e7029e009400d83c102ca37ea96dcda91b660c446c242d39be60b4c1df88bc85a70b4c6f983bd11c637cc1d392db11a10b4e6f983a70b2e1db40d783bf0b9a171c0e686a705a54b6e15a956d11614a9e26990eca467002c42e44c98992385a90ec6ab0e45445e2e385bf0c8535f66be82671d39435e49a8de99bd2234269ece9d1d6e087469e505f81ca0a9a6f9cdf31f2918b621c862c9be70e4c82f88d1039655e44584de98da6243a6edcde91be60b3c6ed505f872e0e4c00980251146417c43e88d121a304946e44f6b839e074472fc39506f538e634383a32bcd21ce09288729b1f073400d802503a2059ca57816a9103488c79b903c887f10fc440489b8b36006c01090bd03760f1c0774885910a226a6bac5712465233616688cc9ae70eb41d7889a9ad30ebc4a2d26f1ed6241a466c2cf284d21b6093812910d9231e2c881512de1229ea1593a2910b4e8c43247bf871254ca3bec343068e231a28ac56711990fd607b80130036008497688a707ea1b3428a95c9019635ba28ac8d107ea1b3445392ed01ee004c01281cb00420b243df8d69019615fc3be8885254e14541b78945028a0fe490e4515839a074419983311f2a145428d857f0d9a066c87692db098e243a442c1cd002600940e8853d028a2514287c36f0666143c198477d81ee004c01081cb25da229c1fa8d690196009400d93c70f7e22140b383c51ada5cbc3be4d6d874a3e52442c0f7114e0fd40e581cd03a20cc483e83c5110935ae2e381cd0b9e1c0419b4d699ad60b3c6b847bf9ad203dc3df4885aaae35b4b9481cb114e0fd407b81cd03a241f4aab8d6d01a622126b6cd95059e363a6b4d3c7114e3aea3bec929116217342df81cb0d1224d432e8e5f059e38e21fac8a7278e0fd41e283c30ef9251600980212322032a3dfc013003602423bec0f70026006c3be80911d751df60e681cb048a03dcaab85cd0b8e54a431f84570d3e1dde6c98e51093239221face53114e4f1c10c92ed01ee16fc0e68013039e173c0e881cb00420c0c199833121a2032c6b58d6d1ae2447426295cb09be136c6b38d731ad217944a287770efa1a943df90d707ea35d42109116ab974bb407b80130042394c86880cb039e229c0e881cd06620dec6b88d772b9605fc6b355cb85e6424a868c1cd114e074419985bf0026073c00d81d1004256bc1bd83a5210d427616688d0914f4f1c2df85cf06aa427437388a71ca5427645380f70026008497693c706aa35bc06581cf003600941d295631f2a41fc1e283c30646555c84e80910015427607b9557002600840659299004a0fe484e90d12d5a4aec38a95caad5b03dc009802101964a6401290d12aae5ab4121800aad5b0fe42e3913aa13b0e942e685c7039a528c6d0869f05a622f2453c0f70026008497693c706aa0d5c6b780cb0afe171c00d80250d9a229c1d2871b2ac6528c7ca847b078a0f0c39a95572d5a002c04882430a8244ea453c6cd01ee004c01092ed278e0d541ab8d6f019615fc458893511a223c41c786d3121e229c84e88ff0a7214cc490891d096e166487696aca13b14ac1fc84e30ab212dc376891d0a622482453c33d213a229c725509d81ee004c00d81cb012223fc03d909d023a066c0c687591f2a1ebc1d383cc914f150429e8921123a16142b296f707a921a6453812510d15c961de91e2a78f228c07b9726a5db4bb407b9725034e555c9e35729819e22f2b92d2ed1162029c05280f700360084b9480ef2e764eb484085532e4a02947de80070e655cee44292d311355ca61b783c52692219a976c3c301ee4bb42e3801b25a23f6cb9457318d1a24a2b94c3c311625ca405280f7039a004c0e7801b03965cd4154953f0d661aa49e197250122) (q (ReplayFast.packedGroup 6 0xe0c1e887ad0ec254e238bc733038323c4009802503960704393828d1c623e5438b839f1ca604fc9848dc890cb2334432888707520ebc473488785a623641da88f690cb0b4c1fa884f909e0ebc6b98de91be62192427c84f11ee0eec1dc88871be622da466c8cd074e3daa466c8f1075e0e9c71c893f10fa171c2df85cf03a2072ca198e310f5a4ee41ea88cd11a13a3e0e781cb220a0b4a6afce8f2cca3af410e8d5eaccb08ac10f8d2cabf30e74ad355f7ae0a4022485c5670ad6242a9e2c2532789572600980250dda0512445c013004a54841aa8141111524562df80130036173c01086e52b922452af6c2b506d9226e00d802502d6226aac9c56524a9564625b853b0a4507860f0937aaad705e40ba8d0eaa9b466402484e8aa7f0e14a884fefa2123fbaa9dc3af1ec2490a853c53f214d53d60f29446a98f093401f8246a117186c151908aa93f0b74aa64b0b85824a3a04fc067013e2c2a8d0c0712341027e07781b3013d5226020806508a20242a3cc3a52bf150be0dc81b70aa65b82a08c2ed2361502e008800d02d54ff6193831b02354fe62c483af06a253d29e8d2e91f965be29cbc28326e7296c2404f2d87061eac3d68f4d0ec23cb40b981949bcf379c0b78d44a6cf19ec40946b187721ac27aec57f1eb94d6e2bc94c6a5df0dfcb5d41938ad6064a218c433086148b61ba93d0862b0d0c18a521b8d6656428cbc03d232d481e2ce96faa3ab35b4b6e4803877a200a8e2c45f2d991b7611b96648bcb15f436e41db8bca076a886c37727f940fe339939681ff030c07f4ebba0e24fe2753d37d26b52cbe2bb936696430f0cac94b1b87563a9a586c39d2bd92bbe1ba95f695db0dfc97748ffa07e278a442c4ad110a2c6c477856311fe2cb479a938b15da2c845988aef161a0e04b5d4aeda7164a641d294a306c62c1c26f8e5b0a622cca442cb1b11de22142b3856315da23fc477929927160e942d08363160e1cd497094a32b6e441c72d4aed93ba2bb42528b2a963723bc3948b3f0d9703cc5a342c385861b2a57bd1d505052bb61d2872929462c6c5978ebb15da50f48ea89291e8e2bda75dc3ad29821eac7a696749267457c3d548ff8ace2792477c5651689237e12b956a91775a542d2489187461a1c91648838182516243cd42f0f59219e8e292fe8d3f54ec728430b839e072c060827e851b502c1d3836f221a17342e388671be61a7c441889110f20e0c1e887ad1ca222ec72881cd1c760f141d3828d051e0db40d98dfb0616237c34788e6912317342e3910d1be61a7c9b988ef1ca1220e2e685c7221a37cc34f921b0f7639423bdc77b06b9219e1b7910d0b9a171c0e6869d240e0aac06688832b4e219a441c933221a502c90383c310f20f543d68761039a17342e3869d055603344488e511c8a38e41c1818f26e644342e385bf0d5a1aac7268e4f0c86090c38a810d06ba029447f819090f33aec451486790f2219c7a58882a40f17342e3869d039a006c01080f5051e17342e3869d11763942499d37311e122862f280529123224449988a1240e3aee19e8eba9187040413f48bb91761a34461540b8396073410c911720714dce1cc82d30d0e579a75dc5c70b7e54a475d808d0c813dae7b582d2a437569c886c85d110b128c442892092530e8cb4248db877e3daa44cc3832815222e0e881cb22192216393921b113235b444583c707865c9c1d383d50f563d3441e88db01ee2212445c929243622646b69373078a171cb9385cd0d3e0e9c1ea87ab107a222c92188c2a6e722646b683a71252225449d94891179486e39588f09edb0bbc1ae4ea9873e4e326f4c3af0756230a48ec4d320a524661e1833a91df23bc45b868f11ed226639388992a7624ec00d802101ee03b444a97312435236e9d195311121226644c80f7039e074444d88db06f606cc9e448db81ee166c010836f2a7e4eb244cc0f70026008471c80ca91170a2c07b801b004203bc435c1cd051d033e06797368f7721ac43c868f11050b9e09297188383004c01281c105ce14ec0a0888b0f7614ec86b85bf0b9e1b946ea488b90fa222c0e082e70a76245419e85bf002614fc20388990ada236c7c38f6d2c19236e1d683a9112a4b4446d489983820b9c29d8915067a21f4b9d950091170704173853b122a0cf4445887c85cf07041738899215224562df8013004a173c0e581412821243e1e2949e913324d40e0887d0b7e004c01285cf0dce04fc7ad90d72ded0b9e19e81c110fa16fc00980250b9e0b9c6f4488bae5e540448a42e7921e21f40e0833d070635cc1e887ad0ec20b9c49f89192852417c3a842e790fa0704b948383067a0f443d5890f0dde166444584b726e6226448e82e705d23d6a445c87d07060f443d58f4d2a0216fc0e68013004a173c0e881cb02821b9444582ff2a460dbca3c8ea8921f21f40e0833d2e664b4443096f11aae5404487573390fa070449d833d075e216ca8087ad0ec224d442e833d123a4ae41cd82e705d23d6c456572990fa0704b9497332e770ebc49d5733867a0e0c1e894290f5a1b343b08751023a3d6c1c183d10f5a1d843d5883d1232164c9385729838221f4b94972f875e24fa82fc6cd20bd5ca619e9501215224526f4c6e7027e3d6c6f487bb122a24fc2b596f4ae431664935479184a61a443c88f729bd337a4b7bc7bb284d) (ReplayFast.packedGroup 6 0x5fc0978df30ea6207c37d927112791c3643788eb1ed60fe4a7d80c909d2157445486cd274e0e3c3864e75823a235473a4f5f9d4e3d7a7cad715033e21d27b5d71511d53d6e1c292fe91ab3a9c1f283e30ada0e443e787a70ebe1eac417876d0ea23ddc90f870f204e047436688d511d205440b892ff11d63d6c47648e9aa4606b41d688f891ab04747af952311aa59b44744f5f87be0f840b9816f1da7399473784511a1d3af679a926b0ab64e2c1fc93a71fc6483a75bc3e507c62444479872d0b2a24ac49e9713108249a26bbc575214d03f61ef83e11cde39942288d0f01fa0fe442a40fd81fa03ec6bb91191b353a9e29f852b123e24f474ec5911d1f37cc3f2877507d539d6909887e9c73214494d886e9be70f941f0815109f537a62ce92369b1f0e4c82c4d7381a603445454d6d84e60b9258ac5e3037d026e9cc82bb073a0d54a2a938d01362c5434f91609ad7548437093e6962b0aec1aa945524b200a2586c2bb24c20bfc1aa91e0927f0f0c0ff82a910ce0de419e90ac927715ec1fa84ea8fdb1fb458342fb85760bea49ac3e307ca1e9a490c577284e3d9408e8839205a1f2a48ac66f0519242e29a926f24ee20e42a787a910e523de1c2939528c523c61a1834717f11ffe03587fe8e3715cc38d48e78fea459c05148e3983632c43698cd091b7166c46cc69f037523461e18357253d233605f83a50b0219eca51936724ba120c961855d2576113429448c18cfe3f0a45ed40b217122c627a84f11c3d22b6b8d8c0085630dd415848a39cea13c473f489b8f5620f41d78589243a564a44ac0e50555222e70f8e2709e2388243ec55524a521ae08093b48c9f17bc327828c80030004b72486980025c1a432c0012de5217600092bc909f0004b7f483380025c0240dc0011fed1fd600088328f770004ae24015800200523cac00128091dee0008b0c8e330004b0f471780025742383c00128251a7e00094dc8c5b00049f040ff800203fa301c001242d178e00093fa8bab00049b845d180023a9a2e7c00124e5173600093788b8f000497145bf80024b8228ac00125e9143e00092d487eb00047f240ad800202b21e7c00123110c2e0009132860b00043fa42d38002408a146c0010ba100a6000802883a31b5440d85d483835b9c0f7405980b24362012c04d2821000601280010432171c2df8645222e1adc0e08e5108ae073e2478e48839b384410f8e1883974e9c2ae94fa838300040e681cb1c6238ec10e8d068337154c0dd41898d2e1e52012c0010396073481c400183820a3400082d300431684399401b87723d7a009c63f25f9000600088a303820734009801b039624842ba859b0616062401281a107ea00841248091214e57241aa889a8043228c000801b0042090c7ca83c701de48ca012c28d11460704000839d03120c2c2cd8013003600940e7819b2b9202449e1885c839f16fc2e7839d0dce15d440c8de503a2435c2ae9550804b0704000859b0b7e0a342e788a3073a1b9c1b7818906161aa40e68013039e00940e58021023a20640e8855d08ea11ccaa993ad21ae53cc74e8eb71dde3b4c35b80350bbe3bac301862c83a315d42cd914706de0734009801b004a173c0e5855f218a130c37684d301224f1c9a8418983820004146859b05a6451c295850f06de0df41ce908303760c140a480f7109e01d40808819023a5b3c0e8833d03121d643d783cf11e1143ead381c087eb073400d81cb048e091431f910a8617070414682d30e610a3600088a303820b4c0e680130036072c6b683a51f7a0a341e283c707ea1dec12382450c7e1adc048810106150fd60e0867b051907462ba81cd03a20fd485485990a2a143c2d54515802600940d094ad02890fd62e385cf0e02363c6b54305817e0432000c1c105a60004398828d851a35b2000c8a303820b4c00d80011ada3ef4182938b07ea1454a94835d0786173408087068b9b00040e088a3060a4e2c16983f50a2a54a41ae8d6d078617342e386a70615145645181c11f7a004c00d863f012204040e686b705560c2a1fac30527160b4c6b681cd0036072c010824504920d741e186b701ea0c2a182c1cd004a072cab18305048a092435c95dc860b0094ab19299074a0734009801b03a2072c182824705f218fc3c0936701210c2e43588bc860b19ecaee4001914607041698001271624d444a891506aa23c4471953f127500060e082d3126a000444a88f11ae624ec9b688490e92241c468400183820b4c18283030b7e173c3738e53112a23c46b9838507a6000445883f506162172000c1cd1c76182c0e58e310bc61aa40e0826307420004af385d50d723932185c1cb0f561eb47a68f57017e58640849577019a5bb2182c8e30b8e173c3818e55039a006c012830502ca0d7458a42d39e6a0b4a0e0c8a30b9a171c2df81cd0b9e072c0e082d31d1e0e5471c80a52bce19647b588db07820f6412386b9061641ac34f905b0f760a3c9ed88c0838321f447888a310ca070438b85150e320e7c44588cc8e33072c7188013004a04fc84e8dc88a2b38e40098025039622b409f8dc910d21c64b9a960d110e145238cc67b0e3223361468f94915b0e0c1e987ad0ec20e7c7ca828d0cf638e40098025039654840a0890b1b923c7409397351159222e0e681cb067a5c9c12386b9111522deb9a9614910f))))) (q (q (q (ReplayFast.packedGroup 6 0x58dc23f43df8e1a24dc04d884d0a7224041d2852b07be0f8494c8fbd20da216444b83f91cc610442ea87f51b2e034442f48778a6a2442386c93d01361c34426c531123d0cfe19f88f68e1b026c29a89110e16000c42688970b3a1c34399484d8b1215941f283e307761e9c420876d109921662ce84b7026604e442992eb0b8e00a42088de890a7167425b857b03725b8c86f85c6909b2424391475d84a6006a04dc93d0956026c2b283e507c616248c2409b8136247c49e887f0eba24dc42a889724f61ca449580f310bd1d7649b893d0956162443f83a5111a047447988772b4e1d74431884d0f5620f4a98849b094621642df8852909b128c42648af875e241a426c3af120e2132455c04b0f02496ca3c488da53221fa43bc3df07ca158c47d96d681fb137c07e4863896e15ec3709521027653149cc485788f651e242ac59d1d260f047de9299109f00040dd4835897e056409891528a0f141c28681ba903f50bc3f2c0e101ba00a23efc3c70bc606da2d9c1ab078a15ec0db81bd02ae156c3fa88e70fb106ae07092c8813721fc04d8151095616142d987df1222225c0a98149126e23940d591548fbf0f941f18565230906ae1d292990baa01ac0d547758d0e3e3427091aa8ebb128c42a41ab87be0f8473184dd1cdd03f62708e64813712ac43f83e107ca161427d87430fe616942b2809b035623d493d80fc835723cc39484a1125503f62518862813716cc48884ab0b0a0f841f284fb01fa1f943a4809b07a9051e2b285a481fb0f841f2858509f61f943ae8775028e1f7c2b0856510fe06b41d381ab01a203f48ac811d030e0cf48f147d987ea440a3eac1f525251d4e07088ea8e1b0e5c1e0884e8b6712ac49e85630b1e0f941f1918483370f040cd91588957000c49140fd9c7223d2001c93d01fa247c42b870d095616cc00189010a663a3c44b470d89561c3442b45b381fa163c2cb887710662232255c85701fa000c480891f11d2163c74e88972c7e1cac0a489370ada1f7a07ed7210a76244425597210a76215c395881f0a560f941f185b301fa25043ea85930f9d12ae43f8857095649ec42f44abae4214ec48897210a5612ac3a988570e5624da07ec56b2e4214ac07e44ab90fe215c00187d90e561cb448284ab125d1f6642b857122b2047479a97210a560f7c1f28569099e1f6441a856910ae000c39688ab071e1c4432e892a915722bc25588aa922f4a1c484c493265d23e6236828c90af215c47947df87ca0f843ef48eda52a02fc95848eb81ba0fd494a48d39eae1d843a8905f1ec922fe2cc959090af24f44758571000624041f288f90a56215c05f92952536569c08e893706de0e744699277122214ec09c84dd11da11fc44b846f10c9215e47c852b0006240447583e507c2215c29d891f11da21d42c7889711ca166c90683c5117e06ec91181492b9d23e62b89069112e000c48085ab0b3223b648f88e9028d23ae0018901093e217a474c533123d235630e830091970e8479980b10342030c4344875860621d2459c7051ca922a60328090828f16446f981472c110026094875a8007000c004889690af22a443f4009acfe0024295854110ae22a648883df07ca22962b5812725ae518242bc857127a14fc0018937112e247c43f91d5078a239443ac7050df2395242bc8570a8221d449e891100120ebc29f852b07be0f941f18569123e21fc2c789450aea234c9bf811d099e1f3c3ea48758a8214ac3a9891090df1d84a004857800659fc44b485187f2248436693eb2c6e1964a20902881370d441a3834d114a225c43f88d30136239240fc56d0ad6245a3efc9350fbe13ea3b7c6cd0e2219649f547538ada16ce1ef83e5024e4b5c9b540fd87be0f9409384ce801316cc47989370ea603f42cd876f24d614fc49e856d031e247c2c780088edf03f42cd86ed12211d4e00188970e1b20cc43f45b38e5623ca07ec897000724f4001872b01fa23ca097cf2b051903f6097885f000603f493488490e9221ec753925f116503f607e8002825f000c39384a5125503f6393892a80130f941f187cf0ebe4dac43f4003926e165400180091d4e1cb41e58ebd1d6d002646a887e80072354001887f11e60e1475383e507c60024b8980fd0b6604ec097815124d635dc1fc855b10ae02fc7e845b38aea2154ad390a7073a242497788ca81fb23cc00483e307ca5c4c1d680fd12364e8c7a687ab293103f60d38ea711e600241f183e52e2603dc07e83ad070a04ec09781791eb616c63d581cb9e9a4e8a097c3ad26460d344694009875a3a9c3b687ad035a3d6c0bc817507be0f84769400391aa3a9c1f283e3000621bc47c83bb00121e9c420876d26da06bc0d693530dde03340a488ed0a4a166420885232cea12fc42887f50211002643785751d4e15a4475870d284620bcabd88ec800723540018ea707be04bc2b4800910ea0fe46e6412f875a0f941f187cf0f4e1eac3b68f5b025e06b2004c569122215a42ba83ad11aa00243b993531f2a508c05f93a310ad04be1ef83e102f205d46f78ded08a233ba004c385108e1eccae38f5b06a224f4943893d1d4e1a2c47288a503965c54064893f0cb202944598b1b117d000e46a8ea70b66002400183e50b620f8c08e8f5f1cea23a43b6876f1e9a1dcc7ab97130e861eac423870d070a0eb4ae39323120e) (q (ReplayFast.packedGroup 6 0x4b7e0b1815b00514b5e1a68be8a5ab0d1c62d52c3868e2e9295fcbf919061b4c63452bd86fe1a341a69542a5633d1c4c0529f8a6a26aa485c9a713721b4c4c34741921626243a052778d16492a4c4c535134d242e4d589890252242a3a0c9b9130e1d044d3490b937a26ac48589888d0b0aec19d46738d0a19cc1465273860a119a90ed21d005126a62b285631351494e98e8a5b08cd2e761d783b917392c561e38b1497db0d1c1a68beca46f04a44855233880658ca90ed0612069485e2ab80a29f673fc48f28fb2a40700f43be51e185820cc28e8c37f2da1030e05880c2a36319f47c951898a6a32ea8b3c34d22a714d445d514b8b3a0f1c0de81bb02b2178a189c1f7062544de56786d3153944ce2088462a2330d0cae550d98dde3d0a137d14506ae09ba75ec1cb21b23af288bc5cd0555441600c800d0289440e00f811323a143c6ad08cbea1bf072c86cc7290f17072c48087270f15435e15d891984162462862c36323e91e2e660878b18e629541c18f3b199120461fc854108c51e2e63989ad102237cc79a878a902324040e587fb102142760689736a0d708247cc47fb878e4752054c0a9054d1e2e3fd878a8bef3e3449485f7074619ec7c9804504ae3a3c1e391b12ab64d6436285cd20bf40fc146501fa03e4d7a3c5d4c1170909a63c5837f0756094c134956c8187030c01445518976154282dc079069e062a816c2c12ac5408e41582a8a04333149108c4c9f3f5c349b642d1870a0b4497f4f45a936210a799c5bb22950c36186882e95032a0460a4945875e251274ec3fd09011f463e890f0970f1a3c00d4b098e1a3f22553cf9f24dd2a063698ca88ffb1d847a247898782478a11ac3fd009d072e66381cb1ed626b411a8df30f121feca604789970e52643d58f4d0f111fee3d58f4d15b20eb49d18ad8846b24040e587fd1ed626b45c282350ff652646644235878e166c1e58603037608d40a487af0eb249ac117852b030e04748a680c511d63e124f9c5692aed1fee3d68761257229523c4cf33150108d61ea9499161108be1a68c14839726b47b587fd046a08bc4d683851be60f4c0e587aa845f3cd4117868b14aa15b4ab087891d1e30641d785932d5108be1e18f3504ae0e141e59547045e1e24747918f055a27ccb9183630fcf3b1c3d8c48f1d811e262b695610f123dc46094789870a3dc479d8c18845f29644ef807906a23cec1ea8a530f62463c3c48fb30c4a08ba11ac9ad1ed61ff479a8385046a1a2c3fd87e71d3a571c5538c512e1a4a1a3fdc7fd046a1a2c7b590231e6a0e141e987ab107a4084747902d0ada1efc3fd8c18a05b1fec52c4fe58b26550a11acf6b0ffa408c4d68f35070a08d43f38e9d1fca0f4274ec56d20461efc3d587ad1e9a3a74a1f8a968fcf29643f389ca846b1ff41e38f6b20463cd412b838520420f4c3d6918f1f660ab430a93cd046a50cc52a5023875e0ea462850219ed60f2c398481d8bb61b5636a881d0fa53fde627814f15b13b4e0ee8f3c8fcf544451141cb83962b6237dc6fb0fce1f4a6f9c3ad15b1246e1d6891a919715d446547fd9ed61ff45e890090f5620f47698c9381aa3322408c6a32c9e39423fecf6b0ffa2402331c6630fa320443e847fd97a226b479a90090f561eb441e87610ffa51847fb8df32446127c6494ff7a44632b23fed22314b1000e00187fc838b000c0e2473d80061cf23e8c0030fa116d600185b48fa7000c3e9473b80061cea7f2c347189d3e561d088f29ed72404639872d1d793d7e89b81669e6759d45c34ed3a4462e1a75ec9ad094a330275bc3bf072a095c87791449d4f3d348128bd09d3b59d4a6d8c50981304940938c088e2715a436987129d1f0f1c33f839b04ae4df48d693c1018e1734a1694f29ceb0ecc0a78e39824e58aa6f9c54110a137be12180949bdb19fc064925c9b9b118430e913a9aef0e744794b838ada487a58dc2c10bc52c261a68c1893e70d441a68b08928b0eac5ea4941a85a3dc40b5466d87561efa2e8c39b0ba20774336937a927b0ebc3b349378dd23a0249ac0e90ba924be7e487e920da02cc34f87de92570fe42a3960092472144adf49218ace295a48fc3472761246e1d48aa68edf1dbc3874901920232fa488c83d26da1bbc7a6952302920cdc10491f505821c32484c4a117052416ad085431c95240625189ac91f74a2c107806d22ad23d641e89f291e715d48f681a1008623ae1e288db01324202474d29900023ef2472c3bd06ae478a455c39b03ba0aec9f2432d865a02a608b80a8914f0d8c19b40d5875e0e0479c9222815301b40b5405780ae03543b08003072215b43a88197021e00bc054489b83d6480caa6489785760d54856487784ae4e4a3e5d5951c61154609994fa8957226ca4c43e5877a0d4c81043e38aee1eec20287ca800724f42a884ab0b12000c2b383e507c64614295853910ee2404250892b10a21ca449b455191e612ac2c480030ace0f941f192df230a15443b487ad07060ebc1e8817f1e5d22361768f3c8aa3000c255856707ca0f8c2c4855090ff097434f48798fca06f204dc4bd27e9000e001809b1245213e1e0859d109e3a4a42fc58f2a8521661a683ad114d215e2ce85c7037d0f7e43c8906813721fc04d83df10ed21361d288ab257e215c3be470d8166031401445e98bd2179ca3c43e187f2) (ReplayFast.packedGroup 6 0xe0c45d5475869a0dfc45d4739868e1ce2a39c1252c5550ce1a6837f2a85504e58587f4a5170e6ca1987fd03ba0d8244cc1271131485e29a8a4aa4070e6c3fe507f868e2daa830cb93207b0eaca604739870632ba2dac7390b6926163f7883d10a7488c642481f824e2fc23a0c5c70375173e1c0903c837315ec2ce8853016e5b8a0cec59d106a067405b80ab0fca171c0dc419d8b3a20d40ce881f0b8e1f942e7419d873a04dc0ce45cf837a0ddc90b96e2858f1c1c3be428183e60124022877c84df00ec90142018dc213aa0f2c247049a00fc04841df83ca077c394820104ae0e542d088c10cfe031c140826f228a47f41ab941114b6173c83f426f83ca08040ef867f077e095c137939f2a1909be0f284a30402077c137839504ae19fc14088c1018e1ca41df89bb0e820b1ca9282a3290e256a163c4b70b3a178c1bd82c50efe563caa9426f872a095c33f88c1018e0efc8378d55130a45149cf835e83bf079410085a104de54341a981df058d09be0f2820104ae1684830826f0e5d49ce29e90bea0c3079410085a120c20b1c8a2506183ca08048a281df83ca08041df839503bd250e7a389428403128ca09820120c207923fecf570ff941861e094c50b3a0e54749907107ba5084a6a90612ba148f64ce895a8403080440dc4a3282508060f283952ace07941e082010cfe206a629d28b18a5440693995f0933b036c4c04201ad2a168491e872f0402564c01d803f0d0e0a0a100d695247a16840f2872f0d46128c8da8201133a14f4a3983bd2cc23e3481f8327220108062d0872f0946262472584a303ca3cd42be9625040252b474942018d46582c10085a50fde3d34b6793598d22394291ed695094625b4a3a9359247a14f42d0872f03ca0e54af88f350bca579ca7e86432a422bdc02190932b9151d6251969512da262491e947526b3449c9ac547583ca1684af88e4b08b2579c24080c7016a52649ac523d8c8e0254af847fda47a1ff2629c2cb18a651d2b67c97f204a25629acc4a326b15b3634793bead2b5b340f29695072a5b3ab4ac1e52d9a5b441ec80f103ca0d6479a859d03760564a6a881b2d2a1a1c37485ceadc30e5493656dd8782206ab68c4a313395b3e1ee83c101e15b360f284a31d26504a9acc6a3051e08022e7c4a329ce1d02100c4a112fd030e9ac8257046208047ff937b018654f42e756bb84ae0c82b54c57708061392b4ad4e729fa0bbc09f5687829e3162b42c08b2cd30ff4232566597ba1a5c66b56478a722eeaaa3d5470a49034e06980d11519590eae48642ac6f418413f56338c760a32b0fc53519713ebe1fc8462930b095c7d782010b9a54f44c2507fa19a41fa163d5e71f86095c1df9525018e0e54140872f1f524e7c0f882311aaa412c163955aac03355418d8e5eaabf082caa642c7877e095c1ca835f058e3eac2e295252abd57a62b2962c902f205c9214e5f877e095c72f41df84ae452c0ef80c72ba20d7aaf3c67f2e3941fe8a28257072a41fc75b8b2106424b748f285c4aba30b9413f5273ab0640e2880c5250c3e440493955cf8a6a3112ae5c5351659572620786110a4943362a990ccab8b35cc6c9559380c6023a57bc68715ee3e32ac8c46908c617ac820557b897a0c62ab3c3c125a20d7c1ee46498b761922142c2850d76096cb235475859651d442b55638b7616dcaf454f58a7a53d2aaac1dd0cfe3cf2aa8c0f10015553637f8336aa8f12f4381553f82861362a9cc61d289154a6020803d09c954262b2856714cd53d6169840f0c6e119aa79c6fd0519537625e94dc9617056c58554dd8dfa0b0a40dc3950b3a3a4c83881bb02b25354830881aa9b70924b218fec9d5f14d45244e959d2a3abc10f8ee0a98b007c008955510ad52b6a6a949b878216740dd87950142431a0b6c16d19d234240bf8d0ea9331e540785455ad0e3a042668e64a87f54f433946c98d920deaa17d38b2b494bf615a81252acd07960f291b189462652494c8731f964daa214c461008211a20f2d2fd094610a41cd8f350b420fa439995ef125246c40f280a52296582c4c496250b4a1fc43b08f1d12994e262aa9388a5fb3cd42519625085216841f487332bde262497e842909460fa42d087332bde262479a962525a2355c2c385a50fe21d844dd89a724961a5ca308942a84742d4815541392b64ac44dd54058c3a184423453fb826a53ea919c6e324654fae25b851f00de42fa558c3af07522ac29f3d4f504fd4f9629592bb09054f1e2be8716a7633cdc8044429894626549d884290b424f1c9f2842909464ec49dc89b8a7cb128c79a894c885310a479a84a30b0e4f844a6895b075a269c744875f1e9a20f40d79509137510a679a84a327c2253421484a1134e3a243af89b5107a17dc4c09223137510a64a68429134d4f862518986a78f16fc39a53b9a9ce59a4a7e53b189464e5e24d899ea72b126c4a35393ad021fc29bec563149544de89b8ae6a6f315942b38a36a6e3159c2b18a2ea6a310140638480a6130e141c18a6a8883031ca969396885354d44dc4427a61211042138428888339c42208d0ca613398c73384351a15487625e8672930b487405a80288baf175c4a4812513090a1e2e7828d03ce0a1a97ec99512b6260497ac0db1fcd4b8e8058480a5af473ca3c48f1a5ae23c461952e18a6a2f1a96bc8f125ad))) (q (ReplayFast.packedGroup 6 0x37c96c4895a9861eea129c9e10e52094a3c7c67b0529070e66981c31e0d094e129940d1f09094e4f087290f1e094c1b186831716306c52e97a116751e3e12983630d060a045c58c1b1d222cea129c25318f1199e24088311af1173e1dd85ce84a74a6c333825303fe533c669878f112a1a2c7f2478f99a6278412981ff2536533c60d867b075e199c4338a83139a221c334c0a51c865cd22e7cf4d107a4cbca9180cd02924ad4a2f871684a7533c334825319a50a563dd97a484d30f140d581b72d460422129cc790cce2e2c5ec83af0b9e094c60d8a5d0f561eb434b878f04d20a5405292b28cd327843348adf19a62f640c48b8a9c8720c424049e193c23332629d09b232a040a590c3530576578432193190c22200a157c2af04892786bd18b2113c20f047a0979f2f2e218462986a318aa5ebc721942517b15ebe346869117b55e7e59091fd2f454d667bb8d2b9a562ce2590c57d13c25e8c1cc935920ba218407297092f2e2c84936832704be49fc44a869d0c1e40e459d53598d464d643468e50a6b34d645ed5797af2e334ab51c1570f7527865c58adf13c255bc6698c5528ee1dcc423924293c35e8c8fe97a32f5e5e7c60d8cd3281e0e642be927f2af20e1c1dd89e1024a490c7a58841019a1d84b518190af5f5e8c1cc88e516761f2c0ea8c1aaf4731e4bd18cccaf5b1b84a734fb584be3ed2bd5c533192d5e8609281d52f42372abd4c9cd2d3a2942bd3c3f925995e962408483080a11bc01457a3a536199c79d8cd284d31d841348190af4347e4719579f9b462f62bcec681278d49f629796409efb0d347be89068e2f0f0c38b50fba1f60cea140c3a50b0249f4140579b86ea5e661bc82bf2e3d5e5e38281c31ca924ce49983d0aef35de4812544b8e2a4fca47ac8f5289507269679012838f071c0e487a4a433047490c5795813203d2965c25325954a962c692a4ab331a3cacc47418b3a1d02bc9c6591da53dd61c88f74af2315b43b3578fab0e58e2bc5d78b082d4dfe30a82aa8feb0e749bf81310fea068a7b0cf6124e156b67fd83012b595e361b1905906c15e2eb6c97889a9357944448d48af1318647f882aaaf0f11ac3098462842b085483755ed871657b2bc2c149117d5e0e0a893d7a7ae487abc0c5652aed5dfe2988589076a1be427e854d20315df605b91032e114b5e2b3975aa12b05a484a44fda422054c27e4669817a4b5c3344f7990861d0c7bc577b84ba00a2bbccf4f0b9d5a3e1a6968eab3758f461753d7824a4f5a551c15302a22a8a819c1d5206516ce0a986f91ef10c4e12982b5070e0754189959b0f3d02de0d585b301ba17543ec83f506e202dc3fa869f24915dde36682f085cf0d0c17352a18d164a82b81c5852e055dd61aa946eaee70e6c9c657718756241abb7c353230125560a9815112a930266048a1502522912189c3b106255db6118923eae771d84b9d576b97da0f52bb4c25d20b15d9eb058906aecb14c445d48e781ca5a9c0d597090aa6156c0ab88e70ef552ee15d835503ba0bdca5d9238aec70e0c534487faa2e2cfa3e9c87f27190ae615c87d2aec351844a6575f83760f144c5546d8dde545a189c34906252c861de8b212cc113f637c84fc83ef07dca3652d781ca4b5abaed1fd1731575eaeb8c32a5af0f140de81b70aa64b5aa6cc0e529b25c2296bc1ab0b66055c3fa8f69020600f40cf5103a5ce41d494c46699f7a02ac94c83a50b020f140d587f507ea1dec881866925ad5d6e1dd970aaeb320f4429c85317615d5e9088aacaeab2ed455f9753876e5c2aba8c3530ff95d3e34b8a8cae9b1eaca60574b8d7a000c41057498d1a42aa496c3ad123d201e1c185670b160eb440385a5117624b4138574780f20d240c549038776240c982426b83aa09aaba2c347131d5d0e046810c846708cc08157418fea0b1aa74c69b29d1512e41e8f4d2a4652bc0a4944aa0b30f0c82c573d8416080c1af541386a227927cbc3af15d12c3606f80e300511c5e0ff8f9723e519d61d283c305760dec12e904d0b02082c10487170a1e0b1c383867516193cb61e1857b1e9a20f464a94af06e6097410483f528260692403c3832e7a3cb497f875f02f2201ab9fc3850706274ab9ecf2f07063cb40bf92feae774ba451a57338076024a84bcb07069e425a536cb3914d95cc629a8c0cae5f29dc0ea8a84ae530e5cac6906d0fe958f62c5963ca8570e34a155727829e0ecca394293876207dc149571d87b60deab1ec5352c79565e1dc9596ae3721cc7e596b8ab2b565481c57078a6a2df2b82d0f323c54ece29c8bbe9d4b3fc475246798cf24ecab80c539158d5bfe68396fd9b9205bc6fd56fba04a2752b7bc535196d4bf6502869714c92a3e3468a8e925b05c449643e18aee0f82443c34d110d35ae1cf8d6a9143087445041c18be60702796c5671e593ede1a68fb685e30e2497e42df85e20b7ab79c52d2df91fb61e587ec9b1f0ef46c748db878a236ab78c3811e7521d62778874addb14bcb584ab1875a2ac2b74c1df1d7921ae02f886aadcb095c8f956cf846e5ba2a8bc3c32a2d5a561ac86e8aba3451412b83bf072a5742001c5db000550a61c19428a6470eb499149138b12244a07fc27d01fd582e1d583af075a2a3aae4c3ab075a2a2aac7c3ab075e260aa56c5652959531606d9304a95b0e1445d54998ace) (q (ReplayFast.packedGroup 6 0x3e3434389e12c5d248e39497a09203240412d892296b315dc9d383f9280e157490c84ea9247159c4918b5907721a5c9258c830a5614e4ad2885118c12d6664289238ace16841e08f4112460ee434b92232496210442285350a621e4c39791fd19962d64ad08c452b965e8c1498b7c9997331c5a28c5b2f460a4c5c8492387820e4c2c385670b421cbc1ee833d124646242d287f30eb22fb42ce81bb20e205240ac818b0f764cda5f6c5a11209248e1c983c107ba3d042bb89230b3a5e8c74981bb20e203740ac85c7052a101409e866b1faa4e9481849238ace2fb4665892316b240ea5f6c5672df21fc466c8b599eae1d841c8934f0e22029432c848124ba0434a03840520e2024a5aac59d0cf23a4c09e81350fc9240612d8901094626ec91188470f52161c25085a110e626d43948665132528568748e7e9203128c4dd86972446211c3d483b90ace1684b81924b120226e44c493b92be5284e2d0872e924714ac49146638bb6198a12dca1304b62e621f0c0a507c1284e797825b28ba284c94d8a1894270eac5ac8a13183230ac2c285311c79284e2c480d52446211c42487a90e920f2c4398a13142a3cd405b90a328e22d5250aca1b142a14c40a34b5987562d6450e8c2b037215941c2858725a230445f6915296b316248bf80d52446211c3d488731427284c79a8b58a2ff06e450c4f2f84b60e0c1d597a918513a7629c85a48e73030433f95e3110515e65f18bd110ea2e9212dd45d2bf2096c503825b28ba1ce42bc8ba389422f722bcc3830ace2f8c5e88589075e5be4298977f29321fc4b778ba5067a0d443b08f570dde0aec57f819728c2461c92c80a5178e055c2bb85792f4a2f8432c97808e73096c8bf92d10706355c39c8e9d28b51ce639c8f2f023a4b84a7e96468e731d843d684a10e722e8a8bfc56704b645fc0b08be324ee5bbc49c86ef067a461a93bd2e12c8e4ee42df8be0a2ff096c2ce955b28b645fc08e92772586159c24d852b1aae0e0c1e887ad1eae2f84970876f1775556e6ab83831d3b1fe43a48e9ca8b7159cb3852778cf24b828bfcd5707063cbc3b087ad1d3b4b0c1e84af78942292233cc57d0cf122660ee88828cfb021c08646798dc2548425b83191fa90b8607087e50f763a72143c7bb0219096ea2e97652f622264af7867d017a0eac12d8a6919765404060835128b62d1a12dd5ef017a4df41d5867d22fe57bc1cf80c10afa3e34441922f235619e4a2d925d15ee1b6417082ed09060ddc12d8407050e1574aad86332b4249daa47c381291d5ebe2e58c592422294a44cd7af11325ec2bd9c4a114c95ec61e583e89133226494d8a6891330eac33d9521113232eabd7d7af253603544fa57af87560e0cbd457ab894232da93bd277231d5ea634b9612af470e6c33f922f22fe0ddc12c8740af43128466b56138ace16249259543119205fcb09545da8ba5e7e2518980a777047405293baa8bb4f84251979f2ec93c76a2e8f1caf3f0f2cbd085a12f465e7c39a57a38796168439a81df22fa0f2c3c585852c4a16943f887612bde2534a3089a692e725cc06a89aa90c72624431917caf4325e406a89baaf3f19f4064943d28b62bdabc4c03b211119961cf86e10cc94df62b3937caecb0f2c0105741aefe316a3fec7fd0fe151ee33f947a8fa3192c3e857358b0a0ea41c28565068e5d929b9c0c10cfe4dcc4415333a666424ab73c0bf0211533e3b08b82a86b15b4b13532d8cb250d2900c57f2401456e08e819e83731d4c0dc5007878a236247cc481201e100c47c4d4b8fc2352a6a6c37122b51f8621b8443088a35323edc067200e1cfa341cdd11b8605dc67443a380de059a142c00f2659095604480830051094e2ad81ba8387094c3ed857d04a63e3434380c10fc22244141837906ee09640e1952128b645fc17682f50d064974241855d2742556c34f82548387094c448825904b60ddc1bc80c10d0e0a0c3f083a31f2615f47c68735299e46ac92e84830882296c2ae96e7280e0b4c3ba84db0c6a556c9d082852abe1a7c1ae81c2adcf296c96791cd0d4e18fc8c7555faf5632faa06c11120ad1f8612987350e4b0e8c06086871f263e34441922f06f20ddc12c91ab009a1c94a088a5b281a043408491cd010603d2392c3a3245e096406086871f260434084808101e916ce2d987e10e49556eaad93a104b2171a12ac25518a94e8608d87e5037d45fe05c93a084ab1c1412a854328363c1a198d17f066150361d186e12a425b9c17c52b3843e3ad2890c69f037d278617696608fb71a1c06082831f1a466c04bc0970219094e5c589e10e5231e412989e10cf61ca43ed940d19a654841d7929b14ba540465847db93c21ca463c89e104a60e7ca5186cd0cf65484890929b25a2297465887db197d44861c08cd313c2094c33d9521224232c4a6496b8a243448466982530afa278433d839f2946297456f9683017e0bbc241818908de2f6496c955ea243334c1d789e104a60e7ca5186cd0cf654849598adf196232fc093856b22414ace1c08cd313c2094c39480d52e6a4acc341573584a60e7cad397a88fb75ae4093856b0fb55a8e05d810caabf0e7ca5186d90dbe19ec2e6955f23824f1a2d9c58f0b655096b65810aa5b3058c0ad9740a5672b7c44b8bd88f1f20f491145798af21e3a748c2d329452a0ebc48ffa939b) (ReplayFast.packedGroup 6 0x49ec0d78729094e2db429c8a131e8e328c5f3d3b914d12db61db8b6d0aca53125b6d2190ace3d1c53544a7894e25cc90c41af835e0f924a1c58b149a16943f887612c5a311c5b696b9145106be93d81af128614ac2b28f47204a1284532876d2dee12dc5f349438aca48620d7c943035d298e69484a69287250c509cf4719b106be93d80db035d250e25397ad1e8e580a253cf47231106be2c583b7035e1dcc4238943260a159c4b98ccb2f5a290c2538a6492874c142b384a114c5218e16383e51286218a4d0c49b1341250e1f287291426128c93b8565243257cca7e93b90276250c4a84a1387ca1ca492c84a307ca0edc4c4899d2609218e509886316eb5eb4b68486390c625cc90c8b751e8e4a7a5bac4ad0a6a2dd2431c8630ac612845ba4863a432128c4315219876e5312572c6970d222b92243c2c707ca025c90c8486825f14acad4812f2e014866609872924f645fc5748ae713a216244948acf27725c043fed74f277d121e04b9050806f00dc2434781a9320cf43fe42c7858e1e041f483e5012e486491895f7198d48c63c5872524614b0e40389f6a4ef3d1c4de52598aca158c7a38cbc858f48643c083e907ca025c2d082c70e6548c67a39061a04a3d343d5906092e7159c2b18f47149d0b1e2d0866512e60b1c392937d24624bd24b9c1df12e648c6b838189231125ce9188563094625ca918cfe72966267290cc78107ca46c67a38c848f030fa41f280970f022b628bfc5650ace274a8a9c10d0212017c04947818f020082828c4a312b5407e12c895d821248c40864781957619eca9095a90f022ba44ae8f318ace158c4e4495d92ba1c94798495d83be2574798d01f1c791e0633d952115760b1c79883c98ac62b3a163c39f294615f433d93670e4a02fcb41878124ba120c171855d08de11b4a5482c7278e0f2420886ff25b214a2798d5a903be38f43d987a926be2ba2490c565124131ae2b196cc96eb3d1c65b4a878aca158c568495d92ba27547988a86946f2dd4635971b146d40c632e838f2b313a562508ab89c7b0eaca608a84982712845714be78aee3dd236ac6f30da91ff61cd87fd028d2d562b3856314010f961f28b988db7029436d4b1382fe05e4b1548fb8cb65d2a36dc3f9280e54dc3de43e5812e1b6c5d1979f24f61ca45468a0717c2162c2b38be312520f9447d8bc687cb162cb1685a5174a0f943f749e18aca158c5e446db812e1b6cbcf48fb8a562144b2346dbabf22ec436d8a8c90e312845d746db900e281a097c57707f212dca7392c124661b6c28a812e85271594438425b84ea09cc2404097812e096c1498b1317322ec42d0872f2bf20f042d089e1140e2d5447d8b5096ab0f047a083932a422d542bc82bb06a6512a47dd2e10ace2f8c2c485a50fe21d84b5c8bc68527025c5898293173247f42bc91fd07823d0447d839307ba16842ce8e932f4606ec83880dd02b2171c3dd810d04aa444c01f80412c8e120433586b904c20dec16e87bd0a923a5457f4b13812e5e7a149c09704b62ec20fbc5c317cd025e81881f71c7a0a4c589839507820f742d080c10e5e579c7c680972c5d2c4e93d8c2920a2304c5898a18a0a33a4c0669223108a1e4c61093c516c1304e2508c12852738f481883c103ee0a4c1ca83dd16234dcc441823d847a4942149d0310e5207dc2d08b110526286460a8585162630acb7c89290fe2275c6084b138772159c29889eb8d2e492a149cb111c7a40c439483c103ee16749688e93037641c406680dd02b2171c3dd810d010e4ea4020956706be27ac240837d0ace196435c8a2d05262c4a588ce3d24f640c2149d2230d2e21044228f570f261c445b18beb05262c424f5c9eb143a161c9654133816e1d4c09981b7293a04123a0c04b0e8140c60fb825b17f138f60fb93e091bb41d488288dc945b086c8ca889e942b091ca63949693db18e49ff49e796ce5ae461649d78aee1d847ab8751269e3d94993811d014a1b3432c848312031574480492bad2621ca480c577125613aa42ac52b29ca56fa3d0c49b145907de12d890110aa38f45348a151c7a0f042d081f70e5227848fe8697244621143c989f522a60f047a087290b4223fa0fbc5a103ee1cba14bc6f9144d07de1e08f41072647f434b9223108a1e4c14b81f713ce27dc1498a28852f0e4c1e091fd07723d0491780c104a20424066829720a227920fbd22310861e844208f5707820f7419e903122fe27c44eb81f713d945fe34b9223108a1e4c4f291538526289a818c5650782167474981bb20e203740ac85c70f76043402084810cb21c44794c38f13e938f693d8a15abf228d242ac90104b621524c2c87518b521568d889851c7a29a439485a1271621548c485430d46285271ece3d130a46c439485a127162154ad0862d1d7a150c35190310e0a1a5c2518f28930b26148d8503b8aca158c9c58c6a930b0e4c1e085a1130a38f49c58f350c5a15fc8ac81a3124656842a181cb20621c1434b84a320763ca67978f28a07745dcb82503187820d4cad892c89e5f1be44c74e3d89462532665c5cb14c126161c98985124629a24c2c5a1039626142a185311c9526169c584a312a1248e2bf9159109e068a480c25b1202161c2b385a112461994ad289850b49248e2b3872912460ee434b924b0a6a14c429c84a1196a3304bd68c9c93c3)))) (q (q (ReplayFast.packedGroup 6 0xf7419e894101ca4e2c747804f09de16842a381b5299656141299028836b02a402784ef0b42151c29582c9017a1ff439491a7078e0e4c1ee833d128203a407380e527163a3c2c2886f2112178c9e1940722c2589435c81b50b4a0a643f795f1107a1982437c7fd009e13bc2d0854707f202a429582c9017a1ca48d383c707260f7419e894101ca502c0dd90cd0d7211947ec95f110dd250602784ef27160b2405e80a91d1e16141e381bd036e15642ad814928162504085807500c24cf404994fb0a56252c9aa85a50aca29ac43a8a2892974f4c3f9494189de4eaca05938b0b42561406580f922fa242672590290a8d21be2c288ef0b4a1fbc41e84a30cc121562a3913e840318dc31e828c82d73f644db82aa8153168439a82c9017a1684054816b078e1ff42bb91610bc604f420281bb0ab20804397466192c248444b8416ba2ae02a616480bd02d60e4c02784ef059202f41e385a10cc23d0448491fd0e5e502c05487fd0dc2548494282ff267a042a0dac39327e2363ca05416b81d206d402784ef078e16848fe900502d61ff439785770dc224047bf47fd809e13bc5f64661859202f48d38393009e161427782c9017a0f1c2d087fd2716198419e8353275e455c2ac872f0e0a0524a0593ab2b0a1b84a908d290bca032c94293f510aa5c7c07c83792c4a0bfc2d2811d297a1fca3fec04f09de0b2405e83c70b42150cad087fd06a6455cac296d110de2504316894a90df01b4037959105551ff6164950d017919861648f3f017902a61bc80a8809f013c33082c9017a2db43948ebd01ca5a9c93d85831242331c52a88630b4a042443787f0809f198416480bd234e259c2ce82c9017a29fc07380e912ee19845b688610726248c1e380950376039c07489770aee1ca443081df0b8e1ff4202852b009e029425185872c4a4e542d28fcb12dd25962d084a312c9013e07383930b8e417409e804f1fa9259e16480bd0cc2469c16480bd10c2128c9cb82c9017a198443081df16da1ca41c98923149a29fc96884a30b0e25342de85a50fe21d844b780a512ce03a44b4914b07fa4b0424090e70d7244024b4c2c9017a198443081df16da1ca41c98923149a128c2c3894d0b7a16943f8876112de02943f987590b3a0f1c8a581bb20ba0ff40a4850d067a120435c896892df4d3cb0a897a92d3119403a818a92cf161c251894d12ce24a44b7496592d225925b6c661059202f45b6886123fa1c1472a84a120412db625084a3136925de29e94fd0ffa25da55fc5bd129526967f881e492ef04d4014494b8ac2162425196250b4a1fc43b084a112ee2694b5c894a94ff3a4c3304a13aa8e1482027c2ed009d198616480bd0cc20fa407285a10e661b7e1cf867b29461b7c36c85cd23820aac35d86150a1d26de1538fab1f521864886490981ca0f1c12b839b124a03049e091de906b095c1cd930a9007097481a46618f160fa42d088030e650fde2ee864b07ee1982401c5a10cca16f41cf94a3059202f436f86d90b9a470428785a10cca19ec4018e7f0946126c2478e6f081e267a401d4650a911ff625b950e8f0333645f391888b7b128c4c445618942128c4db41dd878e20d49c285e32a0e215a0d7cdc719f901ce8528072817b02f40ee83e5012e14c41c984ef0b421ff41db815126a65d4c3b9854d0aca159c423901d0dde284c1de8353035e16f44019261216601b40b3801f27e21584370872f14ce4e1c484456186a60aec2b185670ac20e4c3c0872922b2332c52747818ac22934a1e878094271ff4ba9856514261ca4531d74119b1284e509938b076e4d4c3b988472ea6159c27797af14d1284e1db93530ee6211cba98563196a520c65d490986a60aec1c9939902764e1483980b32302363c8bb827704c2170488785bd100646dc35d47fda3fa2ab4bbf8ae88f030694a0a85c922e907761f480bd07ca025c3fe8a1307561e04ba99353100e15947a687ab207a4e04477890927164b0c0ee88830946253a484d753121251ec52647818ffa284c1d585310b0a29fc9c5917f2e061fc43fc87610e924e04531867f157e1e044e84abf94f23c744e94a7f8ffa284c1d585310b0a2a1cb8187f10ff21d843eb87492702298c79a8a7f15a21e044e44a7f873651844e989bf2e6a52ec4e14a638ffa38f4509cabb2ea640ec9bc47fd873e528c3708a131e6a1ff49be97528ffb14c479887fd15d1284e1cf94a30dc2284c1d58a632ea64d4c2b18f4d0f5640f45be4a63873e528c3708a131c7a1ecc3d496f3159d284e55d975312e7158c6344909876e4d4c7a687ef0f565d4cb7985652bb240f45bf43e195722acc6358abe858f29fc55996b9138906be08e83b70b0a13bcba981510a9a52fc80e833d0dde46fcb03900c817b0f9404b82c7035e02f41f08ad90e5224244318b6c921306bc52a83e1858e02f40d7872924f6072a05ec3e5012e0b1c0d783e1017a2b642508cc3094e294c43185650b160e4c2d2962d0fe25d4462640bd95b25ba405e8d2914c6593c4b984a1277e33121f0c09707ca0b1c0d783e115b1129e93d8ebc87c3129c1f088630ace4862431c5a10a5643c4adf8851198d0f8648484a70ace0edc1f0917329890f862b385a11992172cb6688410a5643c4adf87610dc20f84b0a44a79d7a49ec5298da313e1121e25189ba835f0f94163848710c6) (q (ReplayFast.packedGroup 6 0x4ec2d287f90e922aec54283af298108d611a804f15d108d609d804f0b4208d43328ae6846b162479885a50fe21d8416389d128c22b3a09dc48b24f608d429884a70b7a04eca7e84a9894657ca11ad1fd046a12a424585652c5a49ec251898e8953122c93d804f20a106160c2818c891747f432f85390a5612a411a856501361ca424585b513ea289c51f838f2aae19e63b5876e8b6b15dc29c85310a56159443184b727723dd433c8c3c891714d4298858b0aca1ca402792172b42573cad9890d0766053caab878114fe58ac857876d0c0a047c3798f570d26122c9938f650f4e176c2da465fa3fa0b2405e83bf046a12a436a865f0b1615942d287f11eae1d84b168a2b07224c9c7b286590d9a2d6424d8c3e8dab162c2b285a50fde20f47a687f12c5a0eec64a9523250e4db4128814b144e0ae63028f571eca1af47ab8391264e3d94b3b87a50bb6192c15c465f8b1615942d287f10fde0e4c32f82bb06a6457c91a8a688cbf162c2b2962d0cbe24a4622465f8aca58b451344a9846a013c25485312b525c044e893b915b112a68fe8235095213142b282c9009e161c2d287f11eae2ab45748a85112627441da92ed264e492c80c865f0cb6181436a44a9809e27445678587125108d604d86e1046a47f493d87290dba32e409d8a63094e53f465084a913711b762b1853524f61ca4b1684a3132108d68fe86e101361ca445b8a67172208d436e853110c51b763948a670ace221211ac2c9017a1ca453385670dba028c442852b11ea08d41fc897704aa44ca442d62d18b51b7616480bd234e54345b688f511d2159cb1288850dba28a247ac539194123a62c5962d14524b144c848b7ac3e250a370c09b0e52013c57346dd829e555ca7f97468cf31db4aab46619e9e21ea287c9e7143d142637f900c846b12ec9fd414d8146095408380e3046a00a204dc5a1029a168439a809b059202f433080a3009e1684284816922c219bcadf850e8a130b2405e86612a1a469c1df809b0b4212dc2848b6d0a5656dc323923318d61cbc33c90f30dba0a6408540a384ba037c23780af014519be12a810b021a038c3dd450f82d24584054872f0e0a0e4c1df91a72a1a54842f290670cde0a34370813d21e6097401480e30a1e0834085860f18d6020c599854711d11b86370816922c2240448495211ad61eec07197988a130b2405e85a10a12469c39a4509859202f42d0809b0cc25a2402780a90e5e0e4c1df950d0bca5eb419e86470a12458433c811d027a43cc12e802901c6042c03a86dd18d6584445b85a50ace23fa45bc7f30eb2063233cd7ad0dc215dc9ad8fd5080a4664ada810d0b4748ec0494509af5a42d485c85091fd2038c08545098dc212dc33c85092229143e07189b6813716840a686612bf2026cad997072b42013cad4852b0b420b2405e87350e5e46241c983bf234e2f9c47a875f0a1e442498c8ccb085211a44e6806327e20a6408480a50b461284b0a8eae8a1f0b2405e85a10e6a469c02795a90a5656848c488f50ebe572c1df83930e5e5c1cad98c6b22e2590c15482ab216a508c1bc80cd03de3d2c17f8eaf0e2a159c45b409b81362fb21b2c4a1139d026e2d087350e5e168404d85491c95026e5f3857d0cc20b2405e91fd234e57e4027809b22e243fc98c86430556103c0668c1306ca117c22e810121fa11fa1b2c10d014a2bdc2c585a5260a1fc41b283bb07661d840cb8a2a8137198416480bd2a1a0cf45f391fd234e0efc1c9804f14da273404d8379057a2bbc90a8255081e038cb34944681370b2405e804f0cc22f9c53691c12bf2304c6a4828d27ba143c04d86ef1aba033414c922918d62c645798b2d285627a26aec10b29220aaa6a4ca6d1826162c207837b1a920a6408480a51aba2bde2b3856315ed35762d287f10ec212845c7961514c13526155862318d603343778b2d2452158cb168b1894db1a2c6658c6b2c222cb4b6b87ef1e9a20f453692872c39332e151829b198b524c0854c6ba07247a4af84be78b6e16e4bce4b759e561a725b6d4e705de53f255fd04b2b1119863308abf0b42013c05491fd1d7a05a46fd815118252afe33085a116ea1cba4accec11a6608b476c46618b42198439a48e9a2ba3802330c661157e0b2405e9385009e412c47483bf07260d4cad8977b20b123a602785a10e5e23a46fd84a309425a1c4ac4a6d94f629b453a4a7fab52462429a90ab029e3112330c2c9017a469c2d0872f0afa0b2405e83bf072629fca5086812f324fcc1a9837b04ba2afc9c2877b1f9207bc23d866105564c64038820d29221194b684661a0820a6c81c866094ff1684397871514fe577455f4a7f8b420b2405e83bf2cc126de90a82ab041a44320f4c13d03d256d2444c3af2c2510f653987f0886357946a48889086210f24b7c3f908c125ae7fc880c92d311ec08449679aba33f427c8d5292c306dc0dd908924b9252e92e80472199250601f8e8a90df03941e3946902be056442b87bb10051ff615582a70c1e4432129c253011d198625084a312d5094eac1948a836b078ca45404f8ffa168402791fd0151013e3fe85a1009e02a63328732809f1ff49c580a9059202f4747804f09de0f1c1c983dd0e52469c19e894101ca03a40da82532b7e392a129c3f9259a532cade913e836b0b2405e87fd01521ca48d383c70726) (ReplayFast.packedGroup 6 0x96404b804f01ca08cc3948c2b04d221d45f542338466096437d423384b2025c119804f14da14c450c8c292baa159cbbf893911125bbc5f4833d116e1fb212cc2592dda1594298858509de16943fc8749057249ec36e86f30ea5224629885850b4a1fe43a497672ea91d4e57492ef19091bce277853104b25bb42b285850b4a1fe43a482b90dba49ecbad88af15751b761c58a6d02661b74457890707562f2a15cc2590aca14c42c285a50fde3d349e882b913a20fac53442b984b2159429885850b4a1fbc41e93d1057229a4513922304d2039450346e1869a23d236ed5a706de3cd493d80bf0aca29b40998b6f18da2ea41dc92230d2e21044228f570f261c4432c908d24ba4e42099d5a706de4a5405f813285730c545344105ab4e0df494a811d1e6a02fc1a688f5075e1d6c03a81050ea6278406a82b884b3096436e927b14da4a6c44846dda7a21bcc12c93d108821b7433d8a668dbb4f4453493d1046627d41c380e5078e028c51a93d10a6216141a686e1075e22ec9be89250db909669e882590e5249ec53342598b42096494d87329123320c9778ae68eeb4bbc5674259a7a2299c9e88259088327449778a3484b329a4164977f140e11044fa82590dc2287a220c0d5146909661e2857d0cf60304220889124ba120c1bc82590aba1a7c9d08775028529feaa489cc924b501c1fc80bb219a4482119c0e5078e249412b80c111062734b72869b04660a9a536c0e52dcd298e05f96e700be043251bc0c10cfe2c448cd4a2d81c2455c506c06102152436572890d151527de1e18c4693db126c2508bb887632e745da83b1186d1cf62508c24896b128464040d99e8e2eea06bc49701b2035c3e7873d09ee1afc25a49e78b6e16e484249cd8cfe220c46b80c12359125637c8494936f086451649918aee5e9214ac577052925fe1e1929c92ef0e4c59048e791ce5df227ec58f09f925ce27795d687c700341f1489bab76226a491d5a12835235e9b9954e8a6f56cc29b46e3875a235a0f4c6e303d120d605c883492230e5c49140bd859202f21d0c3c31221030e1d080c292c3526c74943e380220f8a4a5c4a31371250e1b98c94927f3fc481c491f90624bdc940909b2a3d245e2f283f92f0e190c235412d871204b2486cae5151d189e0ea86271c6d04b62b1812d087b162c21e85a492132ba4bab8ad891ff2fac60b8155185523ee2f786e691eb16241d788ba91d33cec57448d787760edc5da48b78dde4a82446d2870d1624fa442c8630ebd1986330944e90c73d3441e89168f4f126c63147a58936300a3c0c49b14851dae8128bae8e0f128453046fb809e2fe2379c72914cd1b863328a268dbf1ca44dc46dd893628fa36ac6970d1a25fa33ac5b713d919be50e9211141919969088f3723a10a5e14b8a688cbf1e445be45b5a21a195a284c1bb1296258224acf4524210f26051866e85eb40f4990948e85e72abc575921115b5069638681a485c745a43f742b98aca158c5bf4289892a13ea11ad36d2a4652bc3778ea483bf15942b389f6828f134c18c413b80ce53da097c2f30511026e12b8890809f026c1cd82c9017a095c02785a1025e48bc33f81df1e7a04ec3998257077e0b94a86413b84ae19fc79e839b294634a47b882ed05ea150c84a412f81360b2405e85a10e5e095c39a8f8d0d0e2234a8640a9a496406498294b504e1026e02780a9271608d40a3853101360b2405e812f2e0e162c1d68381123e573c8c488972b960d449fc84932e6d02a611a81470276026c2d0804f0a6a14c409788070152292a097c12f15b108d60a3813b285e04ec0a385310a6a14e42d08a3518d231cc63086652772320a0a3c2c9017a08d42c582b9100e0eb41718565070a051ca56962d1fce5c2c13887f1067a0d4406681491eae59dcbc0953309160f248c995070e0e5c5c62e448b8bb65bbc92586050d7a192c37d43c9944e29a444b89e485c708d415c880701360b2405e82e314d24e2c8c983c90ac632ea1e4c80714d20e74b168fe7019a541c383858b075a09c40a48fe7019a122c15d9275067a0bbc45d94a307022e42171c2b9046a04ec04d82c9017a0f241ce938b232614242b183ad19722df4a51838105c60bbca888c45078647d4ba6450982760b2405e809b046a0ae41e49193075a58b4b778fe704e21bbc06681492a0e1c1c287848b8dbe316a1e4c8070b420f249be866514cd0f26403858b0b4a1fe43a483ad298227d215cc2b90276321215cc2350b160f242b285a50fe23d5c3f78f4d2c5a04ec04d86a9059202f41dd975b24964064a91932f0dde18140a4814b019a0ae49c591932a0e1c1c2878b6711ae30b41c792ed11f65ada15ccf570ec20b2451a82b916e50f2609d8c85046a04ec04d83c9271625ccb16848a879304ec1e4856714690f2611a962d2eb60f2215cc2b9269e099499343c9846a04ec04d82c9017a0f241ce938b2326122c2b195d9185a3194a518be70cea0f0c15d86d905de14248bc448ba32604c49c283bb059202f413893052032052406686ef2a0e00a4245850f87860824342448b8dbe30d21e4c13b0b4202a411a83bb0b1604ec04d82c9017a28dc9b8867b0b4a09c492590190fe2052434586ef0ec2470428790d7278d0b1e1058684846b013c57482350276013c7bd8aba846b013c574804f046a4e2c1e48589009e))) (q (ReplayFast.packedGroup 6 0x19b452741b9896a02f40dc80bd012e0f8491b8565135631b41d583df2f56569c94a908f0cb208cc1b788130e8232b2371c3c10afe0e5c7e491590fd223721f0c4a307c1134609484d087c30f84bd0872919b112d693d89ba87c302f404b83e1190a5dc43d6876125d229a21f2d62507c90f861f080bd037326ec099c1b902650f8605e809707c212d497487610f5a1fc4bb88c6d0b97161c43944b5964202f404b8a4f14720eac2c388cc87cb2544336899887c302f404b83e52536161c1f043e5817a025c2c383e487c3321c1f08cbc87cb26644d583e187560d962b188cc817b0f9454683e5103602f425a83e10b960d942b286e3138221c454b93b90ed521c611985312d9a2a6a371c365096a1b8c2e583e513a10d961f280bd153a172c25a858907ca0d94392887086cb172c25a83e506ca1e044e943658b9612d41dc83e5121a2324420968106c921c64e28781acae4ba23b5c49b1525172e05e83e5153a206c93d84b50b120f943b5838b0b962aea3b5c3e1096a16241f2881b0e4a49ec55e86f31d29172e1a686972a850f8625a858907ca206c05e83e10b961dac54a892913811dae91b89c90dc7595c5c145cb8aca0ee4371927b0b1248dc3b543e1896a0ee41f280bd07c23cc43c085cb0dc71b8c54a45cb8772162497487bf0ebe1d8441e87f10b9621cc5668ab30e522b423c0cf31077216244e089c90a6a2334b6689c513a6273a1f0c4b507720f9440d80bd07c22a542b186e38a6a27aa1f0d27b077216243b585630a6a233437183e106162af23b5cab30e4b1a5ca1946e3877216243718acb119a2ad2371c3b90b1208cc29883e12d9a233456644b595d20f9625a83e50dc60fdc25a8a07103612d437187250ed615dc1f2858b24f602fc3c08bb12ece2bec2964781896a1b8c392856507765c2c5e8476b87ca48dc5e347258dc612d41f283f70e4a12d45034725903612d4371872507ca162c93d876b0f02154443897670f563d344f686f315e521c62c5927b0ed61e042a88bb30de627b23c0d27b07ca2f4c5d586f306fe0d34b2795428ed70f9411992ef10e11c961dd83e50b1602f4392876b0ac62d544f08bc124f60c2c5d492bd17891dae1dd83e50b161dac5048a01119a12844fe872914091dae1dd87250b1602f493d87810ed62f2418584a117891dae2c5872524f61e041f280bd10e623343f78b1909423d34185876a8f030f945e088cd17551c961f2970b25de158c5aa927b17511b8e25a83e50e4a2f942b2838b246e2f2c3718a0b16b204945ea843d27724eca371c4b507ca206c3928be5246e2f2c2b2858b24f61b8c5da8891069a52b45ea85390aa22efa392c4b50e4a282c4038bb50e5212845ef4725896a206c1f2858b24f62ed4977976717aa1ecc3d4887317961bcc2a889ec896b3d1c25a46798fde3a7225ac7250aca206c05e84b5046619e43c08bb9183228769dc8bec8f032ee45bf4679903612d411987250aca02f45ce8b67143a29643c096fb071614f433c4b67846602f45de8b67183215445f6c49b180d2d9e1db858b07162d9a5ded27b18ea15443d34b9d817a1c942b28b6d16ff0edc5bf8c10896b02f425a8bb90e7912d625a97b296db48dc65d47259e8e2db405e97a1173a1c946158bb9a5d21d7c7a690248e4b206c119872919921c942df90610f4d2e765ce8729100e2ee25cecc2b197a14d40964b6d9e8e29a47a38b6c96df01d408348cd86fe459a185c0bf0cf64d9c1d2877d2946441402592cf239e0c2c18288cc96db206c93d83b70b1602f425a823316de2e743798b6d18551bce05f86f2973b02fc6438c750cf64d9c3be85bf2d3e403a5b7c81b24f60edc05e8bb916de2e746084bb9876e31b45cec56316ff14d4a624551817e154225ac81b017a12d439e8b6f876e162c5b6c37f16cf0d3406d95a2896b49ec25a49d38e52274a5acc3e527a2282a1fbc88525d100e601c83f69643159c2b18a4e96330f945d9923717512c461c5876e8a5b0d342b2837f0b160eb499183df295a052432c93e489a3158cb7984b30a5a13424cbc997246e264a57bc56306fe21cc45d87f106d21e6c4024551a05211bc2a84af389362ef48128ac88aa353f429e83f90aa2095489983f495df128466a4ae584663052069c0d324792abe28a8482951f1c340d148b7916e567a545c29714a928beb0294a6943f3cbc4dd49d780c2059a1a5c37f06960f320cfd09b23f2067a4b9c3c123cd24e636682d6924b4b3c85b42d7870e07541a782d6916f16fc29c8c609113271450f963d145d1e961b8960e8db7159c5b087a5184e0e34aff96b92c2a047436d8c0c903f40e459347ed8df6207a3a9c973190906de20c91eb00d606da37dc125025228ba36ec04f17f5161625085848cdf1a1c8d54585812e4f441198a6084b30394134423384b208cc33786dd24f614c42c285650b4a1fbc7a6804f17f2013cb048a9c8dbb096429885850cde15942d287f1009e13bc2d08a1913ae24a4606466f8cde09640278c29017e0964119804f0dba158c6138c0d0de719ec9b3947909c21df236ec04f2eb62a72337c2590466013c3378729153e286c96b8c2a8cdf0964119804f0cde2a445fe92d7141d19be12c8233009e286415cc807153908ce12c8097009e039453685310b0a08cc2b285a50fde1fc441e876104d20424a00866e8467) (q (ReplayFast.packedGroup 6 0x528c33d870b0d5214c401c4415878e1a7c1058f9916360cea0d2c4a301fa02f445787b30f52025c0d28a6d0b1221cc4d341a5817a162407e88af0f661ea4439830b159d02f60278097094e237c14083a5294619ec38586a909a202f42f285bf0dae580c2d740bd894e134402780bd074a528c366830b01fa462429681a50946172c4d541a5894e13441d294a30d9a025c07e837f069a15fc3f887f90f361d241e8841506d20b2c40280e9023a0692296c34d15a6161c0948af689a30e9425394a30d9a013c04b88df050219ec38586a9061614b429884d10bca1b5c2d7c5cd007114b675e8a6d15b913462688cba89bf039ca8343df93120f7a25ac9ab246e26f220ac04f2ed50c2e07e837f069a025c2c583ad25fe568c3d580cd2a0e0c2c20a80bf020e12d4433806307ea5a0c1b78942896b0c2c25384150de603f41a6858b075a12d42a89603295a126c65244b581fa4bbc66444158616129c04b858b01fa0dfc1a683ad2b460334a8392ff0f564bbc1e58ebd090e550c3458021074a528c94c91c109be0fd41d0841512250e861d28e908617025c25388df0b1603f41a6837f25fe1ecc3d488730f5620f449692ef0afe013c1d080bf061649c443386ef0b5e02f425a852d13ed16be1bf8c4116f6223446b957916510e8607e83ad0b160d341bf92ff0f661ea44398097094e237cad1892d0b5e19b407e834d06fe4bfc3d5858b2a861a2c1d695a3019a0f2c02780970b420e847de87328cdb03444c643a1a56a0d8c1d045af970221644d544b581fa162c1a6837f075a568c06680bf25fe1eac41e92710dde1ebc3ac9323029215fc04b8c9506e65a0c08e84b50a56244c95d8ff1020e114423f44b596de0632253d7b101f90c2e07e858b069a0dfc97f87b30f5221cc65d40fd81fa0c2c25389110e8249ec828430b8cda0c2c3a084b50dbe159407e80970a620c54b8187f30eb22ab41cb857f22b21e243f4906d023a0cf42d787de8cdb0c2c3a084b50dbe48dc07e8c452efe129c4888ace86171d0436f923701fa025c33688df009e1e9c185881b072e5cbc3e5481b91ca03f23d3c5a1159e2444482474189461d0404b80fd0dbe12d41c5923724f60efc4d38565012e263cb16830f0a5657cc417876e8e8303f436f8565096a5d6c253838b246e0e5c93d84a30aca16242bf8097134e1d0425b87ef105e1694387852b2be61b34a7146df894603f493d86df0cd91e06a7e94e7023a24e2336c4a30cd91d0641e8f4d0afe4cbca91928726da03340a4868b0dde541c83583f5034b2c2c0d247258a625ba404b95f312b626d44bc904329fa539c93490ab023a1b34420814f0f36263c16b940f12d91b8ea7e956929cd19b607e927b094226d207ec0fd0e1600822c2c0972aae548ca57936d185e05247f894b081fb320c2c2809707d2237c354804f074a19eca5182810bca1b5c2e688b700734a6426f84c501fa38d473e80391cfd16161f485851906025c02783a529461d04251866d14da2652336c6e3017a1c922c2cc8309460fa41d294a30d9a025c25a87810b0a569433d83a5009e1e9c40980bd2d06402c6328ab5058219b23d3d5a5009e264c4ab902d0cd91e0611984d1134d1d0636684d118d11c96632959b15691b8e4ab898b2c7a264a336c3bb012e0f0c2c4804f0ac621cc05487ef03fe43122c2c99511ce320a25ac4a3096a3212185c397125d0b9e3268f2a83730d5c9ec410590ea2ab205ec6f30615025e2518105017a025c3718be1246e2f1c2c28a07037219b44c0823317a225cc9688149174a4ee4b2382e68dc706e4394866d820a2e8a2c2c4a3037249ec33641b9820a02f404b8585037222bc3d6876125d2281c05e84a30cda04cc2c28725020a4b843714725820a4a6cbcf46e3820a02f404b8b1913c21b861bf86e08cdb04144c04585820a2f8a1f0c68d175d06e65d88105894606e42c480bd012e0b242c281050e521b8c1f08233146e28b439285770cda488c42087611eae4ba43c085a5093614ac3d38973096e3a4c0ac87408f4f27c452b8a3b070e1dba3c0c56503be2484acb92d114511d063f287bb2a520432336c66d03711c963948589149a19b42d2922310821d84974921687c31624b1283e10cda1694295922310821d847ab92e9272a2c444a743e18f020f82371c585020a1ca405e83c103720ee404b82c90afe244479a927b072e001c4d686e32806488c42088470f525c0c2b289a112f64e9cab68277251904160dc8589017a025c08287250e811e867fe86ba8e83488cb9d884087cb16942b3937906271e842df8a30820b02f4082813307c904160dc80bd012e0c4c3368105244621243a488af2b49041605e929b0372162404b85a5020a5762336c78f0fdd0c4e1dc85890625161635181b90d2e39421f2c1b9077202f404b8697119221243a488af13290f864a7923712910f7e4cb89a928e90c4e4d38563119a26520dcc4a3017a025c1f0838b0aca0b240dc83df07965e841f28585046628dc516831325d21da441d87110cb20a5400f80110f2a3322189ca2d14b227e496889731d2628ac0a481590fca0a543dd8659021a0c4c04389e88b0b15942c3895127a24ba47b5876127721fc474e89a287cb02f45b6809687bf06e405e809707c248dc2b283e507be161433683ab0f7e29a2336ca3918ea4ee43d343df98da) (ReplayFast.packedGroup 6 0x44c8bc9643081e25ba096c09710c2503c1ab81ff2e0253f4a73808d055d04ae04b91892b4221841fb95a88243035c07e8729012e026c0108039242e29a429889f514aa218429c8a6113a228fc934868d29fa539c42090ab023a1b343cd814f05ae289ca0789e481fb035c01080fd0e5204ac29881210b7a4ba43b1879d094657cc4c7977729cd04ae01c921714d214c4b748a5513ea0e1c29c8a3f144e0ad41a184150f321b8a07ec0d70e52035c1cc80210a56158407e857d024216f42f284b7025616f42518724825705842ce855f217e11b437f94f2824326b4256917281af04b409085670256035a096c0212b4a22dc2508c7e82570ebc3df412181ae008407e8121007228d41d78539115e295451f87ab0b7e20f418941218072485a07ec5310041035e01082930ace0e2429892e9024a1d8c3ce8c85069a1efc1b482d50d9a580c8c494e719910086010856702be0482010c12101ae00842438039012e03f4bbf8a5510c2134207ec9c310c203f4511412181ae0084243824b0072025c4ea886114b203f614b88b281af008406b812101fa048401c830b2a1258b2090c58b0ace0e24096843d0b4a04ac09080a90fdd03f607e81a70072035c2c5802108820fa443187ab0fde22bc1f2888881af0084243803901ae052c51595e914d5035e06b814b8ace0e24092843c81af025c04d858b007228ac4fc8343029e0e1c9918a390e525eca010c4ab0b12069401040a9907a3d341dd932f2a464a1c9b681c701ad00862438021015102f60608fc28153137c04b4021890e12ac05e802105a6025ca07803914aa02a42508a6114fe052c2b288ef03be218c24d87990f0229020a5c4ab0b1202f416980a9098a0eec181924b20324c141388605092e052c8c286bf0f2e2082054c039017a121c255802105a6162452a8097281e0eec0a18a4d0b4a1fbc41e80a911ae0c4e9218a6085a700e4a84975a804302f4010414d87760f0c7a6883d192a1c84a57837904be1bbc105917905a645ea05ec097090e096424384ab012e026c0a680bd09a200e404b940f13ea55f4abc89e4817b02f4243809700720c4cb558a54862702f40a684ab0072025c1f4831306fe22bc1a687ab107a0f7c4e585bf0936271a1efc3af111a0d8c499431380720c4a05ec487095608cc2c48039017a0dfc1a683df2a85053604b8487007216840a184b5029a13444308c0906cb150c6e8414d86ca025c2438399096a00e40a1857d013612aca07927f0a5a02a42b189ef2af22772054cb0b0776025c2d0901904e202a4377814904121eec0a68549289914b64f88c091bae277a1b2c4b5095616242438039012e14b4b558a31075e0d92296c4ab0a5a12ac01c8f310dc22712296c58900720eec5258a3526fa23321b2c039148a0d9451844b5890e025c25584b509bf0964268c03913a112d601c937d2eb512ae1258292894f00e4533448ba422289a243c2e30ace121c0afc58902bd10561da8589107a1c8c1efc68d14c10c2e01c8a2685c7128c01c894c852700e4534424b8b0e06962b3815fa726169207ec72900721c1a05eca350073013c01c80bd01fa057c2988539182a1544601415f849606941498f7b01fa02f4119815f0072013c60b855109363012125c1a50526057c01c804f05c6092c2b296f118450b8e79a829302be069401c804f16be12ac5b1429382be02f404b8a6d052503f601c804f2e62069405e927b0072013c04b815f05c63cd4851830b046629b414983af26be23d43f883471eae03f4b5b9463119e122a07ec1a5009e00e40af82e3017a49ec79a90a3012e29b414988f5068e162454f8c0f01fa2faa149c04f00720694615829315410c2e05e927b009e00e40af8f3521460b8c0d28fc50072013c39e42e38ac61594607424b834a0e047e241a5817a49ec01c804f0496069412580bd24f600e4027815f17f615945fe8589017e025c2d287ef0fe23d3441e8f571e6a2d5c8518e792d6e2fdc32c823314da501c5f9925d152212dc7968584849702f493d8039009e057c5fd856517fa025c5f8853514da240c54841a58a6214e45f9855117dd057e94d80bd894602f207ec3bb012e158c29a887305c622ea05ec039009e261a01cc09701fa0d3405e81a514da137c1258589075e22bc3d587ad0f6620f47ab87a924e21bbc01c8565295a518cb81852b0d9a3af4abf84b702be0fd488a40398946025c0d28a6d007226e2125c4a3012e069453689ba834b02f4253830b01fa0dfc1a6824b017e08cc2c381a5075e22bcaa187ab0f5a1a2c41e8f5724e21bbc1ef8565295a4bcc29585390cb21dbc807925d0d762b0c87e93eb1ff90f7e25380bd049608cc01c830b15b6154424d8ac88497128c185895a834b0c2c57440bd8072025c07e80bd14da128c0d28589075e0f2c1ef41a5894612d205ec039061603f41bf834d150e02f4ad488f4817b2bac91b8ad28073025c25388df01fa0dfc1a683cb009e168414080bd0b1222bcaa187ab0d1620f48e092710dde069437992ad0742134475e85bf00720f1c26f859d10ae171c20a80e925ba0d740488ff11ffa092c68c89648073129c0d286f309a23af42df80fd017a16241a6837f2a861a2c027809711be0a041d294a30cf61c2c354830b2e0200e2268c4a7012e03f405e8589069a0dfcaa1868b034a013c46f8281074a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22445019241169e0b4c1a3834d173e35dc5cb4891a8c21d7c41e9530874f22341d3889121010e9e906836f074e0f144568ba72b4e0d1ca808a0a915b1a342d988892b4e27ea448c0dd241a2f8c44686a90d1a54c42d988410ec251849068ba5140e1cc497388da911b48345d84889a8c254043af8347107a54c45d348678a5e219a442c3bb2c5121ce1a7968c90e3163c7bc927090df165c1dd92910359219e1a68129118d216612581d5038d20ce11a800706d11f2e6e58d090f1319c463b4781a74e156c37645898b6e537a2c3d63519e605ec6e141af8b0e06bc0c0817f19cd161e67c8e2102fa37122a8cff316e913de0a881531555137e1379592800f2444003419f807a00ecb22419b85d6067a003c871078220cc1cb887322ae066c0dd8553000e010c26f872909ee24d42f1813110cd13de43983c10376154c00380c9106649ec06b812d04964b4c0d244dfa4f620cc79a885909be13dc2a8858725a61e0226fc3c110e606ec41988590f963cd42c19157019a49ec25284df0b121d743c448599e6a21cc8ab83c10376154c003819b008649ec4198397126a178ca33951d10b204c414c909b0a86248c437487382ae0574584487190660e1a437d5cd04d9219e2a189230f6624da42cc3c1072e21640dd811706f521661e083970aa61dfc8ac476b872a510a336c66d01b61daa42bc12b069a071c0028849825a20860e18732903718fc1264817ab5642da403c0c109024734b174805a04a14e23fcc0c10cfe12023f9c45d0082101a3d3c43b0f4d1fc611b9592858f0f0c37f82c68fdf03343f0c59325951f7e0c795148b2316440a88e388043008452347cf8042557a3e5c021248d070e01081c28f67008447147a9804222b23d3c02126551e760108ad4868300841a0479b804256723ccc0212add1e5e01094d28f1300844be4781804226ba257c021095d1dae0108ba08e830084512473d804230ea392c02118611c7e0108c568e0f008464446f38042310a371c02118cd1b860108bc28dbf008465946dd8042323236dc02114a11b5e0108c6e8d7f008465f467980422b12336c021155119a60108a988c4f008455b45e5804231ea2e5c02118bd16f60108b5c8b5f008460545a580422fd22d0c0211839162e0108c1e8b1300844ba458780422e222c2c021146515f60108a5e8acf008451e45658042285a2b1c021167915860108bcc8aa300845eb453980422eb229ac021199914c60108c988a5b008457044f78042333a26fc021136513460108bda896b008464d44ad8042266a255c021180112a61dd859711a621043b6936d035a1bbcbc244a786c62c1c4ed8dca894701bc03084648943017c9e740df81be4b7c415449b81ce236a24bc1fb15d1121e0a18b0b0a8911061d796c4887b003c006883501e9105629f972087ef17341f4d10d05590f962cd908125d621921f0c5951ce90f7e2f6931483c3095ca9e937b03c2173411882a8871719fca964005804200121c3c0212f2d0da60108a5c8627163c1d7856d2e9a3d3441e9523265e4db494384f7092e1f3a185c06b22c90b9e2b896b285c70fe49d3871509c50b5e2ca909c85ab0eb41e987ab1e9a513a169d24310921d249b242b99a961f84223843b1e2d0ad6010871e855f008464b40ff81fe1aea14bcaa726d90a4e0108c5484e333545a28ca10c4e2e42136c0211675092e0108b8a846b008456f4233a8321c3a0efc021000a26c20e3c021183506960108bd882bf0084136414b804232c2096c021136104ae0108c788243008463e40fd8042334206bc02119a5025e7fc8300809f1a5c1f0403984ae0e6c9f3947e8043013c04b802101ae04ac119803910c2305201cc039004204b40af81a527721dac04b812b01ae00e40a58589025a24a41c8812101fa1ca42b38021110a0654091811f015220bc36d41a58072052c2c4812d12520084606415f81ae04ac11980211829052e01c812d01ae04ac1198021154230642c58929143a3042096c09701ae04ac09080fd0e5208cc01c856700422a7c6158c1716c6162c1c6892b110a303c0ca811d0246047ca7e80a90cf23012090c0d70256025c090802110c22b92090c03900420ae401c802101ae04842c4814b12520e440958233025a159c5488bf1110a4ee40ca8bef0246047c29c80a926ad052e01080390572025c09580d7004200e409085670dba2a4404d867b110a2d5c3349614825b2a5c4038bf2825700842508c2082432ff44038aa081fb030446040d780424f8201cc02100722862010c097004214ac07e812101ae04ac2bb8851025a4ba4092875f284e3d3441e86cd2b7e12dc11a84e709c6012c4379700825b035c09080210a5604ac42896028257035c090812b25d2025c07e80212a6a56844428861159d04ae8c4802081af048407e80d715de4ba40958cd9012e21844428ae6825708cc663412181fa035c01084a7071615942958039012e485c534853114aa14e451f876f105e218c43089d081fb035c01082e30a62072c2de894b277212a206bc0d701fa1ca404b8399077e0084295812102564ba429c875f107a069443097a1025a05340af814a829b205c64e412d812e21842c383990bca1ca404d83bf0a5604b40a6814b2e010696250917282bf15f41fc94e7011a53d417391c08297179405194fd29ce245c36b82550222) (ReplayFast.packedGroup 6 0x9ac1ed89650ada0e441e181090216029405d87bb012612ec1fc904d023604740cc876910764c9c7b2876f0cb21b348e2917b0bf6415435d412386ae47f41938d550556314c35b903904d9047e2b683910e2259ac41781250246047c33480a90b1525be0938c0c91a32cb43698b0e911f16f441bc18f23fa050c41b90d1181920de0c781430fdb049c6e445bd84521cb40ea835723fa49ec2d0d20d13ca29a450c89d114c20eec92188411eae49bc52590a914aa05440d880cd0212030484d957913e907ae0f5909b007e0432265c1f7216d09ae0ea91fd2506038c4b24229a4f60da20eac3c323c6075482e837106e60cd445a92150292033411483690e5a298453481b113a108a682e839904d608a407e872d244908a6135822901ae1cb466b422984d608a40ea905d06e60f0c1b88335029222d42c985a10e5a132c57145a183aa41741b988b507860dc419a81490452164c11a84cb877651ca135c22903aa41741b99215019a0f0c1b88335029222d41cc837d228a2344265826b036207548a2905d07320f0c1b8833506e622d490a822902920334265888f17250dae41c83d7170509ae5748a850cba3dcc4178837107a1e34921836b04d629da265ccd903622b9a114c1d520ba0dcc90a80cd07860dc419a8149116a0e648fe82290e5a30842658a9f036230aa265d1fd03aa41741b988b5153a47f4114872d1842075482e8373242a03341e18371066a05248a284cb16ca06c60d89268899747f4114872d1842075482e8373242a03341e183711ee620bc7a6883d23ee30a2114d1fd038d07564ba897b0786478c8fe905d06e20e641ca8333066a07fc10582a318a608a4999826d099607542d085bd184219747278e312436597a0eac34f1c66372c0ea812513e9132e62986b712f908a6629872d0ae2042c084803b2666024c7188fab1fe63ea48b885510f021b9c22d822915e22c3c5a28b3f13ca19744b7422984521fb44c486af1dc23bac2658de0931330840ea8b8e84533b1474c82291dcd25f6b2f8e3092f70f0c92249758536450a4b7c1251bb525961e190fa92af00cc31784ae8fdb2df40ea8c0c8df71fb437d8a0e92a304940948a4a8f2b3084092879485ef0d6417b494f8d5639424a5c6352c6525264a4842d08463c6a4a4cf1508723c8a392c6e90286175c4858dea83031c940c08e0d02ee34720c0c179030233d2392ce0f1d3e05d469045e58bca38a477d81751aa517962f28e1f02ee350a2f2c179030233ea0dac1b51eb11346ba28994877316942f286e322321c921d5c3ab0a720ee409043ab875e0eac26845318956172c38384b51ad214c22d7c1270b5d24560e1812c8d031a0448a4945870659ecb52494386aa499a347c70b0e5d015e347928921563d2402b88408153165c05449398c865e1c3234937957646c45d8493386a231fa497c92f1e1e1abc785492f8d561ab4784492da3de29d2329c653090510ce2199570925757241c183cd0f561eb47a6876128c22b348128bc492532bf434b8b42915f1154850404f915e013c64049219cfe34540bb8e048f8315543e0491794de2bd47a38b2491cf239c59148a78d0a229a17fc2ff05760d82489c4dd2819244685490a7080d22c64588f00920b11643234903a1763e32253c143094d23d66fc8e411c7e10e461c48ef86a20d2461948e786a20d1c58b48e39f12518246ed529012523261d688c891af060470046838d06235c0b7817d1c01235e687817319e523368da962108d123261c2943a91831a345f148bb968e2ccc43a8b16915f013c3488bb48c631f9485e45578aae18c2446c5711f0249aa444d0b902151e56610812914911e461d78f608ea71a7ca7880288d63070c07e465f8d52070c39744498d1e43a221ad573086710cc76b84491db110ce21984351dc116ceaeb875318e91226157920d0d521a8c64f8e50861b19741c783a9068e495a00dc01b082a4dd406e801b0f2a58fc0ac80e1019a1cac00388890f760c3433e849d1942328c51f8b790d622c9a186c795072a19f40869567288a094424e8ca30b262e1a00dd37501ba0384066963f0e56001c1e08889241a1aa435188af111a59fc29584890d1e006c060839507ba043412a8089011a116c0ab848106be19649f882510b66331c52a8c4f07220c3499345b38b1e2e1a00dc3b90b66006c525865f197116ce2d98a548037520c42088451eae1e4c9e28b91003649bc5b0401b8d1e006a2d9ccc70f222e1200dc58f0b661d7400d8b6b04a2363a244c1490d52336466490e914d232ec2b6858d0966049cb768c2911762e4c7b9882f0fba4a9424484fa9177030408691fd267a378a459c0e1050d22be457849d192122be9ba80e1019a1cac00383c11112163424e8ca1194628fc93183b90f2221045bc8f5701820e54993810d07ba1964902962e911348344598571241a2f8c4448bd1214e22ba444c889096614bc27e82d30e5648345f08ba52dda5d7245bc45b02190b4e90682d3178e4834459c88d115f12745dd48ad93fe49045a6488d8b361bb2444d20d178d0e9e1c1954285a70b4c446920d074e22b49688d5711120d1ca808a069113355c44489fa85a722341d388ad25a24834920819d25360b4c1a3834d17290b4e6ab88af174e0b4c5a548af915e44645cd82d3169122be5f282d316a522b69068bd5128a)) (q (ReplayFast.packedGroup 6 0x4945b0414d8dce1dba081c1230e5a0efc39580bb02060f243738b0d0ede042a081d0a9017a48340b481230e5a0efc39584bb24920dc416283dd026a0d7c12287810206169cbc5810102991dbe91d82970f760a547f187bc8dcf028c957867d8f7619f40144245a22a5aa4373414d82d2554c8768fad048904d67f191152d22169c18c4123877e1cac90680bd023a49ec05190a9024600f491d8029026a053432c85fb8e0a3954545966b198e2b9c62d8cd9062a23fa101d66b1941053605183bf247600f401490a9241a02f493d811d0ade1cb43c085bd01261dfc1be8181014a040415382ad040608ec2a884dd0e0a395454581910ebe20f4704814d1945060624084dd1ae9048e05e90a924f61c1408681810b4e042c2a084d508ea1cb407187bb077e1dfc1ed813500864834000896b09ba09146d2876f0e5617ec2018a8b06fa47ec597875f107a48344848f4d024517ee3828e55204213dc6ff848f1c09100e743824f8d563bc2122c4271051060608580e3021a1eec08a813500860efc854896b000215bc396872b017a49ac2ab8b1f0efe0f6c0c0847b1fc6138a0c0d0a9219a1e042708403048a191c0c0824f0bf6463444f8b47161e2c5c18a8b328bf717ec21a8c02849f262459f4245849e49941224829987237ea3b7d18d1f5245440f982468e8f23445a245bd9ff23fea2d1c95116c11686023810c8b3f37fc0b78dce852f01042d14103854e08dc08540dfa122299a05ec58b0e56483408186ef017a037c5738cc719b209c69b688470ee60faa06fc1030b1602f418f80df241a1bbc13882970b3d0c7e2dd9648852f02f413886a90b4247f41df81030b160a5c3b783dd0652408c12b81ed0e56097c34490ff063e0cac06f856d0b7a0e24377870f01c60a543c080110976046c049811d1a361d1c5a3476f8d5216848fe8103077e162c395876f0b7a0dcc1ca902304160ca438085bb1e66190c0f6882b0bf724bc1b582cf1dd61abc77745a182060efc0ff926d06e6408a1b5d1831d2d0a5e41b80de84e3162c06f856d017a16f490685fb1982335c4428ae281bf49ec2c580df0e5a298206fc58b24f61cac53391fd0d52037c2d040bda4f616f42c5872b02061bbc43980bd14ce29a49b688411eae49bc8548a4a817b21cc14b858b077e1cac08180bd19b209c48a28329290d09c635485bd0b161cac8fe857101be553c853864704e102f643982970b7a040c37780bd10824db41b58f73264e20a45c940bd8b163d5c7b993270cb242a42de926f017a2df2439c29724f6162c90681030dde27442cfcae90b3e162c395920d15ce3dcc9938a851053196405e42978b1616f490681030dde42a4396922519ae2b8c14b8cb48edf07dc8874747a6da29cc420470f854e3ed415540df8b1615c408183bf03fe0d5c93690f506e647cc3a280df10563ea4a6390a722a116f68fe85bd24f628622dec58b241a47f42de8a9c8bf71cb42c545bd82061bbc8fe858b0e5616f4614936d10823d5c3968c211ee6309a2ded1fd0b7a095c5b045bd8b161cb408185bd06520efc15380cd0552185c18f86ef23fa48a45b2869d072a4ef22dec58b0e56483408186ef23fa45143968c210b7a2d846148c210dde4db44148c268b7b2a7c53e8aa11ee6167e417883d1f39162e8fe81c704b208d406b927b06d2040c377936d10821d845c186b08867597c719426b8c2e075412394c703e64b7c87b41d58d6e1cba08fc1c7069e09b2081c1030386047c07e410382061cac90681d506ae47f41df8ae719b209ac1ca96bb290d09ae5a28c2703d655e45c841999dce1aac7744103a41a10cc081858b15d1040e08180a5077e10cc34591fd03aa0d5c2de888f0ada0e440cb875f0ed23d3441d8123055a0aac8378c5304be5cf439693db0e1e1964366878122f6191c14684030bf5048e06692fb265e42a4664410388661a2c8fe81d506ae16f4447856d241a0cf4135852b0a761504091810301c6167cbc59111123e0662081d20d02060aac8378c532142018c0cc459fa3fa075419e85bd0ada4834447826b0a7614ac09184330b171a343968ae284d7223c2ab902904d510ce2de888f0b3e1d1c219858b04d715bc0ea835704d61f0446e810c8b1710cc0ea85bd111e167c3a3826b021a4814823858a8867223c2de859f0e8e030421947478cb25104347c6ed0ab640a22cfc88f0f02167a219d1fd03aa0d5c2de888f04d642a4bc5856f241a07ac2c581990e5a1f0432388dd0865167e8fe81d506ae16f4447920d017a42a448f978b0e5a191c2c58d75017609ac0cc80930867042c21980cd19463d24563426b81c62834135458b911e42a4bc591fd03aa0d5c2de920d0a56066400680e3111209aa18dc573038506662b6833d024606645878a9d182a300c0a8807d10dd066619e812503325cbc53b8ad9158e01f42058dd92226347a0ccc1250ada2e0cbc18763166632443ac887282472ba461497831991047e091819901c607542de888f0d1e0964262835723fa0f0c1bc8299053a0cec18d8659023d0c6e2bb856d07221c2c35d8295022212ec0ad859f0abe240436681f7216e3d94a038839014a1d1a0ccc1d507b60f0c87781d507b60f0c0cc832105510666447868f0246038c1e182a30d6a0cec160829482470754b0091fd03aa0d5c62985bd111e1a3c09189650636) (q (ReplayFast.packedGroup 6 0x16642ce94ab260e42d47f58fe921725bac1af8361038616dc11b83bf072650b41bd91e92b6a0fe4ad54667864e01b411b86652d9e04640b28667064e01b408c81650cca5b3c7e690170852171c05187f08ccf218404a44ab8e7a172c57684aa8ccb3f6480b866708d2199419386bf8e0a39549a28ca28ccf405c193806d046e5274b6781690ce2535c45e87f7241a118432f853512d21aea332d017064e108421a823711791816047809500ca11822fdc43b1a6504d61ca93b722de179c09a45b1913e09b2119c29301ae08cc35f458b8b3a14f493994e72a7237a227ec3932edd0b5635e864b0dee2072144ce891f4e1c4a02bc56d2062015a0d8c289257e0c3489b80f703121ecc65c81b105aa2a04525834d0aea4b44853835d191601ec68481a1220a442a0d0c57510320684a53805f21050c361448189257e0eb42d8890685ab32e40c487b305aa07ec65d41b1831232e465d81b114960a240fd92be83631ecc0d882d58e5a4afa0d8c18919761ecc2b883af069a4bbc3328907226e31143d7859b20d20f143ac908f0a5606ec46d8149018a456c0c3418983621ecc396818885131cb43d9418983120a244c392bf0f66166c3678c27181a15c42c58a19228e3cd42958b611852530406a85930f562e6441e87dd078e1c8c0dd8149093e300c8538a810966123c27d42898f6606249068b990dce28649208c2916c21a5c2c9875d019a420cad34189a57e06c46138c0d0ad21ecc89b860514320a2461482d524822d84614818917310b569208b61184e0e14a888be90786490405f95a70cce0dcc32c8c95105e55da144d137184e4afc1c282d4836330840d88c29061a261c14480f3226d0c360d8927b03620a2489b8c21181a309c50c83911eee1d7c3b4883d10765b1c61441b1a57e06c489b83ad184e0e146108c0d0ad21ecc27e962716c2490416ac2d5130d06c695f8c21184e30342b484fd1e6a2d841868be925a206c454044fd8bf62862144cc21000e28646138391181a3ddc3af883d185206c454092d116722fa20d8cc2718523084606852f096613f45f487b30e620ef40d89137000e58fc00d8a190292261c1c893832c822d8419e8f9a8363309c6108c0d0a5e05442c784b324d206c442088432e261d0c144458b8b161b9c485458ba57e1b3c6138c0d0ad21d9c5b0858b11e25402367c3af1851181695f83ad0d52309c60686d10d9e15a41c288cf0dce261c3b38b610b162fa461487b52e1a3e7c94393270c0a1f42373c18f02861e022fdc1430bf5162e95f818f181a309c0a1876f28c22e643af87610ed23d3441e87ad10764c9c9c086590e8e5b94373952d0b162a023c0c781252a28623c0c7ed18191dbe95f8c27181a15a409389448dcf30a41d7858f29822d84aae87228bf7303495f94610ed220ec3b087ad0ebe3d340938383184e30849c090091ee659aca38874717322d8432c8be907865b940ff952d0b162a04b048a9d01ce03a484c823c8b172c2c2f18b0d226e513c4c34585984233543698cb489cf165c99144d582e64c8a200c3bf29b10f361e685a5070615921e6c37f071216121a0c7970682100412583cd0f5a1d840a5936306d1100615a8585071216921ffc0f11b260bc6068823484d703f448a826b05e204aa179c005038d0bc600281c7000a0d347c240238b3a008a162c59d01c251aa135c26b01f90a5e7e082f084d71ca429a425f829e0a4a122c0a109a908f634f91e10051085668387891b91079609280a71b9244e46b7418183020dc4936418183fe0d5c2c583c303020ccc033914523fa49b41b983990552075413581e5048e107c00f80e710624fb40b3418186ae4da20b5d2230349048e1ca8257228a05ac060823d04fd02ee05e83bf0176095c8a2812306be50b441a8b0d1989048e091842101764abc928914504ae0e5410a9205118505ae8a280bd06be0304ae84135a6321712091c0bb228a490412b8395077e1cac05e81352152048a09ac56f0a821f041bd813509ca4764907413587fe10043f5949f09cd048e90681348177483405e90a902d2048c2a080bb02d620a205dc3bf01760dcc1ee80bd27165ca4957835e82d7048c2a090a902d6428439683bf01760dcc1ee81230a8205ac0f485a7215202f490681690e0a1cac0c0810900761d3c1558fa9048a252447a8dfb22ba5afa122d04f21d906062a081e9053a06020f4c2430c8d06060808299019a01d48548705067a097c1bc920d0c460604586808706be419c0f4828c830314ac85481690e0a492408e84dd129206045458659031a59ac3aa8cc71e9a20f497d82f282d7048c2a090a92f1639242178d06824742a405d83730e5a1cac90680bd0246042c07185d5053a0914bc58135086a191c8d3816a848b42a4bd3416b8f8242a40b487050ade1084bc584351f5a139c08e8e551242040c35585fa82471f042b790a9017a48341df80bb06e60f7412e872d02460234121978b1c1204d20a6cf27085a3c8209ac1691051048ea94816906be226c8b08b0d005209540b580630c8e382440f410399ae488462c40bb817a42a438281230e5a0efc395920d0206469c833816922c204d405d87bb161a48ec0854135879215bc086923b052e0a5423f87bd0b12193a081c0bd21521c1409192130e5a0efc39581032e2a04340a684bb026a39543338dc91516) (ReplayFast.packedGroup 6 0xa64077438f878a031446c43678e161aa4968826a86971df433d92e2861f19ec1d294a30b02077c187859d29861b0c38694ef0dd50c3e0ef83a529464b3c75e85431246443c8818fdb1c2d080e1d2870b0d5209ac2c0820302ba055c547420384060e9433d812d061e1754074805f06964e9c04d87cf0a8e54621a5c70b0d5209ac1e29402862710c404d430f8e161aa48aa826a84070e94a51870b0d5209ac16581610b3a12dc80085bf040611b488383a10efa2c2c37f92ab0e190b56280854f09fd065e2b683910ec23d5c7ba8197264e157499642d189a64e22157c6ad1ca1080e0b082cb1bd22354abf41ad86aa22aa067c3af120e1eac41e834d0796165c977936d019e4c8a06cc347075e0e140eb95011f0e50a43c882d52a85033e0a486ef117e1e2a04dc0cf19420abc189809b16f2328c0d696f118c1033e0d6870b0e62080c4cf8ca3035a318406c80ce8137080c4cf830f158e328c7a38bbb05a2026c65042d1994606b46308203133e0c3c56382af248228fc1a58257171a0dbc1cd8c9505a10d2e420876d0f5a4a1c9b6932f2a46216c34580cd06123f841e18c3c861f080c4cf81ad06963182101cca3035a31841018a3f07060c3c79d8c9c861f06b46308203147e0e0c65182af06ce2b1c2cb971117760e3c5bc87270cfe32842b6830f2cea02943b68f4d235a0b463d582d118050e3e0d6866118c10d9e1018a3f194606b463083af055e0d9c5bc87670ada1c9c6504367835a31841018a3f19460abc3938ca106ce0ecc5dd4367855e1c9c65081ad18c2328c74781fb1805080e65181ad18c20ebc1578203193a03cc92196f11e762b1c4228b7906ce1e4c46592971775080e1578203158e166c6518593035a31841d78f350e4e49ac5bc8ca10a56530406a87ab0f5e2eec41e8759078e5c3c30187230376300c34581491ad2416c6458b27126a42a41b987450d7d080e65181ad18c23d1c3308bbb11be2de20d6c2af040606b2187cca3158e065c86d967484070abc101872b1941080e651870b040603dc157830f158e166c1e080072c7e28fc9c18b790ae249ac1c7882f107a0f4c5dd94032906431c0e543d3855e58fc6518eb7167230f21c7c2af061e2b1c2cd8203000e28fc935857127062de4b1f93270cb20e3c75b8fc30d7e031c4b0438f855e080c07b830f158e328c0038a3f27062de42cd926b264e19641c78f650d9a15c4b1f83c11776500c8638c910d7e520cb368841299e300a1c7c5712c7e001c1e0885d12263f0ca018484861f080c0798ca28407328c157899f04061224563872b19420f4c5dd83bf024602ec05e8b79191630f41c7865d0ad20c3ca5b43d3855e1cac650899f040612245638ca311fa015c93d8a3e84070abc0d6c72d1939036615780d918c249ec51f872d0e5642a464e8ca11916049cb3582030cba2de206cc1ad06962b1c1018b7901b2328a101cc8b055e49044038a3f0cb21a1c093820281b30e041d683d310c61eaa067c1ad0e722de41a58ac719220e04067969d01b22c9a0d6c1ad06962b1a0d6c4a9147e06b465144a9855e57e460190a925de32420d6c1ad19420d2c56382af1e8e2eec04d8b792de20c4e3938c9c835b0d2c56382af095232440aa8f47187a06b45dd8313193a29fc5bc434b855e15c4244920d193a2eec3938ca31942488c06a884116f219fc79a8739018244c451f88d326a2236c35f40cf86a2033c1c284b4819f32841a8834b019e1c9c51f83832d3a54ec647434b83861b7497787a8819f0d441e583bb0a321e2c9a980cf1e9a1eac1a54519a4820d445bc8381096b5a7464840cf933e0eec9a98f4d0f561dcc423969d24220e0461e8b790b2e4e040678bbb2a923dc458240d987960d34b288c03112e0362010c0210b5e1592256c4f31ced12ae8e6961a87674ec491141ad987a122456383ad035a0ecc255900910f6241c4568b7924823dc450844ab8f563d34b048c9087670f2c3c583ad070a5024b0441ad835a1eb4ae041ad875a075ca1a8385035a5a745bb8bff1ee257dc5db41ad8ada0e143b0819506a20cf408e83ad03ae50d45bc9203160a250c601416582ca199480b8667035a11a428c926a82cb0c9c80b8667035a11a433285130a3211ac03685311fda0ff4876816502b2171c2f1880282cb0c9c03690e702ca5d0c82580f902590c5e8a5912f278506b63339017035a3fc421a41ad9fe20abc0d686650b3a49aa0d6c4ab064e01b433281f502920cf436786ef0a3612d40d68aa5187e548c3b9884726d906b619e83170f3e1e8c3b08773095a0ecc2ca81ac895b16ac2b9856f15924dac56044ab864e01b429890e7046219940fa8149067a12ac85a8fe902ca1b3c00f86ef096a15544e38a43095a28822aad21306ba512438c44b58cf212d439e84ad8b2e493c81344ab864e01b42988fed0cca167425585552d4e12b22aad147241a251a255c32703ea05242aa8567000a12aa2b3d147147d15560038a3e8a63199c3329017064e01b419e950b0c42187c21a86cf0b3a056428f8555096e14c42b393af0f8222cc096456781ee0f042ce93af07b61f049e194210532077c36445318b3a16ac2e58707096a14c43d48d6906fe3cec13545318e7a12d41da85cb0e0e070c298819d2a02159a367c1650232147c2cc82ae8ccf1994193806d046e5b3c8eb86671fde)))) (q (q (ReplayFast.packedGroup 6 0x1cac0e142b9857211ac04d440b9d360f6e69d821d1d690dee55c815118e10d164998b3e82e305c40bc817519dd0d0e610834d18fd0d064a78e4e86371ab476343178386077a17bc31b0ae6077a174c2410c8d0b762f89044853b3f6440682a684b3102c04d4215872a49b41798125000a063c07b826d00f20852119c83d2446035a0f0c07904d907760c091f2837f026c03d8263000a063c07b8125037e33a489c8cda837f28bc6b383452215069e1d6875a81d332ec3698c28818f44d43d0404980921062048c52f18d100de50f89ac8047008c04d80e5006e02447ec80c7000e01240358d552c09031e1e98091006e008c04d87b70091024604880c52295024601b80230136024431f80c7081e104435480e5074215c429f912f01d2522423e846f0052032c2e392071d1e162ca9f870281d3008c04d853f0ae203a423584730a21031e011809b0c7e167407283c70e5a04b48a581bb0116143418b40918046026c01b841101ca44249da8091018e03a4096800506be16c2074c59d0ae214fc903912f08d62c5423985130abd031e0488023013600dc208859d08a6113c90393890e1a148c0a486a901ca069c063872d025a09ac002811f106609b47fa81c6818f1674011809b01ca452c9358043018e04b421394fd068204aa048c0370b3a0f1c28e4049a2ca51947ed4037809200dc074809102bf0c3c722409181ca0f1c0039145012103a6024803701ca0f1c1b0835f000e3a3c048c1b70a11012601b802301361aa4072804922960ff4062804308c653f429f812d04d61c2c048800506bd024609680050dd21ecc08f80211bd5012601d914a806f008c04d863f006e5a148a5403780920244b87802301360124048872d0b361aa431f86bb0e0a086407480e705460a74a63824d02be23c47658e590c1259fc22d88691cae372c01b8e5c82bf0f1c74795af037d0246382834302be3b2a024c0490046026c31f86bb0d361a64048835d1d1e4f1caed859b0c0606fe07283c7036e06fc151978927aa09220dbd3ab2816032a048c7050e5a001c39483592d2a057c0a187b3004237d2024c023013618fc35480e5078e4e9c1fc855b08de11841a58541010a022c13580290e161ccc00393af07b60784bc4402381ca0f1c210802301d206dc02485710e5a0d841ae85d10466024420c87050a8a4e2c83381dd0a2a23e4a539089008e0d2c795894a83bb1a6c31a92f0812308cc02481b70e5a0f1c1ae83610ba2166c01180e503ba141c048823f0c6a0964a4282e905ba35ec24f897885d355ec28a42dd836e012439683c706c20244119802306ba141c12c90d501ca174411f8239216210bc17b82dd05d20dec32a8401891e34ea17bc3c72b6a4b1a12cc0e521620bdc217825885ef039485885fb1cc502461e38421004603a402481b70e5a0d740ee83610ba2039417b82a3053a0b9412497890122010435a848085ef0f1c02482330a0e166c35d81bb0a0a0c64b3c4233acfe0126354826b0e16039409681b7004603a421083c705ee10047fe8ff11f665e2c1808435000e00142db81f706be08cc1248577096e07cc418804909d510d621a81b6880306dc2008434884f03940ef44018d5209ac072812d036e001419e80070e161084119857708021c14213440188421c2c0038233034e1004295812d1066071c2b6807b0863487c09291fe85ef1aa4135870b036e008c074842101ca0bdc21887050c920254048910b086a010400383590466421c23242f781d203941e3978b060216f41bc8373240a02548859489086a001c17b81f70466119625b9690886b039421a44318d5209ac0db80e5086210d60ef835c8863108498f800700ea0cf421084270b3a4b740a483691f4a071a213c70b0396057c21341b7836e03941a1872d093e13421a1c8572a1a0a4c1a181c6880312dc2ce8de90a3e55d498742338a6e152437481430f6600846f841b781ca06dc01180e908420254048804104663ff44d242339d82108c75f41b7804606dc21080e91ffa08ca0dbc0e908420f1cb3e91e5036e16f435d859d06e619ec0dd83dd2c9649ac399402380461084072840126ea1ca40e5978b02be1c14213c4210a8e102c3e78f2088030f1c200908110ad100607283c708020d7484081de8803008c210978b01ca0f1c1e9859b037e08cca05903687a71aa41d0c26b071f1c2c3994367a33a0a0a187c8ef11cd0c1695b8d41085e3bca12ccd33084634c2119cd2f085e3b0203ec07d013506f6234843501350536037916481cb4834430825902be1c14072854312463b92072c0e502160c3c19e920d0cbe0c1412c826b10c2039429a870502be001c1e381bd0ab61564b848149267a05349d383f90d6a5a4415586cd03ea0d9c1c8856d04650d9e2be8741092a1b6a0a6c09b23d622f42a3824302990c3e906830504b22184072865f0a6a1c140af83c7037a5c241ee8373116a10048e986b70216023404d8547029b1f3c0a64305a41a2082101c70b0d5209ac1e283a50b02077ca518203259e473c187910502ba1df4a1e83671262482c18286c520220cd419d928322e90d9e0ae800d0032473c1e283a50ab611cc58a81bf274a01ac02f90110dd617a41a5c465084e026a187c1df074a528c10192cf0e161aa413583c5061e156c2378367221e0e3c3be834b0efe044416081bf0676) (q (ReplayFast.packedGroup 6 0x1fac5e84827811a54ba412c3730ba92086249881f891e366217fc2ff06c5207649589f5139e5de450247f78fee342c21c8d108fef111c3fb481b9a1210ec72b4805abf23052401cd5b088e10ec2178f251e32438478f47f78876399a3f9c5750fe91fb61a889d12c1654023f5c38511010f56b048f4d0f560f54a60835115e11f4e714842f19f91f46493806f0d05107e20f8fd906651ef6913914923d63e623dad7590ebd1ea62cc91091fde3c4a3d3d50505fa56ac32246db86aa0bf2364c7051caa346c334464b8c96166c93583c5035606ec2a28157052919a636d8b328c97166c1e290810376055c170462b981e049c50d4449889228d226ac3af07061352303c6c91d9a10ec69a452d8a5a399c2118e708a5b10e42168e628a3b397472b862b1ae10c5e691930085af049417942b78a6601ec0c542b5837a013415c428188de25720e2d4790d9a3cd40d287a70e5204ac7278317050238c42ef870b0d5209ac42b96db03fe38ec10c9299023a0c0c15a83d50f361eac41e82d70cd214b428e8607056e07143258fe485af04b442b82d68f4f14d4252812c8f471ba401081431be11e863ed810a8f3f11b4b6447978d825562331cf65264e4ae43314789877e095c1ca906f0b8a5494ac38f9304fe0b94bb647818576545c0ff87d32a4e022c8a78f588eff028c3bed29514c60fd23b7c36f21f11da624784911b6d1d7672584f11c911d4e39480fc828b5914ac681448e8b03447a4430da26e0c3448547418786095c91d436786ce120239ec73d0e8213d427c8db88e834d2c6c3473d9b7a37042798d8c8e330c3c72c842f1a111c4e03a800a8e0f1adc1554441937e29ec2208a788e0703c435180d3051e367c4608bdc8dfb34442168d0c8def03dcaa846eb814202647e845d18f661742373c72718fd1b862118d968dbb097412b80ca8d8f1b1c38046dbacb22c5a36ac98519b11b3e67984f91a191b2622284371a611b1621584451a651b0e6d3840c846f08dc98c40ef81e203bc033963e8623016418888268d7f00342034699885a39ba33cd0a12db2042a004c37f001119be7308d1502ea3812333c88b0cce3bec27c8f068ccf13cc45846658a66259a324cd091cb605dc6fe4237846e08e40de46058c0a0ae2301d0b32c0a3d7a2ffcd9d22ea120a2fdd19922c64cc47e845e3a272501c0a145d18dd2345a2e7c4371a89172e45b91aa8b7f0d540ff85648b7b537434045b18cbe09aa2d7d3cb28c116768da920927520d2a2c5c8050c4d161e1c88f288b03488c370457d94c231fc6108cc1024a231a2bcc4512349131e26394548aef034ca1b44ad9d0212b470344af8872110c732442184da2164718407f884201fa225c421095d0fc621083f087e710841f9440d8842103204dc44b0135127e24f809a893b127404d443b8876026a21cc43901351116222809a8a6714cc04d442f885e026a216c42d013510ae215809a884b109404d44238846026a223c4470135110e221809a86370c6c76140b98172561a14ecff9053908f61e2823c87cb0f143a9413982720f922b9c0d1133910f621e95868acf10e44ab402d805a1e9a2b2c08d1035126e24d970e8aab0c5caed454f82025e22169c2d30cbd0f7e30a83de8763355c1d845318e4e0c5a291c5eb0fe5006e00d865e83871c9c0e142f785ee57f228fc2192b2914761bf8f7c8a37165c2e745198aea206401e8f688a234284b1182b88a1333046398b852de2332226ac5970ada2c4c26a96f48a0b294c3a88cc2886f10dc04d44779d8a1abc761447184c6390ca2943d387a61cd2149c369046a035c2cb82932e4e071a16fc505136909ee1158e02831f1c1450f8d8c80f701ec04d4171831e20ca064c6bb033226d2038d4dd0dfa1b0c95d846f25bd013602680c90c4217fc038810b0259056e7118f0302ee351a026c04d2342056c15181710d76066429a80718bf20134038862104623f6a0ccc519033108c62b8891082e31884406847725f2056c14c829f019201347f8844d046217e431085ff227a05c42ac850905be07cc13d943e85bf0af416f928e82e311dc238855f097a19cc41882df02e1056e06492f9046201347f886210bf23f5c0ad851b0a3a11c488d85110a3e16748c3855f243a07ca28fc51d01e211ec97c97431fe114762fc92f91fe203240ad851b089a18844068fd70c42147443e925d0906148c23694f28a3b01c404c934101e9146e2b884790a35056e7eb86210a3a056c406451d809a03247f892f90c4201c401480990a3a44c489e880c8a3b15c428dd743025914260388029161a028409685130abd032631085ff278603dc026862100e217e42848099005203249ea851b21da406c7ed451b897e1304185905e8193142423c8071013203243bd88308a331ab43578eec8a27188403885991fb5142631085ff0015141e8ae8cf88a0b1b5434889828a03021c040802889ff0a3c2bc44eb8e0a12de0818e54896b0184a4e882502cd05ce58682aa82e305cc0b885868953382404d44958022006404942af855e3932056c0ad2c6d122692881c324be240c337446ba59e3fea174c45d05d111260938c68835f599422488c082e706bc6f3817302ee33b2234c939057110fe231843f01351196310861506950c16182809a886b24340a8964e850b007c00c80f4817302e47ff8284884f) (ReplayFast.packedGroup 6 0x6420e2c00f001a00ec3ec419181ee06441ad8287038a1cca0c8c005071a0d6c07b82d71b9204fc825835b01ee0b5c1b2800506c637241ae82f3079a0da49e480a522720644b72875f07563d34443858a871b0df416b8dc886fb00f402193c286cb215c722435b850e1aa401083a086af05446fe41df9a562e0a0b6c2b90bce11a20b1c349155903ae1ad807904da2394003835b01d605a43ce8dfa81d703dc1ad81df01d6058c29e807a82c70d6c16987b30dd2394a075c35b00ea03dc1cb800706ca1c4c1be946706ae03ac0b6833102c60f3c00285d52ac90df603c835b04d90d961cb836522da001c1be823d1fd201bc03a8faf00f50df61ad800486cb0d6c07b81df22da3f241ad82d301660d9437483f506e2104403d4371aaea14921b2ce530f66539c03d435b80f610541ad800702d20b4c07b81cb22ba37ea1add72506a601ec03a921323e203dc00380b3001603b4882806b10210cc603a864902ea235a169c72b0e520a1e252853484d341bca958d54838b04b433d81c505160ffa11ed16d0fd241d2119c4b30a5e229210ac4bf1e25080e4c082d317b907de07c80c883c334dc2228ee083bb430c2de41d59fe255347fd41bf8c8e18ec7d841b981a636820c0c70506b505760a8886e81fb095c7d982a6816f03dc01083c5016e031447992d106e6072c07e849b053a392412c863f2d0902de05b8c271722299c0538887075e336205bc0b7190503f6010859b078a06ec0ab90812842535426b9146816f1cb4010c0fd04060d5c1198021030207fc0ee8729256a06e412e815d02ae00a40ea94c68043085407e82330406078405b81df000e0da409680210e5207dc0df82f283ef18fc9d383f90bc61f8c2ae846d2d2207dc35341bf8496029c0df421581fa02dc0038369042a04b2119c20301fa1cbc1cc926c840702dc07e800706d204b410a80b703be1084abe802083c302dc0ef81e12bce4a0421041e183c2579c12541e1816e04b407e800706d2029c1c6865903c21d943c692a9034a3d0c0c081ff26260aaa0f0c36905ae231207ec0d7016e04b40ef81c7025607841b481fb01fa0ebc39a8907110e1eac053883d0466092a0f0c0b70e6a07840d2812b0766080a0f0c12b016e077c0e3837f03c2215c01081ff078a3f9434582a9256a4f8c41241e1816e215c09680c505ae077c1b181e10f9508ce2fb816a83571af433140b7a5a206ac06b8021016e215c1b480e50466069409583830d2e217a119c3690dae15841c1888083574b4432f853523fa03940d2823306ae09b40d58021016e0da451b826901ba08f43f290070d3e0b042ad9249023a0a1c08680a50d6215b41c883e70eca092c81981c6850f444c0809028847b004414382552226151c1f1423381ca06ac9688021078a0f741b8826901ba08cc19881570d3e1eec1438255080a00f442a42338cbe14d401080b706d24b448fe80e5034a0f147cd86b104d203742b683dd06fa06ac1c7831f06ca401c34f823d03e6156c9a088270f9e151c1f28101201e19643888233105d0f962f287d3085e55ac6a2436580220d921c7c26901ba06ac3d283e502ae0d9604382868243163c1d78f3924e1008601081210e69008609085350cbe077c003814300424b44491836482430e3c2c881210e164b442a1438f824247f41c74591800e0e3c090c59101ee1d4c0904591825a070c07e45818776164229cc3c5035609a442580dd02ae0ee612a8286834f150427780f70d5214acad395f9253604cc93d80bf252a298c1be9743021a047483d836300ea116c22f86e9212e069c89b8ef91e1a159c6bf41a78dd2069c0a892bf1c490cfe1e887ab107a54042c086de8243077c0e3814b067e077c09081290772050c968878b0a5e0d921dcc121071e080e10180fc867f1aa413583b90a721aa413583b9029615a4369833e8a731c7c6b486f287731aa4135870b03be0ee2090c1df0e661e8c09688570d521c2c13583cd06d200840a18dcb06c604843cd911f032a15ac0a541218b4a1b8c31381211d12165c3af8f4d0a3650c429c47a38f46189c09087330cf63d1c0e247a38e6604b442b867b038a071c3cd837f07a21eac7a6823526c2035a2a1c7b30a86248c3d1481980d60d2a2bfc47b057111fe41f863b22a10e9629789a686b700dc72a40c5818a0d6cafc81de86b7001c06288572db5031600380c511e604e61b0815e818b001c1ce8139018a23ac1ad815e82730e748a6836f0b3606ec0888139074a420c1b98133106a3cd42bf800708fe4b4420a835b061e206a099c0bf2b4e04cc94a810d06de423c01e886489af47b41b7859b0aea5b8c40c8865048a3da209cd00b09ae04e223fc48108fe11b4b64940312d60d2a41ac83500c2465c9da8818906b166c85e81bb00be0dbc45c42d785ae0da2414c57122611906323863b0c8111e623c88948fc71aec0cc8534884b3b7476884251dc51c6e8599036890b41943f184848c1720b4398871b06de3e3a188c60b0d7a0c4231ec5b72b5918ee31d88290c7a20d442cc49f13692116685842f1cc50ade0a982b6906f10ec68948358bd618f42db95ad1067391c2118e48905318f424e477f8efe49ec63948059c9610ac72447eb956a053c617477fa536331c3bf8ca9199235a4402477f99924a6c9c5822f198e1fac56c8f5b0f561dfc75347eb81ca))) (q (ReplayFast.packedGroup 6 0x43b206acba516d6035462e45f786b617dc0a244d594aa31cc26a8ad88bf7582caea83d082230d6c7ef9529022200a22fbc36d079a19e22f1c9d10152299a07ecff101f912667358e630932365a2f0c28f17b9175630986408ba3054c0a789ca8b9f3a0c2168e728b7b12ec2a245b58abe431c08c85b1896a1f944eb45aba6ee4cf401e85a9878a055c43c4245848a39b2055c01f015614622d3ce5d0872395a122c4391d0902e68a682450fb102b605c80ac8b4b0fc40dd806b2db20f1c89491ca89ab0e3466484d5198d168635c8fb08b37418c3ff810a8b3335cc4da45978cc22e3a2c8c4e10a6d162e14685cd0b6915ee2928611079a284a2bcceb3043a34e22bac44b0c5e546a2b8c9b512e25bc44af456f8bd608c224ec49d10b113fe1ad8f90888b111421d85ce888b35042228ef486270aac1e684fe823f0c4c08f8e648ac716cc72a40058dd600122b0c8290009155e32580048aab1ea400245498d1e0012099c1330009151e3f980048a7314e400245438c1600120d3c1a7000915062bc80048a7f17ec002453d8dce0012077c0ef000914ee7ca80048a27144c0024415882a001228cc519000912d625a8004819f033c0024537a2c600120d0c1a1000902ee05d80048a6b35dc002451f8c620012274c88d000908c6118800489cf1f0400244e18aae001224dc49b0009135eb3f800485cf0b9c00244cb8ff60012263c8eb000912be46d80048943429c00244679aea0012231d1d5000910de3db800488575c3c0024421acc60012208d63f00090ffe9ba800487eb420400243f1a17a00121f3d14700090f96854800487c7420c00243d7a0d200121e9c6ed00090f3e7e88004879b166400243b98b4e00121d5c53b00090e862a08004873314fc002438f8ade00121c6c72700090e1e2cd800486fb1cb400243718e5600121b6c5ab00090da62d4800486cb15d4002435b8ae2001219fd26b00090c4e21584371cc50bce21584431ce10bc6457830b02150bb6002861b0ae24c34329828c842b001496f821485c3393c3578e4c85af20347ec82aa8567184c7f8830105550a5607b8e311c8e341c4508e3a828f051c92d42938d5a4aca143cd331a4e017430681fc84db00142b8860f21ba3cac350426b800a15c4307855084cf0014086845f08ba2232132d0490009097e66c86f918b50946002921306a6175a06fc0df031108a6114878a84971284832423580ca4592114c16903cb457470941c78f1605a43828666834b287c4aa8e26833f119c189419d90220012096cfd90695043e867840c8043194415440058042001448a872e81af018c40040c38436470c44f40a9870a139a017d3430491008606b8021046a030c354826b005e02a401082928153030c1e9800524f604b2017c0c307a6001409682290776030c1e986a904d60e442b6819d04960694420876d033e4a1c9979523295e1a2c06681c70cb259ac9ed9327021e00bc417883901520f5c9b541c7800a04b4a1287e2834b0e441c987611eae4d3c99380a50cb2120413382651c620db48cc82b306b248d20cfc76d265e51dc010866c833b030c354826b07a60e4c002812d0042444491780c1203d030e0108005018608d409680bd034a3d1c06b41718c2656b20b5c2b90297466468d41458d8a34d42178ed6827f123c2488ec7231636aa06eceab043a34c2011d209027d0086002812d0cbe14d401080dd004605c451683870d7225cc0ac8294804705c406e8023000a04b401083870a7a25cc74981590a1a1f9409ec1910a5904ae0c895de81bb00140968021070e0b1409e812b12e63a4c0ac80dd077104ae002812d004216c40a28369072203941d58857067e04aa09ec54900470014096802102e228b41c389731d26056406e8029032204f401184af0a6e39ec7328ffd023f108c7374023804604f4002812d02e200841c38e9301ba28b44b981590052064412a810d109e131c0a54023827a0084002812d02e2008c1c3897302b23a4c08f835901ca28b4107891505da56ac1369039216e4c6c170413d800a04b40b8802100460e1c74980dd145a25cc0ac80290322001c1b485b101ca04f427486cd1eca20bc41e816b01ad064602085a082e3047c01083610aaa008a0a2c02300420014096819d070d04fe7eb93a90379047e0118eb10185044e34c8e7a804700140968021018628b4011838712e63a4c0ac80dd0cf9030e00288488047008408f835f1c89001614381910d5203dc0618369000a044c010826b028a0e541c382d72ace59ac32c96dd00463e4a089c19101860b5c00280f71b920df409f8113028a397c0d295811ec608d20a2c00501860bcc1b480f703ca092a061c191000e030c17880f7286d030e0c8800701ee0a2c00280c32096561c0a2906500a2017c035806900ce05c40cf8303032203ac16985d11a1a34146798d17098a15ec306915903fa1e0c3c28fcf0f8a468c68784dd1a16108c2f083f0833f06440758007046a097c67941718322001416986e90af645648fd817106e20e1a0b8c19105a61ba42bd915909c2239415c84630995030e1438191077e00141cb905d02e258046aa80c306bd05c61438191077e00141cb905d0d5203dc0b8800b033e1fc415582a70d161adc128851f06b6239413581c70f324e8c3b687732bda211c943871e86b71d142b1417182e2) (q (ReplayFast.packedGroup 6 0xf34bc545bd897e16f2379c45f067d17de2a28112883b01542a2434f869e0d447258bf30a5e2fc21e4c0470a8a577c286868e865f0cbc1cc83ab2bd617da197c32f079205a486a84590a8a04f426d86da87930cbc0b483c91d4204f21e4c32f07921512197c047070e042c19787e487930ee43d083c9065f0464876420782d21bcc1d0813d07720d54126841d00da081c197834b02ce419c25d88f88de7043485986fd06961bcc06081ee8dfb05a485980c103de3f6437cc35504991bce379839900aa0d6c23986f902d20d5412681ff0f411be61c38557021606cc75d46f38a8a17de28685f706951bb622a845b08be1aa484b8e571cba35c47df8e588dd7124c6da46e7abea5a5a371d15d1fed1b7e1cc8fd88daf1d1c4ed8de48da71c4c67b46c5a0fe2dca35fc5131fb601bc19d423395624d3c3af8f4d046631448138adc846708cc9a98ace8d6343cc0a1458b8a2a162a07dccfd01f6362234cc3ad1f2d122e24585b326da3212245d301091629a234bd1eb03791a56b56852c803b007472a4693924a14c440b41b9861a06e2348d4e90b1506ae1c283af1fca164c34983d10d2a1e444e888930f5a50a43b08f5703551a3e37e842f088e39c22e8c68f0fd6246c2e895011f0e32aa347c153154605444e18ab10cfb5404567401d803a37ea11dc23b2f1e0aaa27bc4f7189a053c56b467b870e5aba2b0c4af098e15822d4c3c50b5206ea336c047009645322d1cdff085a380a285c7950a1619742d14663878205a2315c68d0d22282a174c00b0bbd09fe12f8cc6815b09fc07880c1015909fe056839502460efc12b952504fe0ba48b793b685d3095c1df950d22de4e7a13fc123077e02b412b95251cbe412c8a2823f2b161dac7d540ad872a02b40918fc304ae561c35c827f2ba2476c41185c4815b0e54078828512ba043400b80a1015a0df417482e68bbf05a44aa803705be38aa0edd51b1f8e076a076c06901d911de23b85df2256194c28686fc88ef01f431584768cbf561c83280ed24b61582329c13d0a8919469e180c88c57177c895813d021a011c20385bb20a6183e1dc90ec8bef11cc1e6810b00ce11e22efd64b0a5910e609e96d306c110164b6815d86a2265209ec13d0742145c1d0813d012a057468583ab074201fc21c96231a2105761d0813d075614ac26983b91d7a177c1be840509fe145c2fb8181095e26ec4b6895b132a0d440ae45f7874204f41dc8095254e4f0a2efc13d0bb30e8424e451780fa11de03d896c88d71a8c4158964827b0e84235813d077204249538832827b0e8423584770c8e145c09e91528a2f0ee408092a7069511de23b83a108d6145c080805f22a626440c886b90a59145e1dc810d254e11ac1d0807e88ef11ac1d083b9002212548a984bb00fd11ae1d0843b875619e220cc10b02120194b99412986c20c3c094842308723bf20f5c38f11da11bc3be416f8322101a094cef7085a3bca03fc845084610ec69940558a560e841cc8e4f0056023422f845b00aa01fc1b88363212e11da03fc6e900fe1abc775407f83321a2c03a874703120d3c03f801b226e04a432e86d323562df2094ccd9198e32e4943815102525954421407f86c611da02ac02b08be02341cc83a100aa1aec1c6837d0d161ba41b1909700fe0624764407fa12e05bc03f8cb918d232ec0fd92ef14960314567416f8efe331c52a8cc903f631ca03fd6ed190633641bf885e80ab00ac0468c2100aa0d3c59f4055874214ac1cc802b011a01541b885850dd2116c041807f06be02f41de835b090246ac79587bb0bfe0b04b8e407f81ee3be42ba8ea3235607aa02ac363212e015465a80c50fbe298202accb518fe30840948ae3118e1dfc3ef8a5280570e84086841900aa00ac0b78e4f074203dc03f92950f2a00b407b8ddd089a116452d8e491bc2145c718407f805601fc1b1830ba12e391203fc055021a042c04c839900365bf40b480bd0e7d0156015816f1c9e0e842fb807f034e45b41a0917100a9069e1b181a682f71ba42c28cf0805700ac683407fa52a1e54674405599d634dc357879480570e84235802b02de0e846e4817b1c8a08fc17085d8805708640b78e4f074238c42fb802b252a1e546e4402b8bbe00ac085839901ee0d041858e4900aa01fc3a58fcf07e60b8422c8e468bef04341d084188bb34a543ca450b92a218aa0d3d0971a1103a695f91371e920eb40748c2b001232f20b7c16f0742050c1cc81a70efd05be3548e4f01ee05bc675802d1bba113422c8ddf1bc2145c2858e3082df393c683837d0d5203dc0b7817b1bf63914016836306ba0c9c72380130a17494441844ef84020932235c10d083302fc0a14311843a38c2018c031085e344a018c0311ce50a0e1418d7b12f10b4602395df05a243b20ecc3b902564a9c0864031906e00c47738e692c463ff400683e52bbd00c62238d4f0062110c6ac403188320eac8e68d250bb2143467f850b1d0e140c1e684ef0c4a43b466e8ff1006234b46af80590f061de40ec82c90622358c869846a88335b64672914909263582179c419082e16dc35f41138bee182c850860f05e617dc30590a10c1e044a325ca151a9a0d72324cc8507d62aea31dc3850706295a2e8c5d1144518c61e1870e8c5f0e0c991462786c61a141b0460f8bee182c83188048c170f3419f44bb8976) (ReplayFast.packedGroup 6 0x154415787950b0a3792061cfa926b900e6002837d000a0efc10c803f07d216442308399009a00e4b3380c326ba0ab4837958309da4ed41b894f92b6a4f243a28978818700141b88219007e00141f4859108c20e64026803904d23eea01cc2190ce20ffc4eb83bf06b6120475e803b276a564c9ae923b1aaa1dbc36e837d22da0f74235819b22ba07347184005809a164401f821907d211841cc8005090200ec43593b52b260aac2518039225a259201cc361061e3b042488daa800b013410c83e9025e030c10b886b00be001417383c700720a4c1b9839f05521ad47dd4293807e08641f4859108c204bc026821700be560c10d84ed027a0a4c17f42299d5a123c75a4217843200fc1f4859108c204bc061804d027a1dbc10b8361057608a40478941052717bc38a86e4845308642c8803f07d211841cc812f042e0d8415580c3094644b42874217825e0aac3b7804d0b2200fc10c83e908c20e6410d95c32662560c3a091df061e0f1c11440c384320d8c061412f8b2200fc10c83e908c20e64026878b025e085c10c83e9009a018c1b1958312f9085e03184ed2b06085c17e966f0bde5c7cbcd8cde842f1d341b08139864e0072097c219009a018c9da83cf0ab6564c00784ed2b06164401f83e908c20e6409e80ed23160a6414f812f02720d84105821682730bf42f7864f223a1b9430f830f0a620c6c0818eca825f08641b190970865013601f821907d21644230812f009a02fcad395f924f64a6c40992010212450437689b70b124f32026c591007e08641f484610732039409781690106028c12a808901ee04f409c83bf06fa1c14324835f288e0a4c9c48481023621ac17586b11c62013414d81990cc713dc0818e1c809b01346c884911db21abc76d4293807e08641f4859108c204bc1cc812306fa109c0728169011203dc942858929223fcc3718e0b009a0a4c70c464982460df42138219027a543420e89b70b12524209cc219027204be10c8591014609540728089007e0fa42308399027a14ac03a83c3017a0b0409781c1090246ac4098055014a47a45f386630d761a2c2c3819306a21924388969d1fca5a5c4ea4649959e3f94b4e8cac832731a451a81930ebe31cc7a686488b0f161c6b28c828cc708641708662825f08641f4812f20710fde1f49038825f0f0c10c85910146095401f83e908c204f4105866b10d638c434083f70cee14541c686e927121aec14d812f27fa597a340c2190cd621ac105835b0aa202f41e18591007e08641f48461073204f4156910d0e622f9c340841c8cc70d14331466b841602f424085150d021cc2331ccb50dce29822c8c219007e14b41f4c3e90a4711742918095027a044a1f4c5910826198c15596cb0c2a0f0c1f4466390d612041e7855b0de6188635c86468b23179c866848110d6164403182ab107e18e4135459180761bcc04944138b9a09aa173c0051ea909e669984f11a7d097615583c305520de412e8f8b123107c63e88fda80fb0d6c146846d155d01362ba8ecf043e3aaa01fc1f1007e01f40268455067e144c81c404d807e01340f8803f067e144c68d425b86b6096a0f8c07d089e184c1ad821903e2096e1468f2b0cd6190a0f8c453089e079e2f38590809b0e647ec8d1a808b0d6c14686732c7500fe10c803f00fa1e443c6804d2be100fe10c807d0f220b9c0f385b7081e104c8e4804526620f3c2ae846f03e20ae401f808f23d209548e184d7057a046c544832302d107c631084552be101168e484810a6e4e24022846f03e207bc01482d91ada046c191866306c1079e10c807d0c8a1e44173835b051a17cc24090cd04f20db422a83991fb620340f38fd90d42096c6aa978c8d4317cc240821904f21a820f3c07d04320d6c3c882e70c8a0a342f98481219a0db41cc880d1fb6115413c91b503ce1a86aa782eb02164644b0241e7843217cc24086450182079c1b1837d07fe4cec35081990b3119161ad86448f230d6c309844f0bda0a34322c46d1e564cc41e7453f89c214fa173c07d05ce11541cc8fd9113d0b9e10c833f09c2144c44f853f00ca1144173958288870a3481f81ee80fb3fc403e82190886203caf8460781e2034c99d4443927e01f610c86130c8a17b422181711ffa184c18091c708363fc410c8607267204f48dc90b7214a17542dc8d3d071a127c249890b06fa340c10c83610a1e1a9c03e8d3a8887086487282190f1a110c8e6813d03c1110e7f882190f1a346a0f0c44303c11e36032878588a25b0a3bfc3711a7a1dfc7d0890a8eff161410c95f10ef245c41a04779a2d649442c441779bf605dc72544438886111c69a475d8eba3952144cc211682278c1448b2a8d97592c347430994ee2cfc365896c860f0c24183476b898613fa3b2c4c90f151d4e02e805b1c21041656c810515d11d2e03f85d50fed19765788b4513ca19749f44747a14212a239ec0d30e791d168ca896d0e6b55e44c34733835e3942364ca5b0d9119765a28b3f0cba2bc2397c5bb2a251cb6374890b1dd51cae0698db08c5718ac97e47298efe3af20f5c1eb017e15240894727823a1d6a38fcefb091e3c12389cdf32a011c466648ad914aa31cc1dd9500874f1dfc5678cad148a319418b8493074d1c2e1ad85330e160f341b6470b82263af20d0c1a1007a5af4b1c83f0897312f425c85448dfb))))) (q (q (q (ReplayFast.packedGroup 6 0x8a2094c041000a00fc0ce821902524c649818019001a0c2c15d95052bc20e740a041298d46045c0208005007e0d2c84f80b5021a2564055831b045a123c77440b58432466452d847b04e602d406081992ee64ca4ae280c8822f001468340d78432227c8ee8d02815701e44da4061800a00fc10c834b213e227c1fd919901820bb2020c219061e010401f8ec100c2123c7634061807e3b0400282192b22018422c84130bda04fc6814061843204fc44f404184320c3c002803f1d82123c7639079249a410444f400586b608640308041012a19c40029127094212d41f8404180c20e1c0028219007e0d6c1eb80ab00820e64044845f08b6035c00f9007275204a408b81b306c245041ff83c10e0a1a8c435862309020f3c33994a8836708641ad83d70732022406b8117070e16ac22d845f043606cc43580c107c653b44db41b3821212040d981c08253086420883f10e620d8443584892dbe086a06bc5b10a3d010624a864708ee147c020852c815708641ad806107ae001401f837d011e125432992d1058a024c3dd804109021884094408f86fa0d6c10c83d70a72117c22d93a906c21fe410d864523d2570c2db908480c30864047806103ce020c0558111000a00fc1ad80d710d61f6c07a81650a92423c898845b0cfe570c1be821f12fa0cf4111c7111951087e10c84c9292a40e206bc219011e018405581e7071a0444002803f02120df4b7380a501820854230853f08f61aec06b9038842b161c10c813d03260d44b058215159e5a749928bc0842b0d442c387112d3a1fb20f3c0ab04320014047912721be19c44eb803f01a636b46c284f91b6644b410f41118a4604ba06dce7b0d5a39fa055c2550432023c030803f0222085423083f9000a088c05580db0fb6079a134c62b009e0d4449540ab817e02ac4ae40db843200fc002808f042a0184088846107f2088c06d826904b6392a134c3f90432294c6538ad7179e049c81290390eda46643b084890a09036e0fa949509921ca45298ca715ae2f3c2b58127204a0edc06d876d0ee21d843c982910329096e2978cb4842b085412ac111055e00143514215842a088e10c8005224e00fc2cc86a3043f207c6d842158432023c030845b000a00fc0b2886b03cf364c2488e4882cb0a041e740618ca60182088c2190c8e0864291845f09d2059422f80050432148c047803f06b621ac1b684e7219a43fc99882770336020c06080af0f764c0c0f3816926ee044408b91b3042a085e98d83232182162210ac2fd06660ef41a78e4483cf086401f8005011e148c22f886b06b60db40b290ff03360304866931b0b120dc42648508833719c475e89d70e79059622f82190a46079a047c35b079a023c1b6412f8c6618e412d408f8432023c291803f08be20ca05ec2dd13ce4112047c60b043204f41cc803f0a5a4734b618063207101860898094808b00f41fe803b08523d74137943d0f3e120201cccb92d2e299a002c219000a00e4030808f008a116c0e64045811e001410c8061008a27348cc803907d2044c1fd85cd06c21aec28a820b2071023e002821900c201144e691990146039401c8041007e0fa410d8063012600a422d83fb0b9a1aec28a861f04160c3c04781690e3e199c39484d4811f12fc2aa404580c200e4002804104320fa40229153039a04ba022c0610146039401c80050082086401f83e908b60fe41fd8255008a10540cd82af017a0cf410b8109011e40e40b284c90e5231c410a8ca6842f0184002845b067e160c10c819b067a105405e803f07d2011415783f901ca00e443580bf0556059426483a718e208563898a52839b010424a81130126454c3a78b0d027a434c05f876f294a473417f419b817a001422d821909c2011403080a304aa0fec020803f07d2066c23d810912fa023e221808f053e188a0cdc21906b6120c097c0c1233225f205ec061000a00e410c83e9017a40e48cc84890e6102f6022800507f600e430f828d23821cc2022c06101460954002845b008200fc02284bf042a3e8c132404580c2028c12a800501ca08641f4804502d20f0c0478e31017a0c9cb2f40bd8432001403080a304aa0394022816907860fdc047ca5b285a4662022c21900c2028c12a800508b601041f4804510d60a8c15284672072296c15e81c0808b01840728039000a116c01f808f09921ca41fd83f904320fa414580bd07860a840618a5b2332030424491ad008a19642fe812f0ea6103424887c70f0e066a097c12f1db1066e96d81fd1b5104be7568e150446174205ec00508b600fc10c80610106028c12a83f907d202f415382572332030e7188d9109223b6410f8eac817b535c14d82c1066a139c35893fc811f00141fd821900c2028c12a83e906b6185c384828d1fe60f0c160846d0906413443580c10ede46643a6897c80c300e40028041043200fc04a9593011e523422d83fb055601842e684150f1613243188708807300140208219007202ec1be80bd080e030c04940bd800a086401c812306fa02f421380e5077e0fa41fd841502d21c1402682e10cc5013683b86890b124fda01cc3bf000a010410c803f012a564c047948d08b60df4030870f0a4a132475e4005843200fc1f4835b0b22118409e8399009a00141be803910d6017c17384811f9213b420883712b0a3adc8fe90c30b12) (q (ReplayFast.packedGroup 6 0x4ee1b88251121633c2055c0ab00f20dac115872c826b00741b8800500620e64030801d22da1c1410c813d004a035c06e8027213e0d7c1fd835b03961b9409a8e8d2b6a04ec3c492152a4a013489880ec82774c3417694d71e7a5812013c01d22da001410c813d004a00c41cc806101ae03741fd919914b60dc40e586e52cda1c1401382d9026a0efc7b7413581e21a8c174402787321c141b881cb000a009ca8680790d46177a036c21902d201b4196832720f6427c8cc8a5b06e20e54a0a40dd827a0e1c20883ff20a6462c18c90ed0ca1035e00280252be1007601280052be200c406b821900820d841cc80610f1600fc19391250039035e012800501ae346c06b80310732009410c813d000a037435d909f07720d84193831909860454b7f40dd80620fec1cc8219027a04ea06bc0d700c200c41fd8399043204f48cc80dd026a04ee2e682ed10020064261860e826b19fc01286ba81bb19fc01286bb004a00142e6860681af0e1c0028025007e00c4b348219027a035c0208361078a12bc0dd905309fd035e1c3803107f60014012803f2cd2086409e80d70cfe466484f836106320f1482981ba81af0094002835b04321aec2e680d7113e0d842639131095d035e8c5861b283a0fc2030c031004a086400280d706fa043406e847b0a721aec1b0806081bb0014018802501ae0df41fd8399071a0434052847b017e030435d85cd0429035e0028025007e00c4b34821901ba01041b080d701df0e1c2d440d780620374020821906c657e419e8399004a04f400280ef021a042c23d80c12332035c65a8a6106f62b8c1d6950081df00c406e804104320d8c012800501de49448cc40ef821a0cbc679827b1bed03760188399004a086409e800524a2042c8cc810d213e11ec20e83530e0a12dc06bc2191a36462c0cc4031804a001401f868e804b00c41be8024809f242c0689136804b086401880ef107e086401880ef009e438c3088615027a577c00790d52bd6194c1e68693004a001401f8d0306c20d8c17f849f2b6a3a346a682a920a6058439f8319020e4ce42488282809f086401880ef000a00fc03f4037891e108c6a84031806e08648b88647006201041b18025007e38c410e822926322f9c3984037843245c4323803100820d8c48280050e622f9c98c8141035e34ea018c2190c8e0e644828025000a00fc01889770e0a45c402780d708ca167480a8f6722d604ec1ff8ebd22ba037401b807919ed037620180ab1a01035e06e80d700f234fa06ec103006e01e469d86ab0365013e10c8647073200c44bb8705120a009400280f724a2042c7b380d70206013c1b894e081af38c475c8d3f11423b52027c005009e15e474c40318432191c002837100621de402a4031843204f40e4837101ba538401886470732072c06b8905004a001401f813502861dfc097901700f21b3c72a4135843204f4002835b000e45b4882848500161cd44bc412f843204f448585d71bc9037610c8135027a072401280051e6a050c3bf96210016175c6e440318432241401280051a0611948b58f110432191c4828005004a340c232916b0a6e11bc1f68399027a07241b880d701ba001c1cb91e3047a03b41de800b0061037610c813d0286142c6e440d78432191c1cc96c08063072c01b890b12aa38b2013c169043204f40e585070692058c6228c5d144e160462d4025804e035c10c933100620f7c0138025000a0432018c0270432001407786b90061009e32c85ed000a00fc10c812f120a191c32183df2082037424083990c224e3c8d4824f0182009c4bb85c5006e06bc6d7412f827a03bc8e6807e81df116409740dd8bda086448286470c860f7c24083990c22009c9c78977096d035e002821900621164097848107be46a4060802581ba02ac06e803f04321aa401280d701de3b6c77385ed2082123c77640d7800a00fc06b813e81df086499885f3000a00fc8e480ef03da466416c834b0c8e45ac1e7858906e205041b08d9d042e5bf2077c2192662001434381db120a45bc1e7846f0e6249442e2807901de0b7c1ff872a83b70864002803f06963b6452d8a89091e1244774933b054a1a8a012c6a901ba001401f82190c4a089444f834b1d6600948cc8a5b1f1a076c54440dd843204f40028d3901ba47348cc8a5b08b219fc13a8687113e0b940edc3d90e61037601f80051a6608641a580dd025e01fa06ec0dd080106ce354834b01ba38c4205972b043a08a206ec21922de410469c8eb30bda0c42027c219007e00141a5812f0d56001410c91710815009e1ad8f2b090200fc002834b028209b410c804106c60b241b0833d033a009c71880dd03b6098c2ff87312bba0e7c1a08e51009e4e3440e4027804e46a47c687308283001410c804106c60d841e182bb1ede00fc1a58141090246a414583031c620374a8d87b90d4a0a1c10e8e3a82830864002803f069645bc0a0810d2786410c7284141800a00fc0ce843f043201041b0836305760f0c1a585e721fe0cec829812986b611d408bc3b90abd010608b8041000a00fc09481e70282082c10481b307be38c411387e6836708640d941e7800a00fc10c80d70c3608240d9821901ae462c1ef8e3119c2089c2488ec083670d2c8cf909e82830f0c44f8d0312fe0aa42f68611221904a609486a3022e00fc09fc7e70442) (ReplayFast.packedGroup 6 0x2ec8e690bb00ea14ac05f95f92dce454c066804d048e0cf40748eeb085a3b7a05dc0dd25a2171cab1406980c2037418c82e100c2037404d83190082473440385cf21da58645c7404181ba0c6427f811301da026c03083ab027a140425d810900821aec0cc80690176041c1424069822601a4083c55709d5010606e84ff01da044c09e85010976137410c83ab098a0c6485d809b00c2041c07280bb00d20104724410782124a5414285570d461c1435480411caa2a2c6e78e771ce639c409285db0d7a0742076c09b00c21a3a06ec3b90225026e089843b0c7a05ba030c0dd0d7203740958113027a0184928824111050186089812b027a134c1dc84ff020e044c86a929502560eac2cd80dd0136018409e80ed0482153c6bd409b822604ac09e84d3077213fc04d81078216042425d850081370374089812b0756435494a813d0c6a134c1dc84ff00c2136c31283ef0a5603b403a85010a9e026c3e487dd11f214acaa086ef09b2052416a8b8481db076408940dd8256044c1d583b909a6037405d831909fe43b40df895d0036155c25b40dd822619041dc84d30632136c1d5861509fe1cc417b854305a207644ae81e90aae23c472240d98ed21bac77f40438086585c065405f80be206201dc0110076146206bc00703420eac398884d0e95032628685a4816b32dc640946114c902ae62592fa814728d46198c6915760f84641407d80de41ea038c6e11b3101b6296882d0226025438d978f047601b4b27842480db14b40df81130e7901a6034852d0ca615141dc84dd09a60c641708a6100da01c461081251ba610b46e7407189ba136c1aa82fb0e6101b60b484f70b4501a624e852d0a8a137494a4037806e096486f4037881200dc020868e806f10bc03080410d6e00da030c5f702260ee49538041021901361519328808317dc089813d0772010426984db09ba0134121824109fe554c1be82fd11060c643be825900c201b40348e3080db27d4aa58b7080d30bf423882cd059e35f46ed406186fa2fcc5ad822f08e101362168e4c8083102401f81010d2900fe204852d0d6e108c24c403195d22b642c786990062010401f869915d2224c24b80d9153a2ab40d68a852e9a20f4391927128da5d3a020ca77027a0d4433e4031822600c44e88365038612845738ad900822b3cb7695f91539010601881eb13a100c6018803f871a2b9a018c37d15761a640189501159e0e3c574885b032e1eb2018c37d1576044c19e835114ee023431f8565056a209a013d2ff075a06a2012c219212e069c03c87248047007468d802504320014011839921be3f6484f8361065204e2012c219000a008c1cc8fd90696042c086918b2cb5008e0de92e506b6144c7ec80712211007610c80050e5e170c2dd8023003a00948cc8a5b004e432c10882130dee02d4034810701921a1c3984027873608640138f7102bd009eb5d8360804b0d2c36f8468803b008c10c80050e5e427c1b183610652007401287310412419c2e485c30db24f1c0ee839f2a823f64bb496690051009600e8219000a1cbc84f85c90b86084c00b873104c20e7c190401d803a0012011c219000a1cbc2e185bb113e0d8c01183990e621b647c6802506963f6c00681ef1a35009610c814a80470864002872f02d6001410c872f113e0d8c00ec5c90b861cc434393c6800b086401f8005003a00940118027033a10fc0de85eb07fa00c407b95910c864c64020940506c201348cc8e3107b6018412e81ae80c30d841c383c50c4e1a7c0ab81610ed501361b0835b2a8a0f5c37b4031809a0014012801d007e009c0de843f07fa17ac10c8023263200c40208361057657e432194052b22135c0ce9251233238c4ae683db00c209a412d891901464b7c6604061800a086400e8027004600fcac881bd087e17ac98c9251233238c41ed86ab0af211ec086404d804e001400e803f087e0ff40de85eb0046009410c89b513761a34ac8931900823ad469d821d0e6238c48cc94111f19009e0118026806308641b1931d1a05008e00e835b06da086401f8005003a008c08983cd1d7a096428b8d0c804700741ad83d7000a007401f81bd0c6610fc2f5807d08e6162c146851507fa0674012835b0432128438086b7071a195c22185f506f20ddc1b9802305fe00c431395cd2056000440a87290452087413c4031837a4c0c80b9621124e042c39e872880470864681941f0045009600e835b07ae0df40268031000a007401f843f07fa00940ce843f04320dc4ac885f500c2086421f85eb0c86170498c90ff06e2248472a806d07b206bc2e282a92d920de419d81030dc61aac70d406d9242123c2f24061887e17ac10c931902d225dc929877e809b1054018c02504320df43234027a3760096002801d007e06f200ec03f000a00941a5801d06fa001401280310732007403083fb007e59a410c813d01ae0374036802701561c140268729211e3cd40769199213e457408b839706be0b6c1df9179041a18b208bc6a30da6177a026d057124e412ca6b820f242a0efc83786dd06e201340fb40aba3fa0d6c0a196d51f9204542398116804f001410c813d00c2007406b916d004e04d427e955906e202ac8c5800b025d02ae00e8219027a009c09a84fd2ab20dc40028025213e45b403080ab027604fc0cc879502f504fe002847b2785))) (q (ReplayFast.packedGroup 6 0x43400f81bd057244bc7ec85f10461013602480010c2a013499a8330809b014c00085e700ea0434085809900360134024801f08a64c5c337848f1bfe05d472c40538d720002024c0750216019c00d801f000200ac1cc8167023204a4086402d821a11ec00f839905e20d2c359826a8057007c20a810b021a019c00ac01f002711ec96640018026138400f80151c9a000422e85368003004c725810b021a341c0bb817d0002372200ac0131c96007c312802b021604346838099225e05dc0be80151b9100ae00984e1003e0234041802b1c921e1429b402b9c9e174c357801f01ee180422587cd101618a2009c01f01ee00b400982e11a0e393422d84551c8e39242b38019892235bc0808d92802700b4170801f00ea0e6400c84eb005a01d4085810d0132006c049804d2be21a2c00f8049089a00ac1f780a500aa0e841cc837d0e0a0e3472a85b304fe19a41c280130aca0bac19e95f90b3e3f94545848d04650066016810b021a026400d8093009a57c40248473003e00ac052805507420e6402983b9071a0da4043801901c643247174087803e0aec8fe801b009a03342a380f5032616fc152907d14ee0cec19e8595062e1bbc0434093821a007c016801b009200ac085809900aa0e640cc86bb01264ca404d91fd03fe007459f409b803e0e642754093803657c402984f71bf5014e37c8b3e8093042c0868099005a007c02a839900360d2c02f82f100923f647ee80f5033257c472a887f020500b600f845f08b2014c6838e471c9e03dc4a7802c80a7007c22f8d07003e117c22c8e4f1c8e042c08680990036013407b802d0bba0a5471d86a900a617b410c9040811f29a4a09822302a2178a043c08724525a7452c4087a61248a4b9f40719ea25a7200dc0e500361a8c399401b803e105403880ef0e0a39540498087071a039403880ef0036355c00f841502662a2c12f856d011e0294b06834701a9023e03880ef003e1054072810d2e86023c334409389ae007c060867f0b95021e00d801f082a039404380930182099c8c7409397a2324c5c240878036135c00f841500e203bc07290c90d6e1ad400280551666023444c9743273a02940708bd1170a536c040c1d305e9006e00f841500e203bc3828563003e105403880ef0e0a0df400d84b680e3007c04496a280d31a8c7d583c30ff9018e30686c280c3105400f402b803e11ec0158399065e17e4103404189f21824206403f851e2bfa00fc06902260da401f806301ba19e4281855f003e14040508060803f044c03186790756592c00f804109121ce439880c10822048c4ae4041822601a403186792b5a170400f85b70a0600fc04091351fe2592c7fe80870126091c0f9944702360474020837d06e210448d394eb050a066401f80690102018c89a8ff10bc10106031803f00d2020408986792c96075489a8ffd00e20104157964c808301a4031803f01023ff402085a680e3044c0348063007e02047fe86792c960754038836901ba140c2af83ab226a01d429586bb038611d42c38109019a026c6418039a5aa00e204dc11300d2070c2c3803f0102018c89a8ffd0d76196433c964b03aa026cb3589f514d21f84503409b807e01a40408063226a3ff435d865902263fc4b25833901ca026c0578e552cd60c1c513409b80c6044c0e186790756028a049c11300d2018c33c8071003e00fc04080870a060eacb25833d01260d64a23835502363db408e809b0cb202740e18587016a039405180af81ca2ac405740b58762161c0578c832cd628d2057c06900ea044c295875a813b044c034836900c619e406e803f0102021c281855f067a024c1ac964b003e511c08d83551eda047404d847500e244d47fe80750a56027407283b1055e31fcaea875a813b01c400f895d022601a40318679075600fc04091351fe23ff403a852b055e06343aa87571e9a20f43b080b5295e2b8a04dc03f00d2020403180c705ee1cc2049c11300d2018c33c95ad0b8201c42db83ab007e020489a8ffd0082121c967835d06fa0dc434481990b0a0912038c0631fe2044cb25803f00d202047fe83690672010490087f524f6204c32595a680d301043fb8063237a042a031c0411065018604e8108807f0184323804100c601a435b8093020201c401f96b48127018432386b900821202034c063008201fa031c17100c3044c0308477027a0104296841900ca203c08091e50126444c7fd914d1fe20abc00785b70b8240e4240865900d20df41b88063051101a6020852d1ff617f420c811308ee194c09e806901ea129c163830f06c2169a034c0410a5a10648f282af0226194c9688439061e1472031c37d06e2104421e868880c31fdc020c0ed02260104269854501ba15740c8814710fa11e403185bd015e140425c891d0a3e001403080690d7606640b98a75168624b44948f4880d301040c8811309a603740a3887d017e57ec2de80ed015e140482785f90b7216dc25c800521763ea435381c306fa073417e86d68083044c076807501ba064404d80610a5613fc18c80410a8a47340b788070b7602ec03481c306fa1aec05e80e90b0e43b408491530caa013458682a5048e1ac419e8b0b1f4614a40a48d79031627d43aa96971e9a2b3ca918b8081d30104034811301da018406e83190d761a2c1be81c30136064427f854502de) (q (ReplayFast.packedGroup 6 0xe1c53489e5149601e49c0835129721ebc5138759078a51f201ac0010066031401a805100a604f41cc80410f1605240a98055129a0004ac79501134d015600083872ebd014e01a8051006603141c68001132a25344dc958f2a0221444d3405180021012020c001027a14ac01980c5008225b201fc001027a14ac062896d007e0524020c041009b00044ca894d2d36269a020c00102b900fe000838703760f140c04035800200cc0628387012a0e3401a803f027a194c1b481bb25a203241ba836f06c20c3c18284ab0e4900fe0008035012a010401f878b006e14cc28b96231aa500fe0008095006601341658361061e00fc222404d800202540199621009a0144187857b21ca1112028c337121e1bfc84b90e308890136000809506c20d8c1e286850dfe438c180843e808300d4019804125a2000404a8361061e056c38584471a8901060008095037a1e2c299851722925b646ad849319c500d6019803509ad00fe35b90e501b100d6000838d012a031409e86530a1a11dc968815906c20c3c182872520ae47343d34033800215da018c001004b0094253402f80020d84187870502d2141c03c81a4805b00044ad402b9fe20dbc1b980970edd0086000857112c5007e0008dee8037022c0428028803300044dd40138026316a00ac4b30a5e133a009cbe11ee2309a000c02100c2004c00f80f71a0e020c000965d1fb2115c8b28e471c9a0abc1558567020235ba000c01f0026341c04680011c92006c6fd805b0032392c0158e4d0bce1ae487f8e5502f2010472287c7263608dc3c3801480570064725801b1bf63924000860123461f1c3c380270c9a1ad4989869d1caa186c00ac01500b238ea013ce49091e394200cce49003637ec02d80131a0e000400f83a105ba117c7238e4d004e054c3e18018804f3924013801f0026341c22f8e4d0c02006c6fd805b00420a2c0fe8e3b005612446c9402b803e004c683845f1c9a00041d082dd1c8e008407b8101054635bc1578566804f007c0098d0708be393400083a105ba391c3c18fcf0066006200dce49003e004c683808901060234010828b00c2000400d80f726ee05a40b38dc906060f0c16081c11c6200d401383a107720da416e845f0b6a391c72684750c0204242ba902f0d520abc3dc908b0d4a38ec81c81f8804f006c030816906063924010828b003e392c0138e45064e0cac71d875d00ba183408781fc804f006c0308013005a341a010c0610036007c013808d004200ac22f8e451c9600bc016c17f26ee3722015c01f004e02340108061003600b422d802b0fb600be7228e4b02f237ea016c027003600ac0808164805700ac410801f004e0234010800102124cc44be803100c23f6401f402b800200c472840218002007c01083d9004e02240158015263658c481c95c3151248fa015c01b14ee00841be837100c203dc01581510e522be459a889d13be2cc402b8b368057006c030802106fa06bc3518e0521561f6c0b48327051e2c0a010c02d00420e343514021805a0084015801f00260e3459f82af08be341a015c02d06c60e7c1b083030912008419e80610026000400d81c300561c542a3802f122e570c2fd82ff0f5e04743ac8183086a3942016c001005a00c635a86a2805b000432c8021005a0d8c1b083030056151c0268109014a014419e803122460a3a028cb0127b62762018c109014a006c03080310b1a395448b844100a236fc45184f109263662028c0611fb2392c14784f50c5e2762026c01b00c20cf4010802d06c60d84181802b0a8e00c40178101009a59740b2404d803601843ed800109924c4c7248049891e38142798e7e80632be458e8a710c760edc992402f8036042cbca810c8057004c000801f00a2020c0858d0f005623340358cf31a0a34342798062805b004c000801b005a042c086809908f603d402f806b22de5cb2016c363003e008419e80830a8e018400d801f0742088c53b89170b1a0544317808e8043000400f8027011200842449285002a4c6cb18903880430084013c0131a0d008639880010d72007c04480152c6240e4ae1933f04ea48ba00ac5c30009004e00f8415004e000435c80750216004c0718049002a009c03a810b0002004c07190dd1ca1005600d84351bf5004e013807500020134024810d003e005401080130216006c086809901ea00b400f83a10786179c15483790676184487f8701017e1eecbba953e804301d40868001009a009c00f863f266211ec14a4015800201d4085804d004e006c086809901ea0084b918049003e11ec00a802f0c7e1acc18787b10cdd00be013807502165c8c024826b039e19ba00ac001004e01d4085804d0036043404c80f5002a00862f3801b06fa109c05683bf1f720084b6440158002009c00a80750216006c086809901ea013423a835d06c208fc1dc83690abe1eec00f86370c7e179c08a84c10402443439b864d1d1a0aa200ac075002a0432013c075021a00042bf804d009201d4086810b0132000400d801f073211ec02f834b01ea3f7401383c306760de44b5402780ea042c00d810d000211ec02f801f07320d2c1788fdd1caa20342e085c3055e0e8402695f1019a196433484eb049200bc277837d04fa151c19e838d0b662a2c2e88587004e00c2026c075021a000400f804d00a60e6423d812c80a7) (ReplayFast.packedGroup 6 0x156c2a9847d09060fec05983b9004a1cc494c95dd28f244143cb92cf1fb61322012c3b9071a00040068017079a1e2c1c38553003e149c042877b0dd20c34256401f801a000419e83cd0f16007c0a88e010a5e024465d80a91971007e341922b070e2b3c2978e011d0245741aa9136802f156c00f93a70002007c00b802507720f341c38559005e2afc9bb8fdf08a21ad43bb402f8002005c012800d003e02142a98559077254a43f883cd0f160e1c1c686b5005e13243bb8705064a540c078402f879a154c2ac965d0a823f6c27185c305de23ea012c01f0aa615641dc855b05c61cc200fc01707720f3400f8746802f0ee40178017004a0ae41fc8001037a144c1e6878b070e5b642998e551b36034c3de915d01f6287a017c017079a06f415c83f9244d005e0008025079a1e2c00b972309920f3400b9723087e00bc006863f028900be2f58030802f0f342a98559005e0c7c8a784e3002e00c61fc8fb0802f0f34017800d0c7e489c00b402f800200941e6878b070e00bc1b08239006a00c431a863f082e1c1c39e4031a1c200c201ac5530ab2138c7b684e4806300041e68764805f00041e6878b004a00bc2a985590062175487084e30ab643ac9d34031800210fc2f583f9046e1994299882d100601ec7cc82de805f00041e68387001a18d431f8717082e1cf2016c0690555009e1c380d2804b0e1c1e6816906460c741958025004e0f3430986be804f00040128387079a2afc0ce847f0eed00961e68027004a0fe434b402787421b2a012c3cd070e154c2ac84e500fa067a006c37d0019008e000898f029e256a007c0010ce2275a006c00d082a00040168025001e009c01a878b006200bc022834b004608241058f71233e427c0294023805a009c0078025005e01140de813d00620aec01a83c3071a008c83e8333216640ac18f8fd32b7100be016800f005d00c60168025001e009c01881bd0572011488486c8806300b40128023071a04f4018402d800200940078671005a275c01f803b061500fe000800f0ce200b44eb878b004a0c3c0f2403b800200d41e191af2e2e51bcb2986c104a500b620a800c805700ac155402580020094006800f082a1e2c1b18361006a3dc40164025806a0d841e18363004a095c33f939e804b0004006800f082a1e2c0298079004a341a015cfd90eed0096000802329a2532c9e4400f806a10ac073800d070e0f4cb398437078e0e340138415004a00ac01d96df008e003c718965f007d003e0068387067e14ac01a967302920f4c011800e808f0e340128035078e10dc1c39673085600341e980e7082a00ac01d96df067e14ac0a48023067a01341b08035070e59cc1938027207200fe0118af128ae279201dc38d006a0f1c21b83872ce610ac00683d301ce1054012802b007e0cfa015c001004600d40db93d5008600ac14e8fdb00760dccad582fe807f4f0c01f402b8002009c00680230196532cb344025800200341c383d3006a10dc011867f06ce3a3c9da83630049009e00680118022113c22984e10d7214da00bc6b70eed004635b8026801f0144026400d8002003404a8035001e06f437e833e801f000400684e7012a00d435b82b3087e438c308861504ca135c000803504ba00aa006c001012a00d4329800d001e016c03f868f2b0e438c34d937e801f00040068653012a4b441b08718801b194c1e680350a1a59cc00080230ca614348528ff1001e04f404a80350022005c006960500d6015c07c896512da0c3c44f90e5103500460008ffd1506197c3fb400f80aa003c89a8ffd231d003e00080550ca6025402d807f001e0044801804728b101560008653012a003402a805b8d1e15bc03f40558002003400b80350ca6025407e8ff10a1a01ac1ba805700aa3912020c00100810116000803507863f640228abf029a0ac420f40459fb200d41e188a720fa1874363404180ca22e201dcfd91fba45944bf402b80020102011c001018a00d4011802b012a534401d83990222016c02284612b260fec88b405b80020254a448065081e4ed428a84808057008c20a805b006a008c1e6836503c21fdc347802b0a0643b40d1405b804600d435b82b300b301fc336856e8077000401180c5006a19c4a68803b2912019438688b909020dbc1b986b5055900ee000809507320f3425e84ff018a148402292df2901008e000803511be03143c58053000a170c01186b705ae00ec338852326ba1c34b56403b80a65cb403c802d805a000402c89948047000401a88df018a1e2c02980050b76016c01d80230ca65e2c0de405baa9e4e140f7405394ee0164591403b80021e2c01a88df018a19c4a6889d70076014c53b80d12e71014e000895300b2258a01dc03511be00142dd85c323d2000406294d1012a00ec89d93df08a2016a01dc001018a534409e80530076016eac980c280b30eb41ea40578ca600d41b0836325be01cc2874055806a0cf493a830e805f00043c5802f1175014e0008455012901061b0830f038d00d61be803509ae00ca01ac033018a00d451a8035027a1aa46348041072214f46414041824e15ac3da8194806b04f40208383006a2bfc59688e32d4900d60208035070604f4295807927020d44b4b87ab178e1e3c65d4041800200cc01a80410f1600041cc8095018a3e844f24041827a14ac0198035018a)))) (q (q (ReplayFast.packedGroup 6 0xed41b684a10a5601ec0c285930e41003e0008009190a0e346418365001e2fe49c58c6929721e2c250849e801f000418a91190f160f946344009801600041a3800f07ca0ea4181838d002e0d941b684a10a5601ec0048cbb19720e143ad9511023a2b3c8c981a106ba3422004c00b00f60d941b6852b068e0ea41c680091e6a007c6138b9123260e04393401f868e0ea400483850ad21d6c47b811d2326062200bc00f082a0d6c005807b071a3d441a3800f07ca0ea4181836d0a5632bc01c87ad002e007c525939b03f62df49458c0c803f002c1b6852b00f60d1c1c68f51195e1ebc3ac818b029e05243d68f5707521d6c08e800f07ca0c0c01c85692a024464a3189d114321b3426681bb1d1a4734723401799765404534400f8002002c181838d03961c1443a86d51caa0e141a38153001e2a2c93e939b0ada32ec5c9842107a614ac15b93d70eae4a2c614400f8002002c1c681cb0606054c1a386d510ea0d941b6852b2b8e1ebc3ac82b7030e0f4c08e8cbb23265bb4614400b80020f3400581cb06e2005a005c01706fa000400589b5003e003c00ec1512e91003e000801d0017002c0a883870041002e1e6800b094a13aa005c001079a0e1c6fd8abf0016000400b83cd070e2afc00793772dc245b430193c8803f007c66b837d002d007e00084a51375005e0008027003e00bc01980d1005a00ac1dd8017079a1e2c1c3815126a61dcc423802502d21c142688a1f1c4d009e000802700670004017802d003e00ac1dd8017079a1e2c9978773108e05440198035004a4ac201ac001079a0e1c0b4818e804b00342c192b528be0092019c001005a005c6ca83cd0f16007c0a88d83079a0e1c00593771b0205fc1dc8d9a80632dcc5c8968b16a100be000802f0056007c1e6878b02aa263c0798c58805f0004015801f079a1e2c1388001005a005c1e683870dde00bc2898337029a0e8c1608333078600c2017c033005e0524015801f2156000400f80d1208500ce01683b91b32000401683cd0f1613c46cd4031835e1caa017c001079a1e2c377802d002e0e1c01780330d4606bc069803109f236ea019d1af2546425a018c001070e1a8c0d780d31b1500be000801f002e0f341ab878a805b00041c3802f079a3f640168abf0f160ee4264402f800200b400b83cd070e2afc19b802f001a03c4066801f00560eec3c5932f1e9a1dcc3d58847242248a42d9887b120e2dac5f482572aa900be066802b003e0f349148f490d1a040a016c6ef019a00ac914801e80573214000802d002e007c01583cd0f1658244dd8e45069a30a43b68761005e19845c9402f801a0e344a18cd9023a1d446f68a68805b000400f83cd0f16054400b838702d23214b4c8c5c805700044dd84a519ad007e1c3801f15d10096000800d03fe0f0c1e6838725460ccc55f922c803f00041c38abb12b6005c1e6878b003e00862528ae2803f0e1c1e68105001a0e34573838507662a341e181ff003e40343778120803f2a741a68e44802f0ee400b401d870e256a00bc001070e009419e83cd0f1600741c68017132a01c44ad4017870e009400e838d0d520cf400b8ae7157606ac574401780020e1c012801d071a005c00f95ab001a0cf41e6878b02a253340688f4d0ee61eac423848b06aa0c346d08abf1c0d007e015801d00220e340168017079a44ec7ed965d00de007a00ec02d004a005c1e6801d0042184c12181f080430094016802b002e0f34010965d03e200040168387004a0cf41e6878b0b06187472a802f151645742d9862f020900be000802d0c32007400b83cd0f160d54018802f01b500c60008387004a005c19e83cd0f16096c2be8ae28043000428983cd070e0ae46e6913b046a3954157810304ba1c0a00ec731005a00ac1b18031003a1b64010401d803a170c010c00500020e1c184401d8e620bdc1e6838722762034b2e847b003a3e3407c80208063184c98d901305ed00b60008031037a10fc2f5802b002208dc1c383cd0f1600cc0b48abf0656002c01680691caa0b7c4514033800200c40de802b002200ca018c001070e00940158017067a0f343c58583006a00341c6808b00621324382831f1fa60d542569137009e4afc18b80de806300041c6800d079a0e1c2ad85530ab205a455f832b06aa1ddc01886e90d3647cc16186dd155d00d60008387079a1e2c01a816906561d7201ac0010067005c1e6878b099220ac00083cd0f1600bc0248e6e805f000412d84a5074900ae00083cd002e15141c3878b0056047c25495eb2bbe17ac23390b30b421322015c3cd006500961e68017004a15140158731001a00bc019c2f30a2100be1e68545005e090c3a3402f887e06f433695de80570f341c3884d071a1444036843e804b00bc1c68017005e0094006863f00661ad400683cd0eee00ac289831306aa00c2019c001070e154c82595871ed211ec9a6402f877200941e68387005e1cc47de847b10da4c44019913b1fb60b5c20d806f124205dc21a8cf68067000428987311f7a0e1c309824b055600ca017c001004a0d8c1ce934908f6464c09b8361079a0e1c398816d0c0a534426f80410bd243fc016819a804b000400b8025005e0f341c3816906562afc2ad855907721cc400683550dd20b0c33a8691006300043748387037100beaee9102804b000400b83cd0f16) (q (ReplayFast.packedGroup 6 0x6c1e589b5003a1e2c1d589bb12b6269c82192691e925bc442085730e6225e43b088772ec100760018001136a26ec00e895a8037000400d8995000600044dd89b50b261a34010895b25a20dc400389ad1372253401196e112f23dcc417883d29061c7486c898080470004010895b06e226e496889ad003e04f44d396ed23fa261a010c003000226d44dd868d250e211c3b983bb003e4d4c4d683990939007e005833e803700640008995000600044da801b12b6008cba4401b80060004003894d06e226e41c8898f030226d41f29359134d005e1aa8780802b000c275401380061d2a006c00d068900460068b3e801300343974003802a000c1be800918660044000800306fa31a4642838d1906004c00681cb2dda2fe429a835505762aec85689368027000c1be8a3500260df4001838d1905004e001837d002a1124004800306fa30cc00a801700021d443af883d071a000c1be8013057600341aa966b035a1964021848110a650349b440178ea21d7c1c6800900060df400b8c3300260aec00683551286509c36692610db60dbc0f18c8516e647d40538abb098e359a009c1430df61ba495f8dd48007002c0098002802b002c009c3d30029000e001801186b6128400a40038002004c0018017071a00340e5801f0042004453489d1004a5a2c50c8897140d004600580010042007c1c681cb06ca0db42a28011061a006c012cfb70ee9006e6148c0d0ad2574a008c39d269202cc006800306aa464c098801106ca006c3bd820504990086000800b0006007c34c838d0396004c1e58017001a299c66c8cb915ce0d941f5815110ce0db47a68c270a8a1eac1aa839d2326225c855801129824d2409880310d1603fa00fc0130006005c1c6801f14ce14ec29a80b6803f00041c680030026007c33d8149078a0fd406681cb002e00340108a4b0a6a1ba40d88e5280430f142b48d6910e21bbc0108a1906aa0aeca8b900d140e07d494995d3287227d2010c5350312574a00fca6919b232ec29a8fb71851004e0058003071a003400f802107a6004c66c8cbb035a54d461440218016007c00b8003071a00340098cd900f615b40d68c291f6e0d3465d84310a561082009c003001a004c0d683b303f600345cc95490cfe0e2c2b08a9c802700841d7800d000600241c687bf184e250c009811d1289008600b838300060e34006854b0ada19fc1c5856115ce5c44aa48be0803f00540058003071a003400883d3003e32ec66c81270ad616bc4648945067a2ba45f1849b03fe531a00fc00b07a6005c1c683af003e32e4bc88b7c803f0ebc008801700060e3400681270ad65184a8089450ece1efc3af833d17222d445b0942703fe146c36681b509362a12001c00b002e00241c68003002a0f4c513801f004215ac62e893d16d500866238c4916d215b449e401f801600541e98009071a003462281270ad6251462d8ba52a6a59ac12b979317d1005624f80168007002c00b836506da000c1cc849e8007002c010833d00120e3462d836518ba0f2c00f8c451ad22fa48c98131073a4d241b6800d0a8a004400186c50162006c01240038016000400a838d039600241b28c5d0e0a395437a836d0796007c2a2801118b631146b48be9232604c42b483af11c2003410c86a928a24954847865b0006006c40485ad1a2100560058001071a072c004836518ba005c3828e550de21bd41b683cb003e15140088021067a316c6228d6917d2464c08e8569075e238403a8077004a2daca60945124aa1eb4368865b0fae1cec00a87b907e500969a3800c804300040058009071a316c1b28c5d002e0f2c00f8c451ad22fa48c9811d075e0e141b6852b001a0f443ad87ad0f5e01ec7ab8759073227cc0c381cb0cb205248ae81bb2ce60ddc76980d4803f002c000836506da005c1e983ab271600dc03d88f106ba396468481c51151005e0008009131e00041be89950002005c00c8385003e00844d3894d29924daa00fc00b0002007c006837d0042005c1c684210756072c00c802500020ebc4a6895b03ae4d4c4c38f4d035a5d344bc402580022652010c00106fa26540008017001a007c00c838512b600844d385691f6e261c1aa8897073a0aec4c0934926de0294a3186cd24720be40408978804300049c580cf130d007e00089bb00020df44ca800b00020e3496883c507ea03340dd81490396005c00f802500020ebc00689a7129a21c43778020804b000400f838d25a2072c00b83e70a6a14ac4d396b1130d007e0058001075e0e3496881cb0b1e00341e283f5019a06ec0ab814920e2005c21083d30a5600dc00f92710dde00844a6870d01710086000856d0f7e261c1aa81ad2a2e40344bc87d51301007e0058001071e2104421883d0ec23d5c3ac874309f612c42a6855f28c602843668029003e25343a8968f2e9a04744c3894312f1007e336893a802f00041c689b880130df4004400f9baa0a5c4b7400980020c0c0048181001600040048995071a26e41c283a9060613441f289a7001e25341b2836d094226ec88c9511130e256c1ce9193034203249a481372296260400b834b07923cd41f887ef12f1005e005800106ca12841b680c903420162007c00107ca269ca808994801300041c68009190632140078a3510ea0e443c583e518d211247bb875f0ec620f43ac835b0016) (ReplayFast.packedGroup 4 0x840a4927d0045001e00e80058016000c00c800708220dc400291fd001200841e98011094a3082008c00300321ba44a88dd5094a1612004c00b2126050c01e804b07a6004a002c371000e004400280088023002c007c00300020f4c24e40098006050c374800912a2375406f85850712003c7bb95350ebe336493c8c5a801f32e462281df1975002637481431432309c5f481890ada003a002c0030032002c00083ff078210440338371000a0d6c00380110cba469c9d694d52756258400f40058002086400285c30012439c880401180020e4c7a08011000a16ec2e185c9057e4fbc04f401193ca00445a28b47162e2cb41c89358804b129400c402387a632d2010c49f00310076001873080371c2c72d401980160cfc0008023134e000c000801b00420e6400e80d7003226d4448894c8043000c0008021003a006c4da8181078a118c00c894d07063cea011c00300021762010c001000600844bc8f35003626d44dc894d0046269c9b5875f107a54c44dd4023800226e400e802112f23cd44a6856d00360eac09e89ad004619640129561130d0096000856d0a560f2c0d684d1131e0ea40a988f72c1a5c6436693ba8047000400183cb27b64c9cb3580a5107604943a4898720123e0c10140218002000c00d89b52de226ea00ec0030002))) (q (ReplayFast.packedGroup 3 0x23a2003c0d10b2a03ccbb18f52800300642528019000600040028ae31e6a165a000c0190006002c0008365000a009463f8ae301a20b4c075839719ae3d1c5ee849d077e0db41cc83dd0a56072c19e80aa800b0094001800b0002001463f8007001200441cf800f2c9a003475492d1078a19ec0108017282d0046001838107062e3c79a8a60801f002c001800518fe001c66b83af1fca0f440d787ad09961d845309461001e32d2004c003000a31fc0038c2106fe0d0c00484cb19ae06bc7f240098006002c5308c21000a0d0c092800906ba372c0a1801507a60eac00d40098002002c001800518fe0dfc968867b0f16) (q (ReplayFast.packedGroup 1 0x2f743b0911125722e3a004c003000e0dc463f40078032000c0008005000e2984571944f1e9a1eacb5040078002002400380188013000400289d10706) (ReplayFast.packedGroup 0 0x9400180070002001463f8a6115c6002466a8cd70032000cb3a8f470eda)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37829 : (runProg 6 (evenMask 217) (s37829,get4 s37829 0) p37829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  intro h12 h16 h24 h39 h60 h64 h76 h80 h88 h102 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u40 := (R (R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s37829 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3771,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z968,Z5108,Z968,Z968⟩,⟨Z1753,Z5612,Z1753,Z1753⟩,⟨(R u49 Z2578 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z173,(R (R Z4180 u60 60) u124 124),Z173,Z173⟩,⟨(R Z1143 u88 88),Z5216,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5749 u127 127),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2777 102),(R (R Z7471 u16 16) u80 80),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z380,(R (R Z4579 u60 60) u124 124),Z380,Z380⟩,⟨Z1359,Z5338,Z1359,Z1359⟩,⟨Z2214,Z6777,Z2214,Z2214⟩,⟨(R (R Z3046 u124 124) u127 127),Z7703,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4823 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1502 29),(R Z5493 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2365 109),(R (R Z7038 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3852,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z997,Z5128,Z997,Z997⟩,⟨Z1818,(R (R Z5647 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z7346,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4298,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1192,(R Z5246 u127 127),Z1192,Z1192⟩,⟨(R u40 (R u39 Z2038 39) 40),(R (R Z5786 u60 60) u124 124),(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,⟨(R Z2836 u103 103),Z7516,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z465,(R (R Z4698 u60 60) u124 124),Z465,Z465⟩,⟨Z1391,Z5369,Z1391,Z1391⟩,⟨Z2237,Z6799,Z2237,Z2237⟩,⟨(R (R Z3234 u61 61) u64 64),Z7780,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4866,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1534 93),Z5527,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,(R (R Z7079 u16 16) u80 80),Z2435,Z2435⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,Z5155,Z1031,Z1031⟩,⟨Z1834,Z5687,Z1834,Z1834⟩,⟨(R Z2675 u124 124),(R (R Z7417 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u102 Z289 102),Z4414,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1292 93),Z5270,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),(R (R Z5857 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),(R (R Z7634 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4731 u127 127),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1415,Z5413,Z1415,Z1415⟩,⟨Z2279,Z6829,Z2279,Z2279⟩,Z3331⟩,⟨⟨Z830,Z5060,Z830,Z830⟩,⟨(R u93 Z1582 93),Z5566,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),Z7156,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4040 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1091,(R (R Z5187 u60 60) u124 124),Z1091,Z1091⟩,⟨(R Z1865 u104 104),(R (R Z5714 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2755 u38 38),(R (R Z7440 u16 16) u80 80),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨Z331,(R (R Z4501 u60 60) u124 124),Z331,Z331⟩,⟨Z1342,(R Z5306 u127 127),Z1342,Z1342⟩,⟨Z2182,(R (R Z6736 u24 24) u88 88),Z2182,Z2182⟩,⟨Z2991,(R (R Z7667 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨Z557,Z4787,Z557,Z557⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z5440 u60 60) u124 124),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2329,Z6874,Z2329,Z2329⟩,Z3452⟩,⟨⟨Z922,Z5083,Z922,Z922⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5584 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z7232 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3794,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z979,Z5113,Z979,Z979⟩,⟨Z1765,Z5632,Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z180,Z4216,Z180,Z180⟩,⟨(R Z1147 u88 88),Z5230,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 (R u39 Z1978 39) 40),Z5769,(R u40 (R u39 Z1978 39) 40),(R u40 (R u39 Z1978 39) 40)⟩,⟨Z2782,(R (R Z7489 u24 24) u88 88),Z2782,Z2782⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4651,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1370,Z5346,Z1370,Z1370⟩,⟨Z2222,(R (R Z6782 u16 16) u80 80),Z2222,Z2222⟩,⟨(R Z3051 u127 127),Z7718,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u12 Z589 12),(R Z4837 u127 127),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u29 Z1506 29),Z5499,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),Z7061,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1004,Z5136,Z1004,Z1004⟩,⟨Z1822,(R (R (R Z5651 u60 60) u124 124) u127 127),Z1822,Z1822⟩,⟨(R Z2649 u60 60),Z7363,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z270 u38 38),Z4327,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1196 u88 88),Z5253,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z2048 40),(R (R Z5840 u60 60) u124 124),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2840,(R (R Z7567 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4710 u60 60) u124 124),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1395,Z5397,Z1395,Z1395⟩,⟨Z2241,Z6807,Z2241,Z2241⟩,⟨(R u128 Z3305 128),Z7828,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4887,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),Z5535,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u128 Z2473 128),(R (R Z7095 u24 24) u88 88),(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),Z5174,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1838,(R Z5692 u127 127),Z1838,Z1838⟩,⟨(R Z2680 u124 124),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u102 Z293 102),Z4442,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1307,Z5275,Z1307,Z1307⟩,⟨Z2151,(R (R (R Z5861 u60 60) u124 124) u127 127),Z2151,Z2151⟩,⟨(R u113 Z2939 113),(R (R Z7640 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z512,Z4761,Z512,Z512⟩,⟨(R u12 Z1421 12),Z5418,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6839,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3339⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5066,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1604 u127 127),Z5570,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2515 113),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1116 u24 24),(R (R (R Z5191 u60 60) u124 124) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1869 u104 104),(R (R Z5735 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2762,(R (R Z7448 u16 16) u80 80),Z2762,Z2762⟩⟩,⟨⟨Z343,(R Z4511 u127 127),Z343,Z343⟩,⟨Z1346,(R (R (R Z5311 u60 60) u124 124) u127 127),Z1346,Z1346⟩,⟨Z2186,(R (R Z6749 u16 16) u80 80),Z2186,Z2186⟩,⟨(R Z2995 u124 124),(R (R Z7674 u24 24) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z561 u76 76),Z4794,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1473 29),Z5447,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2335 45),Z6907,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3458⟩,⟨⟨Z929,(R Z5087 u127 127),Z929,Z929⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5595 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),Z7243,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z984,Z5117,Z984,Z984⟩,⟨Z1800,(R Z5637 u127 127),Z1800,Z1800⟩,⟨(R u113 Z2603 113),(R (R Z7320 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z189 u76 76),Z4238,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1169 u24 24),Z5236,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u40 (R u39 Z1984 39) 40),(R (R Z5776 u60 60) u124 124),(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,⟨(R u39 Z2797 39),(R (R Z7501 u24 24) u88 88),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4663 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,Z5350,Z1380,Z1380⟩,⟨Z2229,(R (R Z6787 u16 16) u80 80),Z2229,Z2229⟩,⟨(R (R Z3182 u61 61) u64 64),Z7734,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4847,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z5506 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2395 45),(R (R Z7069 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1017,Z5142,Z1017,Z1017⟩,⟨Z1826,Z5658,Z1826,Z1826⟩,⟨(R Z2654 u60 60),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z281,(R (R Z4358 u60 60) u124 124),Z281,Z281⟩,⟨Z1200,(R Z5257 u127 127),Z1200,Z1200⟩,⟨Z2083,(R (R Z5844 u60 60) u124 124),Z2083,Z2083⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7572 u24 24) u88 88),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z491,Z4716,Z491,Z491⟩,⟨Z1407,Z5404,Z1407,Z1407⟩,⟨(R u12 Z2249 12),(R (R Z6819 u24 24) u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨(R Z750 u13 13),(R (R Z4895 u60 60) u124 124),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1564 29),(R (R Z5539 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2497 49),(R (R Z7114 u24 24) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3617⟩⟩,⟨⟨⟨Z88,Z4007,Z88,Z88⟩,⟨Z1042,Z5178,Z1042,Z1042⟩,⟨Z1848,(R Z5697 u127 127),Z1848,Z1848⟩,⟨(R u113 Z2714 113),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4458 u60 60) u124 124),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1323,Z5296,Z1323,Z1323⟩,⟨Z2159,(R (R Z5866 u60 60) u124 124),Z2159,Z2159⟩,⟨Z2963,(R (R Z7648 u24 24) u88 88),Z2963,Z2963⟩⟩,⟨⟨(R u12 Z519 12),(R Z4767 u127 127),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u12 Z1430 12),(R (R Z5428 u60 60) u124 124),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6844,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3395⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5070 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5574 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4152,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1121 u24 24),Z5202,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u102 Z1956 102),Z5739,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2769,(R (R Z7455 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4542 u60 60) u124 124),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1350,(R (R Z5324 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2197,Z6761,Z2197,Z2197⟩,⟨Z3011,(R (R Z7683 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z568 12),(R Z4798 u127 127),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1485 93),Z5458,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6935 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3464⟩,⟨⟨Z933,Z5096,Z933,Z933⟩,⟨(R Z1733 u38 38),Z5601,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2554 113),Z7275,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R (R Z5124 u60 60) u124 124),Z989,Z989⟩,⟨(R Z1813 u103 103),(R Z5642 u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2613 113),(R (R Z7337 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4246,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1186,Z5242,Z1186,Z1186⟩,⟨(R u39 Z1996 39),Z5781,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2817,(R (R Z7507 u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z447 65),(R Z4670 u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1385,(R Z5362 u127 127),Z1385,Z1385⟩,⟨Z2233,Z6793,Z2233,Z2233⟩,⟨(R u128 Z3199 128),Z7750,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R Z696 u13 13),(R Z4858 u127 127),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1530 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1024,(R Z5147 u127 127),Z1024,Z1024⟩,⟨(R u40 Z1830 40),Z5666,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2666,(R (R Z7406 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨Z285,Z4404,Z285,Z285⟩,⟨Z1278,Z5264,Z1278,Z1278⟩,⟨(R u109 Z2115 109),(R (R Z5850 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u128 Z2877 128),(R (R Z7576 u24 24) u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z503,(R (R Z4724 u60 60) u124 124),Z503,Z503⟩,⟨Z1411,Z5408,Z1411,Z1411⟩,⟨(R u12 Z2260 12),(R (R Z6824 u24 24) u88 88),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3317⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z4901 u60 60) u124 124),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1568 29),Z5547,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),Z7138,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4035,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),(R Z5182 u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1858,(R (R Z5702 u60 60) u124 124),Z1858,Z1858⟩,⟨Z2734,(R (R Z7435 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u39 Z318 39),Z4470,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1335,(R (R Z5300 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2175,(R (R (R Z5872 u60 60) u124 124) u127 127),Z2175,Z2175⟩,⟨Z2979,(R (R Z7654 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z551,Z4780,Z551,Z551⟩,⟨Z1450,Z5436,Z1450,Z1450⟩,⟨(R u109 Z2318 109),Z6864,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3434⟩,⟨⟨Z907,Z5074,Z907,Z907⟩,⟨(R u128 Z1639 128),(R (R Z5578 u60 60) u124 124),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u49 Z2526 49),Z7206,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4174,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1138,Z5206,Z1138,Z1138⟩,⟨(R u102 Z1968 102),(R (R Z5744 u60 60) u124 124),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2773,(R (R Z7459 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u40 Z357 40),(R Z4551 u127 127),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1355,Z5334,Z1355,Z1355⟩,⟨Z2209,Z6768,Z2209,Z2209⟩,⟨Z3018,Z7694,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4810 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1493 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3489⟩,⟨⟨Z958,(R Z5101 u127 127),Z958,Z958⟩,⟨(R u102 Z1749 102),(R (R Z5605 u60 60) u124 124),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2558 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3773,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,Z5109,Z969,Z969⟩,⟨(R u102 Z1755 102),(R (R Z5614 u60 60) u124 124),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2579 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z174,(R Z4186 u127 127),Z174,Z174⟩,⟨(R Z1144 u88 88),Z5217,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5750 u60 60) u124 124),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2778,(R (R Z7474 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4580 u60 60) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1360,(R Z5339 u127 127),Z1360,Z1360⟩,⟨Z2217,(R (R Z6779 u16 16) u80 80),Z2217,Z2217⟩,⟨(R (R Z3047 u124 124) u127 127),Z7712,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4825 u127 127),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1503 29),Z5495,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,(R (R Z7053 u16 16) u80 80),Z2382,Z2382⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z998,Z5132,Z998,Z998⟩,⟨(R u40 Z1819 40),Z5648,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2626,Z7347,Z2626,Z2626⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4302 u60 60) u124 124),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1193,Z5247,Z1193,Z1193⟩,⟨(R u40 (R u39 Z2039 39) 40),(R (R (R Z5787 u60 60) u124 124) u127 127),(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7519,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z4699 u60 60) u124 124),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1392,(R (R Z5370 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2238,Z6800,Z2238,Z2238⟩,⟨(R (R Z3235 u61 61) u64 64),Z7785,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z4867 u127 127),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1535 93),Z5528,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u40 Z2446 40),(R (R Z7083 u24 24) u88 88),(R u40 Z2446 40),(R u40 Z2446 40)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1035,(R Z5156 u127 127),Z1035,Z1035⟩,⟨(R u40 Z1835 40),Z5688,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2676 u124 124),(R (R Z7419 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z290,(R Z4418 u127 127),Z290,Z290⟩,⟨(R u93 Z1293 93),Z5271,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,Z5858,Z2133,Z2133⟩,⟨(R u113 Z2927 113),(R (R Z7637 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z508 u76 76),Z4754,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u12 Z1416 12),(R Z5414 u127 127),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6830,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3333⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5061,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z5567,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4043,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,Z5188,Z1095,Z1095⟩,⟨(R Z1866 u104 104),(R Z5716 u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2757 u38 38),(R (R Z7444 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z332,(R (R Z4502 u60 60) u124 124),Z332,Z332⟩,⟨Z1343,(R (R Z5307 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2183,Z6741,Z2183,Z2183⟩,⟨Z2992,(R (R Z7669 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z558,Z4788,Z558,Z558⟩,⟨(R (R Z1465 u76 76) u124 124),Z5441,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2330 45),Z6875,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3454⟩,⟨⟨Z923,Z5084,Z923,Z923⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z7234 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z980,(R Z5114 u127 127),Z980,Z980⟩,⟨(R u39 Z1770 39),Z5633,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2590 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z183,Z4226,Z183,Z183⟩,⟨Z1148,Z5231,Z1148,Z1148⟩,⟨(R u40 (R u39 Z1980 39) 40),(R (R Z5771 u60 60) u124 124),(R u40 (R u39 Z1980 39) 40),(R u40 (R u39 Z1980 39) 40)⟩,⟨Z2787,Z7490,Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4654,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1374,Z5347,Z1374,Z1374⟩,⟨Z2223,(R (R Z6783 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3158,Z7719,Z3158,Z3158⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4838,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z7064,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,(R Z5137 u127 127),Z1005,Z1005⟩,⟨(R u40 Z1823 40),(R Z5652 u127 127),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2650 u60 60),Z7393,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z275,Z4331,Z275,Z275⟩,⟨(R Z1197 u88 88),Z5254,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2049 40),Z5841,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u40 Z2843 40),(R (R Z7568 u24 24) u88 88),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z476,(R (R Z4711 u60 60) u124 124),Z476,Z476⟩,⟨Z1396,Z5399,Z1396,Z1396⟩,⟨Z2242,Z6812,Z2242,Z2242⟩,(R u128 Z3306 128)⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4888 u127 127),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),Z5536,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7107 u24 24) u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3963 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1039,(R (R Z5175 u60 60) u124 124),Z1039,Z1039⟩,⟨Z1842,Z5693,Z1842,Z1842⟩,⟨(R u49 Z2682 49),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z294,Z4443,Z294,Z294⟩,⟨Z1315,Z5292,Z1315,Z1315⟩,⟨Z2152,(R Z5862 u127 127),Z2152,Z2152⟩,⟨(R Z2942 u125 125),(R (R Z7641 u24 24) u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u12 Z513 12),Z4764,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1424,Z5419,Z1424,Z1424⟩,⟨(R u45 Z2297 45),Z6841,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3352⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5067,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,(R Z5571 u127 127),Z1606,Z1606⟩,⟨(R u113 Z2516 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4134,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1117 u24 24),(R Z5192 u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1870 u104 104),Z5736,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u102 Z2763 102),(R (R Z7449 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z347,Z4527,Z347,Z347⟩,⟨Z1347,(R Z5312 u127 127),Z1347,Z1347⟩,⟨Z2187,(R (R Z6752 u24 24) u88 88),Z2187,Z2187⟩,⟨(R Z2996 u124 124),(R (R Z7675 u24 24) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4795,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1474 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2336 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3460⟩,⟨⟨Z930,Z5089,Z930,Z930⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5596,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z7245,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,Z5120,Z985,Z985⟩,⟨Z1801,Z5639,Z1801,Z1801⟩,⟨(R u113 Z2604 113),(R (R Z7332 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4241 u60 60) u124 124),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1170 u24 24),Z5237,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u40 (R u39 Z1987 39) 40),(R Z5778 u127 127),(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,⟨(R u39 Z2801 39),(R (R Z7503 u24 24) u88 88),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4664 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,(R Z5351 u127 127),Z1381,Z1381⟩,⟨Z2230,(R (R Z6788 u16 16) u80 80),Z2230,Z2230⟩,⟨(R Z3183 u61 61),Z7735,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4852,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1527 93),(R (R (R Z5507 u60 60) u124 124) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1018,Z5143,Z1018,Z1018⟩,⟨Z1827,(R (R Z5660 u60 60) u124 124),Z1827,Z1827⟩,⟨Z2660,(R (R Z7400 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4359 u60 60) u124 124),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1254,Z5261,Z1254,Z1254⟩,⟨(R u45 Z2084 45),(R Z5846 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2867,(R (R Z7573 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z492,(R Z4718 u127 127),Z492,Z492⟩,⟨Z1408,(R (R Z5405 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u12 Z2251 12),(R (R Z6820 u24 24) u88 88),(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z767,(R Z4897 u127 127),Z767,Z767⟩,⟨(R u29 Z1565 29),Z5540,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2502 49),(R (R Z7116 u24 24) u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4011,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),Z5179,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1852,Z5698,Z1852,Z1852⟩,⟨(R u113 Z2719 113),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4459 u60 60) u124 124),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1327,(R Z5297 u127 127),Z1327,Z1327⟩,⟨Z2164,(R (R (R Z5867 u60 60) u124 124) u127 127),Z2164,Z2164⟩,⟨Z2965,(R (R Z7649 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u12 Z522 12),Z4768,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1440,Z5429,Z1440,Z1440⟩,⟨(R u109 Z2313 109),Z6849,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3412⟩,⟨⟨Z883,Z5071,Z883,Z883⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5575,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3706⟩⟩,⟨⟨⟨Z139,Z4162,Z139,Z139⟩,⟨Z1127,Z5203,Z1127,Z1127⟩,⟨(R u102 Z1957 102),(R (R Z5740 u60 60) u124 124),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2770 102),(R (R Z7456 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4543 u60 60) u124 124),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1352,(R Z5326 u127 127),Z1352,Z1352⟩,⟨Z2198,(R (R Z6764 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3012,Z7688,Z3012,Z3012⟩⟩,⟨⟨(R u12 Z569 12),Z4806,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1486 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3465⟩,⟨⟨Z934,Z5097,Z934,Z934⟩,⟨(R Z1735 u38 38),Z5602,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2555 113),Z7284,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3843,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z991,Z5125,Z991,Z991⟩,⟨(R Z1814 u103 103),(R (R Z5644 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z7338 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4250 u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1187,Z5243,Z1187,Z1187⟩,⟨(R u40 (R u39 Z2035 39) 40),(R Z5782 u127 127),(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,⟨Z2820,(R (R Z7508 u24 24) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R Z455 u77 77),(R Z4671 u127 127),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1388,Z5366,Z1388,Z1388⟩,⟨Z2234,(R (R Z6794 u24 24) u88 88),Z2234,Z2234⟩,⟨(R Z3209 u125 125),Z7757,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z714,Z4863,Z714,Z714⟩,⟨(R u93 Z1531 93),(R Z5520 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,Z5151,Z1025,Z1025⟩,⟨(R u40 Z1831 40),Z5667,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2667,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z2667,Z2667⟩⟩,⟨⟨(R u102 Z286 102),Z4406,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u93 Z1281 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),(R (R (R Z5851 u60 60) u124 124) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7582,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z504,(R (R (R Z4726 u60 60) u124 124) u127 127),Z504,Z504⟩,⟨Z1412,(R (R Z5409 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2269,(R (R Z6825 u24 24) u88 88),Z2269,Z2269⟩,Z3318⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R (R Z4902 u60 60) u124 124) u127 127),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1569 29),(R (R Z5548 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2508 113),Z7141,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4036,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),Z5183,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1859,(R (R Z5705 u60 60) u124 124),Z1859,Z1859⟩,⟨Z2743,(R (R Z7437 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨(R u39 Z320 39),Z4486,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1336,Z5301,Z1336,Z1336⟩,⟨Z2176,(R (R Z6716 u16 16) u80 80),Z2176,Z2176⟩,⟨Z2982,(R (R Z7655 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z554,(R (R Z4781 u60 60) u124 124),Z554,Z554⟩,⟨(R Z1460 u76 76),Z5437,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2319 109),Z6865,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3437⟩,⟨⟨Z908,Z5075,Z908,Z908⟩,⟨(R u128 Z1645 128),(R Z5580 u127 127),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u49 Z2527 49),Z7210,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4176,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1139,(R Z5207 u127 127),Z1139,Z1139⟩,⟨(R u102 Z1969 102),Z5745,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2774 102),(R (R Z7468 u16 16) u80 80),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u40 Z360 40),Z4576,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1356,Z5335,Z1356,Z1356⟩,⟨Z2211,Z6770,Z2211,Z2211⟩,⟨(R Z3023 u60 60),Z7698,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z579 12),Z4811,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5488,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u109 Z2362 109),(R (R Z6973 u24 24) u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3491⟩,⟨⟨Z960,Z5103,Z960,Z960⟩,⟨(R u102 Z1750 102),Z5606,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2574,(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),Z2574,Z2574⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3774,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z970,Z5111,Z970,Z970⟩,⟨(R u102 Z1756 102),Z5615,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2586 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z177,Z4198,Z177,Z177⟩,⟨(R Z1145 u88 88),(R (R Z5219 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u102 Z1975 102),(R (R (R Z5751 u60 60) u124 124) u127 127),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2779 102),(R (R Z7476 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4583,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1368,Z5342,Z1368,Z1368⟩,⟨Z2219,(R (R Z6780 u16 16) u80 80),Z2219,Z2219⟩,⟨(R (R Z3048 u124 124) u127 127),Z7714,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4831,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),(R (R Z7056 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3855,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,Z5133,Z999,Z999⟩,⟨Z1820,(R Z5649 u127 127),Z1820,Z1820⟩,⟨Z2628,Z7350,Z2628,Z2628⟩⟩,⟨⟨Z247,(R (R Z4303 u60 60) u124 124),Z247,Z247⟩,⟨Z1194,Z5248,Z1194,Z1194⟩,⟨(R u40 (R u39 Z2040 39) 40),(R Z5788 u127 127),(R u40 (R u39 Z2040 39) 40),(R u40 (R u39 Z2040 39) 40)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7535,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4700 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1393,(R Z5372 u127 127),Z1393,Z1393⟩,⟨Z2239,Z6801,Z2239,Z2239⟩,⟨(R Z3237 u61 61),Z7819,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z722 u77 77),Z4885,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1536 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7086,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1036 u88 88),Z5172,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u40 Z1836 40),(R (R Z5690 u60 60) u124 124),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2678 u124 124),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u102 Z291 102),Z4422,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1299 93),Z5272,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2136,(R Z5859 u127 127),Z2136,Z2136⟩,⟨(R u113 Z2928 113),(R (R Z7638 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z509 u76 76),Z4755,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1418,(R (R Z5415 u60 60) u124 124),Z1418,Z1418⟩,⟨(R (R Z2292 u76 76) u124 124),Z6832,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3335⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5062,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z5568,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2513 113),Z7177,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4046 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1105,(R Z5189 u127 127),Z1105,Z1105⟩,⟨(R Z1867 u104 104),Z5732,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2758 u38 38),(R (R Z7446 u16 16) u80 80),(R Z2758 u38 38),(R Z2758 u38 38)⟩⟩,⟨⟨Z334,(R (R Z4503 u60 60) u124 124),Z334,Z334⟩,⟨Z1344,(R Z5309 u127 127),Z1344,Z1344⟩,⟨Z2184,Z6743,Z2184,Z2184⟩,⟨(R Z2993 u124 124),(R (R Z7671 u24 24) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z559 u76 76),Z4789,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1468 29),(R Z5442 u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3455⟩,⟨⟨Z926,(R (R Z5085 u60 60) u124 124),Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5586 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z7235 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z981,Z5115,Z981,Z981⟩,⟨Z1789,(R (R Z5635 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2591 49),Z7309,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z186,Z4231,Z186,Z186⟩,⟨Z1161,(R (R Z5232 u60 60) u124 124),Z1161,Z1161⟩,⟨(R u40 (R u39 Z1982 39) 40),Z5774,(R u40 (R u39 Z1982 39) 40),(R u40 (R u39 Z1982 39) 40)⟩,⟨(R u39 Z2795 39),Z7495,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4661 u60 60) u124 124),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1375,Z5348,Z1375,Z1375⟩,⟨Z2224,(R (R Z6784 u16 16) u80 80),Z2224,Z2224⟩,⟨(R (R Z3180 u61 61) u64 64),Z7720,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4842,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1508 29),(R Z5502 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7066,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1009,Z5138,Z1009,Z1009⟩,⟨(R u40 Z1824 40),Z5656,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2651,Z7395,Z2651,Z2651⟩⟩,⟨⟨Z276,Z4342,Z276,Z276⟩,⟨(R Z1198 u88 88),(R (R Z5255 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z2050 40),(R Z5842 u127 127),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u40 Z2846 40),(R (R Z7569 u24 24) u88 88),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z478,(R (R Z4712 u60 60) u124 124),Z478,Z478⟩,⟨Z1400,(R (R Z5400 u60 60) u124 124),Z1400,Z1400⟩,⟨Z2243,Z6813,Z2243,Z2243⟩,(R u128 Z3310 128)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4891 u60 60) u124 124),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),Z5537,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),(R (R Z7109 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3999,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1040 u88 88),Z5176,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1846,Z5694,Z1846,Z1846⟩,⟨(R u113 Z2708 113),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,Z4450,Z300,Z300⟩,⟨Z1321,Z5294,Z1321,Z1321⟩,⟨Z2156,(R (R Z5863 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2946,(R (R Z7645 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4765 u60 60) u124 124),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u12 Z1425 12),Z5421,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2298 45),Z6842,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3359⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5068,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5572,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2517 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4138,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1118 u24 24),Z5196,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z5737 u127 127),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z2764,(R (R Z7450 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R Z348 u103 103),Z4531,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1348,Z5320,Z1348,Z1348⟩,⟨Z2188,Z6753,Z2188,Z2188⟩,⟨(R Z2998 u124 124),(R (R Z7678 u24 24) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4796 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5452,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2339 45),(R (R Z6933 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3462⟩,⟨⟨Z931,Z5090,Z931,Z931⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5597 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z7250,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,Z5121,Z986,Z986⟩,⟨Z1811,(R (R Z5640 u60 60) u124 124),Z1811,Z1811⟩,⟨(R u113 Z2605 113),(R (R Z7334 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z192 u76 76),(R (R Z4242 u60 60) u124 124),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1172 u24 24),Z5240,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1990 39),Z5779,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u39 Z2804 39),(R (R Z7505 u24 24) u88 88),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u65 Z441 65),Z4666,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,Z5358,Z1383,Z1383⟩,⟨Z2231,(R (R Z6789 u16 16) u80 80),Z2231,Z2231⟩,⟨(R u128 Z3195 128),Z7739,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z4856 u60 60) u124 124),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1528 93),Z5509,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7071 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1019,(R (R Z5145 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1828,Z5661,Z1828,Z1828⟩,⟨Z2661,(R (R Z7404 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4360 u60 60) u124 124),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u29 Z1255 29),Z5262,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2107,(R (R Z5847 u60 60) u124 124),Z2107,Z2107⟩,⟨(R u128 Z2868 128),(R (R Z7574 u24 24) u88 88),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z495,(R (R Z4722 u60 60) u124 124),Z495,Z495⟩,⟨Z1409,Z5406,Z1409,Z1409⟩,⟨(R u12 Z2255 12),(R (R Z6822 u24 24) u88 88),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨Z768,(R (R Z4898 u60 60) u124 124),Z768,Z768⟩,⟨(R u29 Z1566 29),(R Z5541 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),Z7119,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4023,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1050 29),(R (R Z5180 u60 60) u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1853,(R (R Z5699 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2720 113),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z314,(R Z4467 u127 127),Z314,Z314⟩,⟨Z1330,Z5298,Z1330,Z1330⟩,⟨Z2166,(R (R Z5869 u60 60) u124 124),Z2166,Z2166⟩,⟨(R Z2970 u60 60),(R (R Z7650 u24 24) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z531,Z4772,Z531,Z531⟩,⟨Z1441,Z5431,Z1441,Z1441⟩,⟨(R u109 Z2314 109),Z6850,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3432⟩,⟨⟨Z894,(R Z5072 u127 127),Z894,Z894⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5576 u127 127),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2524 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3707⟩⟩,⟨⟨⟨Z141,Z4163,Z141,Z141⟩,⟨Z1128,Z5204,Z1128,Z1128⟩,⟨(R u102 Z1960 102),(R Z5742 u127 127),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2771,(R (R Z7457 u16 16) u80 80),Z2771,Z2771⟩⟩,⟨⟨(R Z352 u103 103),Z4547,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1353,Z5329,Z1353,Z1353⟩,⟨Z2199,Z6765,Z2199,Z2199⟩,⟨Z3016,Z7690,Z3016,Z3016⟩⟩,⟨⟨(R u12 Z573 12),Z4808,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1489 93),Z5462,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3467⟩,⟨⟨Z936,(R (R Z5099 u60 60) u124 124),Z936,Z936⟩,⟨Z1736,Z5603,Z1736,Z1736⟩,⟨(R u113 Z2556 113),Z7290,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3847,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,(R Z5126 u127 127),Z992,Z992⟩,⟨Z1815,Z5645,Z1815,Z1815⟩,⟨(R u113 Z2615 113),(R (R Z7341 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4289,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1190,(R (R Z5244 u60 60) u124 124),Z1190,Z1190⟩,⟨(R u40 (R u39 Z2036 39) 40),(R (R Z5783 u60 60) u124 124),(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7509 u24 24) u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z459,(R (R Z4682 u60 60) u124 124),Z459,Z459⟩,⟨Z1389,Z5367,Z1389,Z1389⟩,⟨Z2235,Z6795,Z2235,Z2235⟩,⟨(R (R Z3232 u61 61) u64 64),Z7776,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4864,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1532 93),Z5521,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1029,Z5152,Z1029,Z1029⟩,⟨Z1832,(R (R Z5669 u60 60) u124 124),Z1832,Z1832⟩,⟨Z2670,(R (R Z7412 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z287,(R (R Z4410 u60 60) u124 124),Z287,Z287⟩,⟨(R u93 Z1286 93),Z5266,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),(R Z5852 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),Z7618,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z505,(R (R (R Z4727 u60 60) u124 124) u127 127),Z505,Z505⟩,⟨Z1413,(R Z5411 u127 127),Z1413,Z1413⟩,⟨Z2270,(R (R Z6826 u24 24) u88 88),Z2270,Z2270⟩,Z3327⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z4903 u127 127),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1580 93),Z5549,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),Z7143,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4038 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,(R (R (R Z5706 u60 60) u124 124) u127 127),Z1860,Z1860⟩,⟨Z2749,(R (R Z7438 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨Z328,Z4496,Z328,Z328⟩,⟨Z1337,(R Z5302 u127 127),Z1337,Z1337⟩,⟨Z2177,Z6726,Z2177,Z2177⟩,⟨Z2989,(R (R Z7656 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z555,(R Z4783 u127 127),Z555,Z555⟩,⟨(R (R Z1462 u76 76) u124 124),Z5438,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2322 109),Z6867,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3439⟩,⟨⟨Z920,Z5081,Z920,Z920⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5581 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R (R Z7228 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4178 u60 60) u124 124),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1140,Z5209,Z1140,Z1140⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5746 u127 127),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2775,(R (R Z7469 u16 16) u80 80),Z2775,Z2775⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4577 u60 60) u124 124),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1357,Z5336,Z1357,Z1357⟩,⟨Z2212,Z6772,Z2212,Z2212⟩,⟨Z3041,Z7699,Z3041,Z3041⟩⟩,⟨⟨(R u12 Z580 12),Z4821,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1500,(R (R Z5491 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z6979 u24 24) u88 88),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3495⟩,⟨⟨Z962,Z5104,Z962,Z962⟩,⟨(R u102 Z1751 102),(R Z5607 u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2575,(R (R Z7296 u16 16) u80 80),Z2575,Z2575⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3793,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z971,(R (R Z5112 u60 60) u124 124),Z971,Z971⟩,⟨Z1762,(R Z5616 u127 127),Z1762,Z1762⟩,⟨(R u49 Z2588 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z179,Z4210,Z179,Z179⟩,⟨Z1146,(R Z5221 u127 127),Z1146,Z1146⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5752 u127 127),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u102 Z2780 102),(R (R Z7481 u16 16) u80 80),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4588 u127 127),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1369,Z5345,Z1369,Z1369⟩,⟨Z2220,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z2220,Z2220⟩,⟨(R (R Z3050 u124 124) u127 127),Z7716,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4835 u60 60) u124 124),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1505 29),(R Z5498 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7059,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3857,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1003,(R (R Z5135 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1821,(R (R Z5650 u60 60) u124 124),Z1821,Z1821⟩,⟨Z2647,Z7351,Z2647,Z2647⟩⟩,⟨⟨Z261,Z4318,Z261,Z261⟩,⟨(R Z1195 u88 88),Z5252,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z2047 40),Z5839,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7552,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4708 u127 127),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1394,(R (R Z5379 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2240,(R (R Z6806 u24 24) u88 88),Z2240,Z2240⟩,⟨(R u128 Z3304 128),Z7821,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z724,(R (R Z4886 u60 60) u124 124),Z724,Z724⟩,⟨Z1553,(R Z5531 u127 127),Z1553,Z1553⟩,⟨(R u128 Z2467 128),Z7091,(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1037 u88 88),Z5173,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u40 Z1837 40),Z5691,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2679 u124 124),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u102 Z292 102),Z4426,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1304,(R (R Z5274 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2150,(R (R Z5860 u60 60) u124 124),Z2150,Z2150⟩,⟨(R u113 Z2934 113),(R (R Z7639 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z511 u76 76),Z4758,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u12 Z1419 12),(R (R (R Z5416 u60 60) u124 124) u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6833,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3337⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5063,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),Z7181,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4122,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,(R (R Z5190 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1868,Z5733,Z1868,Z1868⟩,⟨(R Z2760 u38 38),(R (R Z7447 u16 16) u80 80),(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨Z340,(R Z4510 u127 127),Z340,Z340⟩,⟨Z1345,(R (R Z5310 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2185,Z6748,Z2185,Z2185⟩,⟨(R Z2994 u124 124),(R (R Z7673 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z560 u76 76),Z4792,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1470 29),Z5443,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2333 45),(R (R Z6902 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3456⟩,⟨⟨Z927,Z5086,Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5593,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),Z7241,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3811,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z983,Z5116,Z983,Z983⟩,⟨Z1799,Z5636,Z1799,Z1799⟩,⟨(R u113 Z2602 113),Z7313,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z188 u76 76),Z4236,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1167,(R Z5234 u127 127),Z1167,Z1167⟩,⟨(R u40 (R u39 Z1983 39) 40),Z5775,(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,⟨Z2796,Z7496,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4662 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1376,(R (R Z5349 u60 60) u124 124),Z1376,Z1376⟩,⟨Z2225,(R (R Z6786 u16 16) u80 80),Z2225,Z2225⟩,⟨(R (R Z3181 u61 61) u64 64),Z7723,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z671,(R (R Z4846 u60 60) u124 124),Z671,Z671⟩,⟨(R u29 Z1509 29),(R (R Z5503 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1014 u24 24),Z5141,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u40 Z1825 40),Z5657,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2653 u60 60),(R (R Z7398 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u102 Z277 102),Z4355,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1199 u88 88),Z5256,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 (R Z2056 u38 38) 40),Z5843,(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,⟨(R u40 Z2852 40),(R (R Z7571 u24 24) u88 88),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z484,Z4715,Z484,Z484⟩,⟨Z1406,(R Z5402 u127 127),Z1406,Z1406⟩,⟨(R u12 Z2246 12),(R (R Z6818 u24 24) u88 88),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4894,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1557 29),Z5538,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2491 49),(R (R Z7112 u24 24) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3616⟩⟩,⟨⟨⟨Z87,Z4006,Z87,Z87⟩,⟨(R Z1041 u88 88),(R Z5177 u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1847,(R (R Z5695 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u113 Z2713 113),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z308,(R (R Z4457 u60 60) u124 124),Z308,Z308⟩,⟨Z1322,(R (R Z5295 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2158,(R Z5865 u127 127),Z2158,Z2158⟩,⟨Z2952,(R (R Z7646 u24 24) u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u12 Z518 12),Z4766,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u12 Z1427 12),Z5425,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2302 45),Z6843,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3372⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5069,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5573,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4147,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1119 u24 24),Z5197,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5738,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u102 Z2768 102),(R (R Z7454 u16 16) u80 80),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R Z349 u103 103),Z4538,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1349,Z5323,Z1349,Z1349⟩,⟨Z2189,Z6757,Z2189,Z2189⟩,⟨Z2999,(R (R Z7679 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z567 12),Z4797,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1484 93),Z5457,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3463⟩,⟨⟨Z932,Z5095,Z932,Z932⟩,⟨Z1712,Z5598,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z7258,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z988,Z5122,Z988,Z988⟩,⟨(R Z1812 u103 103),Z5641,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2612 113),(R (R Z7336 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z193 u76 76),(R (R Z4243 u60 60) u124 124),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1174,Z5241,Z1174,Z1174⟩,⟨(R u39 Z1993 39),(R (R Z5780 u60 60) u124 124),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u39 Z2807 39),(R (R Z7506 u24 24) u88 88),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z446 65),Z4667,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1384,(R (R Z5360 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2232,(R (R Z6790 u16 16) u80 80),Z2232,Z2232⟩,⟨(R u128 Z3197 128),Z7748,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4857,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1529 93),Z5515,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2398 45),(R (R Z7072 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z5146,Z1023,Z1023⟩,⟨(R u40 Z1829 40),(R Z5662 u127 127),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2664,(R (R Z7405 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z284,Z4378,Z284,Z284⟩,⟨(R u29 Z1261 29),Z5263,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2110 109),(R Z5849 u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u128 Z2871 128),(R (R Z7575 u24 24) u88 88),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z502,(R (R Z4723 u60 60) u124 124),Z502,Z502⟩,⟨Z1410,(R Z5407 u127 127),Z1410,Z1410⟩,⟨(R u12 Z2257 12),(R (R Z6823 u24 24) u88 88),(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4900 u127 127),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1567 29),Z5545,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),Z7124,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4027,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),Z5181,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,(R Z5701 u127 127),Z1854,Z1854⟩,⟨(R Z2731 u125 125),(R (R Z7434 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u39 Z315 39),Z4469,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1333,Z5299,Z1333,Z1333⟩,⟨Z2171,(R (R (R Z5870 u60 60) u124 124) u127 127),Z2171,Z2171⟩,⟨Z2978,(R (R Z7653 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z550,Z4773,Z550,Z550⟩,⟨Z1444,Z5432,Z1444,Z1444⟩,⟨(R u109 Z2315 109),Z6863,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3433⟩,⟨⟨Z906,Z5073,Z906,Z906⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5577,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z7203 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4167,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1131,(R (R Z5205 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u102 Z1967 102),Z5743,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2772 102),(R (R Z7458 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z353,(R Z4550 u127 127),Z353,Z353⟩,⟨Z1354,Z5333,Z1354,Z1354⟩,⟨Z2205,(R (R Z6767 u24 24) u88 88),Z2205,Z2205⟩,⟨Z3017,Z7691,Z3017,Z3017⟩⟩,⟨⟨(R u12 Z574 12),Z4809,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1490 93),Z5467,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6939 u16 16) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3488⟩,⟨⟨Z941,Z5100,Z941,Z941⟩,⟨(R Z1737 u38 38),Z5604,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2557 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3850,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z993,Z5127,Z993,Z993⟩,⟨(R Z1817 u103 103),(R Z5646 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2616 113),Z7344,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4296,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1191,Z5245,Z1191,Z1191⟩,⟨(R u40 (R u39 Z2037 39) 40),(R Z5785 u127 127),(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,⟨(R Z2835 u127 127),Z7515,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4683 u60 60) u124 124),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1390,Z5368,Z1390,Z1390⟩,⟨Z2236,Z6797,Z2236,Z2236⟩,⟨(R (R Z3233 u61 61) u64 64),Z7778,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z4865 u60 60) u124 124),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1533 93),Z5526,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z7078 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1030,(R (R Z5154 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1833,(R Z5671 u127 127),Z1833,Z1833⟩,⟨Z2673,(R (R Z7413 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4411 u60 60) u124 124),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1287 93),(R Z5267 u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),(R (R Z5854 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2907 49),(R (R Z7633 u24 24) u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4730 u127 127),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1414,(R (R Z5412 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2273,(R (R Z6827 u24 24) u88 88),Z2273,Z2273⟩,Z3328⟩,⟨⟨(R Z776 u77 77),Z5057,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1581 93),(R Z5550 u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),Z7154,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4039 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R Z5186 u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1864,Z5712,Z1864,Z1864⟩,⟨Z2752,(R (R Z7439 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨Z329,Z4498,Z329,Z329⟩,⟨Z1341,(R (R Z5304 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2178,(R (R Z6733 u16 16) u80 80),Z2178,Z2178⟩,⟨Z2990,(R (R Z7657 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z556,Z4784,Z556,Z556⟩,⟨(R (R Z1463 u76 76) u124 124),Z5439,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z6869,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3451⟩,⟨⟨Z921,Z5082,Z921,Z921⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5583 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z7229 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3718⟩⟩,⟨⟨⟨Z164,(R (R Z4179 u60 60) u124 124),Z164,Z164⟩,⟨(R Z1142 u88 88),Z5211,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z5747 u60 60) u124 124),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u102 Z2776 102),(R (R Z7470 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4578 u60 60) u124 124),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1358,(R (R Z5337 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2213,Z6774,Z2213,Z2213⟩,⟨Z3045,Z7701,Z3045,Z3045⟩⟩,⟨⟨(R u12 Z581 12),Z4822,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1501 29),Z5492,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6989,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3496⟩,⟨⟨Z967,Z5105,Z967,Z967⟩,⟨Z1752,Z5611,Z1752,Z1752⟩,⟨(R u49 Z2577 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3769⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37829 ok37829)
