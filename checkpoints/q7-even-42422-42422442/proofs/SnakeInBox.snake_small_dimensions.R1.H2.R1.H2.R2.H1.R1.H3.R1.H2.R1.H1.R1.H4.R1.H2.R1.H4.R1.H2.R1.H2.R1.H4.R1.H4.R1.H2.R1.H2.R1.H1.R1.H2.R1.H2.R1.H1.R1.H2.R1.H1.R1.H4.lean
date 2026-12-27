import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s36875 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 141304224653501) (lf 114361021104176) (lf 90117)) (node (lf 101715094462613) (lf 95668451000366) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957911) (lf 7896026204447548293148) (lf 101717107957911) (lf 101717107957911)) (node (lf 990909030104334484) (lf 1044920334828765192) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 13356032135) (lf 3490077) (lf 6789194543922755797030) (lf 13356032135)) (node (lf 88859811120685952352403462) (lf 14362001475) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564827) (lf 9298059819944828796958) (lf 1564827) (lf 1564827)) (node (lf 8389369885) (lf 2097307) (lf 8389369885) (lf 8389369885))) (node (node (lf 96217938927759) (lf 3211601) (lf 96217938927759) (lf 96217938927759)) (node (lf 130303739125901) (lf 9298023783451228373008) (lf 130303739125901) (lf 130303739125901)) (node (lf 581699) (lf 7379562416274619760686) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 114358336749576) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108257235091) (lf 819738699561877528) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318524526737) (lf 7822239225953552613400) (lf 97318524526737) (lf 97318524526737)) (node (lf 1044945627757707400) (lf 900825483825446976) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943791) (lf 7305649321597894688782) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1204363) (lf 135255903944894) (lf 108864805060676) (lf 1204363)) (node (lf 10478020865789331144716) (lf 12080930868) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9076653869361651925142) (lf 963856087936253980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999917328870719638) (lf 9529679886) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 900799099506311300) (lf 3457321) (lf 7305793459875714990136) (lf 900799099506311300)) (node (lf 3825524745) (lf 7084234350616960499728) (lf 3825524745) (lf 3825524745)) (node (lf 12953559221) (lf 7379481350381815316524) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 936839992360697894) (lf 6376054815) (lf 6376054815))) (node (node (lf 26939175837705) (lf 3162467) (lf 26939175837705) (lf 26939175837705)) (node (lf 1433647) (lf 9298167898639304491024) (lf 1433647) (lf 1433647)) (node (lf 117111478853765) (lf 123156980039726) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986798663) (lf 1153018270757289992) (lf 7986798663) (lf 7986798663))) (node (node (lf 7822230220957885309074) (lf 878288799225069596) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16308953267) (lf 9298059816646293913624) (lf 16308953267) (lf 16308953267)) (node (lf 14832771213) (lf 9298122889031309770816) (lf 14832771213) (lf 14832771213)) (node (lf 8389566565) (lf 96766955749396) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 17181769832) (lf 4630814725)) (node (lf 105014031999119) (lf 12886237248) (lf 105014031999119) (lf 105014031999119)) (node (lf 35737953542169) (lf 7822194193255813709854) (lf 35737953542169) (lf 35737953542169)) (node (lf 696345) (lf 828747553519894548) (lf 696345) (lf 696345))) (node (node (lf 86321394720907) (lf 3424567) (lf 86321394720907) (lf 86321394720907)) (node (lf 10920940896786848186376) (lf 7822131135164449013776) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 4228309023) (lf 8264961094718503436332) (lf 4228309023) (lf 4228309023)) (node (lf 140752589668572) (lf 882806692436803640) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 114910844559501) (lf 3449251) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318524510351) (lf 6641539518842936737816) (lf 97318524510351) (lf 97318524510351)) (node (lf 1035945575395639430) (lf 7896107282434980642868) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638249700) (lf 6789068428839538032652) (lf 15638249700) (lf 15638249700))) (node (node (lf 87421443301511) (lf 774708756708950046) (lf 87421443301511) (lf 87421443301511)) (node (lf 99517816152213) (lf 6346391615862070296604) (lf 99517816152213) (lf 99517816152213)) (node (lf 100948774286038799349235726) (lf 138551887888456) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1103514964915290292) (lf 96767089967126) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4764803079) (lf 3440913) (lf 1153012775078117412) (lf 4764803079)) (node (lf 3557138469) (lf 117660831105102) (lf 3557138469) (lf 3557138469)) (node (lf 101717040857240) (lf 98966650126366) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810643) (lf 11812167728) (lf 1810643) (lf 1810643))) (node (node (lf 6346382602072256233604) (lf 3178821) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926403964965) (lf 9297942718657935556624) (lf 59926403964965) (lf 59926403964965)) (node (lf 1441187619047702576) (lf 1135001672419491884) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892547) (lf 76974940848136) (lf 1892547) (lf 1892547))) (node (node (lf 14161436819) (lf 954842291477438480) (lf 14161436819) (lf 14161436819)) (node (lf 8781442908838841073806) (lf 6715398552731947221016) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7047094345) (lf 7822284278442500816950) (lf 7047094345) (lf 7047094345)) (node (lf 1639370194860933164) (lf 8560172032700990390284) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7896026202252887867526) (lf 13087522846) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857884217955877012) (lf 9297933718055750565916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 9298167937122211463254) (lf 14295916691) (lf 14295916691)) (node (lf 974905) (lf 129753378816036) (lf 974905) (lf 974905))))) (node (node (node (node (lf 548871) (lf 1153060608667254972) (lf 134152230699056) (lf 548871)) (node (lf 84122707067016) (lf 1008913530592428078) (lf 84122707067016) (lf 84122707067016)) (node (lf 135802505339063) (lf 7379562406379015110684) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653250196) (lf 140747891343368) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 40133852274697) (lf 3440927) (lf 8560118003799113007142) (lf 40133852274697)) (node (lf 819750800901554310) (lf 15033172003) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 855787295240175770) (lf 10603839518) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101304989) (lf 828752501791981604) (lf 15101304989) (lf 15101304989))) (node (node (lf 711647915559436422) (lf 3277145) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103915728511117) (lf 109960827043856) (lf 103915728511117) (lf 103915728511117)) (node (lf 1630403) (lf 109962840309806) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 17180983304) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321931657349) (lf 954852741401444376) (lf 86321931657349) (lf 86321931657349)) (node (lf 105564995961004) (lf 9297978751853001097240) (lf 105564995961004) (lf 105564995961004)) (node (lf 1925323) (lf 109964048269376) (lf 1925323) (lf 1925323)) (node (lf 7852679219) (lf 9002758783581515202574) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1597587) (lf 141304224555201) (lf 135253084520516) (lf 1597587)) (node (lf 103914386137229) (lf 900827140072210486) (lf 103914386137229) (lf 103914386137229)) (node (lf 1515577) (lf 8265096193911231774748) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 747682759824424974) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 1138699) (lf 3457325) (lf 1153056756886061112) (lf 1138699)) (node (lf 3288637449) (lf 7895891089861657165840) (lf 3288637449) (lf 3288637449)) (node (lf 12685058221) (lf 95669054717996) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 1107976778201088038) (lf 15101321375) (lf 15101321375))) (node (node (lf 10035244958226898321416) (lf 3178861) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 61026184060967) (lf 6420169582758764707864) (lf 61026184060967) (lf 61026184060967)) (node (lf 1630279) (lf 7379517383576880857140) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 8560172030501967134728) (lf 15638257863) (lf 15638257863))) (node (node (lf 1237015) (lf 819744752848519196) (lf 1237015) (lf 1237015)) (node (lf 31339638579221) (lf 10201186328) (lf 31339638579221) (lf 31339638579221)) (node (lf 15906414733) (lf 954873077803106376) (lf 15906414733) (lf 15906414733)) (node (lf 7852433461) (lf 127553281785876) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13221568645) (lf 3211529) (lf 135255903092846) (lf 13221568645)) (node (lf 999903581552459926) (lf 1135014321366990912) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 3825639449) (lf 6715398556030482104350) (lf 3825639449) (lf 3825639449)) (node (lf 598041) (lf 10067337238) (lf 598041) (lf 598041))) (node (node (lf 10537246859) (lf 3440955) (lf 10537246859) (lf 10537246859)) (node (lf 7181017131) (lf 6641602564839673528336) (lf 7181017131) (lf 7181017131)) (node (lf 12953575583) (lf 7822284272944942678060) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 1071957876786708536) (lf 843877) (lf 843877))) (node (node (lf 7674638247921714299016) (lf 3391869) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 131403519221927) (lf 7895918115857467949080) (lf 131403519221927) (lf 131403519221927)) (node (lf 40136939708425) (lf 963869282075787316) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638233288) (lf 96766418878476) (lf 15638233288) (lf 15638233288))) (node (node (lf 118207768879239) (lf 819744752982736926) (lf 118207768879239) (lf 118207768879239)) (node (lf 103916265447573) (lf 7379409283991684235292) (lf 103916265447573) (lf 103916265447573)) (node (lf 44535523123217) (lf 1135023662652096590) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986667575) (lf 6125057705276382412822) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2617434119) (lf 3277077) (lf 9002803831672416895012) (lf 2617434119)) (node (lf 125905692565637) (lf 1597518) (lf 125905692565637) (lf 125905692565637)) (node (lf 499763) (lf 7822239229252087496734) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 13154345028) (lf 1827019) (lf 1827019))) (node (node (lf 43432789811215) (lf 3293509) (lf 43432789811215) (lf 43432789811215)) (node (lf 59926672416781) (lf 7822230214356251344912) (lf 59926672416781) (lf 59926672416781)) (node (lf 141300197744825) (lf 9298113870836938735660) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925283) (lf 7231763262812585050120) (lf 1925283) (lf 1925283))) (node (node (lf 29139004497941) (lf 10939924496) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 7895990173451506008088) (lf 1450033) (lf 1450033)) (node (lf 114912455614661) (lf 954863182198456374) (lf 114912455614661) (lf 114912455614661)) (node (lf 16980484331) (lf 91268994875406) (lf 16980484331) (lf 16980484331))) (node (node (lf 13745439023113) (lf 819749701120606252) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638441930791) (lf 8264925057125391384604) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 698134917183275016) (lf 1744981) (lf 1744981)) (node (lf 860217) (lf 17181212708) (lf 860217) (lf 860217))))) (node (node (node (node (lf 1138821) (lf 17249001663) (lf 108863999754296) (lf 1138821)) (node (lf 101165338624136) (lf 1135002774548742190) (lf 101165338624136) (lf 101165338624136)) (node (lf 100617327796375) (lf 8265006121918684200988) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986667543) (lf 747682759690207244) (lf 7986667543) (lf 7986667543))) (node (node (lf 110510650499207) (lf 3195173) (lf 9076897053841562697766) (lf 110510650499207)) (node (lf 8486322024707295297670) (lf 16912769148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362575901) (lf 9298113863140357341214) (lf 4362575901) (lf 4362575901)) (node (lf 2072797) (lf 1062939682415673380) (lf 2072797) (lf 2072797))) (node (node (lf 783713206178758790) (lf 3539291) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 130303739076749) (lf 1008885487811280912) (lf 130303739076749) (lf 130303739076749)) (node (lf 11953940565910847266882) (lf 1008901980485697582) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16443547813) (lf 8560027915313891016712) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108257235077) (lf 963877532842246168) (lf 117108257235077) (lf 117108257235077)) (node (lf 105564995944592) (lf 7896071238244798824472) (lf 105564995944592) (lf 105564995944592)) (node (lf 14027415693) (lf 1008911876090347584) (lf 14027415693) (lf 14027415693)) (node (lf 16443662515) (lf 7674728318260832927758) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409359877) (lf 3195139) (lf 130855172161606) (lf 1409359877)) (node (lf 990895282651873420) (lf 12215148598) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 3825655861) (lf 117658213859356) (lf 3825655861) (lf 3825655861)) (node (lf 794711) (lf 936833944174329870) (lf 794711) (lf 794711))) (node (node (lf 13624254603) (lf 3457327) (lf 1153035867104346182) (lf 13624254603)) (node (lf 7046733833) (lf 7822122127965194256400) (lf 7046733833) (lf 7046733833)) (node (lf 16980091053) (lf 7822230229749414133804) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 828759096714264624) (lf 1843297) (lf 1843297))) (node (node (lf 10035389090457605734408) (lf 3211631) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 61027123585063) (lf 702645109988229144) (lf 61027123585063) (lf 61027123585063)) (node (lf 98531217821732469624815622) (lf 9297978767246163886132) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 8560226073697495678984) (lf 16040911015) (lf 16040911015))) (node (node (lf 47832447049751) (lf 954852741669879836) (lf 47832447049751) (lf 47832447049751)) (node (lf 64324987297813) (lf 116558433779736) (lf 64324987297813) (lf 64324987297813)) (node (lf 1062963874826322060) (lf 7896161336625625464904) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 134706483601589) (lf 1153018271562596372) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 11074183301) (lf 3195149) (lf 17181884534) (lf 11074183301)) (node (lf 319523) (lf 963880284506996808) (lf 319523) (lf 319523)) (node (lf 466969) (lf 95668115193886) (lf 466969) (lf 466969)) (node (lf 761931) (lf 882790749182656534) (lf 761931) (lf 761931))) (node (node (lf 9731940485) (lf 3350935) (lf 9731940485) (lf 9731940485)) (node (lf 11745452171) (lf 8264916043329066860560) (lf 11745452171) (lf 11745452171)) (node (lf 1564855) (lf 7896107278036934131756) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 936857584546742342) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (node (lf 96218744414351) (lf 6715389545532692463640) (lf 96218744414351) (lf 96218744414351)) (node (lf 7047028807) (lf 116560312827956) (lf 7047028807) (lf 7047028807)) (node (lf 15906726091) (lf 129751768203276) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782145171) (lf 954849988058832926) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702591025301) (lf 8264852999531353325596) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396644407632502259728) (lf 1135030259721961550) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577781975) (lf 1153018271696814102) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10134560903) (lf 3326231) (lf 7305793448880598712356) (lf 10134560903)) (node (lf 1026919682161262724) (lf 14227767331) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 417835) (lf 7379562407478526738462) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 15570526312) (lf 1663131) (lf 1663131))) (node (node (lf 43433863667727) (lf 3227975) (lf 43433863667727) (lf 43433863667727)) (node (lf 90673421184014633310388236) (lf 7084369458605781860368) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 141300197728433) (lf 9298167914032467279916) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876069) (lf 8559955857719852957704) (lf 1876069) (lf 1876069))) (node (node (lf 46731190509573) (lf 1134996725959720976) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362477615) (lf 6715425574329711493144) (lf 4362477615) (lf 4362477615)) (node (lf 114912455614601) (lf 1135007169977630774) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127590573) (lf 108861181181966) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1677910025) (lf 954857689941966892) (lf 1677910025) (lf 1677910025)) (node (lf 30239992635415) (lf 810733700068573212) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 10402988040) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072701) (lf 114360350015526) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1138823) (lf 140753999085790) (lf 130854232637496) (lf 1138823)) (node (lf 1302683) (lf 900827139937992756) (lf 1302683) (lf 1302683)) (node (lf 135802505322663) (lf 8265042150715703230492) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164759) (lf 1044920335097200652) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 110511187370117) (lf 3211559) (lf 8560226095687728234544) (lf 110511187370117)) (node (lf 7046750245) (lf 5829855753602429288464) (lf 7046750245) (lf 7046750245)) (node (lf 8389107765) (lf 9298167906335885885470) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 792724804284579878) (lf 6510338135) (lf 6510338135))) (node (node (lf 44531361898509) (lf 3473761) (lf 44531361898509) (lf 44531361898509)) (node (lf 8707655931444491223180) (lf 116557896908816) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 11953940565910645915652) (lf 8265096203806836424750) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274567) (lf 8560036922513145774088) (lf 7047274567) (lf 7047274567))) (node (node (lf 117110136348821) (lf 1134996726496591896) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 900803493592891416) (lf 12282405043) (lf 12282405043)) (node (lf 14832771269) (lf 8265096213702441074752) (lf 14832771269) (lf 14832771269)) (node (lf 1108019665060905138) (lf 8707800029585975410702) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 2483134469) (lf 3326211) (lf 135253889826896) (lf 2483134469)) (node (lf 10551960965571011592206) (lf 900825483422752832) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 3825655833) (lf 6420241643651337650206) (lf 3825655833) (lf 3825655833)) (node (lf 6510256201) (lf 10403086356) (lf 6510256201) (lf 6510256201))) (node (node (lf 1155085) (lf 3391797) (lf 1155085) (lf 1155085)) (node (lf 7046897673) (lf 6715326490739862650896) (lf 7046897673) (lf 7046897673)) (node (lf 4362592311) (lf 9297969755648862617644) (lf 4362592311) (lf 4362592311)) (node (lf 141302345490641) (lf 1044931880975925296) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 114908697059465) (lf 3359091) (lf 114908697059465) (lf 114908697059465)) (node (lf 91277957880799342247591950) (lf 85772107743256) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1035945575462789314) (lf 8265006135112823734324) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1908841) (lf 78074720927756) (lf 1908841) (lf 1908841))) (node (node (lf 84023517546408279848181766) (lf 10469531676) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93091568025198314593222676) (lf 9298122867041077215256) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 61028331806791) (lf 8265105225299742343240) (lf 61028331806791) (lf 61028331806791)) (node (lf 134705544077493) (lf 9002839851673342902292) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1105927) (lf 3211535) (lf 7305658340891777351716) (lf 1105927)) (node (lf 1368227) (lf 1135017068199903304) (lf 1368227) (lf 1368227)) (node (lf 106115288703129) (lf 810734799580200990) (lf 106115288703129) (lf 106115288703129)) (node (lf 778267) (lf 1098963531296833558) (lf 778267) (lf 778267))) (node (node (lf 95118293049477) (lf 3473729) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 7379481334988652527632) (lf 26941055131685) (lf 26941055131685)) (node (lf 1581121) (lf 954857684640317484) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 1071971070926241872) (lf 1876163) (lf 1876163))) (node (node (lf 10134659219) (lf 878297594512916496) (lf 10134659219) (lf 10134659219)) (node (lf 131404458746023) (lf 7822194189957278826520) (lf 131404458746023) (lf 131404458746023)) (node (lf 57729796874309) (lf 9298167918430513791028) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071986469458493610) (lf 9076536751577721241612) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 118209782145159) (lf 1008895937332641822) (lf 118209782145159) (lf 118209782145159)) (node (lf 6936804533563976614036) (lf 774704903049543708) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085524113) (lf 123159530176596) (lf 123709085524113) (lf 123709085524113)) (node (lf 1112522164304265398) (lf 107763145932836) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11208351879) (lf 3375389) (lf 8781695104366632828964) (lf 11208351879)) (node (lf 6912663591) (lf 1135023665269669972) (lf 6912663591) (lf 6912663591)) (node (lf 1548459) (lf 105563719991326) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 16375513115) (lf 8389402717) (lf 8389402717))) (node (node (lf 87420906365067) (lf 3457359) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318390292621) (lf 7379562399781945344016) (lf 97318390292621) (lf 97318390292621)) (node (lf 1153027620231151792) (lf 819750794927980590) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693637) (lf 96766150443016) (lf 7315693637) (lf 7315693637))) (node (node (lf 83418980840614172431630340) (lf 711652308504789016) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3288702993) (lf 98966247473176) (lf 3288702993) (lf 3288702993)) (node (lf 128106595131529) (lf 117659958689846) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 134149948997646) (lf 1957999) (lf 1957999))) (node (node (lf 3825410069) (lf 11544059948) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 98966515908636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 828747552714588168) (lf 121510330671253) (lf 121510330671253)) (node (lf 114852565098911132447113276) (lf 17181229094) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))) (node (node (node (node (node (lf 155653) (lf 1153060609204256988) (lf 127555160834096) (lf 155653)) (node (lf 101715094462601) (lf 107214061289518) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669491) (lf 8264961085922410414108) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653364884) (lf 1071941932593037320) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 7305658333200028598407) (lf 3522845) (lf 8560081975002093977638) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 14362894422) (lf 100617059360903) (lf 100617059360903)) (node (lf 1466539) (lf 954849988058923038) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 2097275) (lf 15101305045) (lf 15101305045))) (node (node (lf 96217938911371) (lf 3244369) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915728511141) (lf 900799095546380304) (lf 103915728511141) (lf 103915728511141)) (node (lf 614467) (lf 864786791201767470) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 127552476479496) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516339626131) (lf 864774695835664408) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783057) (lf 7896026202248525037592) (lf 106114751783057) (lf 106114751783057)) (node (lf 1044949476249747592) (lf 7822320312737077985344) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040911023) (lf 8781388847497343172622) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1335435) (lf 17249050849) (lf 114362363281476) (lf 1335435)) (node (lf 10478164998020038606868) (lf 12080144436) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9076626847213796245654) (lf 1008892084881047580) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951382) (lf 10403037198) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 900803497552822404) (lf 3375405) (lf 9076680890955053170744) (lf 900803497552822404)) (node (lf 7046897703) (lf 7379382255796850196496) (lf 7046897703) (lf 7046897703)) (node (lf 12953559213) (lf 783720898397323308) (lf 12953559213) (lf 12953559213)) (node (lf 6375989279) (lf 1044926383417786406) (lf 6375989279) (lf 6375989279))) (node (node (lf 44531361882121) (lf 3195235) (lf 44531361882121) (lf 44531361882121)) (node (lf 26941189349415) (lf 138548129792016) (lf 26941189349415) (lf 26941189349415)) (node (lf 15369674949) (lf 9298167915131978907694) (lf 15369674949) (lf 15369674949)) (node (lf 6912794663) (lf 8560117987306438590472) (lf 6912794663) (lf 6912794663))) (node (node (lf 7822230218758660702340) (lf 783715955829489692) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8929043885775664726162) (lf 954846689524039704) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15906513037) (lf 123158187999296) (lf 15906513037) (lf 15906513037)) (node (lf 8389566549) (lf 101165002326036) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 134156257230956) (lf 9463472261)) (node (lf 122606218043535) (lf 12885450816) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362543157) (lf 8264916051025648255006) (lf 4362543157) (lf 4362543157)) (node (lf 794697) (lf 891797948303196180) (lf 794697) (lf 794697))) (node (node (lf 95117487743115) (lf 3473719) (lf 95117487743115) (lf 95117487743115)) (node (lf 1400875) (lf 86871082516496) (lf 1400875) (lf 1400875)) (node (lf 4228243487) (lf 100067101294636) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942032) (lf 891813891691561016) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 114910844559497) (lf 3187075) (lf 114910844559497) (lf 114910844559497)) (node (lf 131403519221931) (lf 7379409281792660979736) (lf 131403519221931) (lf 131403519221931)) (node (lf 1646665) (lf 8265042163909842763828) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 8559955859918876213260) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 100615985504407) (lf 783715955963707422) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702322573477) (lf 6641539521041959993372) (lf 134702322573477) (lf 134702322573477)) (node (lf 100949364644900102929432590) (lf 963886874261880910) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135041811574325428) (lf 108861718052886) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1543626759) (lf 3457297) (lf 6789194542823244169252) (lf 1543626759)) (node (lf 88255274414894044026257412) (lf 123158389325902) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105565532897432) (lf 9297969747952281223198) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810635) (lf 12349300792) (lf 1810635) (lf 1810635))) (node (node (lf 1171471) (lf 3195205) (lf 1171471) (lf 1171471)) (node (lf 59926403964941) (lf 6715425569931664982032) (lf 59926403964941) (lf 59926403964941)) (node (lf 1441187619047669808) (lf 7896161321232462676012) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892515) (lf 7231754255613330292744) (lf 1892515) (lf 1892515))) (node (node (lf 7748434236364146507923) (lf 963849490866397200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715651726) (lf 7084333434206809341976) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436416009) (lf 8265006136212335362102) (lf 5436416009) (lf 5436416009)) (node (lf 1639378441399517228) (lf 8781587004781436207116) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 7896026205551489900678) (lf 1134996726899245086) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002857885867424645268) (lf 783712102304301084) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 138552827412566) (lf 16309215443) (lf 16309215443)) (node (lf 958569) (lf 130852890460196) (lf 958569) (lf 958569))))) (node (node (node (node (lf 548883) (lf 1139544861982818492) (lf 135251742343216) (lf 548883)) (node (lf 101165338640532) (lf 11677319203) (lf 101165338640532) (lf 101165338640532)) (node (lf 101717107859607) (lf 864776895597117468) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 698136016963354636) (lf 1761367) (lf 1761367))) (node (node (lf 4899086345) (lf 3473695) (lf 8707800042780114944038) (lf 4899086345)) (node (lf 1035927981531652258) (lf 15033720928) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1548349) (lf 1134993975838097438) (lf 1548349) (lf 1548349)) (node (lf 1810645) (lf 882795697320525860) (lf 1810645) (lf 1810645))) (node (node (lf 783705509597364358) (lf 3359067) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 130304812916909) (lf 9298059812248247402512) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663171) (lf 9298059828740921819182) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 6125057697579801018376) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516339658901) (lf 954846689523949592) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318457409680) (lf 7379562404179991855128) (lf 97318457409680) (lf 97318457409680)) (node (lf 1663115) (lf 9298059838636526469184) (lf 1663115) (lf 1663115)) (node (lf 111830139851395719213236274) (lf 1153018271159943182) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 7158066364012550996100) (lf 141304157438144) (lf 17181474884) (lf 7158066364012550996100)) (node (lf 846763051944411276) (lf 100066497511478) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35737953558581) (lf 116558702215196) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510272597) (lf 792718756098211854) (lf 6510272597) (lf 6510272597))) (node (node (lf 1006739467) (lf 3506477) (lf 8560181070686570725444) (lf 1006739467)) (node (lf 7046832165) (lf 83572547584016) (lf 7046832165) (lf 7046832165)) (node (lf 12685058205) (lf 9297942734051098345516) (lf 12685058205) (lf 12685058205)) (node (lf 1827031) (lf 140748629696550) (lf 1827031) (lf 1827031))) (node (node (lf 10035389073414974177288) (lf 3244397) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 61026184060943) (lf 6641530511643681980440) (lf 61026184060943) (lf 61026184060943)) (node (lf 47834058006599) (lf 7822239241346715402292) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257831) (lf 7674737322161552801800) (lf 15638257831) (lf 15638257831))) (node (node (lf 30238650343447) (lf 878301993364799516) (lf 30238650343447) (lf 30238650343447)) (node (lf 64324987412517) (lf 1134990677303214104) (lf 64324987412517) (lf 64324987412517)) (node (lf 15906611341) (lf 963880277192065096) (lf 15906611341) (lf 15906611341)) (node (lf 68727329169461) (lf 134150351650836) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 10000375941) (lf 3260681) (lf 17181818990) (lf 10000375941)) (node (lf 999903581552459918) (lf 954873077803057219) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362543129) (lf 7084333437505344225310) (lf 4362543129) (lf 4362543129)) (node (lf 12691792315561036808216) (lf 738675561106538518) (lf 12691792315561036808216) (lf 12691792315561036808216))) (node (node (lf 11610988683) (lf 3473723) (lf 11610988683) (lf 11610988683)) (node (lf 11745468587) (lf 7084324422609508073488) (lf 11745468587) (lf 11745468587)) (node (lf 1581247) (lf 8265006130714777223212) (lf 1581247) (lf 1581247)) (node (lf 876645) (lf 1098979474550980664) (lf 876645) (lf 876645))) (node (node (lf 936845489248256140) (lf 3416479) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 105015240155279) (lf 8264852997332330070040) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436416071) (lf 12080234548) (lf 5436416071) (lf 5436416071)) (node (lf 7449976939) (lf 101164465455116) (lf 7449976939) (lf 7449976939))) (node (node (lf 118209782161559) (lf 878301993499017246) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702859493557) (lf 711654508266242076) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750412305) (lf 1008923970718318670) (lf 53331750412305) (lf 53331750412305)) (node (lf 13798700558169410289718) (lf 7231862349700968775702) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4764917767) (lf 3162391) (lf 1153018272636338212) (lf 4764917767)) (node (lf 810742502000967812) (lf 138549404860494) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 499755) (lf 7896026205547059920926) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 13288824902) (lf 1826971) (lf 1826971))) (node (node (lf 43433863553039) (lf 3342661) (lf 43433863553039) (lf 43433863553039)) (node (lf 59926403915789) (lf 8264952072126085890064) (lf 59926403915789) (lf 59926403915789)) (node (lf 141300197744817) (lf 117659287601196) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990851) (lf 7305550239107557474312) (lf 1990851) (lf 1990851))) (node (node (lf 46731190542357) (lf 9664225296) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719405) (lf 8264925054926368129048) (lf 3288719405) (lf 3288719405)) (node (lf 128106595147973) (lf 963870381587415094) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639725) (lf 96766553096206) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 31337759301653) (lf 864785697394393132) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772698647) (lf 95667980976156) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852433477) (lf 698136016694919176) (lf 7852433477) (lf 7852433477)) (node (lf 1693418338862825528) (lf 96768163708966) (lf 1693418338862825528) (lf 1693418338862825528))))) (node (node (node (node (lf 1204357) (lf 17248936159) (lf 114361557975096) (lf 1204357)) (node (lf 237595) (lf 819754099167117364) (lf 237595) (lf 237595)) (node (lf 135801968418983) (lf 105563585773596) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 792718755963994124) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 110511187370119) (lf 3227941) (lf 8560118009296671146032) (lf 110511187370119)) (node (lf 3288653861) (lf 16912449603) (lf 3288653861) (lf 3288653861)) (node (lf 8389140541) (lf 8265105202209998159902) (lf 8389140541) (lf 8389140541)) (node (lf 1810589) (lf 1071946881670430756) (lf 1810589) (lf 1810589))) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (node (lf 130304812884109) (lf 9664315408) (lf 130304812884109) (lf 130304812884109)) (node (lf 11953868501719538221060) (lf 11677581358) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15369543845) (lf 1153011673687425032) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136316053) (lf 10939990040) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466419) (lf 8265006119719660945432) (lf 1466419) (lf 1466419)) (node (lf 15906463941) (lf 12885540928) (lf 15906463941) (lf 15906463941)) (node (lf 16577880275) (lf 8560172033800502018062) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 135253218738246) (lf 2483101701)) (node (lf 8117414155484147122316) (lf 1135007172595253302) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362543159) (lf 123155772080156) (lf 4362543159) (lf 4362543159)) (node (lf 6510272537) (lf 1044920335231418382) (lf 6510272537) (lf 6510272537))) (node (node (lf 11476787339) (lf 3506479) (lf 8781713142954398154832) (lf 11476787339)) (node (lf 3825606665) (lf 85771570872336) (lf 3825606665) (lf 3825606665)) (node (lf 16980091037) (lf 7896017206044386557996) (lf 16980091037) (lf 16980091037)) (node (lf 6510338129) (lf 882802294390292528) (lf 6510338129) (lf 6510338129))) (node (node (lf 79724190736521) (lf 3244399) (lf 79724190736521) (lf 79724190736521)) (node (lf 61026049777679) (lf 7822122132363240767512) (lf 61026049777679) (lf 61026049777679)) (node (lf 98531217821735768159698950) (lf 7379562419573154644020) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 1153035862943596552) (lf 16577781959) (lf 16577781959))) (node (node (lf 84022336846697872777953286) (lf 954870333855924252) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93089501971846011145191444) (lf 9298113859841822457880) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1062970472298791052) (lf 8265096218100487585864) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 139104664461525) (lf 7231952420594004721684) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221666949) (lf 3244301) (lf 6494001601647080685604) (lf 13221666949)) (node (lf 352291) (lf 13423108168) (lf 352291) (lf 352291)) (node (lf 106115288719541) (lf 9297942726354516951070) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007709) (lf 891797948437413910) (lf 1007709) (lf 1007709))) (node (node (lf 95118293082253) (lf 3375425) (lf 95118293082253) (lf 95118293082253)) (node (lf 15772016811) (lf 94567664025616) (lf 15772016811) (lf 15772016811)) (node (lf 12819226783) (lf 8265042159511796252716) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 1044943975603830854) (lf 1892581) (lf 1892581))) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (node (lf 131403384971431) (lf 7084324427007554584600) (lf 131403384971431) (lf 131403384971431)) (node (lf 4899528713) (lf 8265105214304626065460) (lf 4899528713) (lf 4899528713)) (node (lf 15906726059) (lf 134149814779916) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615985488007) (lf 954870333990141982) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702859460773) (lf 86871887822876) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101206729) (lf 16912449614) (lf 15101206729) (lf 15101206729)) (node (lf 16577781943) (lf 91270471270436) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208302727) (lf 3375385) (lf 8560172045895129923620) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 14228414548) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 94905178124558540946620442) (lf 864777995108745246) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 999920077649821850) (lf 15570264168) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 81605370651179753903570950) (lf 3260743) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 90673421238059478307651596) (lf 7822239221555506102288) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 141300197695665) (lf 138550008840236) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258181) (lf 82472499068936) (lf 7047258181) (lf 7047258181))) (node (node (lf 46732801187861) (lf 734172511369134104) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719377) (lf 7084360455804573614104) (lf 3288719377) (lf 3288719377)) (node (lf 128106595147913) (lf 8265096208204882935862) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676909) (lf 114358739402766) (lf 15906676909) (lf 15906676909))) (node (node (lf 3825410071) (lf 954857684640227372) (lf 3825410071) (lf 3825410071)) (node (lf 65424633159703) (lf 7822230220953321111580) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319301) (lf 738675560167014408) (lf 134704470319301) (lf 134704470319301)) (node (lf 14020088513050675347516) (lf 127554489745446) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1204359) (lf 140753999085758) (lf 134152767569976) (lf 1204359)) (node (lf 1269907) (lf 954862087988478004) (lf 1269907) (lf 1269907)) (node (lf 135801968320663) (lf 109961632350236) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 1062934733606715404) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 110511187435657) (lf 3227943) (lf 1153035865627951152) (lf 110511187435657)) (node (lf 3825606695) (lf 6346364587667236257808) (lf 3825606695) (lf 3825606695)) (node (lf 4094009373) (lf 138549069316126) (lf 4094009373) (lf 4094009373)) (node (lf 6510338127) (lf 828753601303609382) (lf 6510338127) (lf 6510338127))) (node (node (lf 26939175854089) (lf 3490145) (lf 26939175854089) (lf 26939175854089)) (node (lf 8707709976289488486540) (lf 9298113855443775946768) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295834821) (lf 116559910174766) (lf 14295834821) (lf 14295834821)) (node (lf 7047274535) (lf 1153012773199069192) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136283269) (lf 1134990677303123992) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170899) (lf 7896107267041817853976) (lf 12148170899) (lf 12148170899)) (node (lf 15906513093) (lf 116561118134336) (lf 15906513093) (lf 15906513093)) (node (lf 2007157) (lf 1153051256509267982) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 17181573200) (lf 4630618117)) (node (lf 10551960982613777399830) (lf 105564055650368) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 466999) (lf 6641602572536254922782) (lf 466999) (lf 466999)) (node (lf 794709) (lf 738675560972320788) (lf 794709) (lf 794709))) (node (node (lf 24740957888523) (lf 3424565) (lf 24740957888523) (lf 24740957888523)) (node (lf 10920724719606016802824) (lf 7084261372214724771856) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 4362592303) (lf 7084369473998944649260) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474257) (lf 1071953478740197424) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 114910844559503) (lf 3252619) (lf 114910844559503) (lf 114910844559503)) (node (lf 91277957943850287122169870) (lf 9297861658262689251352) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 963880284776317062) (lf 105565196386356) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 860263) (lf 7305550241306580729868) (lf 860263) (lf 860263))) (node (node (lf 87421443301523) (lf 13087506460) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973740197) (lf 123155503644696) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523106831) (lf 117661166649416) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135041812513980628) (lf 1153055654958497812) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1006706695) (lf 3244303) (lf 8560036937906308562980) (lf 1006706695)) (node (lf 1400995) (lf 1135017065582231619) (lf 1400995) (lf 1400995)) (node (lf 864792845495992472) (lf 7822230222052832739358) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 680011) (lf 11007123492) (lf 680011) (lf 680011))) (node (node (lf 10537246853) (lf 3506497) (lf 10537246853) (lf 10537246853)) (node (lf 26941055131661) (lf 783705505234534416) (lf 26941055131661) (lf 26941055131661)) (node (lf 11806208975238779568176) (lf 963864884029276204) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876131) (lf 1071984265065775208) (lf 1876131) (lf 1876131))) (node (node (lf 12013707411) (lf 864770297587589136) (lf 12013707411) (lf 12013707411)) (node (lf 131403384938639) (lf 8264916047727113371672) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535120437257) (lf 138550545711156) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 7674593209172499939340) (lf 1941613) (lf 1941613))) (node (node (lf 6715326495144419672198) (lf 1008913529518686238) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857885867424759972) (lf 7895981168451274506268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329702032) (lf 9298167936022699835476) (lf 123159329702032) (lf 123159329702032)) (node (lf 7986913385) (lf 108862657576996) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 13355835527) (lf 3391773) (lf 1153049058962374692) (lf 13355835527)) (node (lf 30239724199943) (lf 1135023667417153620) (lf 30239724199943) (lf 30239724199943)) (node (lf 1548443) (lf 900806792127774750) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 16375832692) (lf 6510321693) (lf 6510321693))) (node (node (lf 96216999387275) (lf 3490127) (lf 96216999387275) (lf 96216999387275)) (node (lf 130304007577771) (lf 7822284257551779889168) (lf 130304007577771) (lf 130304007577771)) (node (lf 1153027620231119024) (lf 7896026214343152943150) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315693605) (lf 101164197019656) (lf 7315693605) (lf 7315693605))) (node (node (lf 83418980840616371656237060) (lf 774708756306296856) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737416605713) (lf 9297969744653746339864) (lf 35737416605713) (lf 35737416605713)) (node (lf 128107132035209) (lf 123157516910646) (lf 128107132035209) (lf 128107132035209)) (node (lf 1648378493627318318) (lf 135249460641806) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 3825410057) (lf 13087637548) (lf 3825410057) (lf 3825410057)) (node (lf 93696104703966975552176150) (lf 9297969746852769595420) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134705007206549) (lf 882790748243132424) (lf 134705007206549) (lf 134705007206549)) (node (lf 141304224719085) (lf 101166881374256) (lf 141304224719085) (lf 141304224719085)))))) (node (node (node (node (node (lf 548869) (lf 1153060609204256956) (lf 129754184122416) (lf 548869)) (node (lf 101715094446217) (lf 1008901980485435427) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015777091751) (lf 100066027552796) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098995421161226388) (lf 1098963530357309448) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 1122313) (lf 3359007) (lf 9002803832771928522790) (lf 1122313)) (node (lf 127005875364007) (lf 1135024762163740739) (lf 127005875364007) (lf 127005875364007)) (node (lf 1466523) (lf 963857187447881758) (lf 1466523) (lf 1466523)) (node (lf 1843421) (lf 747687708499165220) (lf 1843421) (lf 1843421))) (node (node (lf 96217938911367) (lf 3424599) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318390243469) (lf 7822320286348798918672) (lf 97318390243469) (lf 97318390243469)) (node (lf 680003) (lf 8265006131814288850990) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 134149546344456) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108525670547) (lf 900803493190197272) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751766673) (lf 8264961083723387158552) (lf 106114751766673) (lf 106114751766673)) (node (lf 1044949476249731208) (lf 7896107289032050409536) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407344877742) (lf 9002749776382260445198) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 1597579) (lf 17249050817) (lf 127556503011396) (lf 1597579)) (node (lf 10478164998020038606860) (lf 1135006073083625524) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9076653869361651826838) (lf 10469621788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108003719927611542) (lf 9530466318) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 900803498022609030) (lf 3391789) (lf 8560181064089500958776) (lf 900803498022609030)) (node (lf 7046750217) (lf 684626313432203280) (lf 7046750217) (lf 7046750217)) (node (lf 12953559197) (lf 7822203208151649861676) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 1062940781927301158) (lf 15101321431) (lf 15101321431))) (node (node (lf 44533509398541) (lf 3228003) (lf 44533509398541) (lf 44533509398541)) (node (lf 26941189349391) (lf 5829873772398985314328) (lf 26941189349391) (lf 26941189349391)) (node (lf 14295801989) (lf 138550143057966) (lf 14295801989) (lf 14295801989)) (node (lf 16040927463) (lf 7305793433487435923464) (lf 16040927463) (lf 16040927463))) (node (node (lf 7822230220957683957892) (lf 810737553593761820) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 963853888912998424) (lf 1482805) (lf 1482805)) (node (lf 15906611397) (lf 9298167925027583557696) (lf 15906611397) (lf 15906611397)) (node (lf 8389566517) (lf 107762072190996) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 135255768875116) (lf 10000343173)) (node (lf 855771350710796430) (lf 13087801408) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 3825639449) (lf 94568603549726) (lf 3825639449) (lf 3825639449)) (node (lf 6510157849) (lf 1044920335634071572) (lf 6510157849) (lf 6510157849))) (node (node (lf 9731940491) (lf 3359035) (lf 9731940491) (lf 9731940491)) (node (lf 3154485291) (lf 9297870661063897497616) (lf 3154485291) (lf 3154485291)) (node (lf 12953575607) (lf 9297978762848117375020) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668560) (lf 936849887965347896) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 792713258540826760) (lf 3219847) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105015240155303) (lf 711652309242986520) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535120453701) (lf 109963242962996) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108541542600) (lf 90169349013516) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118208171548823) (lf 878297595452440606) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702322573461) (lf 6715326497336932417564) (lf 134702322573461) (lf 134702322573461)) (node (lf 1712209) (lf 1008922871206674510) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 127553416003606) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617368583) (lf 3178773) (lf 7231916400593078714404) (lf 2617368583)) (node (lf 99517413499013) (lf 1335374) (lf 99517413499013) (lf 99517413499013)) (node (lf 105565532881048) (lf 7084369466302363254814) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810587) (lf 12349038648) (lf 1810587) (lf 1810587))) (node (node (lf 17043571204107) (lf 3227973) (lf 17043571204107) (lf 17043571204107)) (node (lf 26941055082509) (lf 7379508356586416799760) (lf 26941055082509) (lf 26941055082509)) (node (lf 1441187618913452080) (lf 8265096202707324796972) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990891) (lf 7305541231908302716936) (lf 1990891) (lf 1990891))) (node (node (lf 1220629) (lf 1008895936393117712) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715618958) (lf 783709903281045528) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 57729796874249) (lf 105565330604086) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429788191944845590572) (lf 1153052355886694412) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7896026205551422750854) (lf 1135014319085289502) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 7822203199355556839452) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 138553498501216) (lf 14430134419) (lf 14430134419)) (node (lf 7852597305) (lf 134151425392676) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249001711) (lf 17181311024) (lf 77978150488493595035746308)) (node (lf 828746454143238280) (lf 11678277678) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802102669479) (lf 7822284264148849655836) (lf 135802102669479) (lf 135802102669479)) (node (lf 7986667591) (lf 10403020812) (lf 7986667591) (lf 7986667591))) (node (node (lf 79791760533807327459983364) (lf 3490079) (lf 9003056034351061729318) (lf 79791760533807327459983364)) (node (lf 1035923583015338118) (lf 15033172035) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4362575925) (lf 8265096195010743402526) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 891802896575283236) (lf 16980353237) (lf 16980353237))) (node (node (lf 783713206245908618) (lf 3391835) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 130304007577741) (lf 954842291477528592) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728707) (lf 954858784151945262) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 6493992579054663139336) (lf 15906676901) (lf 15906676901))) (node (node (lf 117108525703317) (lf 954870333587488792) (lf 117108525703317) (lf 117108525703317)) (node (lf 864788446912544912) (lf 864774696573861912) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027415749) (lf 954868679756595264) (lf 14027415749) (lf 14027415749)) (node (lf 16577896691) (lf 7674674275065304383502) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1089541) (lf 3162371) (lf 114362497499206) (lf 1089541)) (node (lf 990878240020267148) (lf 1008906383028650038) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 3825655861) (lf 9298113862040845713436) (lf 3825655861) (lf 3825655861)) (node (lf 712789) (lf 828747553117241358) (lf 712789) (lf 712789))) (node (node (lf 9597722763) (lf 3359023) (lf 8560226106682844512324) (lf 9597722763)) (node (lf 3825508361) (lf 9297843639466133225488) (lf 3825508361) (lf 3825508361)) (node (lf 16980091061) (lf 7379508371979579588652) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 828759092217905179) (lf 14967038111) (lf 14967038111))) (node (node (lf 10035389090457605750796) (lf 3309933) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 25841409253391) (lf 6715317487938654404632) (lf 25841409253391) (lf 25841409253391)) (node (lf 98530627489893313900199942) (lf 8264961099116549947444) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577847527) (lf 8560181037701221892104) (lf 16577847527) (lf 16577847527))) (node (node (lf 47830836387863) (lf 864780749122306076) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638464533) (lf 7896161310237346398232) (lf 31339638464533) (lf 31339638464533)) (node (lf 1062970472298791108) (lf 13422411848) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 139104664576213) (lf 135249863294996) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 11074117765) (lf 3326217) (lf 135256305746036) (lf 11074117765)) (node (lf 8191210140077751713934) (lf 954873085252239432) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 532537) (lf 7822203200455068467230) (lf 532537) (lf 532537)) (node (lf 778333) (lf 747682760361295894) (lf 778333) (lf 778333))) (node (node (lf 86321394720901) (lf 3506491) (lf 86321394720901) (lf 86321394720901)) (node (lf 11611234443) (lf 7379472327789397770256) (lf 11611234443) (lf 11611234443)) (node (lf 12819292335) (lf 105564659515436) (lf 12819292335) (lf 12819292335)) (node (lf 843843) (lf 891820488761327684) (lf 843843) (lf 843843))) (node (node (lf 936845489248256136) (lf 3441021) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 131404458762415) (lf 86871619387416) (lf 131404458762415) (lf 131404458762415)) (node (lf 57729796874311) (lf 1135006070466002996) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742763) (lf 108861046964236) (lf 7315742763) (lf 7315742763))) (node (node (lf 100615985488019) (lf 107212987547678) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716973625493) (lf 7822131141761518780444) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750363153) (lf 14362001486) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880279) (lf 9002749780780306956310) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4765048839) (lf 3211543) (lf 8560118002699601379364) (lf 4765048839)) (node (lf 1026919682631049378) (lf 963886874261880899) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 516147) (lf 8264961087021922041886) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 13288562758) (lf 1728715) (lf 1728715))) (node (node (lf 25840603750411) (lf 3162439) (lf 25840603750411) (lf 25840603750411)) (node (lf 90671650296583557193433100) (lf 98965710602256) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 106115557171377) (lf 9298122878036193493036) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990819) (lf 8559928836122088685576) (lf 1990819) (lf 1990819))) (node (node (lf 46732801155093) (lf 13087408144) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622125) (lf 95667712540696) (lf 35737416622125) (lf 35737416622125)) (node (lf 110514274869385) (lf 1008906378532208694) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726061) (lf 101164599672846) (lf 15906726061) (lf 15906726061))) (node (node (lf 1677910037) (lf 900814488306475052) (lf 1677910037) (lf 1677910037)) (node (lf 65424767508519) (lf 9297942725255005323292) (lf 65424767508519) (lf 65424767508519)) (node (lf 5704818709) (lf 698139315229851656) (lf 5704818709) (lf 5704818709)) (node (lf 1024123) (lf 101166210285606) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1335429) (lf 17248936127) (lf 127555697705016) (lf 1335429)) (node (lf 253979) (lf 819754092724666420) (lf 253979) (lf 253979)) (node (lf 135801968418967) (lf 9298023790048298139676) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038389123694614) (lf 828747552983023628) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 84122371432581) (lf 3260709) (lf 1153022671488221232) (lf 84122371432581)) (node (lf 3825524773) (lf 16913031292) (lf 3825524773) (lf 3825524773)) (node (lf 4094074925) (lf 117658348077086) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 1098968479434702884) (lf 16980353181) (lf 16980353181))) (node (node (lf 9346855575561) (lf 3375457) (lf 9346855575561) (lf 9346855575561)) (node (lf 6936768500368374268044) (lf 1134986279256702992) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 11953940559313576148996) (lf 1135002771931119662) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074085041038983332) (lf 6494001586253917896712) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 99516339626117) (lf 10201096216) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421747) (lf 105563317338136) (lf 3691421747) (lf 3691421747)) (node (lf 13624713357) (lf 1135012667535769664) (lf 13624713357) (lf 13624713357)) (node (lf 16577880243) (lf 7674737325460087685134) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630585349) (lf 3260675) (lf 17181491270) (lf 4630585349)) (node (lf 1302559) (lf 1135007169977540662) (lf 1302559) (lf 1302559)) (node (lf 35737953558553) (lf 9298167905236374257692) (lf 35737953558553) (lf 35737953558553)) (node (lf 712777) (lf 1071941932995690510) (lf 712777) (lf 712777))) (node (node (lf 13624270987) (lf 3195187) (lf 1153052362060709992) (lf 13624270987)) (node (lf 7046897713) (lf 9297861653864642740240) (lf 7046897713) (lf 7046897713)) (node (lf 9298023808193998979228) (lf 8264952087519248678956) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510321745) (lf 891809493645049904) (lf 6510321745) (lf 6510321745))) (node (node (lf 97316511015053) (lf 3285391) (lf 97316511015053) (lf 97316511015053)) (node (lf 91276186993368266130636814) (lf 7895909108658213191704) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 127008023060679) (lf 864790089736650804) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 9003056017858387312648) (lf 16577781927) (lf 16577781927))) (node (node (lf 84023517438318590189256710) (lf 963877533110681628) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337380) (lf 8265105198911463276568) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1062970471896088716) (lf 116561655005256) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104664461493) (lf 7305739396888977145876) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 13221798021) (lf 3293453) (lf 6789149506826970382372) (lf 13221798021)) (node (lf 417827) (lf 13422362691) (lf 417827) (lf 417827)) (node (lf 101717107974297) (lf 6715425577628246376478) (lf 101717107974297) (lf 101717107974297)) (node (lf 761883) (lf 1044920335768289302) (lf 761883) (lf 761883))) (node (node (lf 10537279629) (lf 3408193) (lf 10537279629) (lf 10537279629)) (node (lf 8633859947400709554314) (lf 9297933711458680799248) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1564847) (lf 109962706092076) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 1071965573368102982) (lf 1925349) (lf 1925349))) (node (node (lf 3422724115) (lf 3383707) (lf 3422724115) (lf 3422724115)) (node (lf 131403384971407) (lf 7379472332187444281368) (lf 131403384971407) (lf 131403384971407)) (node (lf 57729259986953) (lf 117659824472116) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 135249326424076) (lf 16040943819) (lf 16040943819))) (node (node (lf 118208171532423) (lf 963857187447791646) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702859460757) (lf 9297870667660967264284) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027399313) (lf 8265105231896812109908) (lf 14027399313) (lf 14027399313)) (node (lf 16577650871) (lf 96768029491236) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13355786375) (lf 3408153) (lf 9076680879959936892964) (lf 13355786375)) (node (lf 1368103) (lf 14227767363) (lf 1368103) (lf 1368103)) (node (lf 1564861) (lf 7822284265248361283614) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 15838961772) (lf 1810525) (lf 1810525))) (node (node (lf 81605370723237347941498886) (lf 3342663) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 90673421238059478307602444) (lf 100065222246416) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 869299194305118384) (lf 8264952088618760306734) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258149) (lf 90169080578056) (lf 7047258149) (lf 7047258149))) (node (node (lf 83417800140907063963435012) (lf 878287699444989976) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416622097) (lf 810731501045317656) (lf 35737416622097) (lf 35737416622097)) (node (lf 128107132035269) (lf 116560447045686) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980484269) (lf 127552879132686) (lf 16980484269) (lf 16980484269))) (node (node (lf 31337759285257) (lf 963877534184423468) (lf 31337759285257) (lf 31337759285257)) (node (lf 93694038668630720082395158) (lf 7896017197248293535772) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 117112149942421) (lf 747682759421771784) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020088513050675216444) (lf 134151559610406) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1335431) (lf 140753998954686) (lf 135252279214136) (lf 1335431)) (node (lf 1269899) (lf 954862082686738484) (lf 1269899) (lf 1269899)) (node (lf 7010591510958326464662) (lf 9298059818845317169180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 1071941932861472780) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 684626317392527492) (lf 3326247) (lf 1153049059767681072) (lf 684626317392527492)) (node (lf 3288653833) (lf 6420151563962208682000) (lf 3288653833) (lf 3288653833)) (node (lf 8389107757) (lf 6641611587432091074604) (lf 8389107757) (lf 8389107757)) (node (lf 6510338079) (lf 882796796832153638) (lf 6510338079) (lf 6510338079))) (node (node (lf 44531361898505) (lf 3514795) (lf 44531361898505) (lf 44531361898505)) (node (lf 8707709974640019669132) (lf 117657408552976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15369576645) (lf 8265105211006091182126) (lf 15369576645) (lf 15369576645)) (node (lf 7449927751) (lf 7674638242969750470664) (lf 7449927751) (lf 7449927751))) (node (node (lf 6641530511650192507012) (lf 1135014318682636312) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16308936883) (lf 8265042148516679974936) (lf 16308936883) (lf 16308936883)) (node (lf 14027366541) (lf 9298113881832055013440) (lf 14027366541) (lf 14027366541)) (node (lf 8389566579) (lf 6051207677487115059220) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 134155988795496) (lf 2483200005)) (node (lf 10551960982613777399822) (lf 954868679756505152) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 3825655833) (lf 7084324430306089467934) (lf 3825655833) (lf 3825655833)) (node (lf 6510256153) (lf 747682760227078164) (lf 6510256153) (lf 6510256153))) (node (node (lf 24740957921293) (lf 3359031) (lf 24740957921293) (lf 24740957921293)) (node (lf 10920940896786848202788) (lf 7379409277394614468624) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 4362592287) (lf 7379517379178834346028) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942032) (lf 1107982275759226928) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 97316510998665) (lf 3342711) (lf 97316510998665) (lf 97316510998665)) (node (lf 91277957943850287122137102) (lf 6346391613663047041048) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1035937878814244998) (lf 9298023803242437673012) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 860233) (lf 7674485122781442850828) (lf 860233) (lf 860233))) (node (node (lf 100615582834835) (lf 1134996726765027356) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973740181) (lf 9298167903037351002136) (lf 101716973740181) (lf 101716973740181)) (node (lf 61028331806735) (lf 9298122893429356281928) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135041812513980596) (lf 90170020102166) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1543577607) (lf 3375377) (lf 9002758795676143108132) (lf 1543577607)) (node (lf 1466531) (lf 1135017070347386952) (lf 1466531) (lf 1466531)) (node (lf 105565532897460) (lf 7896017198347805163550) (lf 105565532897460) (lf 105565532897460)) (node (lf 104576584825608356753915930) (lf 11141341222) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 11610988677) (lf 3522881) (lf 11610988677) (lf 11610988677)) (node (lf 59926672416811) (lf 7822203192758487072784) (lf 59926672416811) (lf 59926672416811)) (node (lf 11806208975238779568176) (lf 1008900880974069804) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 1108013062084804712) (lf 1925351) (lf 1925351))) (node (node (lf 14161191059) (lf 107212048023568) (lf 14161191059) (lf 14161191059)) (node (lf 7010555477762724118670) (lf 94568200896536) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7047028805) (lf 7379562420672666271798) (lf 7047028805) (lf 7047028805)) (node (lf 68726792478765) (lf 9002839847275296391180) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7895918115861830975622) (lf 10940039198) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 8264916049926136627228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 138552693194836) (lf 14430150867) (lf 14430150867)) (node (lf 974965) (lf 114360215797796) (lf 974965) (lf 974965)))) (node (node (node (lf 11208417415) (lf 3440925) (lf 9076870031144286797860) (lf 11208417415)) (node (lf 56628540203047) (lf 14362001443) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564851) (lf 8265042151815214858270) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 16375570548) (lf 8389369941) (lf 8389369941))) (node (node (lf 87420906365063) (lf 3539279) (lf 87420906365063) (lf 87420906365063)) (node (lf 95119232770189) (lf 8265006115321614434320) (lf 95119232770189) (lf 95119232770189)) (node (lf 1153027620096901296) (lf 8264961095818015064110) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852564549) (lf 107761266884616) (lf 7852564549) (lf 7852564549))) (node (node (lf 86321931657363) (lf 810737553325326360) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362477585) (lf 7084369463003828371480) (lf 4362477585) (lf 4362477585)) (node (lf 1044949476249747652) (lf 9298167919530025418806) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13503516619794991923246) (lf 17181032462) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10330428896601853558792) (lf 1135001675037114412) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123407757334) (lf 7084369465202851627036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 891797947497889800) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224719069) (lf 107763951239216) (lf 141304224719069) (lf 141304224719069)))))) (node (node (node (node (node (lf 90119) (lf 1153060609204125884) (lf 130853695766576) (lf 90119)) (node (lf 828746454143238280) (lf 1008901984982138926) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015777091735) (lf 9297978754052024352796) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002017000365523092) (lf 1107970729612066824) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 1677860873) (lf 3408159) (lf 1153018272770555942) (lf 1677860873)) (node (lf 127005338427527) (lf 1135024766928781398) (lf 127005338427527) (lf 127005338427527)) (node (lf 1400987) (lf 1008893184392675358) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 792723704772952100) (lf 16980386013) (lf 16980386013))) (node (node (lf 6420178585566483398790) (lf 3211609) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130304007577765) (lf 8265042144118633463824) (lf 130304007577765) (lf 130304007577765)) (node (lf 1614019) (lf 105564793733166) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 135249057988616) (lf 15638241445) (lf 15638241445))) (node (node (lf 117110136283283) (lf 107212584894488) (lf 117110136283283) (lf 117110136283283)) (node (lf 864788446912544912) (lf 100065759117336) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1663051) (lf 8265042170506912530496) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 1153011674090078222) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1335443) (lf 17248821441) (lf 134153572876356) (lf 1335443)) (node (lf 85837127663780156267462668) (lf 1135006070465912884) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9076653868811560468630) (lf 1134992876326469660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553853078) (lf 738675560569667598) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 900803498022609028) (lf 3440941) (lf 1153055657374416952) (lf 900803498022609028)) (node (lf 3825606693) (lf 7822104113566684741648) (lf 3825606693) (lf 3825606693)) (node (lf 16980123837) (lf 8264925065921484406828) (lf 16980123837) (lf 16980123837)) (node (lf 1843423) (lf 1071947981182058534) (lf 1843423) (lf 1843423))) (node (node (lf 44533509398537) (lf 3309923) (lf 44533509398537) (lf 44533509398537)) (node (lf 26941189316623) (lf 6346382606463792283672) (lf 26941189316623) (lf 26941189316623)) (node (lf 8412670170696942895236) (lf 7084369478396991160372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 7674728314962298044424) (lf 16577798375) (lf 16577798375))) (node (node (lf 7822230220957885309060) (lf 878300893853155356) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339638579237) (lf 1008889885857792024) (lf 31339638579237) (lf 31339638579237)) (node (lf 14832672909) (lf 138551351017536) (lf 14832672909) (lf 14832672909)) (node (lf 7852564533) (lf 108861583835156) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 11074084997) (lf 3178761) (lf 17181802604) (lf 11074084997)) (node (lf 999886538786652302) (lf 1135012667535679552) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 466997) (lf 9297933719155262193694) (lf 466997) (lf 466997)) (node (lf 794649) (lf 10403102742) (lf 794649) (lf 794649))) (node (node (lf 95118293049483) (lf 3391803) (lf 95118293049483) (lf 95118293049483)) (node (lf 3020251147) (lf 6420241635954756255760) (lf 3020251147) (lf 3020251147)) (node (lf 12953575599) (lf 864785691690139692) (lf 12953575599) (lf 12953575599)) (node (lf 140752589652176) (lf 1044936279022436408) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 936828446616682632) (lf 3375485) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 97318524477583) (lf 7822131139562495524888) (lf 97318524477583) (lf 97318524477583)) (node (lf 4899528773) (lf 954862082686828596) (lf 4899528773) (lf 4899528773)) (node (lf 15638249672) (lf 91268860657676) (lf 15638249672) (lf 15638249672))) (node (node (lf 100615582834823) (lf 810737553727979550) (lf 100615582834823) (lf 100615582834823)) (node (lf 103916265447589) (lf 7084261378811794538524) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750412361) (lf 14227767374) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798647) (lf 135249997512726) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4764852231) (lf 3195157) (lf 8560081973902582349860) (lf 4764852231)) (node (lf 125906229502117) (lf 639043) (lf 125906229502117) (lf 125906229502117)) (node (lf 516157) (lf 819741998834958366) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 13154607172) (lf 1827027) (lf 1827027))) (node (node (lf 25840603766799) (lf 3260741) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926672416805) (lf 810727102998806544) (lf 59926672416805) (lf 59926672416805)) (node (lf 106115691389105) (lf 116559775957036) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925315) (lf 78074452492296) (lf 1925315) (lf 1925315))) (node (node (lf 29139004465171) (lf 9663963152) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781505959233624260750) (lf 7822203197156533583896) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7047028745) (lf 109963377180726) (lf 7047028745) (lf 7047028745)) (node (lf 1639378441399468076) (lf 90169483231246) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1253401) (lf 783720904101576748) (lf 1253401) (lf 1253401)) (node (lf 31339772796951) (lf 7895990175650529263644) (lf 31339772796951) (lf 31339772796951)) (node (lf 8929188018558074372242) (lf 1269883) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 958521) (lf 135250937036836) (lf 958521) (lf 958521))))) (node (node (node (node (lf 1106053) (lf 17249001695) (lf 107764488110136) (lf 1106053)) (node (lf 101165338640520) (lf 13087653934) (lf 101165338640520) (lf 101165338640520)) (node (lf 135802102669463) (lf 7896071240443822080028) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839052823) (lf 738675560435449868) (lf 5839052823) (lf 5839052823))) (node (node (lf 84122371432583) (lf 3522847) (lf 1153049059096592422) (lf 84122371432583)) (node (lf 1035927981061849222) (lf 15033983072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362575917) (lf 116558836432926) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 1044925283906158628) (lf 14832803997) (lf 14832803997))) (node (node (lf 783713206245908614) (lf 3490139) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 130304812884133) (lf 963849490866487312) (lf 130304812884133) (lf 130304812884133)) (node (lf 1613893) (lf 963865983540903982) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 6789140484234552836104) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516071190661) (lf 963853888912908312) (lf 99516071190661) (lf 99516071190661)) (node (lf 105564995960976) (lf 7822284261949826400280) (lf 105564995960976) (lf 105564995960976)) (node (lf 15906513099) (lf 963875879145553984) (lf 15906513099) (lf 15906513099)) (node (lf 16443662547) (lf 8560117990604973473806) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 872488965) (lf 3187075) (lf 127556637229126) (lf 872488965)) (node (lf 990895282651873428) (lf 1008913531129298998) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 31339772813337) (lf 8265105201110486532124) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510272585) (lf 882790748645785614) (lf 6510272585) (lf 6510272585))) (node (node (lf 11476770955) (lf 3408175) (lf 8560226107782356140102) (lf 11476770955)) (node (lf 7046897701) (lf 7379400270195359711248) (lf 7046897701) (lf 7046897701)) (node (lf 12684992669) (lf 810742496161595436) (lf 12684992669) (lf 12684992669)) (node (lf 1826975) (lf 828759098861748272) (lf 1826975) (lf 1826975))) (node (node (lf 10035389090457605750792) (lf 3162479) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 61026049810471) (lf 7084252369413516525592) (lf 61026049810471) (lf 61026049810471)) (node (lf 98531217785703672605851654) (lf 100067638165556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 1153030365385375752) (lf 16040911047) (lf 16040911047))) (node (node (lf 47832447000599) (lf 900827138327379996) (lf 47832447000599) (lf 47832447000599)) (node (lf 64325255864341) (lf 8265096191712208519192) (lf 64325255864341) (lf 64325255864341)) (node (lf 990906280788394124) (lf 1135017065582280776) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 139104664576181) (lf 17181081620) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 13221601413) (lf 3178765) (lf 17181868148) (lf 13221601413)) (node (lf 303139) (lf 963880277192015939) (lf 303139) (lf 303139)) (node (lf 4362543129) (lf 8264925058224903012382) (lf 4362543129) (lf 4362543129)) (node (lf 761939) (lf 792718756635082774) (lf 761939) (lf 761939))) (node (node (lf 95117487743109) (lf 3522875) (lf 95117487743109) (lf 95117487743109)) (node (lf 15772000427) (lf 7822194185559232315408) (lf 15772000427) (lf 15772000427)) (node (lf 12819292319) (lf 900814488709169196) (lf 12819292319) (lf 12819292319)) (node (lf 942147) (lf 1044942876092203076) (lf 942147) (lf 942147))) (node (node (lf 936845489248239752) (lf 3473789) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 131403519221903) (lf 6420241640352802766872) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535120453641) (lf 8265096207105371308084) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 114358605185036) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171532435) (lf 954852741804097566) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702591025317) (lf 7895918118056491204636) (lf 134702591025317) (lf 134702591025317)) (node (lf 1513254010252492816) (lf 15033172046) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16577880247) (lf 9076536757075279380502) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9597689991) (lf 3277079) (lf 9002839860469435924516) (lf 9597689991)) (node (lf 1026915284114751620) (lf 963886881576763476) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 516139) (lf 100066161770526) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 13959913552) (lf 1728667) (lf 1728667))) (node (node (lf 43432789794827) (lf 3211591) (lf 43432789794827) (lf 43432789794827)) (node (lf 90673421238059478307651620) (lf 9297969740255699828752) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 141300197728441) (lf 123156845821996) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 81372987424776) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 29139004465157) (lf 1134986279256350736) (lf 29139004465157) (lf 29139004465157)) (node (lf 26941189365777) (lf 9297942723055982067736) (lf 26941189365777) (lf 26941189365777)) (node (lf 128107132035271) (lf 12214452278) (lf 128107132035271) (lf 128107132035271)) (node (lf 16980484325) (lf 107761669537806) (lf 16980484325) (lf 16980484325))) (node (node (lf 31337759301641) (lf 94568939372588) (lf 31337759301641) (lf 31337759301641)) (node (lf 65424767508503) (lf 7379508363183486566428) (lf 65424767508503) (lf 65424767508503)) (node (lf 7852433429) (lf 698140414741495816) (lf 7852433429) (lf 7852433429)) (node (lf 1007731) (lf 108862791794726) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1597573) (lf 16577847487) (lf 129754720993336) (lf 1597573)) (node (lf 1286299) (lf 864790088998453300) (lf 1286299) (lf 1286299)) (node (lf 105015642742935) (lf 900805692616146972) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 936833944040112140) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 110510650499205) (lf 3309861) (lf 1153029268558086192) (lf 110510650499205)) (node (lf 2617548809) (lf 5756068777307456864272) (lf 2617548809) (lf 2617548809)) (node (lf 4094074909) (lf 123155906297886) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 1107975678689460260) (lf 1826911) (lf 1826911))) (node (node (lf 26939175854093) (lf 3408225) (lf 26939175854093) (lf 26939175854093)) (node (lf 8707709976289488486564) (lf 8265096187314162008080) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 97926681115941660810297348) (lf 7896161322331974303790) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 6789149491433807593480) (lf 1892455) (lf 1892455))) (node (node (lf 117108525670533) (lf 13087473688) (lf 117108525670533) (lf 117108525670533)) (node (lf 92487031301390908245950482) (lf 9298023787849274884120) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15906463885) (lf 7896161332227578953792) (lf 15906463885) (lf 15906463885)) (node (lf 16309182643) (lf 8560226076996030562318) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1409392645) (lf 3293443) (lf 127557308317776) (lf 1409392645)) (node (lf 10551816850382935736334) (lf 1135014320695902262) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362543159) (lf 138548935098396) (lf 4362543159) (lf 4362543159)) (node (lf 712729) (lf 698140415546802196) (lf 712729) (lf 712729))) (node (node (lf 7453250302387237781643) (lf 3375413) (lf 1153052362329145452) (lf 7453250302387237781643)) (node (lf 7046832137) (lf 6346391609265000529936) (lf 7046832137) (lf 7046832137)) (node (lf 1564735) (lf 98967589650476) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 936845489918836784) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 97316511015049) (lf 3482023) (lf 97316511015049) (lf 97316511015049)) (node (lf 91277957943850287122169894) (lf 8264843990133075312664) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 118210990497927) (lf 7822284277342989189172) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 1153049057083326472) (lf 15503777959) (lf 15503777959))) (node (node (lf 84023517546404981246148614) (lf 10940022812) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337364) (lf 117657945423896) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1062970472298741900) (lf 9298113886230101524552) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 139104664330421) (lf 8560117993903508357140) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 7231862348606289805445) (lf 3162383) (lf 7231871364596804927524) (lf 7231862348606289805445)) (node (lf 1351843) (lf 13423370312) (lf 1351843) (lf 1351843)) (node (lf 106115288719513) (lf 7084360459103108497438) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007711) (lf 1071941933532561430) (lf 1007711) (lf 1007711))) (node (node (lf 11611021453) (lf 3440961) (lf 11611021453) (lf 11611021453)) (node (lf 1417261) (lf 7084333429808762830864) (lf 1417261) (lf 1417261)) (node (lf 1564831) (lf 9298059827641410191404) (lf 1564831) (lf 1564831)) (node (lf 1990885) (lf 1044949473161969744) (lf 1990885) (lf 1990885))) (node (node (lf 3422740499) (lf 878288798419763216) (lf 3422740499) (lf 3422740499)) (node (lf 105015105872015) (lf 774702704026288152) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436416069) (lf 123157382692916) (lf 5436416069) (lf 5436416069)) (node (lf 16040943787) (lf 17181016076) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782210711) (lf 963877533244899358) (lf 118209782210711) (lf 118209782210711)) (node (lf 134702322458773) (lf 6715389547731715719196) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206673) (lf 117661971955796) (lf 15101206673) (lf 15101206673)) (node (lf 135805189939383) (lf 101166076067876) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 10134610055) (lf 3424537) (lf 8560181053094384680996) (lf 10134610055)) (node (lf 3691372583) (lf 14228676692) (lf 3691372583) (lf 3691372583)) (node (lf 1548467) (lf 8265006123018195828766) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 15973179502) (lf 6510321749) (lf 6510321749))) (node (node (lf 81605370723245044590043142) (lf 3359055) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318390292645) (lf 9297978747454954586128) (lf 97318390292645) (lf 97318390292645)) (node (lf 1153027620231151800) (lf 98967723868206) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852630117) (lf 91268592222216) (lf 7852630117) (lf 7852630117))) (node (node (lf 83418980840616371656237074) (lf 734173610880778264) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362477613) (lf 8264952076524132401176) (lf 4362477613) (lf 4362477613)) (node (lf 114912455598217) (lf 9298113876334496874550) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135037413930598572) (lf 130851414065166) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1677893641) (lf 11543085091) (lf 1677893641) (lf 1677893641)) (node (lf 93696104730989123407855654) (lf 8264952078723155656732) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206597) (lf 792718755695558664) (lf 134705007206597) (lf 134705007206597)) (node (lf 14020088513050138345532) (lf 135251071254566) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1597575) (lf 140753462083774) (lf 17181376568) (lf 1597575)) (node (lf 1286173) (lf 1008905283517022260) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925158) (lf 954848888547295260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951430) (lf 698140415144149006) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 7379382255801213173892) (lf 3424553) (lf 1153056756349190192) (lf 7379382255801213173892)) (node (lf 7046832167) (lf 6715299469142098378768) (lf 7046832167) (lf 7046832167)) (node (lf 8389107741) (lf 7084333445201925619756) (lf 8389107741) (lf 8389107741)) (node (lf 6376054863) (lf 891803996086911014) (lf 6376054863) (lf 6376054863))) (node (node (lf 44533509398543) (lf 3539297) (lf 44533509398543) (lf 44533509398543)) (node (lf 8707709976289488437388) (lf 123154966773776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490495621) (lf 117659421818926) (lf 13490495621) (lf 13490495621)) (node (lf 7449927719) (lf 8560081958509419560968) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822122132367603810436) (lf 734173611149213724) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282388627) (lf 109961363914776) (lf 12282388627) (lf 12282388627)) (node (lf 15906611409) (lf 117660629778496) (lf 15906611409) (lf 15906611409)) (node (lf 7852679221) (lf 90169885884436) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 135255500439656) (lf 4630683653)) (node (lf 86441664369572064459407374) (lf 1008911880586788928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362543157) (lf 774706002561171486) (lf 4362543157) (lf 4362543157)) (node (lf 696393) (lf 792718756500865044) (lf 696393) (lf 696393))) (node (node (lf 9887652990688889487364) (lf 3408183) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 10920940896786848202760) (lf 711647911196475408) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 4228309039) (lf 7822239236948668891180) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095056) (lf 140749300785200) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 114908697043081) (lf 3424633) (lf 114908697043081) (lf 114908697043081)) (node (lf 97318524510375) (lf 6420178589958019465240) (lf 97318524510375) (lf 97318524510375)) (node (lf 8486466154191170060422) (lf 900818886755680308) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541542600) (lf 1152999579327774732) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118207768879251) (lf 1135014318951071772) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025331) (lf 138548666662936) (lf 134702591025331) (lf 134702591025331)) (node (lf 61028197523471) (lf 123158724870216) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135041812513849524) (lf 91269531746326) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 2617319431) (lf 3408145) (lf 9076545771971115532324) (lf 2617319431)) (node (lf 1351717) (lf 117653516173379) (lf 1351717) (lf 1351717)) (node (lf 864792845495992472) (lf 8264952079822667284510) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827037) (lf 11812429872) (lf 1827037) (lf 1827037))) (node (node (lf 11611119757) (lf 3547567) (lf 11611119757) (lf 11611119757)) (node (lf 24741897609229) (lf 95667175669776) (lf 24741897609229) (lf 24741897609229)) (node (lf 1441187619047702584) (lf 11543363628) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 5460866824533992112136) (lf 1990887) (lf 1990887))) (node (node (lf 12013723795) (lf 954852740864573456) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 9297933715856727310360) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 4899512329) (lf 864791189248278582) (lf 4899512329) (lf 4899512329)) (node (lf 1639378441399517284) (lf 7305793435686459179020) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7896026205551489900690) (lf 10603749406) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9002839869819446395028) (lf 94568469331996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309199059) (lf 123159664394326) (lf 16309199059) (lf 16309199059)) (node (lf 974953) (lf 127554355527716) (lf 974953) (lf 974953)))) (node (node (node (lf 13355901063) (lf 3473693) (lf 1153052357497307172) (lf 13355901063)) (node (lf 56628540137479) (lf 14362632278) (lf 56628540137479) (lf 56628540137479)) (node (lf 1564843) (lf 109961766567966) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 16510050422) (lf 6241820701) (lf 6241820701))) (node (node (lf 96216999387271) (lf 3178833) (lf 96216999387271) (lf 96216999387271)) (node (lf 130303739125925) (lf 105562780467216) (lf 130303739125925) (lf 130303739125925)) (node (lf 565315) (lf 100067235512366) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 108860778528776) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516071190675) (lf 810731500307120152) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 819738700300075032) (lf 106114751783085) (lf 106114751783085)) (node (lf 936859236700815496) (lf 138550679928886) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1648378493358686254) (lf 6789140487533087719438) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 84122774184073) (lf 900815593925050414) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957927) (lf 7822239228152575868956) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364932) (lf 936833943771676680) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141304224719037) (lf 108863462883376) (lf 141304224719037) (lf 141304224719037)))))))
set_option maxRecDepth 524288 in
private def p36875 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x469e10a84c301e208f28c1c4bb230546963d987ad0ddd468e35b84e11236247446d4249843209228d0c2cb06fe0d8a8cfc4cb103d467610985ef0445466e348880889fb201c404878d034f1c2437741a18342004c0d344fb84ae011c38883cf04e1029e27e847509f50296053800f014920ce03880a49063003441988308a8301fc2a0519986fe440243bc94110ed1506284861d0e6615028cbc4d51041465612c840b051d464e268881aa32315bc3a345f78be617dc339518f84b21cac146518d81660d44083518b8e061d028c4c3a10911461e34585b2a30b0e6420f5183892613828c0c56922e945fe283825700aa00aa8bec5dd0ce545e62b5917890cf2514433492f928624ba71ace350ce523a648988e891232514448517b8f1a1f628bcc72922e902de10e80b6a2ef0d1419f8488921324d4484513f816a0422442d13f110914ee284853aa2eb142429e51738e5e1cdc1af516d8a1245b2421c88f0d6e210c48f51718d3a1a8c66e5167a2ce22128b7c5c1107e222a148c2910e621cd4410516d8e6e14f28b5c735051d45a62e986bea1971a2486548f78d3619ec2e086b711ee459e4aa8914a2cb065c0c2802aa2c706040c8802aa2c30b2c1b1422f8d1e08ba8afc68b0c014576399915b8a1215028acd1410d6d455e28487370a8144ee10b913aa2ab096439b8290a2a7129427c51518d0a174c2d7514f8bba181a8a6c8e510a724ec4295139842e44e28a5c95511ed21a649a8868925724ec49551498f1a1eea8a3cde50eea33ba8a2c94511c5450e39b828e91f321ec48b483f907e23e2452c94b1149450686b8916a27f25544a35131843244c2482c83d120944f610b9130a2771a4c89cc4a50461225e4748913112d44de2518880920f238c4a28906a19b1a4c86651359176250443e51318d2a44c2899c219043a0422898c4b3046144be3d284990fe944b645d8941129944ae165835ea2531c9c39f51278fc61f9c80a4749a02a1f8481f47478e8e1b4c3a45125a0361fa481e5123888e09847eb51219082254288fc0b90eb6220288ec0871df144660cd85250c11445686b90faa203128c27a50fb892e4452874c459219d43862138e2189060d9a4a4c0db046122e612d825d09112206165831a908b162c339483b89621dd4405410f821e175c2e986b90d0a171441188271c4243846c488b91102359c22684910972137c46a883b129221143ee8dc11bcf1fb487448458972113424890fb09be236441f886311aa20ec4a488d3108a22f41658d45223206a46f390f904920e4c1fb827522020d9c4068783203a1d1c1dd903f22370a647f351018352438c88084631df607c45cf510184120ef410750e380de028400881089bcf11346a282cb092208646f38e631cfe2c24231880d06fa397c88d83470e6a388c3a391011ce21a04871511b843a086472e836701c60424037812f04120a5c1e68e5aa2330b2c1fc83fd072609d487c8e470432087473f880d06ce01dc084511791aa137a88ac7ed0d021e943fa5113897243b287dc443092237046b387ed0d021e9425c90faa22343cc26f510f907e218c09648818922084c5848dc11ace335434084b9086e0dec05e888109b9443646a887b929621ea87ad0f309b922e66c490e11172306a66bc45f1ff52d562548314917343345aa8cd7117212ac27281990c8236d266bc493091e335a125c10504952d565aa8b9f219a443427284ab11732c246e08d6719aa35143f684b9086e0e541bd87a521ea137446988d5108a20ec46288b912920ed43fa82e10caa11ca886d0cd02ca062c5848dc11ace33546a284b9086e0e541bd87a509ba0edc885c8d52213252c45c51078a1614343395105872a0eda87ec0dd04ca0c72875c3bb21f143866c48b091b5a370424990e121d631fa870c215097a1a8c074823d110a211446984df09c2110c1bd8d4519aa438487f4b55a1fa122c2478b54a1c31f843f487e71cfe39c48708e7aa20705943cd8602a20336bc0748c80a1ff0e6487c50fd8926124460e50fb89be43cc3fa50f9859612a424450f784261a0411150f58fda110c3d284dd0fe643ce86b88d4a1e312ac0c584e4a1df2c0c0788abc834708c411684ab034538865848d891b5a34246e08375097603ac24984e111a621144428e210432092412590eb00ee359c6848a53071e0a2413b8feaa1db0e541fc4e219b5a043463f8e210d4608f2875c219049243940eb8b9f0c6e36ea874c6810fe9439e0c98210a1cb08640e18248a1c71f8c3fa50e18fa6437e381873e995b1c3c293410f8bae174c584810f09ae12dc6d68c7f042a03a4351823d110a2114469882309aa3704684849306ea1382087c8271b1104360868019021d248646984dc91bb210c46e482f905e24843684b55a19a2d5424c8cd6916324dc4584b55a19a13945aa818b195922b64aa88aca1bb056401550db8432092a86cc5dd0c05435e4a58948a1ab234c869c9551109223648e888ca1a302e418d50cf894213d2866c21701be432e2578230a19312ec248821306da138405e888191b60894420c8411101431e10980bd044a04b4862c87b1296217a861c69b0d6d08be10b818d045d430637286dd043209240e281c30fb1139610b822e89c7139423384e2a17f084c33d8491044542f610a869d097a08ea85dc5890b5942e63ac84870ce5) (ReplayFast.packedGroup 6 0x4dc41952e5837600aa971c13701414b8609e809c8efb03e4015431f8d961df218cc31908f20c7a96fc56d22e94b7609b809ca5b71ccc8ba5237807e48da8efc07521ff1cbc8ba4359899a43fa147c07304b2477c398835306b20a3a96cc07324a52276468889ca5af13cc232428f851e4b561ff8488927b13cc2314871927a21c2969c09d25a30044085516b84b2106c8b552cf906223ba966c259081a1cd414552cb84b20a3c14683ff22ed068e34981a2a4a70964929523789fe1bcc91b52c9a21a136a941c501250548460ae86728bf317e4908451789fe145a934c75324d14b1e2568488a58b102c23152c38e5a4942925c7092495450e12c840b22854b060588672a4bb1e34387925ca4a71cd492952bf82a607b40db52af840a4aba30bc61b0c2d4af6394873ea577142403f861d0a7d4ae63458602a56f1ca429ec50900ea14f295ac74b0ef9215e4a18856a567150c3a34933927624ca958c2e90df249d2957c045014524d635386c2918b1cac39f486f92aa2314239484b90de24d442552ad85f2051a955c4a907c14aa6279838ea4b31c9c92c52a78b7e4a4495152a58f0a1b943ec52a38e3a16fc29752a18dca1e120dcc0e703714a7e28487290ae614f294ec2592285226e44d80f48c1307fc05146058c0a1984304529b89460c5294cc70323a54a5e393917a8a4f141c293529586664a4e297929181ea216c478528f8d1e08b2946c74125171b543c252898cda19a430f528789060d7292cd2590fb14a16393918aa507183c29852818e5649fe2bc9222a4fb00fc2f681530a2e06dc470886b928621aa93dc5bf0ef949e61a08488a4ef0f241de8488a4eb1d2c3b044098806102417c52738f2a1222938c347231d49be37086e3005549b620084888b4f169c2ca86728c2f185c339526b8d56207a934c34105f602cc16a526784021182390c0610e4149963c884888833104c20c8488927b234449e4923928a248c36852638e02493a930c259051d497e394856b2445238e471808ca4bb17f41e887c0a4b702b409a810aa4b31b5c3a052578e021d0292ac4d50911494e206828ea4a31d3c3c2524f8e4e1d02926c701248d492e3c687fb0f75492643d8886a3bb0b4c24448e3a3ba238a3fec0350c4d17ee2fd87fd0f75491e3958740a48b1cac8ca524389ae1abc40e47218a021c843068530a4830d248c7523f89ae0c26357824885f30c2417c8488a47b4514477462789fe1bf42f585168c4b18943338626a2db02048b6523b8bba188a91cc78d0e1e1bba91bc5ed0a2d32b62838caca46b140429881b5246223ca212c7210c2614c2211c42308fa109244dc89b10b724ec42d52338026003c0ed45398a1214e2918c93510dd0f8e03d853c87bf0f8c23b83dea45f1a0c916c6a50d7d450e0409142a45707143568622a45306343478602a44f174c3e152258aea488e382873ea443124c246848f1971078e0fd81f71f45077e0f1801b03bd487e90f92211fbe0ab480a522185620ae47eb521f9e063bec1578ef4a43b095c026826aa43705640ce47c38d061afa3dfc7c30dae1efa0d1c0210192068a90cc94f115324dc45452178f4a1ea46ce5215858a0cea909c71304e548462fa8672a41f02b4070520d8f1a1ef2905c78d0e1e1ef2904c6a70d7d481e266841ca40b05640ee5203815a042a900c0ad020d47fe45c84890f2a0e8a8fec8270d89468626391a0a3f7042c16680ad06391b1e25184cb09f11b16363865f0d89233e23988df119d23064a088c08463085c11851f98d521afa8fbc5df0f3147d60568108a3e7096c166802aa3e3131c27a51ef803a1bba8f6c7230a5f140429751eb840a11928f4c50100da14c28f3c39909114796029819ea3c7096439886eea3c315e439f51df8e6201cc14651dd928a21228edc8130ce547668e288fe91db23b44a18846a3af043404151d58036008408451d189aa473e165835c8be71e8c7bc43138e121fec18985a50eee17cc40986be8be716a43fd87091056132c251880d0be6121c8e884f5062a473c12b805504e1474627991d0a3a71c943a051d19cfe1f8473151cf89460f3c2798314a39b172c6e651cb88e6234c4aa88c4912f093c44b8262a39312ec26e493f8922137a41ec83d127d145627f8514a38b250c47651c3a38a470c155829f1fa547167ea900305323faa8e0c6650ce216ba3f9c7ed0fe546f6392873e8f1f0efc24443138e121fec3bb8813101a205418986650ce21afc2d7882b061a46f43c787bca37b11ec27a866f0cca0f4430087bb0f1f1b7c3a085ab9cfe1f7c7384313902a204c38487fb0eee46f418685970b560c0418986bf0ce61224415878f09ea0efc3de51bd902a203440987090ff61ddc8de86df0dda1e448e086850d1620ac3e184a321f2122417d82ff09ea114c3a0828b2389471e27f86f30ab214528e2d1c50fbe3fdc14f900aa38b400c8e1cff305263f7a8e0c81510261afc41584a3237f1e141658488a37b1fec38487bb0f7a1a2c25486bf0b5e20ac336860107a20f1427a82fb091117ce3fd87090b26169440986730f1e17cc3dd51bb8f1e19ca8dcc2cb0166041a8dbd1b7024a045c7b951b79e72047c7a751b58f6e201a8d9c159033d46c60e286ad049946be35784d7103d439626790e4a35b1a2c28d85aea3571aac3ea881ca353085426081ab0475)) (q (ReplayFast.packedGroup 6 0x24f62ac8543127906e67ee92ef11ea227447992310e4601947eb8fbd25ea06e2588c0711622249497849418ab2026c0f385431fba3d6497788ef0e4616ec280806504a203cc2bc857320ee080c1028fd9127a3e7c7de92f502a6039601f883101ca250249ec93d264e3f7283bc0f31fae1f9c3f08fe5250a3f9a83acfe7252e3f927acc55901e6252e2b98fda90af252c2e740f381e641d47f18fd31fbe01947ee85590a1e15f403a892525e241dc3f487df1fae215c8ae8f589fc73f742ac850f0afa01d483b8fe31fa541de2de907922b61f7c39990769fc73f7c38d87df26563f9c7f48205101a3e7c7f188df06664c4447050778e5e41f2079c0f31fa61564294857d0a8641dc09e8fdf0fc61f7c97b932b1fce49747f252f79fba4bbc477850125ed41de7ef8fbd26561f7c3f18fe71fca49743bf81ed1f3d1dfe7ee92ef11e224cc481852920ee16ec7ef87df265a3ef497a8f9f1fce3fa40a9880d12823f8c073877ea65b3f742e8893d8c622c3a079d32d01e6416c3f487df20aa417c49e906081e73f74038892525e216ec28085590a864bbc47788f110b603ca996c20326573f7c3f48fd6a0eb1564994857d20e601d43ef915d20e94ca62ac856d1fb524f6207893ca64f47648f6532589a2122296ec35908c50546279839081e701941288f45015603cc11a81dd240a054496e8f9ea64711e411841b983e60fac55481b90501471e20081e090af02ac8e3803b11c2239442b885301ea02fc19082d7071213cc7f4532187a217fa588c09d002607740f084cf21b62c3c55286a90c662c4298fc8cd10f14c76397915a836703940d9531b8c8e18c4554531989ae4c5e35790daa0f316f48ad872f20f14c560c38162a38f00ec8e3531388ea109a988c92f0efd4c3e08f8fd4a0ef1c6c3919076a61b01cc051530b894a13927e6c4c904893f2e38287031f963f34984c03f0c4d3f3e3068fcea60f0e6c0b1530580e60282892d12520da415414f9062a6071a4c11653018c024bfe33685aea5fb1abc12352fb8cd21afa97cc0732231252e48188e48ab33d9c8978fdd129615647ed85bb1b564bd697a8fdaa5ef01941288f9f1e8a3ef40a98037015620c297ac60f1f7949ee2fe8caca25f01d429d494980ea25224a5c7471fba44bc03a894aa1c3162c05b50c79d1a19ca581c4cd21c11b2628a86c90a5d156697a90c700e215644a4927b00862c0c7ee50c780e215644a4927b0092431c7ee45598ab24bd6038927b002607840ee84cf0092010c86d865f20e319a42d74559a0e23f7493d804900861564581c09525e22c0c7b385bb1fb54bc67b381191e8915660388558a0e301c429d45598a764bc483b855920e149ee038927b0146080c7eb4b9b8c62191c5cd52f38e3214ba8ecd1d90ba149ee93d8fdca4fb1c0439f527ba4fa01c429d8f6724f63f6c03385bb1b5618347f38727014245ac0898fd323da0a6c4788fd510b604f47a280ab01ea0c841998fe3251646f2978c54d0a8a41ca971c3d50bfd4b862f68512a5bb00dc418527d8fd23f7a93dc54b1fb548e6060802aa46f1aa486d5235904e029a8cec68904593e0e2dd85b91f0544be29d894b1fb9449e34286c2a24b4494833829b20b5449615182b520a544661a491138e620a32863c5570a9641c244dc33311360a024aac3e503bd0036434800c929715842a590768a7f1cdc29f49498e5214fa4a2c1ed24f9250e33d919c928301ac91a493b8936431a49cc71d24f50c4e3a78312852309641484937a24e4492493c07925c5249602192e0923b01bc96e491b8a0e48e2212c5010849244e34591188447084c1114237842a08da11ec2150479244634989488ff31fb43fc4263849e098a112c2130449089e10982268443084c110451189fe1442289c4ff0a25146627f8518921f10ac889423f842a08fa11dc215047508e610a82388503094414045318a0214c2125c4d3049524363f6912e8feb1fb43fa452d8a0214b2299c5010a651fde3f687f691bf157491b488f91be223a441c8df1105232e48e88ca91f7247448d48d1923a23ea41cc8d110712136468884c906f244c41b485592262152450c9371141218e49b88629177250445d489f9282227a464c94b119120d64a588348f1725543c548cd92aa233245ec9551179240e49d8902872f25141cb4851928a2142416c94310591e2e49c878a8da3249c368490b924a1b4232ec9110cb92336485865c9197243c32e48c9921a1972239c8cd08e5231e4648472916b232c2394835918e11ca1cbc8b5072d003641a800c905b20b40064837906e003241cc83900194bbe391806d0b7614ba947c217251d4a8e03392a28e43154c39043e38a120f8a909c257242547b603691eca36308648d851a78d46469a8ccc4c72331465603e9194a31b01e48c650cb842e432a0b1c21b02c50b5612d82d4851b0964146428b84b20a2a115c217045508b610b822c8467085c119427384ae09ca138c25704e109b612b826c84df095c137428984b20a2229fc5090a7d0e8e12e83a28bcf14342f3426b84ae09aa123c219048d093610c824c848b08641224de7893e379a8b5c07d22d54aee39992baa48b01f4922526984b649a2938c07924e146ae26891aaa2ab02048aa483b8d2220ea976c48308fe107a975c02b0dc20a32974c35b232d4b9e2ee861e9067) (q (ReplayFast.packedGroup 6 0x223419d543b8e1a09b2a1cc835117e0fd2446c88d116550de89683b4a86b1a0c9d3543388e20ed2a18c39508620ed2a17c7110e1a202aa16c0d5227550ae1c190e8a85312cc4045427896608ba16cc47105b20ed2a12c7c907f120de14192068da320dc36854238f36379a3a9c4c50ea550864a993b6a83f175c34286bea83b033c061802aa83719a42d954198b1616cc2d794178e16149aa0ac8cb12a1504e45e87c9121d504687a87f4a81f0e54a06c7ab27c1502e424808ca8131374a03d0f30fed501634386a72807208c3605401835208229ffc39527c312649f053fd89821a840d887c9047e0fe49fdc8c111114fe6398828aa7ef01e41b153eb895e4faa9fac8230d894fce2eb86bea7e317840b153ef852e420a9f6d0d70fe94fae3449398a7d3034c115831b062a06249f153e78d4603c411f53e5862a4f8e3868270a7c30edc45d894d0fe94f7e24f86810eb61fda9d7c4a306fe4eba9eec5dd0c414f6e069913ca7b31e6c1ee53d784ee0fda9eac5d70d894bee97d85b2a7a7064c1ee53d180f200aa9ddc4a32775230e45888c2a79f035c18d53cd8cfa24329e5c6a921c94f261ca8277116a22c419b53c7894e4ec29d1c4d327454f163998538a78705a411153c1a1ae24329dfc3e109060c5a9dec5dd0bfd4eee265882709f14ee633e87a30fe94ede3d18de6a76b066427253b3899613da9d8c383275f131c27c53ad898e0d8a9d5c1af07f14ea61ca886e929f253c3d287f8a74f1a9436053a582e6089a9d1c101246d4e8634186c0a73f04041b15397a72e07f29cec7330a794e6e388826ca733034c118539790f621d2867c4c508a6433a9cac05104d54e4e383826ca7231a2489c538f8d1208c29c6c07f0a754e2e262845709ed4e26431888a954b07fc9024a9d954a2a740788a98a70f011c1375385929215cc0e580a2929315cc4a450dd80ee43729c1c6ad04914e0619d88b111694dfe03d90fe9ecf01e47b352a18dbe4a829bec0310abe49729bdc04d04dd4de6389805504dd4d8e3899362a6b301449ac53778d5a436a9bac79107454dce38391d2a6e31c4c02a914ca6df0a341ac9260a6db0bdc9b5c75705a94da637286d50f814d261a39348a6cf01441eb9326a6cb0f3c138536380aa149a9b0c3e525394d7e17e8488a6bb01548ae527b80a649ea9adc1b70c16456a9acc70726af0f341385355810245e29a1c72926854d4e37f8514a6a31c1c3a0534f8aea1d0a9a6c5890eb14d2e1cc8420a69304ec1c54895912a05e29a3c7290ad6437a9a2c08125954d0e2b783e2a68301f48ae533fa67a4b2c369827104de0eec17b917709121014144533d86060f1c135533b8ade1d0a99cc7370519139e17b848886970c0c17b83bb09120d2c273838ea66f01e48ae5335805e045499653338e3a018401785b902464cac297532d80b64cb2998c45907214cbe3839246a65b4a8c995c8ed01194ca642780bea64f1c44138531187321334210530f8cbe188a97bc6d304dd4bd62548880a5c3035c2d852d98326436296bc1bf02c54b3e038820301454a5e023807322b94a16383826ea507199c35f525d8bda145a911c071013945763958707229b4984146827106b209ba889c71304e12a6e1b68a9aa0fb1cac91150798e5615ec3a15077809215dc050507582a602ac01b9064a0e701c4101809ca0cb14049678f58a0bf011c1355059907223d4299489b8b7a1c7c44d505780e602727f1c0750ae602827edc075253d225643488949fb301242bc80a09f9f01bc04e4fcb831612ac34984e49f93451428a4f9f917e0fe22dbc82b09d220822d8c5b10cc616da7cec03f25c11df60ac877d24093d9e1ad91129eb301ac941475388ae13d2180c3010ab31d4c2ac46c980761b22588c8a911691b262e7890111fe45148e286c8961f019c951832b2521255632386311749252e1cc83d881ef0b4c377406580ca255496c8fe701ee1cac3ee894a92ab01947eb932b0e561f9c4a5d18b1fc92506381924690b748f495146f1879613bc2324559815e0b5207bcfdf26561f7c96c8fe681e7132427c40e58c8e18c45db40659ece3f4c7ee8065261e1bc407285590a8603dc2bc8fd51fb2019c97788f5113a1c8c193828107ca16ec478885b01e603d400088ef228a189c7de83f320e924f6392925081ef24f414f8fde81e703cc07b493d80ca3f523bfc6f9015600ec17480bf229a1452378c559129601948e140f3846a255414040e58ab2026c0328fdd261e0394378857320b216ec07946f181ca3f74032930f0ab2026c2a1905b0de216ec03387190a5e23c4481932c8de303942ac90590ada3f8c82b40e59fba019498785590136150c3788203040a1dfc2b98fdb1fba4bbc47791450b7603923bfc6f1040a080c2ac809b03ce150c3bf80651fc64ca4839829f20c91bc60328fd505363f5a288c70123a506e6349930a80cb3d9c0328fd281e72c3c307860d1f92417c101872720aa1f9c8c5905c81cb2c3c3078fcf1f3a1c9c7e5874080cb15642a18fdd1eb24bbc477914501e615e4032813d01ca18ec7ec8f450076144a072c1130b764c9a032c9410ab2150c7ee8f5925de23bc8a285bb01e615e42b98b11037224f47ec8fbd25ea01947cf80e51fce1c9c5d286410e821bc428840e58fba3f947f483d125ad0196391850100ca09440a981ed01c9) (ReplayFast.packedGroup 6 0x37f46fd866b0cca19bc30f86010bda183468b4e09a9aa12043358e091d4f1c9c4104e09a566397c704848729aa12041b185690e024cec146829d1c223a9c74f92931c5138262b4870129aa0874243848104320444923835e918b15a472f859b1c125344a6a85690b363824a678701090e120476688c506bd3b36a6a85690b363824a6787011cbe53049a794db15b24af476654cf8baa5364a6754dd86da2b4aa67ce5f299e121c240836315be536e8c78e34a9af0aa41598e889c1353546f485690e02397c10d821d1c121ddc37386e90dba00aca6b94db1bea0a6c75294b51bf1536e72f94d50ad21c0470487770dba121c24094daa9af121c24094d729b7536c1b1828ca9b71d0ca6cc5d52265535e7018487090237d41af8329269e37ac08b8ea51c0a37ec332866f00a237b430387430be2175456e4e099bf6380c38084870902199433794d7248e37d41af83291c1252d49ac8e051bda181c2f88d1a9c1338243fd847b090a4e4c70d805107b9535e38087410e563a92a6ac5690a225352766c5530abe3b32a6ac50f1ce1534e2a194d30a9246f476954d38a8646f47674e17824e048470b54d182423832a67c11b0242382aa66c14f22654a4e0558117161f16fc587524b80ce4a4a287ce5f04360874287924b1bf645fc1558df2a87b014c90d524b856e397a287ce5f0ad2143c3f487e30fbe0adc332866f1bf238147048e070e12492c3c687fb287a1802a65c74f23c552f614c8e869d67141c2848580931b086c332866f043a3acc9908e3f0c0217b40f6898d131200aa990c21b042e1994337819f26420672a5dc265062949be030805f00ba3ad474c91431c9d3b2615c82b11d5e4d5c7434e958436087493749fb890e120410e82190e4a1cac1af81109097212c0db45699cbe39d44fd86710cca52f42b4477f8156045c05f45699be2383476489fb1d2a52ec2b4877f056e38cc9a7835b29930a74751477f856e1dfc7678055297f0aa4747477f824215243bf45698ad20adc76945698ce2199439791750ad216d2a5dc6710cca16ca74ac2a91d294d1e2a985631da13a5674a80851d4a4dcc7644e9585663b2439293511d12494c74b92990fba3a52764c9fb002a005c23d8487063619c433584810cca121433790b929760d7ca5f82a9056e0acc9a38e931db63b24383872b24a653229a3c6650ce227ec335866f2172121c24094bb06be52fc15482b705664d1c2da54c98dde52d43cc5347802a005c242866f00aa014c7078e8f1d1238ec395870524a6530c377879921be4d1c2a185751d1a4ccc7ee54bf890e1204a5d835f0cca19ac338866f217227ec00a801708f60c6c2428e77297e37a417494cb0a1e532415582a71c0237e43958705248a494c3778def1c0e1e6486f93470aea37f43108dff0c2616e466d54cb8ce219942da54c9a99201540248df2a99337ec0238e8aa987086c10c81e703ea07a47448e4b0816076aa5dd4bb297e530ca6254c780a638eaa62cdf31d4a0adc146872b1d1d530ea5f94bb1d4a0aa4155828d0e563802a60d34f028952fe332867113f652f602485b4a9771994338821d043645fc2da52eb84b24baa71ace3506560c9c7534e358ce219ac332866f1c520ca471a534f843a086408849fb8ce2086c332821d13f652ec74385b30b6a141c01582591d321b8c36d8299269e3ae2a5dc47b090e0c6c70dc21b043a52ea4fdce1b08f6121c18d821b043a27ec17382e91c1e52ee13782570db200aa4fdc47b090e0c6c10d821d13f227ec01554b9897a137aa5bce910af23a967528293055237d2752ce85053a37ca748ce9105560a7c7424e919d1e0a4c7514e1b8436087470d8ea50056095c74882e508f6121c18d89f89d4b11ec243831b296e3a94a5c82931d2152e636c826ea96f19c410d8665043a096401585070b6946d634684ad23694dc639b808126e152d61e7826ca96718ec58c54b18e161c242ff54af9182235aa56c7550ce552ae34780b50ce552a633d93c2a94f44f4025946ca94b073c0ea802aa947177430054a185a20d8aa4fc7af0f6a1bbaa4ec4cf0d5a075c124549b8dbe1b4c3e054998b0a15fc394915aa92f19eca445495899e070c12254938d5a071412354918d5a0714124548f899e074c122548d8b961a6c47cc67b291223e435b548b8e1e49ec293846b81b608ca17ac66d0cd2188a178c2f508d60bc2a44c49b017a0892a43c5db0b6152162598806a8531a54a14546d8d2a51b2a3ec48f06da51f2a41d12d077151c634a947086cb1aac40e436186ca11fc1b05481831a4a3aa20c4ab288151fe1b5947d858a0bcaa28c7d528a134a622184371a5151ee35386890d81043e08786c0a8f3063430054778392083aa3ac4d5103d51ce34490f0a8e3062ca36546f81aa44f2a36c4b309c951ae259913d0b46466aa34c5d72411519e06a822ca8cb132c4139454a7fb0e549fe53d5904e4f52a31c8ad0669518639a828aa8bf19e4486545d894e132c41284f8a8b7129c40454598d12515e413944ea8ab128422c84f6a8a701e4144545183961082a27c6a70d81513645d83b4a897132c41284f6a893209440354478d56467aa22c49504c2111c1dc5443898e0e0c27a5441831608aaa1fc70d04dd4f660b293d8a857131ca15543d87a21ef20aec15d0f271e4c2f349358d12175c4138934911b)))) (q (q (ReplayFast.packedGroup 6 0x399c332866f0c0217b40f68bb0827f06a43388665027e38ec212891d1bf6028c49288c50b5d240610d821d12012316335866f0af223142b6862104b237f2714c21b043a1b9c374802a9bf738a40528543084a247409f80731c76121c2408e350a220d9c1c5830d1cde01d40398dfb1c1a04647114e35931a396a714c425123a38ec09f80910e8e01d403981a90cd619bc3108dfd80ca263672e82991ce1109671d813f1bfa1094037807300ea3a344c681a90cd619bc31093211c7a0a4c032498d8a221c0403a807300de493c74844259bfa38ec09f81a90cd619bc051809d084a04cc7148e8d0ae618849908e3d00ca0a4c4c64e299d2a06a4243821b0cd61204337821d04b2494c146802b06c6142431480651cbe0aac2888e709bfb38ec09f8dfd0146231412c8e969bfb1c2c0d484870cd61204337806f00e601d41ae8e971d1a1444894862900ca3a441498e351d4238a474f8ea91bfa184a748c66b035219bc3148481090e0d7475b8e2b1d6a3a6475d8ebd1bfa0ccc309c6131a1d3a367488e8c9d2f15e4a5b8e8d9d7252f474c4e3b827e1c34749826f06220c7c0398e3b1c8627ea745c72d0f09390e2bc87469c770c448e0413f9c7604fc0a1831f012201cc3a389fa9c77166c0d4866b0cca19bc052809d0a8615ec2b8805900de01cc31093210c0238f471d870d1d2609bc1888e8b1d9e39147218ed29d17094438d829f1c56384c75a90751c7d38ee33786650c0219ac0d486211c763a2c7218ed305323a32745ce8b05323b3a71dce45053238ea749c307287d38f633786650c0219ac0d486211d3e3a7471e8e438c1e17b40f68bac9c631c449b24e2f8a9214ba70dc04b01c1385e09f8e1180860282707c34f02190ca610d821d0651382600781109c0f1a0424f87f69c073afc14e8eaa9bff435426f45559d72155475a4dfd8b7a16ec76a4dfb9c4638347358e771cba02ac2dc871d00ce4a526f7c081267137ae45488d89bd33a4c1588eda99b71204335881e93ff397c15b8e7093f7397c738829f1cb927d64fa8e99056e3a8a4fac29d054a3ae24f3c2b31d3500360068178927b0c7c72f8e0d022e0484711806f1be1240636c86db00550c7e4808e5f063e095c12c8e90863f0c7c4f3893d1cbe0aac0238e5a93cf24f418f8e5f0436087401582b505560a7c4fa809d0db2279a4fac93d1cbe087410d802b0db2109418f85d5053e0aac15a80a313cf3a5472d8e5d1cc609c422a9260927b39c4480c425063e173e2bd8746884b0c7c21286710cca096446285ae8ad3011c70d450f8e5649f2003c5b9000d109628784871d86397c2b4848106ba109471a893d1d21109672f85cf0902121c1ae842508f63b0c18a831f12021b8c4f382e51d1a4b7c8e04901863e4704462c21b043a141c024802a8b9f3b0c2e78e5e884b3b0c72f84250b9f38441498e0e884b121c2878671084a11ec76183151cde0c7c72f86650b5e1204243835d0b9e086c10e80491d2a00ac37488c50f0a38d2462d4b713fd173e10d821d0a8a173c0248e9500561ba43c28e3513ce28041728f828b9f3a2c7178e9d05ca16ec1938ca28a1f3b0c72f8e910ad20c7c38089fb23c24702212c6710cca141c2d7432984ae011c015431f9cbe121c240821d04322314704831f1bfe3b4470b94d51db210941af8ea102220ca40a48e310b7e2b6a212ce5f118a143c99d872b29aa121c240828d299a0d8a18fc5691cbe143c4628e092676086c10e84251bd227d46f9917f1bf6144418f40078a8a00ec2e786c91202001c47fc851017d0c7e6fe85450076049410e82191c0616e438e9293257a37ac48088ff022245144978321063e14524face5f084a37a47048dfd0a1e231499d8569090e11ec335866f04be0b9418a82a71d4a37e492292531bde18a470386130a22336c2dc8e02884b231470493471cbe23142b4850f26761c04212829d248e3842212ce5f0552390c0178e5f118a385c2878e09267619c4243821b08f619ac332866f043a4d3c18a90c700c20acc75294d7084a0964922925311ea392c3148e97109a184c04689f5298600aca6391c0a69f231476152bd8b72173a721ce5f118a143c704933b0ce2086c332821d05ca390c42391c5269e4af4212c6710cd6199433790c71d120184752924524a6392c2128e96a69f0acc72f4ec38ce2086c332821d2579390e72f88c50a1e382499d8e4300c2017c02e8e9f1ca649141598ec29c87397c172802f118a385c2878e092676023414e82b3269e3a7c7468ec3248a4d6472981e91c854d3e72f82e5118a385c287933b0ad2086c10e935b0b9e23fc8e2852f0e3a4d3c8bf85111d254d6e72f829d05ca086c10e85b90b764d3c8bf8e851d2653141ad8e26a69f23148e0533b9c0219c410d8665043a0aa495e8e8e9c13143c72f821b043a4cec7008e0922fe52fa704ce5f0a1e231499d8ed71c02385c10e821b0a12382412c802b005a1cdc767855b05523a3c0288e4526b639549b0934ea6b7450c68b534f80ba054c0f4808d108e21ac9ad4e099c124cee46286710cca497c2d752bda2fe16ba7cec8491d9b45147ce4e098a1e397ca648e00918b143c4628e709bdb494c4104d1785663b1a462d4d51cbe15a4243847b0e02231418a8e090e82380c10e821b22fe121c240872b0e521c9c74a8df506be01441948ded1c0e) (q (ReplayFast.packedGroup 6 0x41d61dd831c9f3b0dd48c14f838f9e1bba719c68f1c653b76167934c9db712e48884ed991ba137a76ac6a104793b4e1c7900c9da3038c86d4ecf81ce06ac11b4ec98f024d32763c0e904793b0e26784889d8306a41054ebf8352509275ec4ab1cb13aee0d886a1047516b633685ac9d731a04a444eb789060c7275ac319063a0b2c1c74eaf84be0bc2755c18b095608ca754c4ab09c91b262a286c89c8338fc72048e3807a238a752c21729550b6624a82d89d471cdc9a24ea180ce4a9a0d1c01103453a7e2648d169d3b0dd4a6e4e2f80c238ba74dc4d128a13a662ee94789d2f125c9e1454f8a9e4cca01cc03926a53a4601f925c9d1f057c8e34b9b8c862e6a3c5c7ef0f150e5e12a839693cf127c4f34e8d80824d4a744c71129693a1e253944a8ffb157c3fe4aa580e22a92742c4af2731396634793b49cab132491b4e4f8b7e1c7419592b49223085c488424b8432092a725c4a5045d056e1e2815a9c8f1a54a42453f810214fa722c0552425390635791af2486439439687d89c7f1324a484e3da8660bb271bc6a90d8138ce2728231015a4592716c49f0d0221ec86b822327b2379a715c67d02d6127c1114e27895a064c3db83dc9c3f123c1bd84da9c331a4ca454e158cfe5222709c0d32881381606a94809c070e640e184551a1a4bf41ad8e01905646ba6fcc44f09c537de11e9389025d37b6255822e801b02ac01b800c9bd31a840d6823a9a2f0e1427c4d0d8386133c20e4ad986be0d8c05693d093eb124c9dc49e78d0208922d2c6930461164e3ba919a87fb164c2d2867287f70ff423683fa8ef71d2c3bd48ff8d4645bc11c48e38bde0ec40bc415b82b64dd2187c70d061e09ba42cc579256d1c8602086ff0a2d184e70681151c4515a603b81108aab399c2a38e6a8a5f43bc56c431f80f644ca186c01f23dd04fe379851481eb1f54314402f9cea0c3409f856913ea03d4188831f010204fc2b480f50e1a0c4418f800f04de0b5c3908271079a27d403c807d00b224f4243866b090219bc29782b71da6391470c8e551c6600c40f48555005e238c1b18edb0c523b7419586128aab02ac769870d0b7e16ec76d8ed70b3602fca698851281514be09f856913ea03d4188831f00f21c34007826f05ae1c8413883cd00fa016449e85551c5638fc7098e4f015600c40f4808d11fe212207ac0f51d720ac474340f5856e52fa017c74f027e121433789f50e621c848ca852f056e0aa47698e331d1e018408d870d06220c7c70c801f001e00bc05591e304e209bc1e782d70f324b3419080f510b221443bf452f827e1c842aa8e4f1d6a3ae493782b10e323a1c297870d062223d418f893d1c262134007802f011a3b240f48e3e8e431c8415c82b71d5d1c8668b8eb8827f498c92b872b0e4a1c843808311063e003c138813f1be2279c1e792851a1a1d1c41d866b0cca45a42db4d0d827e37c492b872b1c05279e68689e71d31343614e82a11d5d0c4602683108e4304fc926872091c7121c24092cd27ee494a390cea51d323a1c14b8df6861b39d41868701249e19ac2408e58861b39d409f88e3061a1c3418394b50e42343470087e31c09343673882a51cb91c8673a830d11c63a4c0078dec861b04fc1868df08ad304fc6f8430d827e38d46868569001e01e47138721022604541868e188e43238c09f8e351bf238dc686856901023b4c2a980791c4e3a3c01981f1265a392c6f4456991c604fc71a8df91c6e3434747803303e20174335866f24a63b7431185690e42211c04685430aa614fc7694721a38a1c848ab8ed28ad304fc71a8d0d022615a47138115023a38642d18ed69bf3086c335866f043201f48b5840b2286187c0f24d0d8562396a471c13f11c637e46868e3c9bf337e46fe8e0091c704fc6fa8e93060e0144026802d00aa47049a48df11c5a016c4718ec71c323b3c722855f03f604547ce808c91c7016c2b382b91c82385476081f711be04544714df59c3e38046fa82a31bf138b671982b91c5937ce7238df31bea0a546fc4e598a222082186c217043a0c3272bc7010a22394e92788209c7704440a34deda23219ac2408dec9c6b38ec71a8e009ca31f542134e4d8096051a713ce330562389a725c7310692494271bce550562392a70fce1f1c6d391e72382ad05423a12723ce9b052e3a2271ecec705623a22686c2b91a1938ee71d8ea3052e3a3a71dc2a505623a1271bcec7054a3a6a71acdf5053237ca70fc2b905423a8a6fec2af057237ca686ce01055a3a3a462c1cb041515a610e8219068e041a212c1ff01390c3618680e086231c34188826e827f15a409f924d1cb904fe09f8e6305360a542124569827e398c73882af056a109672d8dfb1cbd04fe212813f24a649342d5413f884a04fc2b4874701323a5492b4425827e024c03984250ad327ec4c68dfb1cb510963808511225212043358820827f121c24086650cde04fc462842500de01cc03a807106ba39347278e1f1ca60a7c14983271caa392c288935909f6395c7218e371cb2181c2df8e510be23432212c8c5027e086c10c831f0086028c74a85691bfa391c0ee81db081e10926fece8d232a392c72782ab1ca915a61888568918b37ec09f821b0432391c03881dd03b6103c2058e5b118a26326fdc0471d2523163a384258cd619bc2b9861e827f04fc02280491c72) (ReplayFast.packedGroup 6 0xe44254838f059610a427188d3117a434c740874708aa135424484e707260efc1ce91b128f252148208fe9209e1f6c14c83f6aa9f013c30042bf84ee0afaa97c4d70d5e5422854c06f00ee0822611cfcb1845380e25e924c98471fc4aa790a9242654bc7018493097a138446988d521a621ec9268c22aa9f42a490984931af612e427088d510f654d20bdc2d1091105de0e485370c49000e0bd800302ed5536330866d0b69552e43d837b2a5555260c9839b27e1551e176954584be0f7aaa1c25d2991550660184371ff554fe26a86af1c020d3c86d553d8fee44844f34e039c06325a854d52f0fe254843f890a8a837197ca0d50a9905642a28d8c6af09aa20aca3a92430f060d3c8d887d8aa77397c1ac5539859e12221f8c21521a622b41f8886ea5cb07049725433892650cc270553780de0282a9accef1d7230caa99c437212954c606f822aaa5f0df408987f110560e3c2269094aa57235427054eb895212241ec826523e5443e35094ea8cb7443c4454615aa5614ac32d861497a3310c75c8bd0aa5b329c75c8be8aa0f541c66053f183764fc2611ccdd1d72308aa95c5c90a5617026fbc5c91bed54a60868f6aaa4f08441058071014148a62ee9228aa4b0e4c4375523898608f2a90c35910563a02a8fc21b073643e2a8ec681093e543c11154d5820a5352a8dc82b248554663ea8420aa2f0654235551581d23642a89c0e709863b52a71cd0d0386538c14655119eda514c7f6550fa242379aa86c8a910fd542e0868c871ed95426a819440aa0f3ae460155058a36528aa81d0db015a4ccaa80c07d051953fe35790e4a9fb12ec8c182c528c6234aa7dd0db01664ccaa7cc7bb07b94ce62549339091153de0c18195005553d60d483faa90b31b46b686a318da521411e4dc5991a37146b98baf0d4646a2a79d10d09c153c686a84e0a9df12f42278dff1bd153b625e80e90d4653ae76384e0a9d30f7c9bc86049f17113c7a54ec7a1aa08f2531d4c31aae298c4158f8b092646bca738ec7103e134485454e7897612f46274f8b90563e2c854d4c71af53e2e7c5872d102e20ac1cc87cf2151536e2278b6aa1533a041be8d212306235443d90d713ea3764854838d19de425475c844f18663f2c5dd50a9895238b42448c33059e0664a66826707b13e2e3bc882b1d020df424992431f164ed427088d321a622b49da837d1a4235ec64b843701ce08dc85483f306793e2e921839909a2107c39894db190e04341c68f8aa9cb162c99954e380f24bf2148c29100f24c5aa70c8d329bf434c8d38dce9d8f0df427088d321a646bc34b8ec6a5171b4c94548afa76a484c3bc8cef1a420b146e780eb067622bc458887b11b23ae470f8c331f96533aa6dc4a907321344931c489059e1e12531d4c31aae20ac531921324c553662418479090e03daa6bc48308f20f6aa6ac1030055534e3d18dd88f330e743cc54d187b60f74028826ea99f35ec21a8bbaa99b2a3c54586ee94c7298c41594cc9d8f373c7638c96a99b0b2c26a849328ea46bc40d866b0d2e0d645479479299e1db43b994c50e6a0df4a6654cfa8ea2a3c26a866b10360b2c76494cf298a1c9c39a901f20820a8c7fc54cf8da61b5c26a9475103619ac35583590fb153361b384e101c6234c869823d192d53261cd802a94c720aca6449db89aa1e043c194cd069e0d2486d89db090a398c72e8e231cfe107c1f6948493b70d64a628a63145e276c21980e91ed9533626a837d0f021e0c72f8ffb06b253142198a2ea9930b2c25494c90ee6099c18b8349203e3fe414a8fe8a9931e043c184d51d020d64a628a2f298f10cc80f54c5895243e445c839d0ddd530e8638d568b5b1a2c28d85ad0bfd22368d384c311190fc619a83f1046d5306869823ca97f1e6c1f054bd8326471a7c1c7d31f05396634984ab1cb22444272824b034652de0c1802aa96b0d7ca128362a95716242c582d4a91713543e987cf01ef22e407b8488a90b35b40748c6ca8f312f425c8c6ca8a30dd41bd8ca6a8970134942543f81c64c5c64353b589764ed2a19c8d521ae27d2929c07924a5509603c9260a8474434271540b9a0a0dcc7b58d051ac6514c9fbc27706e63faa9ecc2c306394f461b98f6aa78746dc7a4900102323daa9dac4b919f94e660918f48a6cb0094085536189120eec18a516189aa45829adc39d09114d4e36b86d30fb14d3e75b83e0a69304346438f7ca68f122445c82cf0ddd4d160869344a38312a48e053459ed6321e6438d1101d2313a643c0e701d6321a99dc2cd02154ce616693338492436c03b810aa643435426d44e789520eec27352bd80420782863d0c71b454ade0918f08a56b01bc97e52a79df23fac937c0730511431e2148493218e1d6c953921309c6235486b87f70d0219f493752a78eb6124c214837d09c6235486b87f70d02433461950eb859612a401790eb06294a560d483f8a18f20ac21490c72426138c46a90d710f6124c6778eb9277249be6198ebd1bb1498e1c8900ca4bb02cc16a524d81d21a8c11e521386f633ba863c49308520df427188d521ae431c76951ef8352478e29b93dca3c3099418c50c789aa431a8e3c51b0c09431e86384631d020d62863d3b91bb2064c863851b1866508c30251c1862e45fe1dd8488a2af1abc26b8820a1df1e0c37750c7859612a410b80df21f2))) (q (ReplayFast.packedGroup 6 0x12a40ca80d904554ce608984a926724c5e04e94eb008a08aa94cc4a91eea0f349af822a82c70ca4254811302c64a64122920326760c5294cc16309520864517953906523dd42298a0908b210a46f281a9262e281c5b58be92386021c9cb816502d60f8468c87b90f624a64377872722ad4c5e0b183291eea114c22c931726730dcc7f58ef9052e3f5298bc4a902260274a758013062a078435694fa82c728bc10c83291eea114c50484a904ca0f3424491f3262e058c3338248a62f4ce498b50079fd63dac1999006a673090c0898a2f04324ce2517c3291eea114c25484590226120c1cd83bb062a28bc901d203048928be08981e10d5a540a504ca0927ee28baa75c0430139535e3ec880f27b9462e3dd83da9ca7474c7294f75aa420ca46f94e9584ea0a2c953872b0572400a6f9c4a909ea368a194c3291be6567c966845309e64fe440d4e5daaf63c6a6f9c3291be6114cacf4df38652044c1c784f31ff21d6669082771af517ee98b92430bf61abc03b82488bf746bc39691fa8653567c2fd8df307320964254811309ee0ca42108735101a0a3400f80730eb20f6c4a0921e8eb30e64254826705ee0c1c7c1875909110ca61cc84a900fa106c8c79119051a2084335848905ee0ca4acc921e86531b841cc84a90652487c13282f71d2a1222194c4a903fe0f6417b8329091137ce2fd94531be60a2c395926f2a16321c77382b91ee937d604384391df537ce73085fbab3e12a408995a32b5613dc1cc841f101e20343e78df30bf634826f9c399083e1f4c20e956f231637d46f945fb8732107425481c7037a3974a7584890db2441c17b94d70bf60f6272ec21d1cba39dc08383331c4556be3a091d30e4e206aad5d5a32b5635eaa10c49f21ee220ca1055ad80de02840088106ab5710eca855223a466488aad4c9e7218a04a2ad3d5a7055a0a847e955a79dee0a5477a55a5ab4a0a8c1508f02ab4b3fcc15c8ef6ab47044c10c95a307321074686956f231712a41cc841f0fa6122417b83db2316487aad1cd7b2b0e34829cbc49f272e43daac3c2772b0d568645e8878a3f749448fd52d380de4b4aacfc113071d55be25480712ade0272acec2af1fa5566e42089e6ab3312a482b956f84ca55baacbd5211b4556563bc881eab2701c40f05591887a2e4aac7c043062937d66fa82670e8153ae254848929d6063c8f9558da7f2518440d558b86c60d74398958980e64982ac3c43b1fd9548626c9520ab0b113c7fd489589aa2252ac1d11d1775560626990f8aaff029477c557d83ae10828aad46122aa0a2403e8624aaf73c4c14c8f36aaf31724097552186fa5482abbc4b9086a137aa5fd0f71bce0594a5f5575866a11c41fa556f808a0f62ab6c08701162e72a90d56d2a4255baab9c82b201955be3ed84632ada54843ed956eaae3021c77d556fa99e20ac80f42918d5e135c1484ecf977a348c64c8ecf1af946c68d88d7caadb20ac0898ed2aad7124c3fa5569814a3c22ab3c7d510414d2608993488ecf06a411d47638922123c5ee46cb8ece1b2c3b147598ce21d6275bc4a91d6e0f62ab2c4551189558e3c19196aac3176c7b948958f061e04a6247db912a062ca3687daaab303a432d47db8fb6379275fcdeb28f937861c9847d2922092475f8de0aaaf434c07383f10cae08f244ac89508aa555caac84552426044c1c89550aabb133410c81c31a1a12241a892fcaab30d642268e62aaaf225422a9556aaa311347fd54e389a211541cc81c31a1a108439a94e29983441c27e48958fb622546608de51866044caa8839108520df427188d510f61244757837d2a82471c6df87470e7a400aaa8d55118654a561c99294aaa30b2c214837d09c6235443d87db09220b5c256914710761edc1e79558998311346604e27a4924932660ccc1203e1134415921309c6389c46a54c789aa1e0c1af94858e6a455a757c16503263abaa3fc4d50d5e441c37794d50f060d9a757c223044219fc05e8ce49c4f229443d84ad242633bc6199541017a1a443db81931d5d330625488951982164c3ed8895298e33061be8c330922135441582cb0fb6113427188d510f6398c87c84a905ae451c41d87b70786556244acc33112a1f6c089838d1c4e3304a3f8de499830df49da9485198254cc6014cc1892253cc8da9095086e330470a8d72aa8333bc70a8dd8a90b54cc6be4e279056389c619947f9a420df49da84292aa2235443d8491114a12b467780bd1c2a51fc3488dd90eb65212713c113071a0df4aa0882b06fa4ed424884e111aa21ec4528e270d225572713d3b506fa124427088d510f6234c109882b2ac210dc6608e1529120b146b986531c4d5586089955f871a3feaaaec4ad194e02f470a82211a3205943db8eaf90160f7c3ad8eae9c4f389c43751c78f6e471a713c3931c4d39863578290912b12a43ed88950b26379244ac1132aae0e3c1be882b186610a427188d510f6234c9da81e70922398410984a905ae0e9441d8775079e0f4418b8319200a3f547d082c301721bec01e886f044a098c0aa867f1129531ea638d7caab70c743fd83deaab30c7405c82250cfe3762aabc37d022611341c78ffaaaab11fc18e55538cfe4322aa8c4db1c3e12445ee550b8226542aa42c7b7101546c613b8d229847325c9268dce8fb7044c61187f1074a298c415837d201a) (q (ReplayFast.packedGroup 6 0xe64a928d7c8da334841b984a11e324dbc05e82c5272e0e64901427d83520ca213dc27d04f61b42a92c4bf087a39944374eaf893621e445182211d5e0bb2901c49b07b60f7412f816524054e5e16280bd09360dcc10987ed1d7221e443f88a905da097c6bd83db097e5492901d20304413abe0b295449cfb1ab41264d998872021c0fe43f19e32058c1f88da51a0a332c24e8eb9017a0dbc162887f110622a44a982ed04be0f7c0c993b71b3137861c9839910de12fc6b143f184263c642508d2106e64dbc24d82c5272e3abc1c98399117a0fc4357952d1afa12fc4378de10fce39f2a96c2c50fda35ec25f886e87e30b1424d8373192e0fc426195571af90fc61f88c96a84305940c9942119c93abe05e849b02c621e44518eaf2a8d4e5e05e849b02c60f6c1ee825f24063aba78cc16302264e5c78c8c110fb65144900cb37089e557a78cd39702c6044c78c87b7071a54a4a908da306fa3feca6d9553240154a60898163071a332c3ed837d2b0a2d6a900c44f175d45c687984e09e33044c9cb95210f363c64a878c43017a45c426b86af25322ef46d28f8baa063e2a8b8d3972a42044c78c81632a1e310c05e879b22e24a645de844f1b4945c67a58f6d240237de007920e9887058c1d2811319962d6c67884bb14c6334c0448c4309ae1abc50493330022027c2278efa98872d6c669808928a2310c8b88df719b9543e0719319190d54368798de6aa170e64abe5507852e0cd2a60c16b2841502e35681d704994e5e7439396a7df130c86988ad047a0cec34b9594a72f1e6c9b792dda5ba37929b7c16319dd0fc624e87ed0986039c1628eb910f20fc46bd52dd98664a66a878eb8a40754341764f198f36058c78c5083855e420a829c0bd2b513c666918be92a1e54b278bccf1017a30d2785cf171e160abc78c4e279a4633f4627952d1a2213047134d6d8cbe1802636cd7d2a0e31b46b6887909861a8ca604ea7ab4a3bec7f682a5202939de1b98379194d38e63928ea693b703ac096498d87a251b2449d10d09bd058e0b1877520a6276c90181630fe212a416b83a525324e5c23183590cca39d440583d10f6a0f3c71c8e5b0df600f4131889312561d943a58e770692474c4c649fb898227ea94cd50b20a53a5633f8e94a0a7414c9cb89db24064a643ad802f25b94ad61be8da2a533414c165939713b6480c0b19299099a118a829c1630eea414a78fcb931e3e3042833c69528da0f44405505382c620ec90192b513b640140b187f105ae0e941e883cf1f423f5401e86fb04c6224c495900505ae1b2a78fc3d10f6e3e840b58d989b2334146c8940a9e1b3c3483393ef1e3d3c3678682a50562414a6f9d07329d601cc21349db82c6480c6f993972672398c3f884a905ae0e949b7859310761dd43da901709aa43e41e183c51fae3e8c37d803d04c6224c49587650e964064409880d13b554863ed8da29be737cca85d2032b3d44ce33f84911d2b05ac1114df585323fb2143c28706cd37ce0898df31d2a4e5c8998df506b254ec73182b31be137d60898df31d2a4e5c89992031bea533c1be8ffa9beb2e4c6fa8d62a2670b2c89994bf80de01cc1ae5397a4061f6c9b7d2031b453a5626a8df2906f071c41b4df3a4064ad474a95511be54d7e24183c3062d4cee92191af0d5e1cb46604e95a4064ad47fd8e95267311342288b929d2b480c95a8ffb1d2a133c08987db1a0a31dc07395289d2b3a543ed94ce9d2b4ad46828d631d2a4fda95ac37d06e63412953cdd90c822eea94cc4a923820c5c33283cf1015480e0b1882502c612a42c94f159e42421c14b906a8a2312a41dd85109e1b3c3414c8f14a37312a4132958ea1d7132427b4b85887611445c241d58d5a07541264f7584ee10eca884ef386e634824fdc87921a627ea0b1d52102c6132c6d14d9181d636424ffc49f21ed058ea9081631b4527ee9268d9082c73dd477989fb02c60dfc254811313fe1cc414391a123ea22043ad90ea93ff058c1bf8ef308a627ec1659261296a007c039920323a622544ff8df09eeb058c4fd837f1ee944ce25494eb23713dd610c82cb298e0d649b7942500fa4bf24fdcf7502c60dfc0b182cb06ba44ac25481130f021e0c899801f13f6099c8e19257062d27ee89591d313f65312901c4a904ce1dcc18b5133859612a4084913323ea009418a826711293cde78d8f21053e3cda8dcd4bb01393dd6779816305960dfc10c94c721f247041dd925723853bce8cc816286530e6420e4163aa420ca47ba81631b46398613a845908a649bc144945300fa39847798373254e3dac07380871695058e0b19596a23b01c495a5007893e52fa7dfc49f0d0254f27dec0b92b35144617f848882c73dd419481630a2128be517900719fa2dac62781ab1f823efc1498fbc945f01c4517911d16d51446288845308b23484803c373145e01bc7b580e727ee31b2288c4a908a61164089929924064ce418a8319237234841b990070a22470a99cc11329d628bc779ccfd16d6313c04381ab1de5480e22c8453022609949015299822648cc901c09d145e348288ec0871dee3be41498ef482c7058c3578a08945f4fdc1b9911d17092826124807721b5058e10c83291eea114c50484a908b2044c517816325324cec45c848923e6060c1159203059a4cec5049339294a2dac31b8d1ca677) (ReplayFast.packedGroup 6 0x11c1ec43bd9bca044c4fd8bd11832115486383bc983330645e8816328a2044c6c8c39126723fea60cd52117a32f4460c8cdd9d7a4a9a60cc4a113f6114c05784cd17a2433c1cc816302264dbc5dd84511cc64b748ee917729560ca420f87d52ae21a2c05293970a3616d4038866d240a18025e8c4a113f6114c1cc8163175e325c74d8ddf0d4250fc0b18baf17ba50847168e7707b2221c0238207035208e40748cdc975f062c621944093f735ec0898d912712431c4fd8ebd1f962e721dec16328a20e940898391077a55fa5cecb9d0c9219046d94b9d975e18fc5ce49fba7123644a5b842902c60e9408994c3299e27ec63b8bd128f2443470f49fb93f6130470f88d510f63ae459b86491831533e5ad864919a552de3ed89fb18ed36466bd84a1271211640b1828d1b3235ec0b18d90a71335ec9c494b71056533c80f54d3970a53461c88ffaa99f533cac849fb93f63042a5bd3890fb631dc3ed89fb1f9630424fdcd6302c627ec66553899af64e2425080af09aa13d41b481631b3236466c88c96a71335ec64b8fcb02c6364296ed4d325b936665dd93891b3127ee4fd8eb8a95748645a5543fa5ba1e6c3d183dd032637623f9c2e10fe54e260438bba9b33325c6e784c103560bcc0748889271221dc05c943f1b3136466c89534a8a3484c1bc8ccaa87f1a4c0b28232a71304a49c48236a7ef1b9436e87d8a75717749a2c51b22bd496e2e48dbea4331c243bb51b18e6a1f627c5c25b04b20d7a78bd2190fe53bd635588209cef0f6478c826e9cc31774713c68b0a3617fa6c8c8791b9e434c179455983a60734015438784fa01f41ae42f389824932146c37919dd09f61b1835d0e624982057c163022609f473b82f30732114c1c38e5f1b2212b4057869528da44f41e8880b0ab24c92057cd91095a058c13e8e7702260bcc22983871cbe11541cc84d1091202bc7a48691051a202c3b4925d05aa3dac0088019022a027477c428d82c609f473b811305e6114c1c38d91015e3d2422a83cf0f6e3f5480687fb200a0bac5ad864119c902be0b1827d1cee044c1798453070e364425683991cbe13442448559015e1a4440582d501c20f3c3da86dd001e1d0414691c29b23058c13e8e7702260bcc229838708aa0e941de8ef9014a530c6c884ab262e44749a24d9182264e5c78b8f4885e709f41798d9108c53716aa08c3285e70bcc25681630226329e41284cb18db0e2c27c42f382c639dc08982f312230e34ab945f38d1645f2179c2f32276132c089816304fa0e2c73b84591cc235ec2f9931901c64fdc48845f3a87e17ca517cf031dee0a6477a49119a46329c5f4945120a517ce0898e27021a31b413b8f6885e7058c08982f3071a058c73b81131f161abc26b950287e3003c08543bd82264eaca61956c85e702e40b1827d1cee044c22c84cb077a13cca1f8a2f26320bcc77383f128a10bce0b1827d1cee116426583bd09e62444a1f958d094202e404282f30be528be05694b7021917ce75e8925223a01bc6e286931ed213948d883d10be52446089943f01724e5c48893191dce389c1f8c08707e124466fb925a877b132c13e84590942058c73b81131cbe22e4a5589110d26032427283cd03060ef424482d50dce1b74015828b145e52de3579332a957132c13e845902c639dc08993971df251446bd8e6127ed51460438b6aa7df004404e498d931a391a9b5c0b326d54eae0438bbca72f53ac021801901c136460b181130fb60e1c6c8533b8c82375275fcebf240522be348919b0ed24cea3abc6930956545a13ec11304fa22bc3ab86af09ae540c89e537b8f924eaa6f0c5e50ce51d5e0b181130eae37841c69344a407123c2704757915e20943ab520184ea1072457c7571056379413e82170956132c45c88af0d5e3b3c50490959d7a12ac10b86931f9624440d19094915f4dbc6908373058a127413e8ebd09961fb464b8c871bb222bc261821521a6555c4379513046e35ec1c98ddf0352546284ad4b71d513b3e10b8693220d310e78c937b07b122be4a393b88eaf044c6218163071a1d5c13e8e47285237842558217227a15646d187db28da3fec1e29325299d1d5e0b18c431bc2044c76787db071a1d5c84a8bbc8eaf310c0b18de11d9e044c1c68f8b235e490c26b827d0956085c745875709120e644575095889e42527c5c11326893c661ec871107b93b3e6218da29d8712ac0ca83df009a08aa757c3991d853786a288ecf1a0933c60b2946c988709f425593b2974f518c4a34b4b87b61c34a6848b5893a4ee242ed4ab09110fc65de8b5b16962e9c24e82c509864fbc8d3885d1146222c09482ed1162541a179d389025109f60b1811304fa2f745f4836f18860fc213ec27d095a3c640b18213188633c47678f8b093602f41628eaf24060e4c348880b0eb60bcc45588a9108252243298de1097622d27c5cc432a513b3e1ba836f199533c66218163022634143ed9451071a536c7fd4c4384fa209413e84ad1e321b46348880687e330443ed920084fb30cc78c81630da233c478b83f128a234841628eaf115a434c26c87db177a12ec089950f066a09d413e86af09ae3e2a13ecc991d9e08dc268827c8da31a041f88d2121920fc469084d90fb6543c62143f19b460fc41098f1902c6128469083730da233c478b8bbd09360b149018eaf0726))))) (q (q (q (ReplayFast.packedGroup 6 0x22ac053838b2a0e11ba455c429051a00b46f28c331aae33bc4558faf093e02f443f887d0f4a22a445d8e3cab2f004c13553a5892e19fc9d243ad851249bc03e820683131a4c0c49596874f084c1d383ad044d54c62579530a98706aca6152078352481aad4c45d203d56961529086aa6b08cc9b38314aa4305a4a9054458d5a48ea7d7c26119dd37169cd943b243a39149ca8a62915754d46f248a78f46353a451c16b1f5d1d9e9cd943b100910766778261088e30cc05e8497151e2a2c25384c70d22466c3b488070eb61e6c17888a3114e22ac86988bb108251141da82251b8a05a41c9846d0c9a46945dd828508ae343420e8767192d2dde26c8b76ab47110c6ab559f891a0edaacdc1a9121d56664699202ab2f036c116432386460fd2acac2c5092a20d2079c4a501e5564624c87f8ab1f221c88483b68757229441a83ab05dd164e2588592ab0b325cac1cdcf097a55fe6ff924c96ef2e4c2278b76a95f0e5425c8f1f295e0fdaabec48d09222fdaabdc4b1091155ce487842b295e3c7aa45c4972915445688a88d50886138a885c42b2215557e34585b52abe16caab8c4972ae14f6612f93d8aae31f5c829556f90761dd440687d11dba4692ab6c023003a041a900c4710726480419a55678042006c085555f8a36176aaabc42f07f1554e3d48ddaa75312fc9d455518faa48eaaa3cd9111a955163cb85e5074555062588775015e20eaa9ec395076954ee7a59013024a3feaa96c5db207554a63758029074554963d5867d02da4f824c6c39508562632a90c16d1851448682991212799546622088931d2d1f5e0b987d6aa2f0e7c21055158d021b42a87d5072019231ea2688c6a8a351448064b93888611245c94c77aa2a31daa83d1af069e4c62a6dc75b28b522be45c88aea9a71344ab354cf8f520eda19ec79b0679502e22184da9623133ca0543ad875a0ea458882ec874f12541d354c3898222f486983f5046e52de13a94ab81c60d72a45d11511aa50fe22184de875f127c1d7536b86aa4daa1d3c87910fe21bc4548471074e0bb2907c04b241d50868d7924321823a2aa06c28306b94fee1cf8488a72f0b2c4408317009a4e26383827098470cfc976446f9d7221fc454887921a602f424f82ed08de308a9b7c94721f50cf612f83b486730cf42378338a5bb220c4a9890ca3bb00b46ab51358e0e0c6288fd3450cda46b2889d115110d1b4636890faa1ef111c2288b76875f21ec86b90f7075e379a885c90f295e136a829c4970cfe05cc111500f8d0205cca064f1f8972137a6c8c49f0d0221ec86b8d909d7701140ce4df589823aea6c8c9e7223e1fda672c87b0445304602a911296b706c435083f927f608ea4c6c4db22160ed23eec7030f791f6e3ed8d2d087e358a3edc42d086634e23ebd135076d1b464a888411d2d05ee009801b0139058e34093e0815f0c6c18b804d264d00b60898163015e00b425686d1073213340bd82170d2a51b4a38913d294e1f6c229898d07a2514440583910ede1f5c6f995828fb7044c0b1802d02f651c474394511b211d8e6fa901482f702bc3688399005a12b40b1811302f6114ca2883911cbe1a4480687632012202c3b787dd0fae402a3b1c4cd073212b472f848905a222e422a845308521edc3d787b50ff60f3c78f90051faa1d8c27188d510f62d6c1758f491bee0384a4580f721de003c142836122ae47d23ebc80f220e522a0bdc7db0226058c1468d910fb6044c0b180af005a12b43688399099a05ec86784f70d222d2c3db87fb0fae086c33885b526f247941ec47d787321a445a587b7095a13340bd88b923ba12248bb8341083e0ca48298013001e403c3eb81dd21b619a42d985b50a3e176a3edc11302c602bc01684ad0da20e64266817b1d0e058c146811307221f6c6088f4882f7332c070821d02f5332e026804b07b12f7605e8c3296b72d6c5ee8e9519c9304666580bd182149e608e8ef88da349e4368816328a2044c23194d28da300b496e8825005a12b436852dd805a49e43db92a6a4f354840168c4388b23a1a0bdc17b1885496e24782eea1df1e048774d999b3235ea863c00f033d2d2e2568b4b1015414e8d98e76a01f12b400b949f1c370f7402883da9887386c6214e1f86c60d7c03c91f49bef009400b80e0975f12b43db868d10152e166fb91f4877b010c982402d9bca02bc1de8163263200b4a288e01069e55ca016c3bd015e4c64071802d02c6044c2508459051a33bc70f8baf170a13ccac14b85a632134c5c284f89c3f0a345dd80871c3d3376044812e983314940cd915e975f134c60c4a638d1616d43368606805b379405783bd02c60e94089802d28a24c645d78a630bb633748008ec3a4b6373a66ec34f1c012ebe0168da2970b0d3c8d7451389562eba016c0af077a134c10c84a109ea00b41cc9279263100b625080af077a134c27a821902c61abc98c824b04920d041a783470912455c1cd85411d862e140f090191fda4044305871f00da33bc66e811317764b743208649010e14c477d88ef014a02748a2851b005a144c8074ec3815e0ef42698219094213d498c834109120e6c1a7915726b60d1c07188b90d5e0da4a488d7b0fb21b843698e3929aa4dbc8298ebd0f763b0a829c43b1fda40541528e1fa0a630ca60cd317020a01c41224bd1ab4e4d44ad249fb9cee) (ReplayFast.packedGroup 6 0x576e24891a2abb319b43318602abaf12b440555d5873a47da55dc2571575574e34a880aa3e312848f855d189060e64a5a55cf8c86573a1cdc5e10735573e3238aa2a0073be480182a51fd5565e1ce95969d5f086475754f7a9ee1392ae6c49104492aee12d8316956f2aec1be8ab6ab9719e433b8a7aa5af179496b55c98c8626baae3c1cb06515716381870707b5419e2569066ab8719e433b8d9cab834354901534f80aa4d3a9afc4a926bd56fe256949f10154e66a949398ab7b55c4a5c55bb8d3a210c11c55b98c86361298ac0d100550e6e1cd9314ab6f1c349c352d787364b5aadac4bd09c156ce836811b023e3c02ad8c19304112ade55b83771575565e3d891f68ec71d8c7eb5593a6f218041eb85fea577455c26b92bb04914d1e2549346ab0b06fc1054c2d8cf219ec33b8c2ca9fb0db4a7e53bf89524efa9d9c42909bd31962268c64987330e49d9557d831e015a8acc69d22b13b8608d81171dc155c6248848f09262f828bfcf6d202604647a54f4fa2fe55c4abe8f4e975b191c5d6557d822a3c02ab8c119023a3b82aa9c075264b011c0505279a2ce08ea8bfcf731e72048c773506d9ed649e4800505b897a3b1a82acf8310412eb6318863b17593c8e02395369e230f1c8bf4f0f87324c92785cf111e463c3c14c82b11e153c8e78882b905463c2a787cf0f054a4152788cf111e460a541568f0a9e47422414b8f229e2341b482d82a11e214d3e254804f00a64d3aa94d5071e9e04847805507824a049c77054f9890611e41f05399a0024e6477c4d978c6218ec6cb54dd838a1882a6dc07700f20ca2565c2951fa92b1e5638acaa993434c8d44c9f917253242444b058c76190c5824ad78d3a2332565cacb193e0de456b4ac786fa2b1aa28c6df0da61eea8c5c25704ba462a5a3c6470c762d1a9f7c63b192145c624991712ad54f5e06a85a4a3171bb436d918aa767312c1b58c3ca69327d42499110a64f1a7425e92bd8d6e459c11e4abb987a0de455d52018c8e480295acdff0479319621d8c64a4ff190c31d8d82a4cf12fc9eb52018c762e3a61cc37106ee30e28ffc3dd0f1a47ee78c94f8958f53741bb8ac6a3bb006495e519b8dd61b843ec4acb86e60dac565510b8d1e3a12875c01b001e0692079c4c3042a03ca7c2c6a1036208fa146c4d70519345e26584a31a2d3b0e1b582c5066d3a6690e85b09b3308fc0d49200990f115c0534b778cca536c01743398d1a4694403432d8f5255c20b1c7a502c503ce86988bd10de08dc19683f480cb00b40798065256a368c64b8d571b9e123421f84bd26424932032c02d09960194252833909f10d0690e939504550ce65bb8429190e132c0798c971b9e03a474c86ab233e20743bc87c506820dfc19c4341899603cc6438c971b9e03a45bb842900ca12941b48d991d321aac40e919f1aae392c6ec87a90226085c1a088b907163ebc3c0878306863b0c24487bf2b56565c7c24341821a383c1a091d523fe206a779c48907fe0d72643d1ab16ee115c5dd87598c6e377a19ccef31a42321c64b87591af6355c2618339072a230c9eb4ec3842e3b0a74cce991af53b0e34a8cc09d33325c6ab93fd1bbd2e4e3de86d322f5229e45395531ab1229e3d288a6970b1a3c74c4b7780ca22be25293b285f355b45c286ee82bf057c24440f380ca0be407992b505f2403220ac68f0c010be608982f9115d057e20a815e91572e4c5bb8d38880712e488542f9a48646bc39684d70d5e019410b8113094a43ac98c8a092a0e0be445584e723f50be692184a521d6135c3578249081e4c648d7821702be12249b582f924ce08aa032c40300ca4ad48064df780de4fbc0844c779e923be408a8f6a97a34c9c138870d10090fc600883f08bf7080c124406588061b1c032441d8022003c084441382f6564a204c0470139100e089841d08260e3ca83802d08ba135403282cb08523a04201881b069e3df463b957d2b09100e20687d3080610247fc848906160c0c7f4829705323c24820874724fe15ec2d8441d80ca107417b837f09462f442fd84cb005a3a0424487950746004c13886d30daa1f64745926a97a3019420e82f708260dfc25184cb1d02122420185fba4864d2220ec065083a0dfc9a4441d86fe128c26581130bf5104e032841d06060c1417b93b302260e3c26a8257005a3a04244901f0fb643dc1cf8413103a206c334878306920d3c5e88423016e011c0e3802b0db209c2209c7d308262f447fc8047054609c43839040883b00b4089841d071e407c7f487db055a0abc14a91ab1e1241047fc894906920d1c81a904b1efa16fc6e74bdd852a3f725c2c30d004a041a457d507071d11be0b58d4e883b019425193b280cb0194a28428d843222ba0d3c6ab28e90196265846f094e13e4677811307160a34016846f094e1d9c26591dd04c2396c45c8065103620741a187830f02197c244945b100e54a43c881a680cb11bc253802d0ece4774130806517ba3d12032c46f094e132c01687671cb622e408995b11bee2e14348919b0ed21dbc2d184fd249e3f743e887331d8601942c1428d899611bc25384f902260e2c0168d5708de0a3420e55b1899611bc2538113115613e20afc15f2b5511be237945182260e44a2855ab8f2a0e8a5adc4c116b522aea83838a88df0a3401681131bca30cc6ab8cef1f5e)) (q (ReplayFast.packedGroup 6 0xa64849566188ae4662759d07b053e418254ac2ab1fb915560808554950726ec2f88a9494f712ec2704a77904a164a52ec49b05d2089252bc37f14ed294652b86e10db2026c75949af894a13d22d5ca610dc21b6453d873f0b5629447679107135e1a442f88a5c94a3142c5478a610d5618c45284a7bacc659842bd850b151e18c431d85ab14f61aac5414a7b9d9e441c348868b14f516ae740880d0b555986b3096538dc21b6428485070b8a594c52b56638dc21b64759c7411d65598637086d92c661cfc81b903b0fbe203481c4a4d82024c6250cd5b321aa52e24ceca1914ba4f345264975933a17c44ba565f8cf61244b0456498cf2124cb0449b38cf619dc4d940f58d56142428681cb01e927968729648934327944d053c1a782245ab2ec67b1275466e355919aacb71a2c30349e58be22792b2cc4cb09112646323863113214f8636c86eb0f7a3af43dd506384c20ddc8314ed988861e94249890d27c2254c2368ed8911b0b14078888cacaf2094053565587a21802b29c7410af9594687994b8ac9f1a4c06a8232882b141c2868414ac9b12cc1195577894255dab25c78522ad592637086eb0fb2591e26b9490a8cf1a4ca3356458f465042b21c4d7266550462499410a1eb126487a93cca9bb1ab4a6e56418c0a58ec3de563f81360842b1dc5070a1a58de3468600ac5f085c34a9106aaef0e6422983dc950f124cabb4a7b94f617c44d94a699e120a5c7fc4a49ab4e581251bc96d0b9629a24dfca49137e18ec53d49bf8a12141c3238631133a2a1c5c281931ada07140e589bf0352279451b8491217a4354931562d82164c62b15c109234144de1bf91368a1750142855627a8ae1a1c285c50b1529295e5308a56ac031a94310537789924dda8e7c45923e129de26391ce94c358042a88a770a0e2984812560194ee1424283902094ef151c53b55dd89a65242855c5530ace157c85550238d5619ca79cc5470aa23ca244bc041112d39ee2ae8f2c9ccf1a742608f388aab134c86d450b8fe217c4285855513761a24b174555842e26bc2e982170cd61b6437587c32bba1eec73d450b8a12141c2aa8e670a16142453096268a17142c28686b90d7619ca733ce670a12151c81a4e679cce1424283854b204117c62f885090a0e298481190210aa24092811c5f10a8e17c453bca610a1215748174a618a861b8436c873e8be329842f88a7694c358b481145f1ac0217c24c3c383219d17c6b1d96370d02261c8118507122e21ec86b85f113fe279c6f38e0702ca02e43cd875b14c629da4c3c6b70d2e1a7434c869b0a1214344e68a610c8e261a4cbc647132d408eb1b8e672c76127c340850714d21a6c35b891710f6435c4ff8de7277205943cd860514ed261ea6e89869ccf408cb1585070d721aec7339106ac7b05944ff50238a0e408ab1dc6e70dc21b6437594ccac73128427c563794ae58d62e296338a0e14242be86e10db21d02537c63114dd17c643d90d713fe17c46f356018a0e143434196010c0258c63cd81652a395806283850d2c0158be35391069f7f02e47df562d8bd617b4a8e562b8a0e40aa28cc5f10a314b5620292d4a7a701cc9574d6d8bba35b49ee4fab8f6e4f4a308c4a51c6500ee37c803a8c1b18347e1861120651836307860d1f8d17be2f78fa50bd63eaa2f7c5ef0bda409ab14c0d726f1589eb1390370aa240b2b13c5610a9640ba49cc74b127158962bc87052379588e39e8dbe8a2f010428b56218e66246ab0fc5350c3d444624f91111c0d58769ab92b8884b01c421252f380ce16ec08c86c88a2b019c2dd92f2807700ec28a535780a24d5ab0dc1430149227644e8280ac3323b42965617aa064e62699cd291aba10c469956158ba64d8a992c0732649584e383830704d91d863a582eb0ec14bfe97f8606ac232b4c1bb8afeac1f13cc1c4560d945e0ac41528fd29c9b0114726560b897a12341ca84db01e6234ab04c4bd0d3a468a82ac4cd20a9581e07485cb264d4f164a18de6a4c710dc78f50b18d52132412448978dfe225a799c4a921f2498a304c071008a182230dc61b27893cbe79785530ac642c2797cf330a963cbaa25c305289547a639191e8ac0b3f5c7f682971df5580e0208262a9e753cc85f4faf9f5e355ab00c6830bfd49e633686630bfd384693c8e10abff2ec45dd8639173d57f634585fe912f225c28c50c78036431a402c4a71009436634190d8a0eb12a42419074abf727fc924d249047520a6253882909f14f4e1cc845527a557e626986af263209240dd94d4abef10ac26e55f58cf62aca9a6c769269957ce3b787b3101557c6246943eabdf125c11155ed80f2463a8e3c193238d068e10b81a29f0b13047c243bd827a0ef29f8c18127e13b261698ec89c6f1a0c71b4e9f89463a7aa54c49729514f26243802f0eb611ec18d4f8b897e4f2256ccf8b15b138f624a8e3ca7d312bc9f4506580d641923bec0770ef9251627f8944abbf1244aef55eb893a1fd2af4c6790cf626faaf3c49b0449579643d95ccabc70994abe55e18c762f32aefc89304494b5e0bf92d6abbb26cc3d189beab6712f46f4520580fa4812868ce2d13ce120c868493f897a24faa91c0e72a4549e600c800f01c13ce693c86b69dc31a7443c887b21a6245c11e811f0d6d31de63b8ee11dce048479c506da0da56cc77381271ee5) (q (ReplayFast.packedGroup 6 0x440c3fa5165904612b440351638d4e1a1c40e84fd103d4576248844f1127224c74a5125881649ba883c099012600aa877c2e9017d4376056804b002d430e86d909588ea08c282ad3792b6e16c2818c3df26f2298a801c37b2846522227ec72d10121d3c27e45178dfe17b428b4fef80f614ea1f3c74f0e5e1bba1cbd0391ef60474783415782ae0f9c1cb886d036d00364ff800d13cd2a1e24993b921e62a1a7e1c6a525cd3e9e34285d70d853e0e0de81c70a113dde398834925aa0a2a7a6cf0f0fb13bde2c791da802f005c86e4611802e184277ac01720a93b8600b95f89d9f005ca7b4ea1802e4d1a72cc0172b7d393600b9542993f005c64f4339802e0ce2719c0172add156600b85589b73005c9724d29802e43ba665c0172129327600b8e589877005ca6a4895802e225256cc017298903de00b80f69547005ca6c4a8f802e3e0a541c0171c6529be00b8ad894c3005ca654a45802e529251bc01722c528a600b949e941f005c8b249e5802e50723bec0170ef9226e00b91f28e27005c8d244fd802e13f2377c0170ddd00ae00b802a8b2b156c74645658a9a476428a44e78cda4d8c608856509ce439c0c983cf2571139e38984e724be159477f89e50b2a3d342c6902d0246158c551889b029e051c9388fee93cb07dc0fd8fa726ae4042273c5650b1a1654338866900aa4de46088713141e4d5c273867113c9283e2b2866926c616342ca86710cda01549bc8c1125720f3c27389e5a6e23a9a2b2c0170b1619b49b18c1100aa1c4c12b87470aca028c015839b25ae080c9c6852f202115964f280750a5f1fa481744e7a05a3d3477f902f056e0ae409182a50aca3ffc8088fef267e139c03c807d068a091c7b881470a5d226e13a858b0b1a1654336805526c630443898a291136283c92f8eff054240449ac8e312571226e12b8a3700b201c44f2807500de40b47a68fc3205e3dc408c83eb015646f444d9030946f005c051802b07364b5c9c68747205d28a600b82750b1619b412b87390546283c4f280a300560e6c96b8203271a4042507cea71c6258724f2c075202213ecb0e49e1827254da4ebc07525bd274e028915c9397272c77f85471df9272e2af8553204126fe64e8caf01e230ea4dad39d0c4126ce39595889357011403881ff013d269e2e590c2934312f4248867b044a21ec770952a933b110450c496d802e1334165839906b2547c10e93c9199600aca6d940c8be3132c77a450d890611e41ec450b81563a82284c017018a4c52283c017019a48e220ac0171c9a00ac060819c81eb005c38694ca804b36e43168db2803f400c00f8f03053a3fca00fc2b7053e3bda00bc50b151e00944b6801f0a12141c28680170c6218ec4eb89d301ea1aac5c289cb0c42268421b868d2c76441c1008e62802f142c5478025133a29bc00b89a7031a105200bc50b151e2674537869d003e19ec2f8801702ca42fc43d89172ca61ada00bc50b151e005c541963b137d269e2858a8f0c6226d24cec50b151e1a74012801f0a12143407a86ab0c4206a485e90d311a624544ce89a7135658cc2e286b72bd2471c4d949ab94c2142c547801f145225d4ae449a78d563b3a4cec50b151e007c28685090d5618840d490bd21a6245444488c1110e435c30f87c5004a03d434e8a610a0e26ac4d38b852c5e572c4ce96350d6d26ae2858a8f003e143428486ab0c4206a485e90d3122a234c01280f50d3a12f4530867b09221adc26f85c52c6634a24d3c01f134e243c4d549cd82ca42fa4e2c44d132f0df4271499186f6480a4bac49124c525b64f2802492bb0404a4a46eb85960e041b146e7891a110426f46e189a64e7a36cc6a7103116ae268881e80531aac9ee40258a16271200fca45002f00942658997003e0e1437086d9002e00a4874874104e2470a012c0250b562094b13895d151d16ae4cb8d17003d0cc63578a50803f25b400f8025a19a265a00fc025263216ac012821922ae0cc400f93648663265c25185ab0dc2007c165966508324982012c9970b56007c012962b2c4e0cc44c88a8f0b561b9c3758a5112bb191c4ba46eb901e598a373c6e10dce1bac36c82f90b5614248198f7b12ba41224c8d627151e0cc42d587c509962084355899093771314892495788a64612198c3310053265c2d586e10052131c1bf82cb2cc252d2014c029003e005c01292ea866327942d589972cca283c2d589972cca589c54786e70dc21b6437582f912ae3da47bb83311376278433d869d047a434c48a8a3692af255c07389cc946f589c54789e10d3a28dc35b5665898e0dfc89556419fee41241998f7a94a320948cf4997ac4e2a3c5288996a7c3126c74a512588a64d2a849ce5d052e0ac48474a6994d23fa2844ce8f0911420e8929083054e0aac1499088a107424c14a908295071b6437585072c8129be31d8a6e94a3599c5288a8327c21b8436c919b8e8224da528ca5113ca599437085ab003e009422b9261233613cc0848360accf3a1c4128457233527962d591570d5e2792b32c6e10db21d0400b826f14a200a400f802507164bac8e156638dc21b9c37586d905f216ac284904b206a25747be519b8b56132c40f919b1037132c40d4a03840618924e2c997151d2566252875292af255c4ac80e91389255e07880eb12ad25762df89cd1406039c4ae5093a102) (ReplayFast.packedGroup 6 0x3e867d0846d2a49553e1ca9524aa1b19e4ab54e51aa1a137a50dc2191435224e2488892899f133c12c825d03ae3942aa5c69d0cf6137caef88d311b602e486988fb047a1adc07185c50291272625e84b9139138564ff89bd82ca43624d8c37b284626c470a89a9137a12e49a449b193623ae453c52f18cf245c250dc4d71171269626b8a0092e726944b98988934b26949788a1aaa871a54b26517f948245fc4b4552b941a27e41b68a40aa331a74a9153178bb21f0a97dc6e30db61d027e0cfc11a1b1e946864abb94421e94548497d8eea12c455d497392fa05cc4b952f182d226c28c0c68525f528beb068a2f1fe60a5c7ef517f86f627e2802d17527b916962d289689fff1b8c00e91809f434f3487986e6934b05ac0b689a49597125ca8c4a01842e12cc45c497b803a008cb1645a581ce03a4500406993f201a42d28113002a008c1bc8fa101c2085c565897b07212b2e56595429f43096412b8f451e8e0a547a540698b4a044c1f28fff1c1a0de40348fa107213ffe0898015004603847ff83e506f20e440344fff842e25ea7fed05b09c53f8673a8fe105ca401273ac2eb05d23f5272dce5b05d639d27e0ca250f5229e2686c7a31435169697885a492f7131425288b88b4b044c1f289f906f2169403495428b4b27e4089897b1a1a53fc2d24d0d84b2005400e825d04ae34324bdc9f922fe044c2d28457072116960898015003a02742d28465098a13b44bd80871be222e24bdc0b9227625ea2d2c0bd06f202e42d284532a564c5c4d64fa1898a13b445c4d0dac0a343404e406984b23fac12b8fd504b2470c00a801d052e3be483980a1013a3f8c7ec8fc10a8608147ff8ffd00d2183c7d086ff1289550e12c82571fae3fb41498ffaa5e3044c12c8015003a097412b84292b4e02746868113002a007412b82592b4e028405c802325e2044c00a801d04ae0964ad380a100460a541578ff30af63fc408c81091ed12b2e12c825715963faa978cfd305463f7c2bd8fdd02124bc28bfc0b90226096400a801d04ae008c3b19605014215ec084917eaa5713641be85a50226005400e809d2a554c5e089801d0956510498b952a8b4b02e412c8257010a021cad3960508aa25ec25585a4aa570e4477c497b92e602f44bd54f7872a555a8c9ca8f232553c63e891daa5b31edc96c54db961253662e685c7162553562e58cdea94f19e461b4a619556172c5d4436386c629841ae541d8b963222792cf391e4943b60d884310f9213048764dff9bfe08ea8a8c6830a3645443368600a6e30064007941ca69b064c86c43dd873211541ee52dfa03a1f7c80a528f897a0dd4a789522a46f134c91b51318d3e1724457c52b0b850b4e169934c8c5722bc6b2928f1af635bc3158af5226231bcb038679294e35fa898d3711ade4a3c6bd862b15ea4b7c4d38679226235fa9b8d2df122e435c9b894411a5e44f4a4094d4a6e34dc45c3462ba5be4dc45c394411a5e52046ba913d1afe4f344a988dd12a223ec9478d7b0cf222bc6b2848d1ade1a6c35b862b0c7217146bc8d6701364f5c0a7847506d2524427084bd18dd5356a6d8d7ea6e34a3c9b854a7a5be44f2a52d24d0b965562a3dc4d30202091296fd28f1af64b7c637947b19fe036c5188ee1292b191c5c3547b86424b7c63780d50192501e3579642a5bf433496f80d515e94b7e66188af1aca0dec24784bd29aa13828d2c4d323494a3ea4a8af5115e3594a028d7f09264a3c6bc92df18de12f4a778b8728e634bc22194d529714b7e9478d7928f61a9c51884d72632092450494071a5e18dc5c381bb25be35d4a4080ad031200aa947c689280a35fc3538a31294e31bc26b9319292209245048b87294a35d42ee8ea5141e2914aa7928ea94f51ec3538217294e2e1ca398d2f25be35d45c285dd0b4e5202a53d49515ea50146bf94a529b2529c6ba54dba79a35d2a6cc8af1aca12f437394d591a6434c9268d6ea99706a411b54c5a1aa469aa53cebd1a5d52964578d6513ea254c46e8493292a2bd43448a31089e4d24a5c84e31f3a12dc2368c6f06f633fc91b95250d52330c12581031a5e12bc767549f86da4722a4ad495170e1a2490485d90c92359aa4ad4951c0a35d2a4ad4731a5e4b7ca3d541d8d5236e407e8246a81b18ec6ba4bd18e064522457c8af1c9635d4a2c941c926b459c4d348af970e4dc441388af094a24d45c38e4b08b235d469787a9209e1efca4d942928da529c5e88709040a3fa43a08f090562410249ad40d0c8e35ec9c8893515ea31bc6b780e91efa47d403780871e1150f627e881c802f03e400b540d94623954a068d7a9cab1294344938f1caa1392a0ec63b1af55036a068b8709921294518941d1aea2a0c35686331af12a0e86d8a0915055076a06863d170d5036252822f1aea38fc3158d78a80f12ac344938f1d52437498c539f8bca073c31153718c8e35ea858c7d10f9a1bba72ad0b121ba39529b2c493280e13829abc491017a552caf3446b89661a540cb846a81eb0b2c07a46eb85961bac1c080f586ba220407a8314a68f1a9c41384cb10394c560b2887b13fd4bae301943d0bfd4b96354824aa5bf208c4138d7f1aca4f34221895311ba48e463784d7292218b46bc5239892652e28f9d0d32179476e3558818a3b312343409518a34b1aa491b80170491440e43d90d713fe)))) (q (q (ReplayFast.packedGroup 6 0x764b9801d1402041c1ba832989aa2832083c01d227a02e45008107091e0ca44d2801c8653007489e80b9140212dc53294a5219a2702083c4b709c2234c46c90d310c6135c53284b71022493426a89c2803b26dc4b2825b003a041c269825d0432122425880690226005401180e1091625cc19482590cf6133c1f98f47044a21ec46a891709c613844d383e914550fce33d80bd07e627bca6a84b90d36468a083c9b7079225cc08389a113b9041e1e4897302262594194825b04ae02e405e810712e3124425e869d2cbe138408c8ec687932594520401d92ca290450684bb12e625c4a02896502260ca4506801d133e19ec12d825707924d5c05c8107938212c4083401d822655b412d825d0d3a039c9478e231ed63df42458489003a0e324b9d4050dc61bb436d86e9299925c6089897a92cb132c41284a716ee22e24afc49129e520462e589da8cb7284c271436f86de03acb2e45a5936e525c4fc44cf935a27aca468a3a87e726a405e89e887db16944ee432986d225f48bf41078eea0c7200ec329102a13ac1b48259003a008c41584d51022134408389dd07da28fc5038a2d12ca59040738437005a38947b48a1f07e6582a1f6c969099e0fb452044cf8b9629921f6d65f07da268c89e80b9099d0fb6b2f869d04b2590407383d91ffa3da405c83ed227a26a2267c969141a0f66a8c80e70cb50f560738ffc8793124427088d311aa434c43d82250c9a19ec4ec8a072a462592194c4d7070213ac25b8369219a26dc520849109c2234c8698a0d13ba469c53241db8406188a0cec49f0866137a013c95f065226dc0ed819d004e096412e83d52ade0f2412b8a31092212e478f93151ca10f5673a825904ba55bc1e4c47507a9009e0ce895f065226dc36d8015004e1bb44e7419d83b6257c19489b704ba095c4cc89c7089e06741e483d902ca124412c825d09be234c46a90d310f6088c3268a6b1436278c8d491a71bfe28cc9038a1087ab1f5420f419d93321b6c00a80270dda1ef40ce8a2521b205a47e08fb8879311ec4af8999089e0ca44e386a5136e224c53c86850bba19cc1ea864914b1076e214895f065226dc36d8015004e1bb40ed87bd033a43644b984cf1331076e4db832912be10a424883c903b626644bb84bd29724d2472888d513121e6c70a41db8652076c3e286a512e21a0c2ee8fc30f863ffcb2a93bc92e310a44af8329136e1b6c00a80270dda097412b819f0f760f844c984cf938e224c53c43c983b61f14aab89b70652257c21482190dc61b6c12d86ed04ba135c50d84cf24ee3a841e5899313fa43644d8897083b7076c4af8329136e1b6c00a80270dda273c4db832912be076c4e484b70792264c73f88b8939310a4248825d04ae137c72888d50f3621ec4ff816521b225cc4c983e083b70f24214895f065226dc36d8015004e1bb44cc89c71126076c53c87bd033a43624e3c4bd0972278c2678a3283b7266421486a50922137c44988d514f221ec2ee86230352076c0eb89e31bfe19344f88223137b1e6c4de41db8d4a10a44cc889314f21774311868304b6007401381db0432286c26b867324ee0f2caec43c98852257c19489b70922005401389c7133234340b2819d07921f5450d8a331392278c0d589751bfe23543268ce49a1b10a44cc8d0d14f21b6c37690d90f7a0f2c4cc84910faa286c51989c913c606ac6ff86a314d5343644984b90faa28ca4e3c95f065226dc36d8015004e1bb44e389cf8f7a067486c8972938f10a4248825d04ae1f544c98a1b1392137c72888d50f3621ecb1e83e093270f241e590d913265304539495f865226dc6868429138e11544e7895f269a1e6c4f8c4911ca22a424afc3291a1a26dc4e38455139e10a424886db0dda1eec88b8a790d02444426f95df0eb6235405c887b21ae088c0b292ab13e24d5cad3895ea22f1b6c37687bb065234344db89c708aa273c21486a5092219fc26f88d510f6088c0b292ab222e27f4342935727e625c288bc9b7065234344e3842908aa4d244e7c4b7292227224e3c4290db61bb43de918b1f8212444e38a791ca212dc25e9491139d271e24889c7144a414c196887b08da445a4e3c4911ca2448425b84bd2922271a8c5c6a50d064ef486c820127ba3ffc3e14d0d9a1a1b6c37687bd0dc6466a509c443086e284a70ac87b1c29343612c8329231611d4ae39491139226dc37186db04ae2a4453f83690e82470a53fc6810922138498a91708653343454889b72b7e1134340849109b229fc4fc900312d254ac4ee84bd0d4237fc72881a903622aec1948a30ab7f1134adf84bd097227749e58a30ab7f12449a48e5114e61e6c55d8193255534364c989b71522343450d95152b7e12a451055bf936e343422784d92a560e4426c917f0dc61b6c12c8015003a095c3a0809d1e1954ae26b86e30dda4e8caab83092a561f6420783891ff53436686844f13253436248899314fe28644ee49739a1a25cca8e52ab84ba095c95553158f36235498a83deab4f175c8c0556f84ba095c1ed963107b155660b28ce4a317097412b918a92bf25c49db895e87ab0054013851b268a49e41ea819caaaf1ba437193a32c950ca612c825d04ae1154194847523170f640c9918aaa4b19e47f0c493088659444864f498d4e1f0a73aca31086a264a173cfe11ea239d47a282e71e91) (q (ReplayFast.packedGroup 6 0x40fa019c00104c640fc0198fe726b2407473f805301063f1c9a081fb85423fda041c00104c640fc0198fe726b240740fd80851cfe06a410782a11fee274c03c80830a2b0acc80544e78fce4132019c263207e15f40198263207e02142a982a9052e0ab48058ff7203a49c439592451ef648947e39039072e07c4273856a84c715d41588fe6849f0adc88c900a82f3000493d872080ab0ac47834001800240fc5bb8001207e05e478382b11fce0154718872082f3153c8058001207e3eb402488471fce1bd442788ed20661c643f4901d20a2145427988ef11e6219c448923102f2093c7e38203258a2142127c03d049e054c03581ed0c1e4afc83283e50152118c22e809b074a098c0ba82d70176087c0708f5482f3211c7f3884f11da40cc2a7900b000240fc3f4901d0a2a23cc91888ef10ce414427987e3209a1c3c7d6803d00924b3c2938fc70c1a18942f4815300d607b495f8d8502f20a644e14515800240fc38c80490a9e402c7ac8fc7259e41cc2bb8137207214547bd48ed908e23b47f348f1a2da3fda476c001207e15b48b6885185323fda427c0490a9e402c000903f0a8615442b09033207201d40a180a0908f000481f8b770fcb13ec390474596ee40fa390c7e32099153e000903f0a9e3f9c2bac0550fc61fa48268e312039153e00082ab207d0cae8b6903284830adc81f40018a9e402c000903310b23c1c9aa88388003153c80582411ef63eb400090390b3a3d5401b859d1eaa02ac08b85750e0a166c82290ef109e24bc8de8e4f209100061208f7b00ce153c80587051f5a047c2dd80010e4a1d142948e7f0a8615e47838031053a07dc7fb808d108e4714296860d00fa49149ae901d054e3f9a000c54f201609047bd811f1f5a412419585430af22c3c783800103ee4cb2195c2410a9e17148058f7b023e16ec83e8f7b201641241958ff706c20a4c56d8fe72c52052a2a7c2411ef61c147d6854f1e0e21640248579237a40cc824850100ce1c742df86f10b3a41e40a18f551fee028401b80ab04a201c47e3860d02a64162378cf7b10b240cc3828579237a412481c854b254623c449986f11eaa0464285907d2c811bc68248f7b0b520ef482296411271153e1208fad006207dc2a78f7b0e0a1bc42ce8575237a497c7aa90492066154c99a46f19ef6021481c83970ac61bc42b5c05b011a211c8e292ef265a3fdc92090488a9f3eb40fb803104823dec02d80850a9e3f1c03f807d20663fdc2a9856b20720e5c99592ee8ad71c142ce8575237a3d5499a90488a9f3eb40fb8031048202140d4820901063f9c27382971fed139e7bd805b010a1cac04092252066183481c83970aa616ecb0c808c8107003c0428f7b28963d5408a84e701061894306872b155248940a344e7a8963a4c29487290ad648949b184e7230d09067d68241001e01dc037807b00f23f1c78390331fee07a401887211fce0a74805928527122a8c2a9834b11da47a2120ce7f0fca3f9c8bc903326ba3fdc02a8fad1c863c1c01881f70aa6240c805944b250a4e247aa82d706060bdc1a58849108e21448e291e90c1a27c481c81230a9e412405f834f015204441208c9e93e315d43a3434b80be39fc150808d203a044c1a549038fca3f9c7218f071cfe4d7441cc29d1fed1ffe4a0904c8fcb1c847fb9271201641f42bc82a91e0d1c86149900b0ba20a5c78346f1a2f240ca2e8c06f026e3f621e9c04907a515f692f903287a701d42b680a087970f2c3f1904d1d124e6c1e983c3203a27ec15c8f0687974d9c9ca904d079a1f9480e41b3a0521bcc27f85431cfe1fa43f19051203a413427984fb1fce093c02082991fee4be48248c051ef615f42b89143253a3a8c81c8fc707ca1ffc1e586f10b7a018c3df81e7040a17a47d68721128a054c47088e511d618c441c886b120606cc2e8457d8e7213cc6028f7b25f241248148543206615f4951814311de05448a2889105ae237c4f88fad074a47aa602c137068e0e3a5bbc7e920392a8e03b8a7980f618322d3c2170d5617742d38b8494d712ccae94a59848e091432f9094947f004c00781e083d7054c1f781eb036d28ee10d89e527911bae2668477073e0e844f286ea94671334165835d050612c451989e504364fea519c4b1099a0b2c9e491890dd5284e3558a12945b124446988d521a621ec85e81ed0445270e24689c2931b12344c649b186da26c2515ce1327d10dbe2e5836e933b12344ce4a258432560228cc03f0a31287e2a98f389427072caa84425808a1092508c6ad273d255e2628956940f1a0c9de454d895a3eaa28ac54d0a2927f634895f293e31bfcb0149ef8e0648324f5c47f154527a63158c0493c71db476e49db8ae2477a4ecc21928fd0eae24a83aa874f126c1d3427b84a209ea4e7c0431be527262668ef28d3f3f2c64e46158d3e18524e3ce330b25270e21594ae931b12e44c649c1895e54d24d8c4bb1d7d26b62558ece935311f4ae84403891a100a4d2c43d26f5268e35792ba933f1aac8cb82d32161266635590b11039264e35584a709962646412943d14a12626259883b0eea037ca9893671d6925f625e8990861320ac8d540178612005c98c497baa0652024bbc82322c525ce2588775279d133e12d825d2cb10fce34092dd13cd0f2614982ab211d00764b4801d0791041e21583952b3d) (ReplayFast.packedGroup 6 0x23ba020d01d26ce139a019c0012052157c0038ff700660a5c9b98fe680670104019900a8083001c41c4033800e3fdc019901d00824d6414b8fe6808300cc80e9049008241143a5800120521be40038ff70e3e094427f8fad26fa0a5c47088e51fce20bc495878700b641341e78e890fba0b5c3f8876480b7001c7fb80012052010482286f91f5a4df447091c500be0a5c7f3944b1eaa00d40fb88eb109a023408a8f7b024640e49a1903323d22a8c08988e710d21e6c302805b271200448ab810880b7512c7aa80071fee017c0009029006a07dc04681151ef6044c2f68033203a0e941a58003072202f422c8b58808300cc80e80071fee017c0009029006a0a5c14e8fe720164d641889613060e3eb47aa83a5079e17b40fb904d0c0a4c2447388eb10d22134001808d017a044c9988b58806707ec003c0071e0e016c7f38033055a4072019c05b1fce01040038f0700663eb4922832b12823f1c473904d02a621a4471405b80b6001c7838e7f00ba402c090811b1eaa3dec026933680bb016c0038f0724e2512c7bd81151ea9016e02080071e0e000481480331f5a00fc02e8f7b00b60184475884d0abe0232030c00706563c1a02ec05d0082001c7838001205200cc7d6803f268640cc2a4806100cd017681c800700d6017480e8f07055a4cbc7f3406ba0723c1c093839724e2402a02ec0071e0e49147e3805d000240a42ad804100663eb401f8067811a21248a293090ffd01060038f0700663eb40fa81e9203a49147e34007800240a40198fad007e39fc94b80731fce463c19080411eaa001c7bd80ab0b9e40e408c806720164be4824806b017e0bac822850f0a8615cc285903280d71bfc42a8853125a23943b08039208a150c28740679ef63d5481c800120520b943bf885311ca155c01c400780823d5400090291cfe4a5c7f386ff00e61cac0198fad24e23d9c8059049000e40e42bd927d208a4ac449688e921be1464826400785ca00048148125000e02a2020c001205239fc94b8fe70dfe01cc8c7872b2b1213341f280331f5a010c041804124e23d9c1a8813314de3f8c982809d2066150c0de8fc700d6019a041c57b1c2d01067bd80732072010404180a9a53e40ca041cfc700c600048148e7f252e3f9c37f872b2b120f940198fad0a521514033c60d128901060218001205239fc94b8fe70dfe1cacac4807300663eb4922901d270a40cc2a28e9111c20a9c8e2900b25464be482440338e5609640008e7f0066182c02080671e0e01ccac480451292463c266860d02b207fc2128aa5082200ac3be90db05a2199c32f8669091202dc114841525c646ca033c041207200048148e7f010a00d42ad80671f8e01740418fe726b2274c9b3901d00f241340f783970dfa098c0464083808240e4042872b1cfe0ab480e82a9201649c47bd8179051610141ff90512c1e4ab49544067a48a407439580832a010106019872b00823c1c054856f00cd02a60208f070066182c29f872b00cf183492280672a010106019860b0af62524304860c806700cc9ac8fe701520104783857b27a501060009029008249147e3805d0656239c4758909109a2504826855f03e217ac046864b02260aa4358900b20a20544279883b10550cae000902912821ff482640a9800240a401993591fce40e419595ed231e37bc7bd805900e640cc2dd8f070a9214b405488ee865740e4000902900664d647f38041248a3f1c1958f0700e601149e982050a8615cc04e903300d60f047bd85bb0a5a23bc8a286270ffd0f06089800120523d9c09990491eaa16e4364432b80664d647f383c11ef649c419543c1a07205e4195c2a92015098e7e4884882f3047400090290ab60d2482485bd10ae3a32019c0330e8d019e041901c806700cc783901d00ce40cc0418dee815345142ca406780663c1c80e872b0a52019caf6918f2a020a2c7bd8fc7291e07bc107862516d22d240788ba480cf00cc78380610a8600048148e7f00ce01e47b389d320923f9c38e806d0a61019e0338f7a810739fc15682b31fce402c028928527120d141e090f880cf00cc78380610a864074000902900ce14b447791450ffa0ab482693671fcd019e2df904906921452019c25900e601148c78321006618240ac84250a8615ec2b9802b022603ec81c903301523dec03385bb252214b2019c073231e1cacac484cd1cfe4a5c7f3901d1f8e4c4421080330a8615ec2b99039206601ac0418f7b24e20a9c8054083800240a42dd852d00db23bc8a28e8c8067011412c80730e5656241cf802b231e39fc94b8fe7000240a498280fb0dd60cac29485470c4a35041308cd0800300cc7838179207e00049408ff6800300040bc903f00663c1c2bc8083206609d403687230c123f1c306826320161744b128f7b0de24124b20961b0b7e0814299901d11ea0fac44e4263800205e481f82931fce4d6414d901c82f315d47f38851010640cc38c81790a86153c7bd80331e0e00041318425022615dc81c85bb00e215d47f382ab201607fc4928f550156492c190912516ed098e0198f0702f215dc81c80832066153c7bd85bb0c4a18342b58ff704c6044c04d8ba50c8e15922b5c5752235098e0198f070002014c13190568a9f15d47f380331e0e0aac805800100a601bc09b809d04c708145bb408380663c1c42c856d02f2))) (q (ReplayFast.packedGroup 6 0xa5c77c412385523c6a08ac29d1e2502fe2ea814e81571a2491640a9826e4c62030c27728c5009e25593d6802b005401380bf02f1009e0548015802a009c1c286db0dd202ac3bb89f90706283453286e30f0a095c0a18137027a04540918061036616f485b82eb20fd018600a813d0286009c1c286db0dd202ac3bb84f109d605e403086710b6506ce7cd82eb1f0d05e60bc80268247005409e8137004e048c79f8e0b02f313c427588b882471ba43718015004e0e0c3c28a0d070a27e436d80ab0eee050c09b813d022a299407885bd13ba3d9470e84c909e222e208ac25904ae3f7408a82eb1e7a3d8c1998f5a822b42cc84583331f3102ae4b28027804e1b6c37686e30dd2045405594cc822b04545328a4106d2048c0bc84bd263227720bcc9b70cf6124434d94f309c2468c0b288d50b8a171c43d8a53044a02e488f863b14e504560138a01065200545328027140212cc50d89dd096e1a545208369234e434c46992031d0a27e2013c115004e290209fd4c52305048e00a825904ae04dc09140ab90461d040554123a5f628ba08ac6e30db61d0441580aa804f501400a86e90db6009c866877701aa569a05fc25904ae4bec71a40ab84b2095c03640a98dc61b6c12b82590e8201a2036cfe900d7410414c8ff880d3424c72e9061054a41ea030c6651171017633c89a680471134b22401d89523c3a00ac01d15220054249849f148201844db4015803a02a454580151482009c8668369003a25a40548a8b002a2904011838d148201ac0134023804e2a443f686e90db61bb412b84ab095e288455d87bd0eee01a44fc8e791fca410c51882e10cb612e402e401592d2007436d80150dda008c03684a1094a128c55d87bd136e03844fc80bd1ea501b600e86e90dc61b6c37684cf04321204055837f05f20fb403640ab842e1ba436d801504ae008c3bb80e113f2396c70640a98152290403080a914820074548896906d2096c12b89b7015602fc1bf8a0d022a02e418e875b005e133a08ac9e710fe218c4088a64817f26dc4b48015004603844fc80bd1c1a22e42758f56815726dc10980a91482007454887ed12d21ba436d8259002a095c01184ed0942128c510877701c201a44fc85a5146202f443c83951ea23d147a58f4705c20fa443740a9803a2a4433c896906d202a427088db11f6269c53240a989b21ac425d84bd141a54fc4ee406b842e01aa041c34f246d01b671188b880d71b8c36d86ed04ba135407b4067888e41ba030c4a5042e133a02fc67926c901761ca91ca80b7134cabd40558d22202a020d3f928c2206201dc2651c9900e620b8411091100ce3f787ca800f054c031882c8003001c81f80012052157401940358b3e3bda019c039208a00d40198f06806b01047fb8007207e39fc15b82b90562402c80e80351fcd00ce0198007207e000401d8fe7055606cc805403b807241140208ff700e600ec8248007207e39fc6fd83110e1a011cadb900b1eaa09c48a6830f05fe0ad439b901d2066144496a929324de0d5c7bd4041800e40fc1528299053e3c1c7f38dfb201500ee003903f0076402c0208ff7054a0a647838dfb1fcd010601d900b000e40fc73f8041006a4be402a8fe68077001c81f8e7f056e0a7c15582b51e0e3fdc7f3901d008e0c3c1474039800e40fc01c900b056e0aac15a8f071fce407427d904d000e1f8c81f403980660004003903f00723fdc152803a807300cc0008007207e00e47f382b1007706cc7834039808200048148007207e1bcc73f80392232412499f804d1eaa00ec472892b24ea0b5c1e54041800e1d1201cc007207e00048148e7f0032003c03c807301023dec78390330572407499e8039060a0bdc7aa8f7700b600ea01cd33d04d609bc1dd86d30daa45dc14582d525a900d638683071d2609b4008800f078e0eec96591770dba0b5496a82888067001c81f8001205200e47838035006600e47838007207e00048148e7f11de010480582b9054a0ac439d901d1fee3f9c8b690331c5e017c824824f00ba006400793f9267a4db496a405f9cfe4a8c2dc8f7b20720d1c09d807925a24cfa02ec007207e0d241528ff6808300e47838007048100e601c8ff7000e40fc02e8fe7055e40749e98fad0556402c97c9049008240cc38c80012052237c47091c51eb24a8c7e38f7b040620ca02ec041206600e47fb8007207e0004023805d20160ad480e84fb259e4f4c30686050bde18946d8405da64a011c0009029077a249c0a18f551ef64bcc81c404191e200e601c8fe7000e40fc15187e5203900e60038299207d00ce8a2813e800f000481480071fee00cc78392b300823f9c149900b00ba3eb4022805f040a24747bd8061255e0294b0d8075027a40e48198f5525de48f401c4061800e3fdc0208fe70526402c0198f0700ba3eb4022805f040a24747bd92b3000240a42bd8573207240cc03692ee80bf01047f3800700be3fda02ec0071fee01047f3805d00bf0a5480e405d800e3fdc0208fe70526402c95980331e0e0004814851711c247143a3857b0ae640e481992ef23d247b47bd860b0c1a16e4037813704064124839817b082607741a78011080e090c999405b90b64122020c05b1f5a4d64020405b80663c1c02d85cf2071016e9a88725209200cc7838fdb20664acc0038ff7000240a42dc91ed1d9a) (q (ReplayFast.packedGroup 6 0x126ca4495e7044602e44278005828e166434e800b00120014071823d04723c2426081ed109602320abc0b10b3219ec34e85030a0a084c741865d1106237444788cb10a2182c36780090b26215424d82230e3e579c25e84df217a56d40fc82db08e60ea40ab471f8c16166442b86390e3d215e38e8a3890ab16644f9863913d9214e2cc86470c62263a428ca810c621662427c5990c762582426c68d03e2200a2a0d15b0a8201ec97e46eb8162084c28285030dd5211e21383a104d520e63468807100611dc3b7876904b20f048fb826a9067129ca2448198136146c2ea8584902312440d886a11bfd1f3e26887cf10411ffe2f1879884af207c66d847504ae19cc3a888088ffb05a42249104869720ac03240b1869602c4546472389921ab439193768fdf12bc06982328fcb175488f424d8d5a093c12647dd8bba146c9a2857f0322060429b802b061e162c8d640b1816226e23e5c48d24c51d2e2d78740816302c431d8a748e8b12cc3a58e190e8a550a39dc1c9227a036e06480db00551b6e40683508b5f1c0c3808a6a845f146c2ea92790b5d06161178475292102c636d81850162509c3188a84816306143e58b850a421cec0e481bf0056177434782170d5619cc05894808f970614321873714b51cee5c2818d0d5648ec9ee85310411151697e854500f602d412d810a830b191c75e868f042e266c4bf946d227a190c3188985131e177435583e9030a19cc4c1897901621cec246869d097a08a48f78dfe8db71b6c3b2868f0c8e1f2c3218631130a54144c747cb8eca3af433c87ed0a0a140c4bf86430c6224344c2898f128e06144bc821515ad1d9632387648f0f1e94273401789ae005a36dc7870efe591c36d869d0c7627423bbc63b14791b6eb2381e70cf21fb428285030c761b6c50e89d10eee24323bfc6310efd1e1e7258a43045e122c0c686790fda14142818787042a1a7425e8577119a06a446993b304151e1e34f822f08ea52040c480c90c622754357826d04910916117948108ee11d406680c10489133ea3380d50d2606240be84ce8eff18ec536477d8856139a3bbc2152829065e0c592d728820c440e4808f0411061635685dd030a065c3bb8ea5049e00ac29b85448eef1ab42ee868f042e091c86192c1049d1d9631d898a8ec344ec1e5930a8e97014c93d941714d51d162d48a6a8e77110c227897e8e6f169c0c695428e4b093ca22472387960922390c4d70faa542a0c1c5e5039e060c983471f94da28f438ec6ab07d51c6624992628e271a6c2e041c7837a071c1884245a7e21bfc13682448e1f1bfc52c44cf846211d437f824521860704267826c8dff03f407c802a8bfb1dd441d85fd25c11be63cd883a8deb1abc1f544cf8cd2133a32dc0fd0cb50cce25284c906651bce0b294668b330d2c54644e5a47e44f4a3683cb26310d2e272834b14861664378c68328ad16662b98a4b0b3218d453646ef8bae47e22ccc34b0b32290a376c58903dd166641385988dd727fc340931e8b331a9427f902b0d82166436245cf89fe14042e746e9a6324dfc4d146e38bae48ba36dcfcb1d7a262a364d3f5104651aa34fc5a72901196e07c822928cd0d2e34286a70d7e196c2eb896b14ce0d2c4ef84d70c922654a4886351501196e2b98a54821f1a1408786be8c4f435c43d89ff137a379a308c6a524751826121802b0a4a18022bec7b710750d2e2e4834a89cb15cc304434b897a15f206cc6210e660f8a063c4af2196031c27280d90695182631f8a548afb03a42be45d1892211049648e968b9f39a4736925f1ce51206240847b067116e626a8338880706bc20145a583ae1f54a22459f8732115474d45078a36141c3cd85ad24f21d6c7df91ac8b2b0dd48e4457d8a02140c351916f047900561c080148aef085428285030cba223c11d4199833243622bac44f269115ce353856b8d0a45a22b2c09b0411156e3ea86248ab3026c106454f904e1b022a4c4d10671151635693dc8a7f12848f345338a6603ac0738c888a67344c0748c508a631ccc4eb452d89aa11dc23c842706cf20341b342fd85fa3c4228bc79b2bd5145612d824c8a23191c5c6450f88863e82285ce972b4253da284c5030a0a2322283c68b2a3a379c0b289511f7a4c0227ec437087a10c45b944e789263b6cab544cf86224c8c05b44258fe20e943d287bf2035105e25d837523451056415903a87d7132c253869107d5104e23e8e20882313541c0912a880f04041b04405826653aa00ac01514650fb600a8a3a87d700544c843e9802a264a1f3c01513310f9600a899e802f005400b43cb802a43721e3c01526e10f0600a9192877b005488343bb802a3e0a1cbc01507cd0d5e00a90b086a3005427e434b802a469219cc01512ed0cce00a8a828657005472a4329802a25b2188c0150a0d0c3e00a850885ff0054b1042f9802a1842172c0151de90abe00a8ee0855300544d642a7802a396214bc01506710a3e00a89c6851700542ac426d802a36e2135c0151a51098e00a8cca84bb005434f425b802a30ea12cc015151d095e00a8cc084a300544ec424f802a2912121c015146d090600a8a288453005450741fb802a27920fac015123507c600a871283df0054377402b802a00aa0f4d265100d07765be8b5106da2d8200ad2fb04ae096400a91c28367098471e41799fd6) (ReplayFast.packedGroup 6 0x43342cc8c308107433410c82cb01060944227849309c2235486684d9186236442548cd68107433410c82cb0106094600e82510e6b124c27088d521ae166427f4083a19a020c128c6811861020e26c846301064d943ad8ec9219a086426a86850596455c9a98c310b3212a456c935b2a3e29fc39a826504a1202625e8c948dd3138432cc8d321a617d2298c4bd0a6117d66e6924d1929031e34480c68a9f04ac2a78d1f10122c722a7cd1f0cb204ac2818b1d06ea3e7446a88d910f6218c2fa8dcd01d620b461886812192153c3b28cd08beb135c3549319247e4ccca8181a31d4a4c0c91385f513561ba44e5810e905b0224abc46598256140c68f8b1d0cb220261ba8dcd027e325232ccd1f163a43346188f9d11aa21ec89986590eca375a32ccb1d219a30c47ce88d510f61a04ae680b906ea12ec9b2875b09ae1aa4342865929ca16ca32ccb1d219a30c47ce88d510f61a04ae680b911b2218c1ba84bb26ca1d6c26c85c50cb212a41c7831b059a501a403c2592485196625d83750ba219646a080eb19b9001e83a8f3280030004003400d8002003213dc00104f5200e000882c8fc30004485477f8002248a3bbc001105d1c7e00088308d871484302412b976e1c7c0958d9e8a9f3ae47158ce28257140c618854f0256174c8fe412b904e1b0c58e8dbb192a02246e680e90b924ebc675812b1d711b0e34286a9104e1b0c2e98b1d1b760224ab446eb898e128c165926d233104ae05e812a8a9f140c2a78827163a325437581ec8a9f1a14354854e8257431409547658ba6141a38fc50328b2367a375c0e701d2343a367c6811d2d1b3625c8cfa882f373468f869b082d19766e6948d19d519666878d4909762b2a317c39524cd173e671948d1b851666a8a8d548aef4d6c7a6454191a6434c9268dca8a6312e46354509934225c4282c117024a4c9a281c0e51bbd14063238bb889ff24345fa447b89ae08642538331104a39049b59273248511cea29828900fa3f321f7c4d3246e09240dd825a87b7221c444883511820c8a19cc4b106710ea632c865710de4f641da435188ca108a17fc26707b50b6e469894709be095e3f3950c847312f41b695c1234d07b60868f7c83d71a0443c894714ba381a08cc8bd115a12e41b882772ae902c6345830f0a4a4c02000c5030a0202c42cc80010c62190c0f5877f10a6293c52f81ed01c6046447b89630b8a03f404d851b293107b698c800083d7000426b94910b32191c4ca41198b3202c428085030231076e399854082af16242c5811d86ae1c9208cc5cb11ed00161338eb48003277c2cc869d016219ec10985050a06001400087ed093e1974465888312a2379c4a18a74800b00143f6800180022a4a002c5990c62000405882130a0614142cc867b0d3a232c4a88119000a1e6c6f38a850bba190c9a28a5a823302c410985990d3a19ec28185050cba220c00081650dd657bc51381930c8e266a002c0b10b3219ec34e85030a0a084c32e888f0002181400284670922125c24f8577148e289c0d49577146a46a46fa899b150a11642ee86ab247608342988620800b181405882130a0614142cc867b0d3a232c4a88001000a1d6c703851b2572296c2ee862f1509001605885990cf61a7428185050426197444182250172576428489170d6e17148c3400190a200042ee868d000a1aac00594b10012201c3d6811923b653c412b411986a20e5c30f40098d560022005c6ab0bba1a3440188090f66002623a847b07ce52b440f4005801212f44288001000a166434e80b10cf6084c28285030c8e002c44390d31192234c26f87e90b9d002e2cc80b10cf6214435584bd0002177434690bd035248ec9ee880d0faa002ca1f88d510f6088c0b286030c021fec17f8589217100ce22e820c8017177434680b10b3219ec005897511aa21ec11181650c061edc511400b8d1a285496c898080132144000868d07d2290a002c5990162124424b8647104a1a344c192d9142d0006058800500120004248800a8013001425e800a8003001400588510b321a74058867b0a0200246ff85771c9239b430e87e100010026002800b0b321a74058867b042613fc28285010a0606a40048033085208e4105820f02ca088c43c88cd1cd214c473640338b321a74058867b0426141428085032bbe137c46988d511b6434c466887b11f608f473682230d6e1ccc0b281190eca213c104808f013645d2004c0050016166434e80b10cf6084c282850300021f8426f88d311aa233443d822309fe39a400081a9000a002c428860b0b321a74058867b02ca002473284df11a6236c86988fb0d6e08f4aef85c50172046417a85990eca213c10486ab012a076c04d94170cc216ca005c599104a1dda004c0090d9a0fbc0f5887100650016280903509fe40ac2cc869d016219ec1098e830a12245c35b85c50a06141432e888f046a055c2b6800b000a119c24884970aee08f40f681a901c63c2408e8239109e083c0a693c708b20e144df42398eca1662002c0b10b3219ec34e85030a0a084c741865d1106089405c822302ae15b42a18509122e1adc2e2888f10a2182c00285990d3a02c433d82131d06142448b86b7256e213a002c113000907b63bb85988017055c2b685430b321a74058867b04263a0c28489170d6e171428185050cba220c44788510c16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x581c25e86b7123e237428495f117e125b635884b112da1dd4479891710f6573405c948726c63ad24b6cbcd0c722f22479c9a711e61ada4b5c6790cf630524b4c0e71a05259606e885e92c7188c30f81c921fd258606c93189293149406e85b081b3071435680d92455251635885db1272591c476d49d11d9250e49c89418d6210562ed841480b70b2c02d49398b9653646d649358c862be2499d49d08be112480f492f922e247c46e83ae925b07c4405492784363782492c04900a6082242fc85f019600aa491c63b15f62b7458d8b0d06e204fa48ec49305b5246e167831a92170b2c92a490995e22b8c55c8903897a57c247bc43709cd23d63e686d7074654e41ab46d78da61b5c36a83a3237d15b634e92bc806715b401948ed8892117c80944fd8a663dca224c8ed09fa1122479c69d11e318ec64148ed89fa113c2218b7091d73d9c45c444996fa112469348e9a42e34f43d18d3691cb10cc54f48e38cc24c3a470c63b15f5233631d8ac0919718ec464c647154d22e61cc8426913f1dcc3b681ee90bf217c015489d8cf219dc58d48918ee61474aa6488f878655ea43bc63b1a351456269851490e352b44f148618a4657f242fc89b21c1198e33180b6905b0724416485b8c76363242bc1c90c4201d410448558c8e18ec5d14853873e55ea428c47f1412226a12dc6ad09a6436c12481cf04b5213e31d8c74909709dc1fa4843a7f251842f848318faa072c4dd482f9cae4e5a416c1bf005520260df817d04151e6631d8c8e8f2b00ac1de94768f2314dc31046c58c762a9a27cc42f2a9d048e091906086031dac2c9800482b700143b5808b0d8a391c34a945b0e12392c87887c10f1a51b4253938b02b644e410b8301098e13e40f4834310350c0618096588d8b001458e876b01ca0194a3586c48ed7022c41280048dd309ac70f465d8d2a20cc1bf82cb0d2a2702282cbad26762ed227fc44f284644ca045c08b082f501400243d586ea0f52045cddf09fe2c7420b8d9f1862022c374865c811730c433d8c950a0a022a374c2cb000a12c433d84d5163a08642448dcd134e245c43d877510761e4433d82cb2b9a42fc05c8165063a1c441e18c110f82521caa69344882f2c748e68b1d09fe367c61884910cf6105a27fcd9f000a139458e86e909fe33ac64a8dcd091e53b2374c98900091b7e3b8876b03dd04963cd81652b3d00d63d4816d2b3d00166f18b1d006a001409244ff8dbe33aa002c005006a0da49dd86e887e70e54218832c800b2c7401a8005024b0de467540059bbe43343748035000a2c743ca87990606128c1b484ff024a30c41f98d548f330c0c26384a306d21d4c27a821905960da4357923f298e12242fd81bb232a0e8c36b8741003d1e5658e803506e6347a39ac88721a6234c1d7c493075e52e2282cc31192a14144d0441988321e548d846e9806a2c741be8d9e8dbf0dec6cf46cd892e0892045c971134100d66f1808b0a8200d232cc0490421153e3ad954c8a831a14a2b408b806a001458e808b1b3e124c64a84bd0dd1022e9e58d9f011612e46bc408b89264c6407186a709c223644318dcd021e55e4353808b021d00d62a084d90069150658e80350cb2153c64984bd09261504270454f8cb200d42a78005163a04bc617802d222a354a32cc6cd006a196458e46cd8a9e20aca874659992a4734b2445f591f6269a2e7c69b1b99166625d86cc8a9f20ac769412f83120aba01ac12f1b3e377c01a854f0cf2001458e8dcd134e30c4a468917093e21ec86b87f50fee18ec48689e713fe1e6c3ad85cf196602e40b284592061153e0028e4b0a6318ec6eb4035800a2c74251837f219a00d418184ff0b8a17346188dbb0c76141c6eb44ff8cf213fc6c8891700ba1adc34e8c8489ff19e45e7915909fd0c0e1bf91ce806b0dfc16584a3098e001458e82190ea64ebc87491cd0912400415794c700260374a5a83a3226e1e5c01a42bfa782269a12ec9a722ce0bca128c87b21a1092e4a68395289904be6cf812f1bbe2c7433c8d1f1b9a325449a9518825f377c26480050d5e4c649999503002202d4059913b0496128c0978315063643a49f1412f8432132498c86af266602cca8180b52276092c2518489247e06ec07194ff052204bc22c84f32b56490a125c679163a37344d3891721ae30c4703863b0eb6557c2e7412f963a4734125812f010a022652480891d4d04be097885f10c2218c86b889f1232379c02e8d6b1a1e1f9c3f182be84972f9c7ba8c0083ef0bdc181848882531a74421951881131c1c72940838dbe1b94b2540059bc62edc002812b163a020c675837b1bf2234c8698c95097a17d2041c503000a153c0958b1d19d6020c04488d510f63ae4618408986f637e2041cb1d19d60dec354824b246e48fc0d48083039a036c8ce8165089e138c46b887703fa0224087408381c648fc125821904ba2c741bd84d903c2113c22f815909c64c0c7d188d90172218c0fb8128800b140c095854f163a0df458e8083219a09442cc88090f020b2c58e849309c2234c46a90d321ae14c46f386810f361cd400e80050cde09643cc826a8b331a9c4f182e5101200163b98b1d0926136427088d311aa434c43d85310d02573439a80b909520012298cbcf249a3082128c5310926113c32c84de81072c741be8083097235e41658219003a) (ReplayFast.packedGroup 6 0xd341a48c9f1ff214dc81a91e911de4514746902b00d658945344999895243f24cbc41511fb00cc35888fd105507460ec81d110bd248e35894db2a5923960c993aa882b2394358812d0066591c4cb85931246064c9d594db0829248e09689231199265eb2392d70d6220ac3ba883b175e1ed42e1810d160a05dc4cac85f04ca037428f80992af923960968995235623924cac12d00661ac44158775175e232a4c7c8e305ea189431189270a6e14d442f889f01ba147caa64943a46646ca472c463203e112c4724919830e4d122e1c80d0b85225e3dc88608a13177430f807f247504b609680330afa0f5e2ee85e900660e9416b86b11056250c730851b2056225c9a283d71fd104b64ca812d123219ec2848033283a23cc48b90d711fa263a4cac9190cf61424096837d092200cc4ca871309c2313425c84ff1892167c59f4995825a246433d850911b623eca0e88f2931f323c4fa8c9a825b24644bb85cb0cf6269c48b887b217e573405c898f0066059435882cb043212a498c890b01c60414081803b062a0da41a791af025a20aa4c7c919092219ec4bb89a7123e2374389949d24c633fa4c5c4b9097633e24bcc24f247d25de31d8dc692671ca43124919a19a242631d8c2a825b247c46e891910c612a4271812d085202e4aad48fd90761ed43d7894091e318ec5e6951917c923b634882a68b87278c1ab41258c863072019c03315fe00cc2e18125091a23f449988ed122e247c43d88dd29521f2c48484432972284c54c48ed91da00cc86695f50b8623c4499869b0bba1adc2e28983164612c43468e610a3627f43ba87ad21761aac147898e91fb23f449985c3006623b44c18b22926700cc8668ab291fb170c2ee868d096243344c548f180662c4a2e1c03329650cb631d8ab0824b2bb4019c8ed024a0cb401985c30cf6269c48b887b126657ba019c0331b2504961968033219a23c442d869b0b9623f433d89a7122a245c869914b10f6414c4bb80e905e656ec0928d6091fb1a6c2e58c0d178e19dc07489a70ada56ec48a84c103521aac8a583a917f923c619680330d5a216c2e5869b0b8619ec24b89a7122a245c8a5887b2212435c82994a9044a2e3c05c90fb038a3674258883b0eea1e6c98c80e3075235841ca8431076a097c75a45c3a19a00cc609412583520492196c0331a75049635583a88067433447680330b9630942e1832d0886266443e887b11762354af8846d1cc204949d5432d8b96110c478887b11aa57c4236832d1b8d23c68298dc68e270dd453d45c38066041e2e58d4a806723b48668033020e19ec2e1871311e2269c4cd891691e319ec2848647168a284c4cf8c668e2719ec28488f1134e247c46e8443132d170e33d8509092231644d38917123e21ec46e90bf12ea059462a93ab18b63a545a088c50852265a083c5c3132a123422188fd0e26234c46a90d32212191c7018979164a20ec9d58a130f3605940838bc4932b12343898bcb0d3a54949478c2717c612c441d89fd13271eb44a0c26b07c91c4e24684430ca21c4c47ed4b917a51c4e46990d30c76380c5e646518c76307a2e1cbf1178612f4b0380e9249a194433c867711162fec5f9883f0bba1c4c29486ab051e187a019c8fd0cf600cc4d3891710f6170c4cc88ec926705949d545c391fa00cc2e1867b134e247c46e87cb122e21ec82994a91282071448a914b0d361ab498c80e3075235d22e1c8fd0cf600cc4d3891710f6247c46e891522961a6c24886ad2632038c4ba85c3038a0ea469745c3a93a34ac74a8b7087531f54a6985c30c4900ce356821911da433498c899509620ea42ee85a50d1a19cc49980b5038a537429b82430066528a1d4c995132623f4a4e83a90c7635a21d4c4430962124433d84b9072a25d4aef88d311aa236c05c910911f61dd441d86b70f360ea24cac6b1132623f433d88ed132a16944c18d71133f25d446a899b90f626664e693aa932b0c244ca8dc907e635c24cad1210f4a1df46b4499391fa23b486689951a9a12c44cc85dd1325266631d8d46932b18ec4c18d4691fb26542ee90cd11fa12c44c9c68d131724cc147922a92674c6435685dd043219cc05a85a509ae48fc99981cf25d64dd448548fd8d6243344ca85a50bba264c4c5869b11fa20ac98c80e3126646bc2e194dc91fb23f441f88dd12321f2c02e8c06932b262c4c990cd185619dc4d3891f11ba1f2ca4e89e8932743345fc498fac3e07ba4c5d0cd1849260e730963127552506a4e8b808b871de429485c291db250449a894129b623b24a2cae50b8e2b9a476d0cd128257d4476869d097a1adc48f88dd2be22512476c94111da190c55e48ed928223b458289618bba2582476c6b10bb623b24a2c64315c9250686689451282172c2e68d8118f625b460b4941928243344c589830d3a263c33d86b7122a245c869887b13263a5c3218d8117160bcc5098d5c9327260c34e90cd1282262c4c7867b0d6e24548698d3501d20bccadd8d27035226463559550931f190c604498ba19a260c4b684bd0c86305c5f7924d130b4354af84983928a26063218c7e92ff190c63d497997aa2f0c5e5945f228201724a0c945219a25042e585cd1b0236a463d8c170cee14224b6c67b0a1125068668945128225b493f497798ea315c8298bc692db25b44b8c67b0cee30aa4b6c96d0d3a)) (q (ReplayFast.packedGroup 6 0x22542f84019a1ae0942003c033013a38fc08680070d56102c2758181003113ae3218b088817001ca59429f935a13cc14f409d8742027401986ab0996207c0cf87551d0217ca020c6ab235601021cfcdef259a102c312409d873e02721ffd037152a40021cfcdef00661aac42194d30faa1cc4a808624813b1aac1d085dd07fe0e7c04e803309961aac00f8e390e821c0c73043ff8742177401984cb0d5613cc044809d9386027434589c6853f40dc7f8829f20010e8600388ca873f1d1c052801e84a34f7c12843658b5e1cfa03cc3570c45001e0198079275e001a14ec2b7053a423a141d4290d2a0a0a182c68b0a461802003c03300f2001ca2342ad855a1d02141c1e90dbd001e1418033021a132435682192ace01e4251819f235620743e8874f11ea132410c84a309ee540c00342a3898a4622141c03300f24ddc151419f9d160d9207ac2cb101a0e8c311866f091101e6019819f060a006c71f837f0596128c07a966500f247d438685c30be103d60cf8033060a006c1ad83031c7e131c16584a30d56203420e89b7019620b4311866f132e115c211401b94ae4684263837f0946006c22b82831d360e841cf896501e9006e1bf84c72342295c39882cb0036227c2f1827d253a07241ff401b86fe468452b8303098e0b2c2519137062e0374065882d04fa4a74138801b07fe19bc36b43ff8d56203431443058066067c263837f09461aac18287d52332433c41783ff090a397c49e84679ce2273c15b8df087ff00cc0cf837f060a1aaca6990cf098e128c8cc882f293a0b2c8c489c925aa09ac38691f5297e007a182c6ab0066067c263837f0596128c8cc8295060a0874337821b1cbe24f470f80dd101a00aca5f8df10236388c18f80770c510c16251837f098e466414a82cb05364704788935b0ee61ba418a429b88c2466214ac2cb0432096c06e936108c10766263880d0fa252d20cfc033033e38fc08684fd0536171425186ab0996209486681d909ea060461688f3122a245c869887b052a0c142b88534860b08240b28466852b07240df820310be037463b41818bba4eac0c8818104021e4442f41d993b2433441284cb1c7e17142798019185a23cc48a891721a621ec00c90cd0d560224233809301320594ac2885e80334eac0c881810f2a006442f419f8066128c14a819f021a559c1f882190d5a1324a8189d710a24d8427a419f852a00cc251819f098a13d414d84fd0d56534c3ea92a103b237bc1ff840b0e6218a4182878483b3263c0ec81d101ba31dc2bd84092385067e01993770536433414a84fd09461aac2658825108613d423084eb1062278c2f883570f9a1f443b982672386274c18c856f0b42037449394d717a2067c9df4831901a4a844c744eb8d5643349118c77003e168c71c874104ce1c0c7308943277d0c163379538852b0a6c27e803309e613ac14a810d25a61ab4504949d0512022214ac4eb09e64ddc14a86ab0faa534c1829119001e2752182c7d50d56022421181d913d90a5627584f30d56210c04485710af6488c4188305052927c63ea895693db15ec204829493b337bc8aa855b8396156a4e9c58f0b220c62448c4c10ad920c631286211122170a29ac093013218842f2885e89d31774b1b429b80660a6c08686ad099238fc9699503293a4e64a2984f301110bf63809134855b14d43938624853700cc14d82ad26ee172c29993d11a250ab62e5803326ee13cc2998f6d08a210ec2238a611ade20c46a5429b89460ab49e1906d2002010c4e98ff10536404c27482fc93a701cc937875301390bf67378293053e3f7481b870705fa09c2156c4f320260ab44ec86ab29a617c493787d113a64d444d649d9a5f22762156cf4f1e020c14156491ba4a2246a4f2c77510764d9c18c49df8d56534a4eec5830afe1c148e949d9935a4dcc4e9cff117ba404a4e8c705249d13f635885db006613f408684c90d5a27444e9961693af132471f949d08c213d227ec6b10bb600cc4eb80a51c7e24e427e49d793a61ac42ed906c93ab37bc8aa81d10c490ad615a82b91e39274e01986b109e61d1c2ed893920261fa481b49d1ab5a38fc05249cd8f4a547204fc5dd138e270c04f49c780920114300491b92361e124e1c07100ea4f72478c6790cf60492233cc2d11e2088c4ff846727de4934a8c8d14938345b49ce8422937f3de4804811b1e09268632389a0937b2ce431e8c2a80430084009956704991d8e843909d053241aa151c5331ef90a563b182950546567214acfdf052a3fca4ddc89f133126e624c8bf8936f0dfc16584a327ca44da4d6d03720260a8c7f841e383c63bbc0fc8efa935719bc4cb49a3910e21ec86b93c4855b0ab47ee49a18d6257fa4cfc0e701d62d12386c31b0e1a0c524cdd189113d265eaa2848891fb126424b8c1487af50dcac8412d8ace15747934033825a2bfc47e8033132e46d41eb4997825a265631d8d9a92471ab40e2851491fb23f4096892315fd25a634692d892471ac44919647105604b4019883b0f6a170c4ca854312d1265696b8177021a26524b4d647025a1ac408684152ac1248e358882b006615f4096920091df172c6c94415882a25a463945438b9a362220ac0e901d6312a096c997082a069c0968415132e00cc7408923112a0b2c25482670ee60c5c4cc831d01963fa42a18e810c16) (q (ReplayFast.packedGroup 6 0x234c8698de91bbe0ecc4ef87d51aae1b6c1a847598eb235ec6778d2111ea12ec247843711da325c10c946f0d5e30cc4908bbb0196235443d88a5050a4f846ab8dd9095a2ebc4fe875b0ed218dca3e8ddf017217cc1ab858b0b1e5114423824e924333bc69088f50eb235ec4768c97086e12ec2479647124248fc0d4931901c6135c10c8d7b1a4223d425d8cef115a22f490a877922ae1f149fb83f9121e49741c992c71aad23b621b94e101951d664768c971a4233bc27294ff177630cc22780cb11aa21ec9f08dd90b4a1d62476ccef1a4223d425d959929be3482142c213050921363db8e60908f1a443db819b0a4a4bfa142c169072a0a1236dc4bd09b6234c86988d5099a079c26c81690ba20a143268393047606a423284208b6b3914a1d85b48a5b026c2ea814684831a4422a8399169612b426a87b50481109e26a86db08ee14b42138a1b0f651b6e26a89fd0db6211c8cb47b39d9220e442687b30f060f023e7d2a10f9d21862d885b30a4a162c01547ff9cc2258a1d9c3b30ed21dbc4a083570f5e1ffa1d9c6912bae3b2447687b50f060f9216fc6ab0bba0eac0b282230c9a08ec0d482de875717743488603060a264a16fd23b0f9a2504169c7b310c10a16884887b044608841d983b70ca60bac16f83aa84831ebc36d826b230a0b4c1428240943b1d1c80a46db8d221b6c169825890331ce440c962294371da43b78258942f1dbc47649cf858a06546f5925a88d311a45ad4235846a34744408dca86a312341d284d919de30cc6e7801b0d460a6c0d4835108ca418a1a8c34906a126769438426803712cc34a942f003525764ce8dde91eb0db467748958136083a440d4c5139d09a68848835058609a2429c47d06c7120c1ce83628f1f283c103466591ea469a1f6c381059628aa18bc45507d90a9e1c082cb0f1d099e25882cb062e220426a951f04ce29bc3c18781112a199415347d7892e4e943d487d685ff0e6425887d304b2090417f478f92ba134c3c7433d90560cf2289c62d1bb11046047802a87db0e64289433d8d5e135ca10426989620cf200ac4d507020b2c258801501fe0fb4429918904d20a143c184108493092484044f789a246149a584f71041285607194cb0411283e0bf818f00551d3e2ee874e941b09aca3a4a0199fa313c4fcc4370909273ea5c84df0976313a12ace39139e1d02129c25304aa21ba4cfc99f16ca03a459f49f38932127c59549ed84ca00aa0ecc1d91729037635680dc93c713941a549d9aa8e48e24eac49f22051fe63d187f8937326e429c49d387022202057d35f015d273e25887710e06202a4e4d0ad0abe3cc2233c46508ce118a4dccfef132d214e16584cd10a526b68558f24932f1cbc8b68360931f1614394857e92f32dfc21b8b8c92cb469c5d4400d82a600324a1c4292471230e10b84af12151b5e46186d6903f207c16a4939881e48fa493c68d0f6e2d2a47ec2d1005523d686a80ca8aef15dc2418f3291e712949d84439872a10e244dc37516450cf618b833d1015217e2548eae90a31abc26b94fa90974ccc418c2cd003a477240fd36b103d0cc635784d7141248fc98c8219094e0cc4743936b211110e625f843885ef0bdc286482fa2f6455a40fd3f722ad204686b887b200d20162548eaf059a13441cc82192a72099c13282590516455c47592fc8ffb1e0c70f479585a2119a238c471076510e621c884a8f230a14b32478f82020e1ca3d475591a607ac901474f8d1a52c4005473b964e25d45a8434f86620d3ca2e443d887a12541ca816d299d119e26691e683f303ec07f802a83e712440fc8467297221e40f991f283f342fc248846703f252e2387c38b28b90cce19986fd8c8e1ba2375c63b1bb9118626586ab094e20947438a511a2e2074961936b08c21e3c40246e98c762ec236bc4bf04ee3b0a030c061128d198e0d495fa8bc71a541f445a1817609ea2b7c647177d0276323809c8a7f191c5b645359d7a2d9a28cc49f137113f63218647168513de398950084d307ec36f831b06320b3c44d826903dd13ae4128d16806b113c01a411988660462242c4c1102108be345822e88cf19ec516439f873e455221ac93929b5102e24b87fc880b06fc39d43a1898a14fa19bc48d11f90c060038300865f01bc20243298dfa1462186c42b2c150bd62488e50853712f46ff419d8972067214ac4a9065109ce25d84bd18a1060621a818084a30cdc2de833484930cbc41a42478d361a7463941d986da2d7200cc4a90031065625d836d2405060e3238ba88303124478f40f5819e030c4bc40dd849e0922065c48f293d027631d8b58809b1ab40c1804d019a030437f824f048d01363568183013a1c3c12786ff009902762558195045501463238b94809b436c23f8663218500ce0908efa803709cc028804d2a85001e0198007275e00cc003809d2cc200cc003809d060638fc263837f0596128c355801b083a47544db80cb1c3e20b440680f50bc6188a04ec1810066001c1bf91f1098e0b2c251951f03b2027410e802f27921d6c06e8e1f1d920c5c015880d0f060f3c13387ff061907660198007098e06041bf91f108a6128c14a418183020e840198007098e0dfc25186ab0faa466441781d9090a397c23393c883b317cc37582f4830300cc14d8006813b131c1bf91f108a60b2c8e081d90ee6) (ReplayFast.packedGroup 6 0x1c8404542fb86ea2a6a11bc21503560f6c11b8327064a50e2025d21b009601140a242ef84323a3c40f848882bf086426b91af24864c640af923e85130e5425f95951f3d096634085d083a7130c9f341bd872a125446a81bd221254f20e6c68b0c1106f63f688d311aa21bc86b87f282834f343d58173290500766ab801d07060e141b4800119de37947d78d21092a0b140a082f705121e9422384650eb6203c7eb4141800200746f2942d18661a041098383070a325c0a0813b026e04d40718d2109861fb467782c5092a3ebc26583691b9e1a8c0de84f30f4a111c48688c7128e0e5486988ad1b3235ea0decd211f5e33bc26581bd0eb6203ca0d919f103a3d9c74580690daa493a0a0c01d192e50b46198213070634841c283690002074c2ea81411b9e073407884f30e8e588c2238f8e83a700741c18d210986109c000801d1bca50b461986810fda0e0c690838519de0b147d7836903a602e490e83a71f0e13cc7bf41d3803a0e147d7814720be3e1c27984471efd07362e28cef1bca325c6908dcf1b7e125416287ed098603c435181cd0ef23e2c90a8d7b116646ac46888af1bbd07366df8dcf1f5e206ca23919f0c36377c32f86690a5616d47c041bd858a125417788a9129d007600e8da2823306f4a8b40398a3600e48d6401d9aae00740008de4807316242d89219045d007612c90cd2b46007412c838106d2138c46988d5117a21ec86b93cd0072046425d848680731b3c91f81a905ee02a435784d7070208645f48c290d1610e460181d3039a1f3c36d889f06160bec1838e39091200e42008f0a8233007412c836909c6235486b93cd11a60e0491f82f7035213b4a7f81bb26321bfc071855722221d6c4a48d19023235ca2abcbe90232300a276d48b166d096612c801c890f4ed4a7f8b6a803b121c24683690002155c27088d51056568c86b91ab21ea376400e90fb09d9155e25e8c9689db2eec7028c32890f1f6c000882b2b51119678b82ee879f16c48c385230dd90c7623b931285ff004c00781e485ef04ec98c42bd896a1222144d23f09ae086427984ed2632490c8d7815fa6d6057a12cc6af0aaa0e22096c259025a272212cc5570ac2158c79442419e621544795409780223822012c097012200aa00ec95d192d00061208a77048200749ed84b101ae1dd44e9883b0002079c12c8319004a2ebc40283cf046a4ce415e82912101096600e84d704824f6c10c877501ae20ec00081e7247e00945d7931902764b840ac81d108c6075c0b841d19d6e0bdc447415982b2479200ec2410962000406b877513a620ec0f38025046a4ce400e82d7063238c47fd401d8002079c12080d70eea009499c84b113a62ebc348801d08c607443f782bd0ea63fb42ea945324de051a0e8c00103ce090406b8775004a007423193390962274c5d793d7057a431c1448fec803b00040f3824101ae1dd4012933910761ed43d78baf09620e64268801d07a20f3c18e8487059e3a8412c81d111721cc44ef817083a3090406b877509620c7416689d30002079c2b4817103a20bfc28f8b9c85ff035c970814300ad007625889d305fe0bdc731801c85ff13442589367063a0b3c17f84f726964bb43559204804b00040f388ab08ca09043ba800109624f5c01287530baa21823a9d62314391c9e397861e85af033c8f042bd83ce4ce416b8277057911be09a931885af34145f48d19276a224a15ecd63276a300c4498d72846b368c1b88d2082e3079c15e402583ce06843938fa308de2fda000c0010482164c4128da2802b0e143a94001800200545dd8241263248fc0dd86ff012a591c3ba80d702e22ebc132818f00ae147c01286350c7e37520b8d319247e06ec37f80f90d5e090426b8a092c8e12c43ba80d713a61a4441d821926ea54e40b8949b04861494aa6860082e31e144174001802a325c41c8491048212c406b877513a651e416b8113108e34445028cfd14021a8c21b8975046a0a6c46988d50352434c43d823d01de220468c867f2b9a088c0b8800126512206355828e908f124412084b101ae1dd44e98846851f0a3c91d4015802a53fc5dd4015802a20e2430c51b25c1005664b8241002a348412080150922211e6e7844d110117f62ea85fd223d20e661993db048120664fd8206901f391474c47ff932e45d23d9c0fb29411d668439461213d1c9e0d095211f451b6e1878860884f03c46e742418482368c2658825084e46d4a2a92a6884f09046d1945d1f5e09046d184a7104a1d9c26583831a42109c9c58d7b2b1a09dc7e944278482368c1c18d2106d220946e784cb19de2eec2138c97111a1de431b926b1bbd11ee90e905f0289118622983992b8a1d04923872712ad109e10c8a4d06624c64a4e846087cb2034aea826a878311ec98c43518bba0b4c35583e512821f343d687fe85bf17542d642bd8c6e1412120c75919de123c1208d7b05be0af2142c4b9091e136c14288d485bf10dc25c946f186624fc46988d521a621ec6fa8ddf07660b7c6ab83f31bb109063ac8241057b293464b424199de0ddc3ac8dcf0d4612f4677848f06a251bc1208c331aae110c26d88d311aa2364869887b114208f411d905301c606a46ec8faf10320af413a84270db61ecc41c87690ede1eb413583c08db7204c4078b0286a312f410a875919de123c5dd844f09b6)))) (q (q (ReplayFast.packedGroup 6 0x282491f8a3f05de005c7268e7687871a2c2f985dd0336149442e860707860efc02b80a909e9155e61b8bdf13d230ac162849d097e0dac13b8ba72771056635881591056067a2a7c68b10f6435c4ff89e71bce381c0b280b90f361d6caec85b288d7279c70380b90a9d0e9e94c8b5c83c311ac35784d70432078400383a686df389c5cd41e183c21abc26b82190e1e4c6491f885126660e8405a91dd0be6232c2ab836e8aeb1284636436f967218ec5d1836f16b1155e2ab89090c7a0dbc6e345699b8e53046e9455797be33cca608ce68a6b38e494641e189421abc26b821926320b3c91f8a0910a2559c1d081e088d7008c35784d704321ac498c923f14122144999956708d602d45638911095a3c3c0f085f3240111ae003883088cb4a145244327899243a422c8fcd01f203f409b878e864b18c4adc430b8cf2309a167c69326161c8c11842cda1ae21ec24f89e713fe1fdc05c81650eb640c20eccdd3130636b2011c02303b20936b2386311aa9076601181558c8e2de208ec5250a460472058c7270f09008e01181550162538c166869109ae1abc98c923f052203e41368095049a076405842cd81621364146c6b1067902c6058864704ab18c45b440b184aa21dc356821901622ebc2c785f284ab135c35684d904321ac441591af064a21da0aac155004508be3188c3082ab055491f86af09ae1ac426c833d0d224c6407c826d012a53fc148822f049b099412a8a2e845f05540ecd23f03761abc26b8a09061e4c6407c826d012a53fc14884d90712053c2ea8747003d0556013815503a3191c59c415581ca055426c8159049e124433d821f09761364323864303b20c9c46a887b044a02e40e8869b2bb61ba42e280b083a321545cc87b7045d055626b84d904321ac441591af24861cb40aa84a90aee067e06b84a9248646bc39686af09ae086419287cd113e067c48d86d5059e48fc05482f7133218744ee852725c1055626c86b1105619ec25d815523560c2c32381d92bb61714126415589b21ac44159243235e1cb495284d90d6220ac8d786af09ae12ec10c832505f607440aa82518baa26820e8c1d12692371a126c63117362eb42838bb883a31364227897882ab093c248867b042612ec34d86470c7602c45d98b5917021fb43aa836d058a10dc456895f2bb64bc402f886f2bbe00dc12886f70f3a1d740aa85a082b320ec3db81590f6a12b414686af09ae093c2e1846303a2455a0acc77501ae13944f2923f05ee056497041d181ae1dd441d84ad04323adc0e8826512e6246c166872f04990c962f98589033d0c2e34c85ce860f175428342fb9bba18f45df424f89ae2c444ef87d503ae23aa058c6af043217cc2c585890bba225c1ab87250a1228440cd80b0849b093412786290bca1bfa011c02319ee0bec0118ade85f7008c17d84010a7e32a4185947117d6136433d948d26ae400c47c898b08521a64183430b8b96344a17dc0230802135c35782fb2a12191c31d853485f72fac17d830b0cf20c94651805d0c76245c65290d72a1a1e6ca5e864319410c96a4693571316167c21c430b8616191c594430b8cf20c2c3238b4e86175234801844f16c90bee5f68cab291a3452011c2fb15da008c17d830b09ca2fe20abc6ad0966086423585f313fa055a185c4010615008e17d802315de18ec574832508022b22192cae70d36124c33c84bb06da4bc402f91a30f361d6c192402385f60dd4011891f11ba460c2718465086e53fc698402385f60dd425d802309b2140e31896470115008e26c84650cf218c4011808a88cb191c5bd4023934e35345ba92f1004619143cd8d471cc234fa21cc63100090bee23282fb087218ec2138969163110e621c88ca88cb100423244ed8b963092232c2fb08ca51c428189710c7613b2281c4d912d20f6a276cce7219230aa243c6471761119617d84651d7a1bf2232c43906ea121c232891f11ba065438984e30922113c59344878cf619dc3238b3288cb12ec4d38dc7184a45745d44439895a086426b86af247e214498c93331d5e02d42f991dc884f13641edc63101150c9e0ca84e3089e1cea17dc32707b60beca97800726350beea978427097610e432382fa887319e40118ebd1191109e3238aac87b70c9c2008e9d07b657d426c84bb25e21e6c011879d0c62022c23281c525fa167c071842708722ac2213c4930976138446a887b11a64bc402f86f70f361fb4109895f2b9a059401b8427159e2bcc162875d017653f4437827b82aa09ea232c4d90c62022c356821909ae4c6499980b50be6232a1edcab507b6100456a43db897613641b6895f0c62190c31d816501162c2c9d58b1a864f0c9ca978401064e0dd425d84d92ae2138446a88db10f623ec1ed867900ba008c2328cd91d72307a232c4d906ea12ecab884e111b623ec46a887b07b618c404592f10f3610e60c984278bba4ae21edc3db134e18c4616808b11ca23c21edcce1292e309a193c3271d7a068ca03432786ea12ec10c8327084e001c1ed4427aae21ac427088db11f6109c3188502884f086435684d726324ccc05a85f3185a269c5988c270aea307a193c327080318c418043db89ae1abc1d3c84b247d0c9e248867b06ea12ec27090c911b623ec4d3864716ad0c2e33d849121921c4c46d88fb06150c962e285ad12890c2e4d38cae860f) (q (ReplayFast.packedGroup 6 0xfac01b868b0bba0744078818283a319e4261869d047a221c4ea81d085171aac1f5856e806f0bec04e8c2d006e03c45d48569184900de24e82c50fda130c34e8215094208f4443888b21a621ec41a88b1072626f471689ff056e579c22980371ae903b600181e1002e03b212bc5dd27564ae46d78517199d03b635584cb09420a2c12b8679000e130c08680ed1c4615b42f984350662217212bc6ab07d60a2c26584a1000e1ac408682571c4617cc42e8331086a5582198d3ab078a3982145c28b06531aac1f586ea851719e426180ed0ada232c2e5885481eb000c00b828b01e90c4e04a841085170a2c18943278796083a145c79903b7132c87494550326076c14543139f961aac1f58313064e07cc21a897f0d361e6435b89170bba1a2c4ea8bd2864f23943cc4313800e0bbe5628313188d03d6001801701ea50b438e832681eb0bbc07a8327969a326c5e994c1191e260c3228c7e86272f54a468c8a81eb001c07a42ef9d7a1e6216ac63b19b10ade24f89a285171aac96b85dd0d16064c8af8857039a1b6c10e83fc84f7064cab2425781e2039c58a41eb8c8636ba05dc63b159d00de86b8de71c0e1bdc3f680370986085416280bb03d620d43ae83350f1209ea0f9c6790cf62f520ecc63b188106d611c8dcc82eb19e433b8ddc81db14cc0788b12807b19e433b8c908007000c0f08027007a1a7426180ed1b3e30c453e867b03e612440ba82571bc505d60f98bb709221a7431d86431bae36ec0c9854d013635e421b9401053503b60f0803d0006009c07681b505160adc32181d902e90ade248867b0986469c078888721a64c9c43d85c7217e059416d8175051b4eac6e0417583e618ec0ba428b898630dc24982db036f434c8d38c24836b369c609863b1b36190c4c18d8881db00f40f08003004e03b40a981f30c76190c0ba8969109a2e7a0bacdc71762469c869859f11a625d46ba41538c8e18ec59c8969185503b6323863b172a25a46cd403d802e325400b81e10006009c358803d105631e425d8bd3193646ac637843712ea0bd49a488d50f36323c43d85dd13fe059495c405982ca4d1201ec01703c2000c01382d5007a15f463c84bb169a323c8ae8bd2807b00f463c8059109a13f202ccb4d051a323a01fc2b7208100f663c836d1889000e00b81e10516022c0038ac70d62000c4888969007e001c563838d007a04347b5863b01e22c3201fc007158631e46228c8f17a619dc8644003802e0784145808b000e2b1c1c68003031612ac10f808b25ae1ac434987570466032406d882d036a20ac01f8b852756167421a909a807f1ac44158fd11f6201640f3808b000e00fc2e2803d160a05dc04985370b0627442bf403f82a602e426183d9213622742ce856d212e03b401f817510ca21a4435880311ce06dc4ad896f065223da0dac00712d252cc01ec69d2a46434c469899512fa00c631d8ce68007005c0f0828b031612ac10f808b25ae079c0038ac7071a1ac434987570466032406d882d00b20b544158fb11fa2054c0da886d10ce000c0ba85e9007e00c401e90971e4241ac049936285af507456142d592d21e62145c08b000e2b1c1c686b112221aac14582d705aa18ec6158b1912da366a16bce5f175e17cc426858f086a400216ac08b000e2b1c6478b4d18f20a3627f8bd28517022c0038ac70d62244475e913d01720a2c003828d0c8e2aaa146c4c30d3a548ca5290d30a22566404e428b8d62022c0038ac7122244f405c838d169a31e4622844f13623fec3ad906683c3078467b426590f6003205fc09b017d0946b1f809b02ca198c10741c7838e2062126c16512bd078629f825103c221dc22c81932c7e190c68441e18a7e078443b87f10c86093421c4251802e14fc0f08c510d3a19e40f382511416341c5f584bd0926095e16d863b21a642f411e800d10f6220c46a895304ae48e2006c063001a088a128c2510956062cb2742518c62190c31d808b1a3609364728d0883c307843188d1e83c3349429f896910ed03d626588250ae9008e5a388cb01d2215200bc0f503c2008c00b8cf71a0e132487483270382116498c80a901f207ee507821083c3008c00b80f519ee341c26494551c7e018207ac53f002f03d400b824c83b713cc0a1821082b31e5c1d140f582aa005e01184d70d5e005c07a9319247e282407c826d141e02540ac84590421067e0ed931d22ad056691f931901f209b404a84d70d5e28240dd949102b207ec132957d1b2e14841924159a47e4c6407c826d09ae1abc5048a0f292208640ac828d095a12240cf83bf1b2e1b0c192419f89ae4c6491f80f904da1abc5048a0f012a08420acd3190d5e135c92e936b2182455a07ac0172c8e03d426b80dc81eb140c00b40dda8aa0186318876a809b190c60d40178046078400b804d01c9014635784d724b214d48ab404d89524c6407c86af09ae08640cf80f502b203741f5838504ca0b5c18a87730906170c8ab92a1009a17cc0cd858f06260f82026c7bb07c20114128814e802f4c6407c923f0d5e0864026805109420cc400b839908a60e8486787cf0516386c27b82d508de0bdc93487d30daa0f3c8a4404d8c8e4c6407c80e309ae1abc504923f0432013412781cf01ba0c3c5ca84a107d62ce45df83c316ba2e1c5d893b7058a12fc1b58060802f4c6407c84d70d5e) (ReplayFast.packedGroup 6 0x8c98c8103020a07ea051c7d90722531a04ec3992ab9020696b892280e7063c106806b1e460f7a037d54903b6248a035c0990419018615a909905663cc202fc37906fa18ec6644039804650ac71f84d301b9008e01183a5006e009401c403f87020b2c4b940398802008a012c4d52a3e12a41c080d7004a4f24485402589520b2c1c080d7016e0adc18d870d026600aa011c3a5006e01bc0118b9b004a1d1c82089a10d16076c2ee80392b263c247f4930d00d500e674082b9054a0ac480f8ff91fd20d1419f402580462e6c4d081db0bba225c0128747014601cc1374025804601bc8068f090e8e00fa011c06f1d020e9401b8023016e03342ea903b018a0da41c18039004a04f409b80fb1eae41547be8b47013a48047f484bd05d62154823805f0b7a16ec82582fb206a0d341a184ad0d2201840f48396807301bc01185d520761acc1d28037018a0e0c1b480cd1e1202040718135068e3fe406891b5007103465a3920105423ff2040c06f00460e9401b80c507060da42ea8027016e03340a380b901a2053428d80fb0b0a15fc015944b010229a20a6c5d520761ad45a3809d240212f424784e111aa57944de40c580de008c1d28037016e40340bc814d018a03ee2f08918818b02741bb92008123263c2c287410e061c042d6406f80460e9401b86b1012201bc4c3882b095a2ebc3db89fd0766286c1f291970cce0dba037c091074a00dc01180b7019a1ac4037882b09aa12b45d787b713fa0ecc3b483e503be0e6c231892709060e740f78913005603fc143406f81220e9401b8023016e03341c1806f03be0e6c0a68b9a816f0b4407d858b018a02da0a6c5d5004a05340a780ff061d052e2ea91ac826703fc1b1406f812217743458023074a00dc35883b310560e0c8f8806f03461ee42918747229e066c0c383cd0e2a1d6c01790230b16165c2c7802b01fe052a037c0f704a2565c037409180460e9401b86b1175a02444c383b31055024601189a10baa2eb41d280370d620ecc41580f706621474048929d2b1215fa048c9a1074a00dc0118bad0baa1ac41d9882b066214740668b47013a525426080f7070647c425086ab09aa0dac04883c50e0e1c047ed82e702660c3c1b085e5101a187a1e2d1c30e220f342f7848686d7008c01389a10baa03345a3869d074a00dc00f814d06d61c1c07189a905f608f44de8811110d0cc607b83830d561354729825104de0cc42f8436b829a053c07d80ff26d603444808c9e86630d6c1a9958b029909be8e19387003d094626a880d0f9a0daa07bc7830fa217c2030c6d30daa285a011c3a5006e008c26a8061236a18c4002926b0bba1e0444b83e680c30e9401b84d500461ac403085dd07661aac0ed8897105609bc729825109e603dc052921e81ef12842ee889703b61aac26a83311cc21ec413585f10fa20d5c07b8e291cc639c44e18dfc84a30e9401b86b100c20ecc41583a5006e1354011868b0d6247c4318876b0bba1aac44b95931ca6068c2ed843507fd068e73083d1275505e6263963880df09ac2f84023819a0e9401b84d500de05e45d6926b1c1e008c7be4179874a00dc03784d5201a58e41e2406f819a0e9401b86b100de2d1c5d688cb076620ac128885502f2172c07483c882f3277c1a489f080df0e9401b84d50d622eb41d9882b094213d4465809d06f2397c0668b4704a221543498ea9034603a493b83cd1ed646347ea806f02f10f260ba88910c550aa635586230c3e408c0d485290b0e23fa0d1c69303460aa21e2c8cb24020dec04e43c38ec63acc1e48762877f26b48558a1f1cf50e865558b5d1752523459c433f867e3c421b5c9eb29690ca635885db086a40ea14ecf37053a569484e431191fa09f214fc54315f1093e24d867b0445033631880cc840f120c1ce826b06bd03361d28037149a081c0668004840f0c0410383a5006e0e841888103020a0dac19484352076040c0828329049e1d1c19a829e823b177410c868b2046162408e43a1840e12841678301074a00dc3588311020604142ed825106534eac0ed832886d712841678250866b0d6ca4294248653061c0154311a6ee081a15bc381059612a4a5d428b80fe067a12dc2d121c1081e10383a5149a00da128c8cb013a2154a4689bc840f191c1d280370116096c31d8bb103b7177460c41d194c21ada07ac99f153902c633c867b167500de3188003802e07840018037192a02c422c84c30d3a03d462180051862378c12881838c8636ea058c003006e02c207ad42d02b502c607a80b1000a1ac42828b9b0baa141c28040b1904a02c207ac18301ea00120c1c0cd01eb50b461840cd8ed602c68da8bac806f000c01b80f503c202c422c84a1099613d41c2859f1d0e03040ed80cc8253190c6da40cd88b2130c34e80cd0c76377432182511b6903362ab80f11849030696b818b288203040668311105a023c10340ed801a08ea058c00301ea00dc7e581e10d560fac00384590d6203b42ee868b0326239430188970162457c21a85db0dba16242fb873f1d8a1fa476b40ed985a03b431d8b191b8e523467340ed956613b40944037800603d407681e1285a1aac01b838501ae4f240e880f1030621520e8c1d10d56060c34e84c3047a26f415b848683a31aac19481838bba1a2c43880b18bba1aac44b8357016217c201bc28b0d56))) (q (ReplayFast.packedGroup 6 0x5343188bda829b12f434e80d105b504ce03e802300be033600981930d1a12b43db80cd175d04c61bb9202819b1354302860326f21c2c333866f0bbe53e41f0826b1042106420980b7122603fc72640c580fa008c02f80131bda50ac34e80c50a9a25ac09886b7019a0c94099813d8b8a141a098c05f0046004ca158ded018a153422a8ccd12d6245c86b8da72bd61e6c1668c12818b01f4011805f002637b4a15869d026619ec09880c50d6e03342e28507064904ce3188c0e8263008c009942b00be01f48e3832480fb0e94011805f1bda064c2f481e712d209ec03e9571026204cc03781370c864eac60d41378cf212f434e8755026b03448f9406f8046064c43d888311aa254cade950d085201ba099c643051904c6ab884bd0d3a17a406e809d217a08f46798bdf198627dc006910d033901f61d2802300be004c6f6942b12d225ac2ee869d032617a40f38ccd1b4e127403e894712a2434c4208d651826130407bc23b01a3434c3f68215047a094c006407d80fa57aa066c6311b41031648a90d31aca37d46cf40a3986e25d46bf409da1a6234cab882db17c225d466240898f721ec43558a0c810343544be405f8046017c0c59467002501ce33c867719d101ae3188c9480bf017c31d86310766375a02fc0310266242402f8c2d010a008c2cf94b328561baca06849b0d3a0e9401181e7098226543aa90d3047608f4931863b11aa29c4132405f8226017a009c023002601ac25680730102064c8da8baf0f6e56dc1ef94f907c2054423e86052b1601248e39536810352cc011806b28e2008c009806b095a01cc040808502a618ec673867b0269021631885308103004c042803903b257841bc80bd292e21fc43182d7026101ce1cc8455018901ae0358ebd010101ae03580230102064c318800500e6190c9d58b0a80e7008c040819300e601ac318800501461164a74879b00720274044869d2bea57ac4a888fb0d6e190c0118193019a4eac55740cd8b8a141c21a40a3a75624d2044c0230c86022204ec023010201ac3188643000a23945664081a96601ae02f8ebd0046017c0c980730102027434e806b08b253a43cd8631000a028c34e8023019a239409240cd91f21734a4688e51b5d028e01186792bd64a644a888fb134e1adc2e688e5182d01ae0118193087255944b5869d01a213040358c0b1b2a23e432185c50a0e0a7a04ec0810046017c0c980730072027422c94e90f3607cc17795eb253225442fa8bca813b2f1ca468c728103008c02f819300e6020404e8459014603743188643019a001206ec6790cf62f82066c0cd19c2097466240cd819a2f644c18cce819b01ac4d384c101ee245a04ec02312d618c400295650199020602f80730072008c0f98c3d1782311c22c809d122e269c61f405f810204cc02f80a301ba30b431d81359b8e01aca4684c117fd037661680dd098201ac16a40dd8c7632fa051c02301ba004a02fc133185a01cc09a805f0982028a09acd970b3e008a099c0390f3103ee03795ea81ef435c5eb80f71bcd027686b809d01ef1e6c16640dd88b212841cc80c580c227ea04ecde72bd62f02044c8e5157901ce03980819f96008a039c01300460204039842725ae02240c985dd03b6239405086ab10ad022625e869d2bea55c419680bb160a0ef41bb84e111a62354869887b047a573407180b904b50206ab8802300e612f44b6837d09c2234c46a90d321ae380c31880050ca2064c18595712c12173412b407389b200e40118ab703e60f6c03981930bba5594632808080e71364226807280df1e6ca74401380de0ecc0118fcb00de008c009845508b210a4044869d013a064c10481a9018a0374472893481bb008c0c98209035225ac06680d10982399c03585c50a86302c2838d9481a32ff4a468d5e819b32ec12e8cc6818b55c414d409d8112008c009845508b210a4616809d00be130447080a380d6216a04ecc2d0d3a55c4ade829b11aa06a443d820902ca42fc19696070ca10226037802300261164214803903e6190c039808911ca31c2044c0230072004c214845903e601cc0c9806f0bba2adc040c4e311aa435c177950d00fb1e6c95c4073abc2213c0ec9003119901be011801308b20f6a035c5cb01d215b202fc63b1ac1004e01c802309aa083c108817f031e017c2568e870722018400986ab03920224188916b25d101861cc8837008e283a02fc0230422063c0bf90e7041e00e403084a100be135400986ab01ee0724930808880270794009807d08c90186358882b07223c2480f82b32019017e23080230b3e0e6441b8047141e252c9bc83dd00be51448ad85810d6210d42ed80612025017e1cc84a11e3213348ff91fb230a308c37282a3069219ac1724047843a1e52009d21f1d4e01f40f2926100264bda01cca4d0046017c88e86af09a617ec01c9319020601ac50784ad013a12b4081911d09a60cd44fd83911c9a081c02387b507bd01ae35880392a36008c02f911d0d5e134c2fd8103141e01bc0e2808100d6010c024939d01b201cc6b691490e125532037c03900be44740118103141e1ac4a8d86af09a617ec0379353270e0f7c286878d014501bea7f802280bf017c1d9803907b5017e98c80230072017c03783da80bf031435880392a36494c2698219105638041c883551e223c5402f9610818b) (q (ReplayFast.packedGroup 6 0x22405d8153097a00f43f880cd11a6434c0854105897a004c48a891f21a62374082415380e603da0a6ccf300ba337a05dc073007a2b4a044c073009e02ec0448c44820b380c08240898112234c8698e0305a90226481801301110416af88cae817701cc01e80ba80e700f402f8073097a04444be837b11a6434c0a6810b25e21e6c082410b831a380c0a981eb0c62042a0a9c73707b50536039811112fa234c8698e0312ed044602f8693002604440c681350d561cdc2d39229275617745c28233241611d44b18820826b00f41ed4111807a52ca082d22907b503569dc8c6280e700f402f804f00262b0c1bd807318c218ec221863109c6022c46a90d728be3244321818d27563202039c04f00be00f431d863101161cdc647403d80be38144ca805f27ae11e4245946702fa0624a3780d51c0a1a4c027803d0d3a12f409a8073020a038c0fc823d0ada434c2e288d309c20da405f814f011e50640884135a7ae11e4245946702fa0624a3780d51c0a12f434e81350cf2041407181f9047a221c86990d711a61fd40ca8d1b0f56078209ac4bd0d3a04d40ba810501c608f486988d3032a3492082d0e1020a00ac2e2808f23460da40a24135816e07e40158105011e17140a2836902ea582201ec04f00be3814a37803d28ce05f40c480d5026a30e464d8013191e31843d5827322e104d602781f90a5a31fc31c8c8e820b4384208814681ef013c62240cdabe20332044c63b1961017e02f808901ee33346c9948d15fd03de609808980be022407b896d15a625b400981051625042e9d5808a820b25b411c8adf15da18ec58c9525020a2c8a07bc04f0026311433d810b157e03dc62c410ba91a2b0a044c08917be309455980818102380a082c35107b5040e0818d01234e2214a2f41038cf6040c09a4063aa4a342a02fc10b020a017c0318c131a0e18c433d8d9f0262364c0818d88826b190c680410b80be018c05b86311b3e04d43218d88820b013c63c805f80c6042c02f8105029a32a433d863119d604c466f810319a90536031810b00be18c4321814d026206d468f414d9a1208e46d6410597d62f7c08281948263026c2ea87dc81b30874098405f80c6017c05b863119d604d4051c64319a9017e0a680b70216018c06c81530c62028c6f1830700bd028e26a868b0d6217743558a131056069c40e878106ae148c18285ff02ca1e6c127951d10f62354051405f9b7619ec34e8de300be37320a9c4910cf612f41a881530136175422195df2a9602e41b4824d223d054e318818280bf24bc02f40d98cf61a7400980d90d6e18c46aa81351a8a171c6a54151aa4a30da0a6c0b700c618c4618804d026b026c28d85d5275615fc29b82428217018c027810b18722f4c139895f02ca18c464a93ab1301042e031804f17a6042c64d83071301042e3188351192904160db88d28207130c07885c70ad9018e031899481df1cd48d3408d887e418a031c031018a242406e863b1b8e12f44c283770d3a12f411e80ef217a018c0d4823914e2124408981e72cbe257c27085c702ca05bc0b388d91b6a1c7c450809b10922264106808d0852098416082bb0e361f8c4c6828081bb004c31d8d5081b312f4009891f11ba480c1bb8cb6818b013c3cc40b38c76316a044c04f17a5015e0d2821b2421013e027805701b9013e26b86af00ae0224027897b009e135c35780570112086400980c52632071450985dd0c4200841f8944500f61514ad5810b204602cc34682bc809f1abc04480130d620364a1381850d1e063487282af2902013c30286010bbe2e4ca8d40d9826a022408180d90a420aba06cc089263203142ee80d8818b015c06241038112015c98c8103020a090c27480c4826f52040979502826b004c25a86b11056057a098c68b0ce6162c0e641258bba1ab40e2862124761ccc10c85f30b1207c473095fd01b20ff473e847500a9041e0838aec80af18c4a7f8089026235e45268017011218c491f931901f209b404a84d70d5e2824121813103760914187852500ae097c2188137024a0f0461884971bc61e94125945e824b30c46758213097e0e5409a86570d3656540928d8e826b04d46cf4137811218c40988a4d1a3d04d625d867b0d160db44e795db0eb6171436d4133a826234a098d49301fa03e412181c50aca2582092c8d50f9503ee2aa947b016e199c0e081bb039903de221900281bb38fc062c631018903360098cb6818b022c1e080048113591c042406f9b3e18b46cd40398ce22172009c3a5006e01bc01c801300d5017e2e386b68027031400984d90d6220ac02f85dd0046064c04492b8818b008c02f89690199004e03780230072004ca158c78813b251c4a890d3108203da03ec87b01a101be011805f1bda02742a6806f294e017c011809d08aa004c0c980c51bda12f403e854d01ba01bc09888d321a642f40d4855911aa435c07d812480df017c1d280231bda01f4062809d0a9a115406e95710bd2079c099806f026d04ce3188de281bb2f7c06e9571097a1a741d28023032617a40f394e90f3604cc3fa806f026a251a099c63119d9027606284bd00fa0e94011805f1bda17a40f381332ae2027409888d311aa434c43d814d13d237d4618414d826e35fc4fc8de2813b03141d2802300be37b40999571097a01f42f481e701ba33cc04e90bd00de) (ReplayFast.packedGroup 6 0xa9c0178c60807f00fc0188003054e31e201fc03100060a9c0a8867b0d62110c31d8015105605fc01f8c910f0e31a201fc00300620a9c00f813100d50056018803f0007007c01880bf002a01340a8801f0136000c1b4803703c218ec3188d3b09861244270895f11a6059486990bd234e06a46a48d47041a0246509845c8007005431880031a7600540f0804d0c62000c261869d003e026c01880d70baa05240718091047a434c48e8d5a8123007c2ea803101ae03443ba883b12e6506c9709369293611fc0fa87851041013600a8031009a18c40018c60802b007c01880bf002a02740a8863b092e02446cd806301e2371a068c03101ae17f204ec63b1a360246048801e802b00c400f809d070a128c26584f50852517400a8151013619ec06881030062007c04e80d118a102fe1c280d7017d040e64d8c6f21f61e9413b8395097e251c9ff88bd02ca50041fa40d1802a026c98c923f2c8e03e4028826d0516147c2c0409d8c62027463c81510c620274628863b0cf6110c25d95df2be202e446a887b2bde059464787e5003d02761d2801f2632591ca7f80f901fa14c4121845d2c7d025622e8210803f190c018801f02c202741818d450062027418183810946040c34e81510cf6370487d8d9112a2245c42086b70d9a171405c814f012a26da04ec103030a362434e81510cf6079c24884bd1b8218ec48e809d21a6379c85e87e701a2443449f4185820636240a8863b092e00c426a82cb070212f42218063031e01b4071958a82c3007c01f8030820700c41538c7e80c71a7425e8160803f06140a886430336018c3a3819d00620e1426584a309ea005468481871ace370442187a504ee007c8e184fb1fe9018e0ce83a500c6065469981a30206362a0d1c4c3092e1a74a9292b501e207aa0cdc03109d6190c0cd819d8c62000c6a2419b8c8634246c481850986054431d849700621a7432184430c620a6c95a81a901e236ac355828f1b5101f603e88d48207040c6c041958c76063c6c18631142636120c7d5250c6236dc5098dbc80c7018c68041878c6236ea0c2c6430c6231fcb238dba830734ec4ba8d2e82ff00c415391ab00d505e625d8175abe243cca2f416188864ad20afc455052905460a8942d0062054400a89e902be128c1c28c370fda132c8748bf90a320e5431887a528be30c44a3894d1c7e22ec5e99431042a130412f886f0586035c18a415f806213ac0a8c151219a00c20a8cc1302c2057c5e9815102be2f4c0b08031007e2fac25e8c25130a469a0b0cbf90062009401b402f87021354094951f04ce07e43ad877110a600bc87c415fac8e08ba06cc0d9039904de267813680c311540304141892e05020acc4bd09b5054e2508460815f120c057414d8cfa503a027c4af009d017e246805e827b0cd4a294135869e4c62094c0cf056d03de25282ce802b128c00a405b8432016a066c1e119e900de1d2803680070e9400140a382c20562036c4912a95013e10b8282809b0a9c00b4031807a028c318800500da0334321804f0cf600c40268013142603dc4c18e61275632e46708cc50f36059424b808481ef333c12e8cbc80db033434e803d0c86028c027867b00621a2c0268ad5159a141c28d85c50d6e245c43d90d700d900f601e80310d16013431880f6814700c4048804d014503de1f48cea819b013407b404f809a00f40188e4b17bd013609a8129009e0334018804d0d3a0534a4688f9027a374a0a6cb23130610e209ac129019a00c401e868b07d204d4a4686311b9904d634583e90c622c72094c03101220132066c129006200f4725801317f2517c4a688bb019a08ba048c09b0baa146c0484129807a00c47258c37006200f4725868d07d208ba042c431072a563c179406d88d62752026c06d0c860134584948d1b5901b603680310026013433d849b0c8637046a282610f4a2434318894d1b7622ec50994311acd013601e80311c960132036c03d099600c4253868d1d0e20949c593b110663a24ac6874700d9013e01e80311c96013c0428bd3158652346444085807a00c4725804f17a604a41838085193504a60278980810b129c04d89fd0a3617544c787410b0900c6018803d0252087c31d8085002604d46a881751bba2434318894d000a22ec0664135807a04a40428013104a044419441298c7604d40948c2a826b0214a594129a91a371a088d13d28da1a544128e87106650a4102949b0b52168c3a58584820b05940dc40dd81d244c2062c3270421021601e942d007a037404280c50c7604d461581290222115c6ee8d7521f61e94082411181362254b1f81110396059426089cd1aed04d631d8085007a004c2538129013620949e38767008229a2088c69d0422083c0b281a92492093a066c7a5093a098422380cd076a27a41c984571d35042e3d48ddc820b44b4066c49504c250c205dc47105d901ce25d8c5280bf12e4afb403d80e600f402f8693042e013c09a86ab15fe02ec0c693ab0bba17cc21a8d93060a162463c80e906ae0aa205dc03d00e6033457f80bb2b86269c6c940cd80e6017c09a8737132902ee48a8073009e04d408880bb21a61ac46c98c7905e60c246b240bb822204d4039805f009e101435589152296434c477824718f2364c07482f307523592044c447076901ce03980bb02a604140a6805f00e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1294a2c8ca71bc900e600180391b4a1a9c2b586351b1500e600186c91b4500c63168dda805f44f4a138e4728521c2434a82170d4e4fd43e085912375008e0018da2802f037c4c48775226d004e24687128007000c00980b10045001e2548455008e01841cc894b106e27b2001c0070006001c018800706021a6400b8d5b0cf22bb401781070d6e247c46e89c4802f001c0018007002e100401e8aec802f001c00b8989006300c40aa402f800e005c69d40038c8e000c5bc401f88f24382003c01f000e00e40178647000618c45db86af043217742f982d30b12162c1ab811d22ae4a2493c872f03e100be3238039000e0e9400b807308861004018802f0c62022c2d2845f29a100e6323803880b32c641bd8ce6807300e400186e8807318c418080310dd100be555837b16b9009601c814a800f191c0038003004a18c402c8b4d08861234001801f0d3a240c25e8063053623540d4887b0c76017401780f116da2edc59c867b2bde05941d5402f80062cc433d95df017200ba02ec003176100be321800312aa2e64355923b0baa1f443e6802f079d0166003946f003d009600b800700062e52003c01f000e085c2598025219a00c402c863102b62d343558443091a1a74031829b01d206a431d8ba313fa17742f9858900f10166003801f004a110c8668031227a0324a36848d15321a7414d81a90c762a9c114863102b6573c35591e2804b001c866805c800f01cc221805901a200940038031016618ec59940d18c620c0401886c480b301cc221848d002e01640128007006202cc592806301d22cc2059c0310cf625b48018b3c80b357d4318808b060217740188a99152e240c46a887b00b2573a039c017004a001c0188b94806f12f40394025802e0f6a00fc647003e433406880b3004a00dc318801f01ae126433c80170d621e94a2f8fe102ea110c3be894d12a612dc23688bb11ba0ed4271825f06d20c6441587730eda0f9c5a48807170500de00b8037165d0346200801e804b005c0018025003d02ce00f8bbf0163005c0018025800e0f6a00fc02502a219e400f805d0de63b6202ec031002e2e52012c1510cf2007c01880170d6218c43d2945f02b6254c46e802508861df4271830916a20dec54f402582a2517c4a888fb0062005c550805d1719007e01880170d6202c40128b2f0c622cec00f8b350f4a110ca8d87d509ce2cb2012c031002e0cdc35880b32a361f1401280370f4a517c221948b222a253423688bb107a0ed415587ea804b009435880170166546c3e2803101620cdc5cb8b5f0886400c556863102022ee497e8b11035255cc5c440b3802e00c40a880372a4a052201bd121171e18c43218b9113062e2a012c031002e00945978b2902f22cea012c037002e0cdc0188631016603443f682130062517c4a3895311ba03940128b5281cb25d40ee911481a3448400b80d1291612ec12a85a516cd03465c785a5172102ce3188031002e2e5c5af814f16de2ee425d836d12be190c0b293ab174100de00b80310262007a012cb6301662df200fc01f165d005e00b80370006039401281550c8e00dc001942d01ca29dc06840f5899603d43c1879081cb00dc00b838328ba00dc00180e50c8e057a072c037285a000c32380d18c622edc5df8b392242190c5d88983173d00de01b801706fe51740948037806e191c0b0403d8026352c5fc948d196d00de00b803d026a00da027d3190d261d8491f40378c8e100401b803d006218c400280f701a2013c01887a5074d013e0188b5f291a2eaa01bc03d002e04d401e804f0c66001407b80371645013e2008031155500f63238017099600f4081882501ca0dfc165804f0cb90396081803d0062178c0724103880200c45df8b4d0cf21a74a2f895111f6074201ec401007a0e8207ac2cb06fe128c89b93c9133500f62008030802f191c00b86f5002e00f41f586ab0006039201ec017104a164c01e8102802f191c00b4037aa2a2aca00bc0f5006e05fc0c28631070a005c1d284a313ae2eda0c2c12901e900de0bf8b6d030a05fc01b8b79169a517c4a390d312c906165df817f81ea000c094c007087103d601880f50d5e0ccc0188b6d01ea054400b8031002627cc3f68b5d16720b141098631176e52745c3812921f505460188bbe81eb00c40a4815109862efc33c816102622ce4a168a6101ea15b20b0c03102bf004c5bc4131829204c40a8c03116d9053e31d8bb2829300c45a6413180622ea48d39113177d04a69d48946820703d40f640d181622a5c59d82bf166102fe869924d175102ce16293a8809f1ff4027405980b257ba04ecb1907e62bd2047c6d700d501b61bd893a80d710b4317404da43a4e54116403f89924e0a017c76f0ed20d5a00fcb252a4a2cea00ac20b041e023c12140038062007c05f80150006054400f8da70c7617542838d9a800700bc0a8803100060e0400f809b097a1134036402f806200bc05f801e805f00c400182a705960e0400f809b007e00bc62b812909aa547c31d81f9009a31d41c395b0805f00fc0188003054e0e040a8802f002a02cc254804d00d625d446a8d91193501ae31d8c68805f00fc0188003054e0b2c1c0801f0136054401784d500d6027409481932a3e07e41c38208813b0c1c631406b80620a9c509804d0c623172026c38102bd00be01f80310006) (q (ReplayFast.packedGroup 6 0x37a0a5c003026e355a06fc0df0006355c35381398006507c6ab40df800634ec6ab8aed1046356c09c844f01be48e209cc0031a76355c4118d5b16f2006c09c8bf88293000c69d84bd1aae34bc0c189f9086e23546aa93490c4e354209cc4bd089a4d2403e86a31a9504de34490f1003504d63e895628267124c1b8844b02b100ce0198f4a82631a24754412f949a000c000833c80f306c486988bd00f1041e34286ee81b7000c6194095a80a356a046c08d003e02546f180031bbe1fb4221848d1862084c87d894712a622f446e893f192a4f2c9d1923f1af2166468f81a9072a4ea4191805e812b000c00f80951bca025400f86a70c5a37743e185d90c6a370204ac08d003e036c04a81070253293419e41078006110c87d895311ba24fc64b409581b643ec3168947117a041c9e580951aea047691f87c92b35025635493cb078e1f0c98c80f90272090c04a41078886036c87d895311ba24fc3168c8f0d0648242ec863518fd036e0018c3301ab03543168c2a81ab3d242ec8635183503269a4807c811b3554001808d1aad01f625e8681092224fc14d807d11a50236353802f0f861764026c6351a8900be3168d50803f000ca028000803700c40ad96470062056c34f803102b6006c344922d003e00bc02680db08ba1d1c3df8936809b277c4ed855a803f00c40ad801b0192007c01786a50d1248b48668107021e043426a808d11d2013408e92210f7e24dc21484e311a6235486990d7025204bc06a8c5a825f037c27141298f4a1ea46488e031b910236017801b0062056c3528689003e043426a810f01921efc916808d023b4d0c71c92251395044631f8c8e820f00c40ad801b0d4a0324087863f1631036e00d803102b60166352856a809b01643d487a31ab5007e018815b00361a942b587470062056c0c48107003e0724107804d08b90236782856720790136018815b00360624083801f0392083c352856b0d12433426887d50c4a0e44026916d13390136026839f158e3c32017c02f003700c40ad801b01b6044408e812924522e144f7885914060232094c0030f7e229c827411d8036036c41581118062056ca3681ff0b5e0ab408e40db80e620ac088946d02fa006c2d7913d0062056c8de83652252591c35587290e56465c20291d701b50446018815b28da006c2d7811104020ab2088c03102b6101410740c9831a06241049303019220b200dc01b00e5007e34980db0056007c118408d831a5204404820b0392036a00dc82b000651b400d82050852509c0468745227a02e4866803102b6591c0888d8719a6350c5838c7d1b6625f43d488d5114a442409441118bb604b2046c03102b651b40be913d00360814046853701b502362c1859d0b01006e866801b02220e44011808d025e3fea046c00315d60234568412f8006484a094c00319a6350c583837b036504761b29129126501ce00180728223000cad184471a71041e0be81bf0411040e080803c80cb000c03240319f9600c2080c0030695037e46990d301a3380c6a540678d520fba031c37920d100c60688030806f12e403140318006355c00180310fe200dc72587bf114e1294866834101ca037c032837904c241a427980668063000c01b8e4b0c161a4c98580311d0e20944198111040a0194a35949b0a723cbc58340318006392c01840e5800633ba066c0031bc901e67c294b707e9018e24c84dd282219540de4037806e000c03c4037806e04bc03140838006325a031c03d0006018c64c8da5097a1234221957f1ba1018e0119427000600e43168c8c8073000c24684432b0500de01b803900c651cc67b40638072516401c860b010600e4a39803700c60334072849300ba3182072c03928e600dc69d40cd807200dca39802f1ab5018e01c9473006e2bb201cc003006e00e40668ebd00c5037e00180e480733f2c001803909ae1abc01b862d026e353a01cc003006e18b408081070006040c00180391c96353ca388dda8073000c06f8039023a00b6001802c823b51c4590403980062bac6968c5f0fb61f2423480388203000c3168101020f392c6ec41018006040431680370207040c01680031d7a2c5a081c0031a72000c2498aeb00ba317a080d0cd006e04041c589588203037c18b8003196a2bac62f848f00b9037e0018da528e234e2058c0031aad00de30580370106037c05880370202013c07b410180062bf472580e58c5a2c5a06fc0df1a4a139401b40df806e037c3058083a47e06ec26b93190d121aa410b95032666520405a86730f26020c2f340df81be00dc0728003091a13641d294ff09ca48fc6be87db03521f2448788c111ae165207bc00313c5039601b800309ca48fc98c8da503820be401840df806e037c2728ae081bf039406f80372796139491f8af7113606a4099805e81cb00dc06f832b09ca2c0206fc003006e13945904037806e03463538635021d02ce33e8fe08163000c26c80798fe220ac039c065163d018e3168d18806f00f400180370fe201944158e4b0a2501860018d7a807b000c58f403986ea12ec9909512806f00dc01e8d24806f00f464d80610072123401e889b006e544c86988d32815018601e8b2280bb1a84947403d874a00f401780478006348201ec03d074a00be411802e807b000c01c8c9700061234350928f163d00e601c8003219a) (ReplayFast.packedGroup 6 0x1d1c000809b070a06ea09fc083001a008c023813f02bd06ee415819d208106e60a58c30836f3af43208158836b05a4afd418183020232088c11118fd06b604e86350ae618b46da41a1892212f414d823b0852221caac8210830704a40414181843e052e31b80d5829603540a5868928d1052e06d817901db381404ec62d02b100f6353941e801b00040664009807a0024a028b228013027457a8009158648fc01e86a9001a01340a58b19244e2c240768009158600f4354923f013a2bd4006804d02962c649138b09038a1924555414b80122b0c31684f9163a0714555400d801a2bfc04e8af5086e12e40da80091586003491f931900ee098c5598aff013a2bd401e86a9244e2c240a58aab0302235431380ec8297591c076c635163902760048ac3247e070ca4e81a1155500ae40294f910bd003601e8827029600f2004c03d0d0a0024a27803c80130024413803c801303b458e8aff097a00ac555800d074a00f400d8ab329162c8c41191ab00120272076c03d0d4e2bfc25e802b155600340188ab329162c8c34394028057068401e818315fe00aca2c8ab2805706b457a81ab0982060c57f80ed1646003401e86810056142a0d6c03d03062bfc41391aa830700f40768b23001a11040d68af50a1e2c643ea86110352060a0d6c00d088203b459181998356060e3d2818281db501401e400d809a00f40768aab28ca51cc57f8ab3001a00f402680ed1556519457f84ad0b72152456f8af5086e066456986651625066601e88230b2503b60cc879b009a00f40768ab328b212ac57f844f035a060c59187b70c822c620c1c49324720a6c0c188d4835b113c25e803d035206ac0d68af5163a1f542a48611164606d69a48b1881db06840cc804d007a190458c87b7286a03b459141a18c6e2c72006c00d16450666026819903422bfa0ccc03d009a06d40cc8b22836b1a1c8b24199897a013401e8493001a2acca398aab089e53bc9a48199163904ce86988d30265068601e946515561a9c413864127422c62098c4ab271e04c498c83cb247d06660cc8b18801b12f424f81b7036a138446a887b11a6434c340896703722c7435095b3034208eca19800c8373127c27088d5007a189ca198b18836f12f4a4541b586d21a0424f804d036a21ec86b89e70fee02e4174875b15a64bd41b88ade81db00f44138aff01da06d646a844d127d03b60768369007a1a044138aff1fc2013424f887b21ae279c3fb93b705d22c64569862700322c7421494ef0d4201f2076c03d0d02209c57f8fe1097a127c4b3943309c22c6446988d50c4e434c43d8b1d1daa53bc35080ec834312f488741498356017c18688d30cae5322039c04706fe0684072802d009a01cc0a49122836705940a641a18342011a039c38300e505ce34083d682930e0c0a4807389e601ca0a4c37f029248749c9939520be068403284f10682039406d804d017a06cc0b98dc502b106ce7a18f4105723b7a0d0c383007905261c18148817721fc43e88a9117602ea0bdcfa31df605ec75d418b904a01920c1c64d27d905ae1cc94410316384c25581c6829f008c0d98149805a00f209cc44f0045037e1c780011055037606795e281a3038c9fe40b5808e469c0af40b18af2012429340958aba237c483818280db183c817404d8162002c04a402b8f8a4d1a005c02f16f2002c31b8d54801702c4015800b0bd200ac0178b790fe201345fc81a102d61efc3d18fba809b01b4630949d0bd200ac01787f101620cac3df844908be1e8c853402b805e2de40368c610162209c69d802b1aa252745438d2e805702c44138d3b00da31842d28d2f097200bc22f85dd04321a0c8118b79089e135c354923f263228240e780b50056271c0f180530452281c5fc879b05e900be0368c61005e591c6aa402f805e01b463080b1009a38da036c14f01be02c40688d5500da002ea1a8d508013177434386a50902002c3a786730ea200241ab82970db21cbc973406d816203746ad868701a2355435281b515da04e45fc814f1a7619fc35e85c500da33dc1ba80e71276164c65b406d816203446aa86a501ba356c343813917f2053c69d81b50d7a171433f8aed09aa352c19c80e900da32da06ec0d11aaa053c09c8bf923560522068c1b515da02c435380d1224e2224482888b107e02c435385d31a96351407480dd0ef21b642d587c51a5e06c430a40d1836a2bb40a780d11a750376445883f01ba352a0dac14f1a7604e40da8b79036e355409c8bf9092253ba0dbcb7917f202c4a1a8d510342228a0dac14f1a7604e4058808d0d4a3e9a001c00329cd06ce00195a28347000c11a401d80060072000c0030001067600196228337000c87b419580063eba0c7c003228d06260018d22830f000c5444185800630d20c1c0030c9505fe0018dde82fb000c6ac417980062eea0bac003177905860018dd082bf000c6e74159800637620aac003193105460018dbe829f000c2a08d5682971a9c34286c08273000c6ab94050006355ca2c8d3b1ab6124c353814b16f2037c22794ef2972355446991ab21a604e46978aed05e6352a0a5c0031aae51643538139029501360a780031aae05440268c6109b2037a0a8c8271a7501360a88961009905460018d570d06174c8fc404d809a1daa0a7c0031aae1a0c0a786ef18c1053e0018d57104e))) (q (ReplayFast.packedGroup 6 0xe405a84bf008d02d600580610f920e54218816307f2059476040398016018426589af01b6595c06691f1009a0e5421890ed02c6020c0b286350422054404c82ae804b002c0308023005a1f2c0264015801a4f3470281588017009402680f70106002c01180150072002200ac025009a002c011848d01ee020c00a8179016a11040d480c2802b005406d800b004a013405d800d0046110c7028424802b003407b80830016008c25e802529160132005c025009a002c00680bb098a00744d780db01ee020c00a80fd21f5002e07b8083042a009402680bb00120194005817901ea036c4ac8031219a0da4039876b01ca039c2618495058a209474d89df019a0e4c3bc87ed270103d600480f5001605e403280f7010600940268825019a43ec890894702b2434c509951302fd03d60328025009a011c41280cd21f61e944a89299108203944f380b901e9002e00580f98316002207bd4ff01f205e2025d4ff0d5e012c2aa8008809705e402580f70209012e025804f020a002206ecead0491009606e802d0012000401240dd805a002400680bb02f205ac06d94ff0106167c0bf86a101ba008c1d281ad0bd2037e226807c81bb0e6400680010176012c250800b02f253fc0b5808301ba036a05ac00d0176013400e923f0106037c26289af0096036c36780b510f1037e91f8083001a013400080230882037a082c0db005a01340b4811303ce02ec222808702f503e6a4e863702fd02ee05d802308ae05e407c80090002002a07cc17900ca209400540bb885202ec004802d009a123407c8083097a52e446990d3020903e607c923e821712f4082d24d02bd03e605d84d9085206a407c8179039611540e1808b009a020c24686a1053503e60d480bb001210a4016804d091a03e40eb80c3010503e626c80ed8c6e022a061c29b0d46057a05dc00109b202ec0618179105646ac0bf80ed0119030e0618083001a000421480df8926136450c830902fd02ee0618083001a124c00084d908aa20ac0bc94ef0175030e91f800109b2103ca8d4025819a002c0118493105604e480f80250106286405dd1ab02fd009649c92428017033426280bb0016128401690cf0732114c00480030096054c2289015033a06dc06d80df2982020c0ac846f004902ee06680f92a2a036c027808309b20414061864101760562082d515016d03f64a380b5a1a602d207cc3a5098a0194004801d22a6545406d40df805a002402584530732128406680dd9c5a221c05a40d7820a20aa042c0090f4a1264042815e8187030c004802d009a05a467880da81870024016804d02d2036c0b681590d1e0594985882a81770024016804d088a021c0f380bb03fa18dc0d481ab0256264403040bb805a01343d2849910e621d4869910921ae0edc061890d072619344619523008d029e4cb853c80d345cc8ba404ba7aa0052017c7a5021500561c18015014e005402593af098e0e0c8a987d5001a261c2068c8701b601a482f83c302f202ec0b84015801a261c00a845701ba02da00ac383098e012c40687b301be00344c389af09ea466423c835f083600540bc80d701b500560ca802f01b6050400a815881bf261c223802f130e066a025d3470002012c06640bb860e1d1a034c29d272601a478a82930229012e05d804b08ae261c06ec17901af545400540c3801606541dc40bba68e02dea1680da80970e0c26689af014e012c41380da80970e0ca2184a7014e012c41380cc809702dc1c1804b288611e49d680e3099a11dc21081a90dc2122c0539199130e209c04187a521f6251c4a690d3117602ec2368088817708fc34b91968113065404440b7930e0132025c383014e0e0c26689af130e510c23b84a70946107c210835b08f602dc41380bb009605e4061800b02f9030e2228fd71f4609840b48bde81770eec08c8313028902a60018388812b084c25c805f08560e54aef88d30ca621ba048c4950176089a034c123210d01462f68094803f000c88040118022158c2b0854b1e59004612085670aa642ba001c003043200f400e8381070a4c6426b80f901fa007c0284003807a00040088381070a43340118369000601a40aa818902c205d40c291a70896124499040698106011c0bc813301690146054846f05ee037c8d7928b00a2474c034406f8cc24a0a028cf6725f2051a01dc4752aa9007e01d81f68023007c0618143070200442ec9647078e4f2c028819f0b050046008838501ae01bc00f93eb01ae030c008814307020da413986a7037212442ec86bf280a19d427088d311aa434c43d8091191e50cc64d40c380220e040a1801f020e030a06bc01f019f1a94a0f40c38bae035c8c081bd028e025ca0b4091897a573411180b902ca28540a3401f87020e141b48001025204fa008c011032600740c68385003e02346cf86a7262e18d46c4401f8022007c0c983850121007e0088193003a06341c2801f0dc6023200fc01103260e041c2801d0d0648242ec813b0e8e07146c4804d1a0e364c63c873d088e03c47c74011803e00440a18381070a0da406780c3041209b409f86a7262d033e3f2801e8023050c1c08011001e033c29080dd003a1a0c2ec91f91c75071617b91f8803f007c01e838503771d1c0dd4055a82e32b402a41c191c648b20dec68520e2507a0a1c1bd0286482434281bd8136) (q (ReplayFast.packedGroup 6 0x251c45e806b004604a4077808280d700e402680410016018403587c50f9217c40bf403980be010400f8001002a10a4005806108b220ac03e80790072011a03cc00b00c2005422c80230972003402f80db093e0004214801f008201f434094090eb650443d0879d0f3601e40ac882b030e0c8404480e50eba0b7c0ce8747216a423c13c877f12621dea044c00b00c2005422c80230972003402f80db093e10a400f804100fa137446a80030952364203ec02301b600341b481a306ee101c07280830952276203cc00b00c2005422c802309720004415800d00be036c3408041085218b4b22817f034e068a02fc07d004e0132020c08f004602dc00a808f0046003403c804d0f4a12640058061072a0074020805f2bba020c0af86a3098208543c184d50d56007c3f684290d0202549d893af08f203940ca808906ba05cc46388b701c603fc16e82e321a602443eb823f02ca05640d493ab200902560068079009a12640058061072a0074020805f2bba020c0af86a30982085426a86ab003e1fb400a8429101a403c87d8159128e48ec869886f035208fc16194aa811f01e4026800b00c2010402f95dd01061304006808f2916036a047c079009a01f600680150852002c0308e0502b21bcc0a6407980160184020805f2bba020c260800d002a10a422c80232692005422c8023074a010402f95dd0106057c351800d0852079c0ac807d1bda036a02fc001002a002c030817f00f21164011805f030501e60bf8041003e0054214800b00c2013403c8023011e0a9c52b80d10105023e0058061009a18b40ac800d0f4a12641ca8041011222dc45e80fb21da020a03cc4d9030101060238779002a002c03080410f8a203403c804d08b2068c13b80a90eb1023604680da80f30e9400e80150016018422e808f0d8e0392020c041008e007c0068001002a002c030882b08b201343d2827700f2591c0bf928b25421f243de909080f3002c0308047002a00044158277001a116402687a509e6007c041815f10262054078928b25421ef472990851f12423404b82ab04e24172020c047002a10a400580612486020c02086ab02be05fc078805f27fa008c22c804c808320742658047003e002c03081a3007309dc0549086803f007c000801500164b349fc803902fe1aac2db8040807300e4011801f00160a44041805f00c100e6005801f0522020c13a8061108605fc0d88038803f002c00a801f00c2293404184c104ea000421480790f8a026c22c804d072a0fdc45f910921ae025204dc01f001600540308a4d01061304006842903ce008c22e815f074a1a8c0cb80c901b50256006800b00c201341ca84990f4a43ec04483ed01b501e63558135232a4a7426a881d232e18a441584ef06a611644d5401f949a020c13a817f003e00e600680150852002c03087c900be0fec01188bf08b2435c02690fb279a036c7258158803f002c03081a9036251ec0414015802a01e4023801f012a002c94e8349068e00e4011806108663db480c90110b7e057a00fc039003e0024000809b0375025601c801f001201e402384d5000229247538707105656ba03cc039003e00240978083003e002400a8039000603940058061004610dc332815e80bf10dc242814a8073005400f8009003a002c1c1803910860eb40bf8193013900e60058061002a561c039401f803e040400a80730016018421d800b00c209dc1908fed2a2211cc0738082803f0194089801506d2002c0308825005a008c026801f00720394258883b0f36263412f805f01723ad202fc01506d20194412802300160184016804d0226053c00d80db0072039441d879b131a123400f83f302b2138c46a887b11a60e5411280950c9e405c072883b0f5a1e6c25889fd0fe2002c03081870e9a1b2c37d892b071e3b244a081f102fe1c5c3e4878b0fc100e600f800b00c201940898825005a013400d80db0046053c25c801506d2138c46a887b11a622f424683950fe2061c05e809504420b24163816f02ce405c170898d0f4e1e7c3af892910061ddc3e3827f07ed007e005806100ca044c412802d009a006c06d83f302b2008c0a7801506d2138c46a88a510f612343f8875b0ff620043ba818f071a02f426a809504420bc4161816507623d7476585a90912028cb2d4015803e00540898101005a006c011814f009a036c1098691001601843e588d5091a0e543f884b91ff639941bd80e5031e09a200ac01f0012000400a8023001601844159532802b003401c80db0d020054026801f0046124c00580610972017c93191112bbe2354174801901c9017e00f844d004500e600a804d03ce087c06080d502fd005600f8023001a124c3f6800b00c212e41ca842b0072036c04680e5002a251c4a689531176237402f80cb008e13545268083042a21bc16182d900f21e6c3d5817f24520562046c00d00160184069910b095e08ac0d981588073008c1d2800d043e1a0404696471fc2020a00fc00b00c2132cb2b89af019a036c24f80390012007c874804d072a43ec3d2894d1176022201cc4cb135e036c1099657019a1a0424f87ed00160184089806521d201341ca90fb0f4a25344a8895311762104a18803904be1dac71f8083098252244f388cf01ca02e4161929a8073132c4d780db2cae0334874804d21f6251c45e800b00c2) (ReplayFast.packedGroup 6 0x4849078f52817b1bc400040ab8002131c378800b86d2000441490e9001500c61b48001098e20a487481131c964e4401889af0f7e02ac001800b1e0a167400b9026806300c40ad407385a20b2c0704015802a010400a806780ce0dcc1bc8ca880cf00041b493ba802b0054000403986fa0de466640158d5215ac97284d3292201cc0cf811301161d1c01c92e509a6524403993cb033e019c1b482cb298e00543a3845d017702a4029865880e7044c269949106d220a4047800480730de466f8073007240ba05bc37d1a6d02d61be8d9a8163174c00040af8d4a17ca00cc88721a600644698942814737dcac54007899a001a001c00300c71504000405f86c2205cac5400381361d1c001403b8d4e0002001c03d0136000c101912f011601cc036400381361d1c00086a5040601bc05193a700c601242cd89e1007a16742c69077260a01d44e186252c2a02bc02f8eb50076000c23c8366815f0e448e14063807a026c3a380a90a7a45b4aa98063015d02a6054902f01064092057c003238502a604480972041028e33088e3273a580204ecf7101063dba04dc573000101be352806f136a070201ec03d000101b60368fc4802f157c00b40978aba005a04ac5c9002d024631f8016811f18d400b408d8aa6005a044c551002d02162a580168107151c00b407d8ace005a03cc561002d01ce39e8016804b3aac012406b88ee02ba034c113026d019638280b080c71aac09a400f80de4d12006c6830d4a18442ee90d90e6618048ba800f0019000e1c48003071d01862ee8509247606fc06c405f8d0a0c64b0a85b2809f1a1491640478d0a0002020c37d06e6341a01fc0170e8e04b201cc52b002d00d6269917300d226e41f181d4805f1144226843b16f900460088016805b0efc00b4025a272006a010c649002d001ea8f8006803f5164000401da80a000200bc0010d4e043a00ac2cb144a0e744dd401389a6547c51292950a29003665681f50b1217da005c02f00990006000800b019a003407c400b802e03940058061002a05e400980830356130410a8001003a0e543f6801f00ca00240af86a3036a036c47980472b2a221c0e9401f8fda007400b80e5092a002c030801502f2004c04181ab085e0e5400f80f30041007e3f6801d002e039424a800b00c200540bc8013010600042178395008e01cc263801f004300540bc80130106007443c86cf01b60004a16800b00c21fc406b8084803f130410a886f0586530a00bc00b00c200540bc8013010606ac2608215000200742178395003e132c41280cd0fda126400b886f01e60b0c02380732985005e00e801502f2007c00580610002209406684990f4a005c06d842f072a22dc06b83b6802f005400f8001003a005c0bc401f8016018400a81790026020c0d584c1003a10bc032800902be003435181b50119004e000801f00ca004c0048e9f01c9007e00a8179003a000402780db002f05a40058061085e0e5441281630199004e000804f01b6084c0058061002a05e400e842f00ca490c00487c5001a007c52687ed0512011a000c001008e004c0048a4d00260024006801d0046002c030801502f210bc0cc808280270074011800b00c212e400a81790dce234c86980130216020a009c023002a05e400e800b00c212e437388d52212234c45e842f072a004c072837b050a036c08089a5087a05fc0ab8158802704040008047004600540bc801d0016018425c86e711aa44240898013002e036a009c6f90815000601180130002020a009c01d091a002c03084b9002a05e4217839502920dd411b80090fda0032000c0010046004c1ba8009001a002c03084b9002a05e400e842f23b20232009c0010016018401184b9002a05e400e842f0026002400682590119004e0118001005a057c26b82190642002c030801d072a0e9400a81790226019407580210026234c46a88ad221200948ab882b0fa21f34ad5803509621b7c0ac95390d1a24b2012c3210016018425c801d074a00540bc877925420cec1d182c32af6122406684af004900b600e800b00c200540bc817f0f92100a012c25901b50006011800b00c2007400a817901ca10bc06588d3115a2354011800b00c2007400a817901ca0db40a4808309ae1abc24684b9085e0e541d280011da24852000c32105221de48d7845f105600041c68eb101b9007600e804c803f00540bc800b00c206a40d581af010600fc0bf401d802a05e40168009001a19040ac8ebd01b619241838150802b00740048015005a013200ac01d0012007c0bf803101b6002c0308015004627e4041802511a622f408e4015802a00e40664015803e05fc00580610f92007401880db092e0e5400a84290f4a43ec4a3894d117a22ec41e90ed076a1fac041829929ea48fa00fc01d0012019400a801f08b213cc277804d008203343d2805f219a392c1a080e5032a1efc031405f808203340058061002a007c22c804d1c7e020c00e800901b643ec4a390d305e6057a020c01f0073007407c401f803a002400a84290016018401184b9003e00b4026801b091a137c06d88d311aa434c43d905302b2057c0928e030105007e081801d8016018401c804d072a0074006805f01b6127c1098041003e1fb4035840701061354260835f058621bc9b7406b808e057c01c804d001a017c06d800121f6)))) (q (q (ReplayFast.packedGroup 6 0x182c0f380790c3a3f6c041808500a21d22042c7e92049020e7d480971f4901e604c8747000602ea03bd0a1214a01447da4035809600d40508571000601dc3f4901080ef012c01a80a10ae215ec8174053809600d403b8053138641da03bc077009600d41e98003202101de032804b006a0f4c2974073812a0022038c047043a2112037c5dd22bd00060578000801f003c000406b80de0002034c4170001013e027800080bf4e9c000405b8a92000202cc5b90001015e2b5800080ab3f0c0004053a45e0002025c6a5000101063418000807f1b0400040398d76000201bc6b9000100d6a0f8000805b40b403c902e804b02140449036803700048d5803503961a9435d80cf0036000c4e088c527ba5804022859f0cda015c06480248037033c8d580350d76072c107845508ae1d1c00d8a13006e08243529601005a19b44928056806f072c104820f08aa115c067801b142643ac87f89de806b46ac2ad81cb006a000c4e04035839645b43ea842308ae0c740e08209007e014c5098055105500ce7e5801a80634e34104402fa4120002015c8230001009e01080108047022477f4015813a3c0a009d05b127d00460318001280a2efc5ca8011169a004c005c0150016002200ac107000100465df8b95097a004400a948b004617a40138bb70d42037a013c6e30001008e5ca8bb1089a4d2200ac0010bae2efc06a8b39176e009c917804d01662ec2008cb95097a124c00480112b6a02fc469401180220022009c0010d0a1bbc226800900020054026813116721a0491f86a709c6400c46988d516ba22f443d90d713ce27fc4fa956b1c0e02e40b28bb10f361d6c01590d914c64d3c5c391dd082e501c25c87c90025005698c8001222a110c3d28b3909c6433446a8b5d21ae00dc45a8b871762527432d808f082d00362c685f8801700e41be802f0082031c609837d005e01041b4800b001a369c343805b09620052006c00b06fa1dd46d3400b801a002a00ac06b10150036a6080150021002e1be802306fa01040058015043200c401c80c7001a2e3c606868106b21b4405b400d802a0044020803905961aa40058369001a00d401981d727b900ce08980ec801b0104018837d0eca0032018c03906fa369c02080c705960df400580150432044c2588359002200342338451009a021c0b4817a805f0104025800a801b00e40638c1280170034058800a80230df45ca400b806200e400884d50596002c08983692b16028ca5f8fcf065e531c09e840923720c6422d925721050046005811300624b4c98c80ab0016118c01780111f1900c6005802f08c6029a008c00b005e118c01980828017044c00a800b021a00c40058015001a044c1b4803909aa0b2c00891d500b202b470f83bd00f6277202cc015022602d2018c0010ba60032005c001001a174c018805906d200e4020800b0596017a02cc077014a0004006805900e2174c01840598002003402c801100ee0104052800100d20054089836905fe01cc26a827c80ef029400a811300ee02d68fa8010814b000400685d3002a00440068113016a02948fa8a79011502d601c804105960da40618030814b005408980a5015a0042052c1770211020ea8380830b8a03140184083824e00bc77d4033823e029401985c501050296008811f1eda00340498015022647d2041c3692a7500ce1978f6c801b00040528083001a118c01980a7a026049c77d4033801a118c3a380410d0a02940418369006616742c880a91cc64b7c30b89b8814b0034017408382260034052407f86fa31e2018c36920d9002e00580410072003494e8369059613548b0958b13b9004600a8001001601a4006836906fa00e40208d9318f2359417988870062304c0088da680630b2caa0877525e9004686b887b008200e400083690d02127c4ff816522a202d4829804d25ea1d6c3fc400d8062003400880150226438c8db4031802254a4006c083002a00040058069002201fc006803100720da417e87430e5202f40908017011a3d7a018c113018201fc01891d5083a00e402082cb016a0da405380cb002e17b42f58ef11e6a06949b38b5481973ca40908f60814f01f404ec0971df900c60188ee9012e3bb2041c0150016004403f83690226438c02080c1014e027203fc07f06d200e42cd831880ff0da49bc8c110b364bd4020400d81960044006808300fe046c0664083810600344d980a8819b01fc04681211e75020e065800b06d200e48e8804080ff033408b8eeb01063ba2006c0cb0022000400580410d060da449e87ff137201fc3528a070a1200349b386170b1e0c6401c40cb80021a0c1b48011127a005408980cb00f614ec89f86a522f9033677180831dc9032e00a811321c6019e3a3802c8023044c033801523ea01ec00880c98b3a010e3a380a88023019c00a8113008647d403d87470021010e021953680cf000400580690226019c708836900820b2c061c4d52b15019e033800b002a03061be8d9301d231e205eceff01063bf2055c37d0829019e773812700ce005c046807d1f223e5492f8f9680cf1674018c01700fa1d1c7c9400b80ce00041b4923506d200049dd80010de200c400183690002131c41490e90f7e002c00a811306d23c144df8121215247d47a94031800600c41b48001098e20a48748113015602f43df8f05137e) (q (ReplayFast.packedGroup 4 0xbcc00440358c260022019c03d063d00c60748008804b002461b802517d5005603391910029007e01e801e8033434c4698887075e006402640038006083a012c49300b9008e01d8672801b008c0c8804b0061000e04d80030a5200d48974003805a00f40318025006e00e4021808b0e8e01b430680a9009e000c2c68673001a0572012c06b0e8e0092016c047007d009689780248047012c03785250061000e001820a801f008c0c9800e804700b401e80230086023c3b5402383260824016874700921494020802f006e008c018c03300c1008e9c680178046005a016c7470326010402f802d000600c48208089206900fe01d803e805b01240c9802c8093064c037915f0cce00f40478048801f02c4007404981160fac0024009807a0022016c03d04220124a934025804a00b2028c04b0c424b6c311404f811239aa00bcf03011a40ba00ac01500fa005c812402380fa008a022c04b0082027a021c0350a52012c0238057008617744e3802900660152021c747008600d429480a88087000c0248cad00ca24da019c04b105a1864038401f803e00ca01ac043006a013a021c05300ea024c021403580a6000c0f3803501320114105807900a23ed47d98fdb012e3eda028c60b143a1ce403b861d00a21f7c8514079800600d4022820b00a6) (ReplayFast.packedGroup 3 0x13a003c00100a600c4351801b1aca00dc445883f008e02446cd85dd001a0144014852900f617042c38e230045001600a8001004200440318c1300962f7c01f90d311a6240c02684a9003e27a402d859f000e0094002401f802a00040318c1300962f7c01f90d311a6240c02684a90d4610dc38c8049186e01645f54017803e004200ac01f004d000604d802d0e8e011c0178021011e024401d803d002a005c2ce858d1b8e000401980351be100f60218ba3007a0112029c03d00e5002603f8008809f00f4034404b81020022024c3d5001101063898008807f380c004403b807a1daa01cc03d0115001601e8004806f))) (q (ReplayFast.packedGroup 2 0xb40158001000e00fc86988d3000a240c0268491097a13841b480310d46004c21492630082012c44390d7000600344fa80190a9e339a006ccf31a4a0a546bf4003800e0044058800d000a000401886a3002610a400181a9007e434c469849124c6006c0218d7f0d020682003c09b0022018c003800d811e) (q (ReplayFast.packedGroup 1 0x9cb23808f00710006000806318f2008400b800117a6026c0318001003a326c002804d00064452002c001004e003c08840038002002c00440018042) (ReplayFast.packedGroup 0 0x100c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36875 : (runProg 6 (evenMask 217) (s36875,get4 s36875 0) p36875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h56 h60 h64 h80 h84 h102 h103 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s36875 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3199,(R (R Z7426 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z594,(R Z4390 u103 103),Z594,Z594⟩,⟨Z1389,Z5132,Z1389,Z1389⟩,⟨(R Z2184 u108 108),Z6006,(R Z2184 u108 108),(R Z2184 u108 108)⟩⟩,⟨⟨(R u65 Z130 65),Z3456,Z7567,(R u65 Z130 65)⟩,⟨Z962,(R (R Z4679 u56 56) u120 120),Z962,Z962⟩,⟨(R u93 Z1491 93),Z5275,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2339 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z334,Z3690,Z334,Z334⟩,⟨Z1131,Z4857,Z1131,Z1131⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5532,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z489,Z4075,Z489,Z489⟩,⟨Z1230,Z4995,Z1230,Z1230⟩,⟨(R Z1868 u108 108),(R Z5709 u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2828 127),Z7086,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 (R Z3263 u125 125) 127),(R (R Z7444 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z692 u16 16),(R (R Z4454 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1409,(R Z5166 u103 103),Z1409,Z1409⟩,⟨(R Z2237 u108 108),(R (R Z6109 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R Z190 u84 84),Z3512,Z7688,(R Z190 u84 84)⟩,⟨(R u20 Z997 20),Z4740,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u93 Z1527 93),Z5421,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),Z6418,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z365,Z3765,Z365,Z365⟩,⟨Z1148,Z4896,Z1148,Z1148⟩,⟨Z1753,(R (R Z5577 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u49 Z2589 49),(R Z6828 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z508,Z4124,Z508,Z508⟩,⟨(R u93 Z1293 93),Z5019,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u102 Z1965 102),Z5741,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u60 Z2957 60),(R (R Z7190 u16 16) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3337,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨Z767,(R (R Z4538 u56 56) u120 120),Z767,Z767⟩,⟨Z1425,Z5215,Z1425,Z1425⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6190,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩⟩,⟨⟨Z275,Z3575,Z275,Z275⟩,⟨(R u20 Z1015 20),Z4777,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u29 Z1565 29),Z5449,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6494,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z395,Z3861,Z395,Z395⟩,⟨Z1177,Z4924,Z1177,Z1177⟩,⟨(R Z1817 u103 103),Z5611,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6906,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z543,Z4194,Z543,Z543⟩,⟨Z1341,Z5058,Z1341,Z1341⟩,⟨Z1999,(R (R Z5784 u56 56) u120 120),Z1999,Z1999⟩,⟨(R Z2996 u124 124),(R (R Z7295 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3394,(R Z7500 u64 64),(R u1 Z92 1)⟩,⟨(R u20 Z894 20),(R Z4628 u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5243 u56 56) u120 120),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2314 109),(R (R Z6303 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z294,Z3632,Z294,Z294⟩,⟨Z1102,Z4824,Z1102,Z1102⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5486 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4023,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1197,Z4967,Z1197,Z1197⟩,⟨(R u44 Z1835 44),Z5656,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2757 u38 38) u56 56),Z6995,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z562,(R (R Z4240 u56 56) u120 120),Z562,Z562⟩,⟨Z1358,Z5100,Z1358,Z1358⟩,⟨(R u109 Z2116 109),Z5855,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 (R u44 Z3062 44) 60),(R (R Z7406 u16 16) u80 80),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3208 u125 125),(R (R Z7431 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R (R Z613 u80 80) u108 108),Z4404,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1393,Z5138,Z1393,Z1393⟩,⟨(R Z2188 u108 108),(R Z6026 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩⟩,⟨⟨Z159,Z3463,Z7582,Z159⟩,⟨(R Z983 u84 84),(R (R Z4693 u56 56) u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5288 u56 56) u103 103) u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2359 109),Z6358,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z348 u103 103),Z3729,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1135,(R (R Z4864 u56 56) u120 120),Z1135,Z1135⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5547 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z496,Z4094,Z496,Z496⟩,⟨(R (R Z1249 u84 84) u120 120),Z5000,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z5713 u56 56) u120 120),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u49 Z2902 49),Z7104,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3306,(R (R Z7451 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z714,Z4476,Z714,Z714⟩,⟨Z1413,Z5173,Z1413,Z1413⟩,⟨Z2241,Z6118,Z2241,Z2241⟩⟩,⟨⟨Z194,Z3531,(R Z7732 u64 64),Z194⟩,⟨(R u20 Z1001 20),Z4745,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u93 Z1531 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),Z6442,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z374 u16 16),Z3810,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1155,Z4907,Z1155,Z1155⟩,⟨Z1765,Z5588,Z1765,Z1765⟩,⟨(R u113 Z2604 113),Z6842,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z512,Z4142,Z512,Z512⟩,⟨Z1310,(R (R (R Z5032 u56 56) u103 103) u120 120),Z1310,Z1310⟩,⟨(R u102 Z1969 102),(R Z5761 u103 103),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u60 Z2962 60),(R (R Z7196 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3352,(R (R Z7484 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z773 u80 80),Z4548,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u60 Z1429 60),Z5223,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 (R u44 Z2262 44) 60),(R (R Z6235 u16 16) u80 80),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩⟩,⟨⟨(R u102 Z282 102),Z3593,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u29 Z1051 29),Z4800,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u93 Z1582 93),Z5457,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),Z6518,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z402,Z3874,Z402,Z402⟩,⟨Z1181,Z4931,Z1181,Z1181⟩,⟨Z1822,(R Z5626 u103 103),Z1822,Z1822⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z6934 u16 16) u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z547,Z4206,Z547,Z547⟩,⟨Z1345,Z5063,Z1345,Z1345⟩,⟨Z2037,(R Z5821 u103 103),Z2037,Z2037⟩,⟨(R u60 Z3009 60),Z7307,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3417,Z7509,(R u1 Z102 1)⟩,⟨Z928,(R (R (R Z4636 u56 56) u103 103) u120 120),Z928,Z928⟩,⟨(R u29 Z1469 29),Z5251,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),(R (R Z6311 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z309,Z3639,Z309,Z309⟩,⟨Z1111,Z4831,Z1111,Z1111⟩,⟨Z1639,Z5492,Z1639,Z1639⟩,⟨(R u113 Z2517 113),Z6738,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z471,(R (R Z4034 u56 56) u120 120),Z471,Z471⟩,⟨Z1201,Z4973,Z1201,Z1201⟩,⟨Z1845,(R Z5680 u103 103),Z1845,Z1845⟩,⟨(R u102 Z2768 102),(R (R Z7069 u16 16) u80 80),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z567,Z4322,Z567,Z567⟩,⟨Z1365,Z5110,Z1365,Z1365⟩,⟨Z2136,Z5954,Z2136,Z2136⟩,⟨(R u60 (R u44 Z3072 44) 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3244 127),(R (R Z7435 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R (R Z617 u80 80) u108 108),Z4414,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1400,Z5143,Z1400,Z1400⟩,⟨(R u44 Z2199 44),Z6050,(R u44 Z2199 44),(R u44 Z2199 44)⟩⟩,⟨⟨Z174,Z3489,Z7630,Z174⟩,⟨Z988,(R (R Z4714 u56 56) u120 120),Z988,Z988⟩,⟨(R u29 Z1503 29),Z5296,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6382,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3741,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1140,(R Z4878 u103 103),Z1140,Z1140⟩,⟨(R Z1733 u38 38),(R Z5561 u103 103),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2557 113),Z6800,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z500,Z4100,Z500,Z500⟩,⟨(R (R Z1253 u84 84) u120 120),Z5006,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u102 Z1954 102),(R Z5727 u103 103),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2928 113),Z7129,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3319,(R (R Z7457 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z721 u80 80),(R (R Z4498 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u60 Z1417 60),(R (R Z5179 u56 56) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6138,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3540,(R Z7775 u64 64),(R u65 Z227 65)⟩,⟨(R u20 Z1005 20),Z4761,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u93 Z1535 93),Z5436,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2435,Z6451,Z2435,Z2435⟩⟩,⟨⟨(R Z379 u16 16),Z3820,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1166,(R Z4913 u103 103),Z1166,Z1166⟩,⟨Z1789,Z5596,Z1789,Z1789⟩,⟨(R u113 Z2614 113),Z6857,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z531,Z4162,Z531,Z531⟩,⟨Z1327,(R (R Z5038 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u102 Z1973 102),Z5768,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2982,(R Z7237 u64 64),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3373,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4568,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z5231 u56 56) u120 120),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2299 45),Z6254,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u102 Z286 102),Z3613,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u93 Z1082 93),Z4808,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5467,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2505 49),Z6570,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z406,Z3878,Z406,Z406⟩,⟨Z1186,Z4954,Z1186,Z1186⟩,⟨(R u44 Z1826 44),(R (R Z5634 u56 56) u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2713 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z554,Z4227,Z554,Z554⟩,⟨Z1349,Z5068,Z1349,Z1349⟩,⟨(R Z2055 u56 56),(R Z5830 u103 103),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u127 Z3042 127),(R Z7342 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3430,Z7522,(R u65 Z116 65)⟩,⟨(R Z933 u84 84),(R (R Z4657 u56 56) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1477 29),Z5258,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z320,Z3645,Z320,Z320⟩,⟨Z1118,Z4838,Z1118,Z1118⟩,⟨Z1647,Z5501,Z1647,Z1647⟩,⟨Z2522,Z6758,Z2522,Z2522⟩⟩,⟨⟨Z477,Z4042,Z477,Z477⟩,⟨(R u20 Z1206 20),Z4979,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1851,(R Z5685 u103 103),Z1851,Z1851⟩,⟨Z2778,(R (R Z7073 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R u44 Z574 44),Z4342,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1374,(R Z5119 u103 103),Z1374,Z1374⟩,⟨Z2156,(R (R Z5970 u16 16) u80 80),Z2156,Z2156⟩,⟨Z3158,(R (R Z7415 u16 16) u80 80),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R Z3258 u125 125) 127),(R (R Z7440 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4432,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1404,Z5152,Z1404,Z1404⟩,⟨Z2231,Z6078,Z2231,Z2231⟩⟩,⟨⟨Z182,Z3500,Z7661,Z182⟩,⟨(R u20 Z993 20),Z4734,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u29 Z1507 29),Z5305,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),Z6402,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z357,Z3761,Z357,Z357⟩,⟨Z1144,(R (R Z4885 u56 56) u120 120),Z1144,Z1144⟩,⟨(R Z1737 u38 38),Z5567,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2578 49),Z6812,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z504,Z4114,Z504,Z504⟩,⟨(R u93 Z1281 93),(R Z5013 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u102 Z1961 102),Z5733,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2942 u125 125),Z7147,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3327,(R (R Z7466 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z746 u16 16),Z4515,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u20 Z1421 20),Z5208,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u44 Z2253 44),(R (R Z6174 u16 16) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩⟩,⟨⟨Z247,Z3564,Z247,Z247⟩,⟨(R u20 Z1009 20),Z4772,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u29 Z1554 29),Z5441,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2469,Z6470,Z2469,Z2469⟩⟩,⟨⟨Z386,Z3833,Z386,Z386⟩,⟨Z1171,(R (R Z4917 u56 56) u120 120),Z1171,Z1171⟩,⟨(R Z1812 u103 103),Z5603,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2628,(R (R Z6886 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z537,(R (R Z4175 u56 56) u120 120),Z537,Z537⟩,⟨Z1333,Z5045,Z1333,Z1333⟩,⟨Z1983,Z5774,Z1983,Z1983⟩,⟨Z2992,Z7245,Z2992,Z2992⟩⟩⟩,⟨⟨⟨Z88,Z3384,Z7492,Z88⟩,⟨(R u113 (R u65 Z872 65) 113),Z4582,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1451,(R Z5239 u103 103),Z1451,Z1451⟩,⟨(R u45 Z2305 45),Z6282,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z290,Z3617,Z290,Z290⟩,⟨Z1096,Z4816,Z1096,Z1096⟩,⟨Z1606,(R Z5481 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z6614,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3996,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1192,Z4959,Z1192,Z1192⟩,⟨Z1830,Z5645,Z1830,Z1830⟩,⟨(R Z2731 u125 125),Z6957,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z558,Z4234,Z558,Z558⟩,⟨Z1354,(R Z5094 u103 103),Z1354,Z1354⟩,⟨Z2074,(R (R Z5843 u56 56) u120 120),Z2074,Z2074⟩,⟨(R Z3049 u124 124),(R (R Z7401 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3451,Z7553,(R u65 Z126 65)⟩,⟨(R u20 Z945 20),Z4666,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R u93 Z1486 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),(R (R Z6337 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z328,Z3684,Z328,Z328⟩,⟨Z1124,Z4849,Z1124,Z1124⟩,⟨(R Z1656 u80 80),(R Z5524 u103 103),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2528 49),(R (R Z6781 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z483,Z4055,Z483,Z483⟩,⟨(R u20 Z1213 20),(R (R Z4987 u56 56) u120 120),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1860,(R (R Z5694 u56 56) u120 120),Z1860,Z1860⟩,⟨Z2787,(R (R Z7079 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4354 u56 56) u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1383,(R (R Z5123 u56 56) u120 120),Z1383,Z1383⟩,⟨Z2180,Z5986,Z2180,Z2180⟩,⟨Z3183,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3183,Z3183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3205 u125 125),(R (R Z7428 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z599,(R Z4392 u103 103),Z599,Z599⟩,⟨Z1390,Z5133,Z1390,Z1390⟩,⟨(R Z2185 u108 108),Z6014,(R Z2185 u108 108),(R Z2185 u108 108)⟩⟩,⟨⟨Z139,Z3458,Z7572,Z139⟩,⟨Z979,(R (R Z4680 u56 56) u120 120),Z979,Z979⟩,⟨(R u93 Z1493 93),(R Z5285 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z340,Z3691,Z340,Z340⟩,⟨Z1132,(R Z4860 u103 103),Z1132,Z1132⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5534 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z491,Z4079,Z491,Z491⟩,⟨Z1235,Z4996,Z1235,Z1235⟩,⟨(R Z1869 u108 108),Z5710,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u127 Z2831 127),Z7091,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3293 127),(R (R Z7445 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z694 u16 16),(R (R Z4455 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1410,(R Z5167 u103 103),Z1410,Z1410⟩,⟨(R Z2238 u108 108),(R (R Z6110 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R Z191 u84 84),Z3527,Z7695,(R Z191 u84 84)⟩,⟨(R u20 Z998 20),Z4741,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u93 Z1528 93),(R Z5423 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2397 45),Z6426,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z366,Z3767,Z366,Z366⟩,⟨Z1149,(R (R Z4899 u56 56) u120 120),Z1149,Z1149⟩,⟨(R u102 Z1755 102),Z5579,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2591 49),Z6833,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z509,Z4134,Z509,Z509⟩,⟨Z1304,(R Z5029 u103 103),Z1304,Z1304⟩,⟨(R u102 Z1966 102),(R (R Z5743 u56 56) u120 120),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u60 Z2958 60),(R (R Z7191 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,(R (R Z7480 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z768,(R (R Z4539 u56 56) u120 120),Z768,Z768⟩,⟨(R u60 Z1426 60),Z5217,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6198,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩⟩,⟨⟨Z276,Z3577,Z276,Z276⟩,⟨Z1042,(R (R Z4780 u56 56) u120 120),Z1042,Z1042⟩,⟨(R u29 Z1567 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2485 u80 80),Z6498,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z398,Z3866,Z398,Z398⟩,⟨Z1178,Z4927,Z1178,Z1178⟩,⟨Z1818,Z5612,Z1818,Z1818⟩,⟨(R (R Z2677 u84 84) u120 120),Z6911,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z544,Z4198,Z544,Z544⟩,⟨Z1342,Z5060,Z1342,Z1342⟩,⟨Z2002,(R Z5817 u103 103),Z2002,Z2002⟩,⟨(R Z2998 u124 124),(R (R Z7298 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3395,Z7501,(R u1 Z99 1)⟩,⟨Z908,(R Z4632 u103 103),Z908,Z908⟩,⟨(R (R Z1464 u84 84) u124 124),Z5245,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2315 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z300,Z3633,Z300,Z300⟩,⟨Z1105,Z4826,Z1105,Z1105⟩,⟨(R (R Z1631 u16 16) u64 64),Z5488,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),Z6721,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z455,Z4027,Z455,Z455⟩,⟨Z1198,Z4968,Z1198,Z1198⟩,⟨(R u44 Z1836 44),Z5658,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2758 u38 38) u56 56),Z7012,(R (R Z2758 u38 38) u56 56),(R (R Z2758 u38 38) u56 56)⟩⟩,⟨⟨Z563,Z4246,Z563,Z563⟩,⟨Z1359,(R Z5107 u103 103),Z1359,Z1359⟩,⟨(R u109 Z2121 109),(R (R Z5858 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R (R Z7407 u16 16) u80 80),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3209 u125 125),(R (R Z7432 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R (R Z614 u80 80) u108 108),(R (R Z4405 u56 56) u120 120),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1394,(R Z5140 u103 103),Z1394,Z1394⟩,⟨Z2189,Z6030,Z2189,Z2189⟩⟩,⟨⟨(R u20 Z160 20),Z3464,Z7607,(R u20 Z160 20)⟩,⟨(R Z984 u84 84),(R (R Z4694 u56 56) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1500,(R Z5290 u103 103),Z1500,Z1500⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6362,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨(R Z349 u103 103),Z3733,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1136,Z4866,Z1136,Z1136⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5549,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),Z6793,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z497,Z4095,Z497,Z497⟩,⟨(R (R Z1250 u84 84) u120 120),Z5002,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5715,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2916,(R Z7117 u64 64),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3316 u120 120) u124 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨(R Z718 u80 80),(R Z4482 u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1414,(R (R Z5174 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u44 Z2243 44),Z6122,(R u44 Z2243 44),(R u44 Z2243 44)⟩⟩,⟨⟨(R u1 Z195 1),Z3533,Z7735,(R u1 Z195 1)⟩,⟨(R u20 Z1002 20),(R (R Z4747 u56 56) u120 120),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u93 Z1532 93),Z5429,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6446 u64 64),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R Z375 u16 16),Z3813,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1158,Z4908,Z1158,Z1158⟩,⟨Z1770,Z5591,Z1770,Z1770⟩,⟨(R u113 Z2605 113),Z6848,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z518,Z4144,Z518,Z518⟩,⟨Z1316,(R Z5034 u103 103),Z1316,Z1316⟩,⟨(R u102 Z1970 102),(R Z5762 u103 103),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2965,(R (R Z7199 u16 16) u80 80),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3355,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z66 65)⟩,⟨(R Z774 u80 80),Z4563,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u20 Z1430 20),Z5224,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u44 Z2264 44),Z6238,(R u44 Z2264 44),(R u44 Z2264 44)⟩⟩,⟨⟨(R u102 Z283 102),Z3594,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u93 Z1070 93),Z4802,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5459,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2491 49),Z6522,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3875,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1182,Z4932,Z1182,Z1182⟩,⟨(R u44 Z1823 44),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2682 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z548,Z4208,Z548,Z548⟩,⟨Z1346,(R Z5065 u103 103),Z1346,Z1346⟩,⟨Z2039,(R Z5823 u103 103),Z2039,Z2039⟩,⟨(R Z3025 u63 63),Z7310,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3422,(R Z7511 u64 64),(R u1 Z103 1)⟩,⟨(R Z930 u84 84),(R Z4642 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1470 29),Z5252,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z310,Z3641,Z310,Z310⟩,⟨Z1114,Z4833,Z1114,Z1114⟩,⟨Z1641,(R (R Z5495 u56 56) u120 120),Z1641,Z1641⟩,⟨(R u113 Z2518 113),Z6739,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z472,(R (R Z4035 u56 56) u120 120),Z472,Z472⟩,⟨(R u20 Z1202 20),Z4974,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1847,(R Z5681 u103 103),Z1847,Z1847⟩,⟨Z2769,(R (R Z7070 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z568,Z4326,Z568,Z568⟩,⟨Z1368,(R (R Z5111 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u44 Z2150 44),Z5958,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7411 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3245 127),(R (R Z7436 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4422,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1401,(R (R Z5144 u56 56) u120 120),Z1401,Z1401⟩,⟨Z2209,Z6054,Z2209,Z2209⟩⟩,⟨⟨Z176,Z3491,Z7637,Z176⟩,⟨(R u20 Z990 20),(R (R Z4715 u56 56) u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u29 Z1504 29),Z5298,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6386,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨Z353,Z3756,Z353,Z353⟩,⟨Z1141,(R (R (R Z4879 u56 56) u103 103) u120 120),Z1141,Z1141⟩,⟨(R Z1734 u38 38),(R (R (R Z5562 u56 56) u103 103) u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2558 113),(R Z6805 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z501,(R (R Z4106 u56 56) u120 120),Z501,Z501⟩,⟨Z1254,Z5007,Z1254,Z1254⟩,⟨(R u102 Z1956 102),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2933 113),Z7131,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3320,(R (R Z7459 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z722,Z4506,Z722,Z722⟩,⟨(R u20 Z1418 20),(R (R Z5183 u56 56) u120 120),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u44 Z2249 44),Z6146,(R u44 Z2249 44),(R u44 Z2249 44)⟩⟩,⟨⟨(R u65 Z232 65),Z3542,Z7808,(R u65 Z232 65)⟩,⟨(R u20 Z1006 20),(R (R Z4764 u56 56) u120 120),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u93 Z1536 93),Z5437,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u44 Z2440 44),Z6454,(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨Z380,Z3821,Z380,Z380⟩,⟨Z1167,Z4914,Z1167,Z1167⟩,⟨Z1791,Z5598,Z1791,Z1791⟩,⟨(R u113 Z2615 113),(R Z6862 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z533,Z4164,Z533,Z533⟩,⟨Z1328,Z5040,Z1328,Z1328⟩,⟨(R u102 Z1974 102),Z5769,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2989,Z7238,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3375,Z7489,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4574 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1440,Z5233,Z1440,Z1440⟩,⟨(R u45 Z2300 45),Z6258,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z287,Z3614,Z287,Z287⟩,⟨(R u93 Z1083 93),(R (R Z4809 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u93 Z1593 93),Z5468,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6578,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3879,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1187,Z4955,Z1187,Z1187⟩,⟨(R u44 Z1827 44),Z5638,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2714 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z555,Z4228,Z555,Z555⟩,⟨Z1351,(R (R Z5069 u56 56) u120 120),Z1351,Z1351⟩,⟨(R u102 Z2067 102),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u127 Z3043 127),(R (R Z7398 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3432,Z7525,(R u65 Z117 65)⟩,⟨Z934,(R (R Z4658 u56 56) u120 120),Z934,Z934⟩,⟨(R u29 Z1483 29),(R Z5260 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6327 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z322,Z3647,Z322,Z322⟩,⟨Z1119,Z4842,Z1119,Z1119⟩,⟨Z1650,(R (R Z5504 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u49 Z2525 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z478,Z4050,Z478,Z478⟩,⟨(R u20 Z1207 20),Z4980,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1854,Z5688,Z1854,Z1854⟩,⟨(R u102 Z2779 102),(R (R Z7074 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u44 Z575 44),Z4343,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1380,Z5120,Z1380,Z1380⟩,⟨Z2170,Z5974,Z2170,Z2170⟩,⟨(R Z3180 u64 64),(R (R Z7417 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R Z3259 u125 125) 127),(R (R Z7441 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4442,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1406,(R (R Z5153 u56 56) u120 120),Z1406,Z1406⟩,⟨Z2232,Z6082,Z2232,Z2232⟩⟩,⟨⟨Z185,Z3501,(R Z7666 u64 64),Z185⟩,⟨(R u20 Z994 20),Z4736,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u29 Z1508 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2384 45),Z6406,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z359,Z3762,Z359,Z359⟩,⟨Z1145,Z4887,Z1145,Z1145⟩,⟨(R u102 Z1749 102),(R (R Z5568 u56 56) u120 120),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2579 49),(R Z6817 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z505,Z4115,Z505,Z505⟩,⟨(R u93 Z1286 93),Z5015,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u102 Z1962 102),(R (R Z5734 u56 56) u120 120),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2946,(R Z7166 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3331,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨(R Z747 u16 16),(R Z4522 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5209,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6178,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩⟩,⟨⟨Z255,Z3566,Z255,Z255⟩,⟨(R u20 Z1010 20),Z4773,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u29 Z1555 29),Z5443,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2475,Z6478,Z2475,Z2475⟩⟩,⟨⟨Z389,Z3854,Z389,Z389⟩,⟨Z1172,Z4919,Z1172,Z1172⟩,⟨(R Z1813 u103 103),(R (R Z5604 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u60 (R u20 Z2637 20) 60),Z6892,(R u60 (R u20 Z2637 20) 60),(R u60 (R u20 Z2637 20) 60)⟩⟩,⟨⟨Z539,(R (R Z4176 u56 56) u120 120),Z539,Z539⟩,⟨Z1335,(R (R Z5047 u56 56) u120 120),Z1335,Z1335⟩,⟨Z1984,(R (R Z5775 u56 56) u120 120),Z1984,Z1984⟩,⟨(R Z2993 u124 124),(R Z7291 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3385,Z7495,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4583,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1460 u84 84),Z5240,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2306 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u102 Z291 102),Z3618,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1098,(R Z4818 u103 103),Z1098,Z1098⟩,⟨(R Z1627 u16 16),(R Z5482 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2510 113),Z6658,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4005,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1193,Z4961,Z1193,Z1193⟩,⟨Z1831,(R (R Z5648 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2734,Z6963,Z2734,Z2734⟩⟩,⟨⟨Z559,Z4236,Z559,Z559⟩,⟨Z1355,Z5096,Z1355,Z1355⟩,⟨(R (R Z2081 u103 103) u120 120),Z5845,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u60 Z3054 60),(R (R Z7402 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3452,(R Z7556 u64 64),(R u65 Z127 65)⟩,⟨Z953,Z4668,Z953,Z953⟩,⟨(R u93 Z1487 93),(R Z5269 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z329,Z3686,Z329,Z329⟩,⟨Z1125,Z4852,Z1125,Z1125⟩,⟨(R Z1657 u80 80),Z5526,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2529 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z485,Z4062,Z485,Z485⟩,⟨Z1215,Z4989,Z1215,Z1215⟩,⟨Z1863,(R (R Z5698 u56 56) u120 120),Z1863,Z1863⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R Z7080 u16 16) u80 80),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4356 u56 56) u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1384,Z5125,Z1384,Z1384⟩,⟨Z2181,Z5990,Z2181,Z2181⟩,⟨Z3195,(R (R Z7423 u16 16) u80 80),Z3195,Z3195⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3206 u125 125),(R (R Z7429 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z605,Z4401,Z605,Z605⟩,⟨Z1391,(R (R Z5134 u56 56) u120 120),Z1391,Z1391⟩,⟨(R Z2186 u108 108),Z6018,(R Z2186 u108 108),(R Z2186 u108 108)⟩⟩,⟨⟨Z141,Z3460,Z7575,Z141⟩,⟨Z980,Z4687,Z980,Z980⟩,⟨(R u93 Z1494 93),(R Z5286 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6350,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨Z343,Z3719,Z343,Z343⟩,⟨Z1133,Z4861,Z1133,Z1133⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5537,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z492,Z4083,Z492,Z492⟩,⟨Z1241,Z4997,Z1241,Z1241⟩,⟨(R Z1870 u108 108),Z5711,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7092,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3294 127),(R (R Z7447 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z695 u16 16),Z4462,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1411,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1411,Z1411⟩,⟨(R Z2239 u108 108),(R (R Z6111 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R Z192 u84 84),Z3528,Z7699,(R Z192 u84 84)⟩,⟨(R u20 Z999 20),(R Z4743 u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u93 Z1529 93),Z5424,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),Z6430,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z369,Z3769,Z369,Z369⟩,⟨Z1151,Z4904,Z1151,Z1151⟩,⟨(R u102 Z1756 102),(R (R Z5582 u56 56) u120 120),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2602 113),Z6839,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z510,Z4138,Z510,Z510⟩,⟨Z1307,(R Z5030 u103 103),Z1307,Z1307⟩,⟨(R u102 Z1967 102),Z5745,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u60 Z2959 60),(R (R Z7192 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3341,(R (R Z7481 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z771 u80 80),(R (R Z4540 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u20 Z1427 20),(R (R Z5218 u56 56) u120 120),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u44 Z2260 44),Z6210,(R u44 Z2260 44),(R u44 Z2260 44)⟩⟩,⟨⟨(R u102 Z277 102),Z3589,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u29 Z1044 29),Z4782,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u93 Z1580 93),Z5452,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6502,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R Z400 u80 80),Z3868,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1179,(R Z4929 u103 103),Z1179,Z1179⟩,⟨Z1819,(R (R Z5613 u56 56) u120 120),Z1819,Z1819⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z6932 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z545,Z4200,Z545,Z545⟩,⟨Z1343,Z5061,Z1343,Z1343⟩,⟨Z2030,(R Z5818 u103 103),Z2030,Z2030⟩,⟨Z2999,(R (R Z7301 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3412,Z7502,(R u1 Z100 1)⟩,⟨Z926,(R (R (R Z4634 u56 56) u103 103) u120 120),Z926,Z926⟩,⟨(R (R Z1465 u84 84) u124 124),Z5247,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2317 109),(R (R Z6307 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z302,Z3635,Z302,Z302⟩,⟨Z1107,Z4828,Z1107,Z1107⟩,⟨(R (R Z1632 u16 16) u64 64),Z5489,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z6722,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z459,Z4030,Z459,Z459⟩,⟨Z1199,(R Z4971 u103 103),Z1199,Z1199⟩,⟨Z1837,(R (R Z5659 u56 56) u120 120),Z1837,Z1837⟩,⟨(R Z2759 u38 38),(R Z7033 u64 64),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z564,Z4248,Z564,Z564⟩,⟨Z1360,Z5108,Z1360,Z1360⟩,⟨(R u109 Z2122 109),(R (R Z5864 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3067 60),(R (R Z7408 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3242 127),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨(R Z615 u108 108),(R (R Z4406 u56 56) u120 120),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1395,Z5141,Z1395,Z1395⟩,⟨(R u44 Z2197 44),(R (R Z6042 u16 16) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩⟩,⟨⟨Z163,Z3465,Z7620,Z163⟩,⟨(R Z985 u84 84),(R (R Z4695 u56 56) u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1501 29),Z5293,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),Z6366,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z350 u103 103),Z3735,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1137,(R Z4876 u103 103),Z1137,Z1137⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5559 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),Z6794,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z498,Z4096,Z498,Z498⟩,⟨(R Z1251 u120 120),(R Z5004 u103 103),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u102 Z1951 102),(R Z5725 u103 103),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2921 113),Z7120,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z35,Z3317,(R (R Z7453 u16 16) u80 80),Z35⟩,⟨(R Z719 u80 80),Z4494,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u20 Z1415 20),Z5176,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6126,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3536,Z7742,(R u65 Z221 65)⟩,⟨(R u20 Z1003 20),Z4749,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u93 Z1533 93),Z5433,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),Z6449,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z377 u16 16),Z3816,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1160,Z4909,Z1160,Z1160⟩,⟨Z1787,Z5593,Z1787,Z1787⟩,⟨(R u113 Z2612 113),Z6850,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z519,Z4146,Z519,Z519⟩,⟨Z1321,Z5036,Z1321,Z1321⟩,⟨(R u102 Z1971 102),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2978,(R (R Z7200 u16 16) u80 80),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3359,(R (R Z7486 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z776,Z4564,Z776,Z776⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5228,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2297 45),Z6242,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z284,Z3595,Z284,Z284⟩,⟨(R u93 Z1076 93),Z4803,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u93 Z1590 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2497 49),Z6534,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3876,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1183,(R (R Z4933 u56 56) u120 120),Z1183,Z1183⟩,⟨Z1824,(R Z5630 u103 103),Z1824,Z1824⟩,⟨(R u49 Z2688 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z550,(R Z4224 u103 103),Z550,Z550⟩,⟨Z1347,Z5066,Z1347,Z1347⟩,⟨Z2048,(R (R (R Z5824 u56 56) u103 103) u120 120),Z2048,Z2048⟩,⟨(R u127 Z3037 127),Z7317,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3424,Z7516,(R u1 Z104 1)⟩,⟨(R Z931 u84 84),Z4651,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1473 29),Z5253,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),(R (R Z6315 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z314,Z3642,Z314,Z314⟩,⟨Z1116,(R (R Z4834 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1643,Z5497,Z1643,Z1643⟩,⟨(R u113 Z2519 113),Z6742,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z475,(R (R Z4036 u56 56) u120 120),Z475,Z475⟩,⟨Z1203,(R (R Z4975 u56 56) u120 120),Z1203,Z1203⟩,⟨Z1848,(R Z5682 u103 103),Z1848,Z1848⟩,⟨(R u102 Z2770 102),(R (R Z7071 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u44 Z569 44),Z4331,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1369,Z5113,Z1369,Z1369⟩,⟨(R u44 Z2151 44),Z5962,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7412 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3246 127),(R (R Z7438 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4423,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1402,Z5146,Z1402,Z1402⟩,⟨Z2215,Z6058,Z2215,Z2215⟩⟩,⟨⟨Z178,Z3493,(R Z7642 u64 64),Z178⟩,⟨(R u20 Z991 20),(R (R Z4716 u56 56) u120 120),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u29 Z1505 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2365 109),Z6390,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z354,Z3758,Z354,Z354⟩,⟨Z1142,(R Z4881 u103 103),Z1142,Z1142⟩,⟨(R Z1735 u38 38),(R Z5564 u103 103),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2574,Z6806,Z2574,Z2574⟩⟩,⟨⟨Z502,(R (R Z4107 u56 56) u120 120),Z502,Z502⟩,⟨(R u29 Z1255 29),(R (R Z5008 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u102 Z1957 102),(R Z5730 u103 103),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2934 113),Z7137,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3323,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z39 1)⟩,⟨Z724,Z4507,Z724,Z724⟩,⟨Z1419,Z5185,Z1419,Z1419⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6154,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3555,(R Z7839 u64 64),(R u65 Z233 65)⟩,⟨(R u20 Z1007 20),Z4766,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1552,Z5438,Z1552,Z1552⟩,⟨(R u44 Z2446 44),Z6458,(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨Z382,Z3823,Z382,Z382⟩,⟨Z1169,Z4915,Z1169,Z1169⟩,⟨Z1799,(R Z5600 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2616 113),Z6871,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z534,Z4168,Z534,Z534⟩,⟨Z1329,Z5042,Z1329,Z1329⟩,⟨(R u102 Z1975 102),(R (R Z5770 u56 56) u120 120),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2990,Z7239,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3378,Z7490,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4575 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1442,Z5235,Z1442,Z1442⟩,⟨(R u45 Z2301 45),Z6270,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u102 Z288 102),Z3615,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1091,Z4811,Z1091,Z1091⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5469 u56 56) u120 120),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2507 113),Z6586,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3881,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1190,Z4956,Z1190,Z1190⟩,⟨Z1828,(R (R Z5639 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2719 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z556,Z4231,Z556,Z556⟩,⟨Z1352,Z5071,Z1352,Z1352⟩,⟨(R u102 Z2069 102),Z5838,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u127 Z3044 127),(R (R Z7399 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3433,Z7529,(R u65 Z118 65)⟩,⟨Z936,(R (R Z4659 u56 56) u120 120),Z936,Z936⟩,⟨(R u93 Z1484 93),Z5261,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,(R (R Z6330 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z323,Z3651,Z323,Z323⟩,⟨Z1121,(R (R Z4845 u56 56) u120 120),Z1121,Z1121⟩,⟨(R Z1653 u80 80),Z5516,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2526 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z480,Z4052,Z480,Z480⟩,⟨Z1209,(R Z4983 u103 103),Z1209,Z1209⟩,⟨Z1856,(R (R Z5689 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u102 Z2780 102),(R (R Z7076 u16 16) u80 80),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z579,Z4348,Z579,Z579⟩,⟨Z1381,Z5121,Z1381,Z1381⟩,⟨Z2171,Z5978,Z2171,Z2171⟩,⟨(R Z3181 u64 64),(R (R Z7420 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 (R Z3260 u125 125) 127),(R (R Z7442 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4443,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1407,Z5155,Z1407,Z1407⟩,⟨Z2235,Z6086,Z2235,Z2235⟩⟩,⟨⟨(R Z188 u84 84),Z3506,(R Z7677 u64 64),(R Z188 u84 84)⟩,⟨(R u20 Z995 20),Z4737,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u29 Z1509 29),Z5418,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2386 45),Z6410,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z360,Z3763,Z360,Z360⟩,⟨Z1146,(R (R Z4890 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u102 Z1750 102),Z5572,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2587 49),Z6821,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z506,Z4116,Z506,Z506⟩,⟨(R u93 Z1287 93),Z5016,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u102 Z1963 102),Z5736,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u60 Z2947 60),Z7174,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3333,(R (R Z7476 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z748 u16 16),Z4527,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u60 Z1423 60),Z5211,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u44 Z2255 44),Z6182,(R u44 Z2255 44),(R u44 Z2255 44)⟩⟩,⟨⟨Z261,Z3572,Z261,Z261⟩,⟨(R u20 Z1011 20),Z4774,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u29 Z1556 29),Z5444,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2482 u108 108),Z6486,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z391,Z3857,Z391,Z391⟩,⟨Z1173,Z4922,Z1173,Z1173⟩,⟨(R Z1814 u103 103),Z5606,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6893,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z541,Z4182,Z541,Z541⟩,⟨Z1336,Z5049,Z1336,Z1336⟩,⟨Z1987,Z5777,Z1987,Z1987⟩,⟨(R Z2994 u124 124),(R (R Z7293 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3392,Z7498,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4584,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5241,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2312 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u102 Z292 102),Z3619,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1099,Z4819,Z1099,Z1099⟩,⟨(R Z1628 u64 64),(R Z5483 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2511 113),Z6666,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4020 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1195,(R (R Z4962 u56 56) u120 120),Z1195,Z1195⟩,⟨(R u44 Z1832 44),Z5653,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2743,Z6989,Z2743,Z2743⟩⟩,⟨⟨Z560,(R (R Z4238 u56 56) u120 120),Z560,Z560⟩,⟨Z1356,Z5097,Z1356,Z1356⟩,⟨(R u109 Z2110 109),(R (R Z5848 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R (R Z7403 u16 16) u80 80),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3454,Z7562,(R u65 Z128 65)⟩,⟨Z954,(R (R Z4677 u56 56) u120 120),Z954,Z954⟩,⟨(R u93 Z1489 93),Z5272,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),(R (R Z6339 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z331,Z3688,Z331,Z331⟩,⟨Z1127,Z4854,Z1127,Z1127⟩,⟨(R Z1658 u80 80),Z5527,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2530 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z486,Z4070,Z486,Z486⟩,⟨(R u20 Z1218 20),Z4991,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R Z1865 u108 108),Z5700,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2810 u56 56),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z586 u16 16),Z4362,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1385,Z5127,Z1385,Z1385⟩,⟨Z2182,Z5994,Z2182,Z2182⟩,⟨Z3196,(R (R Z7424 u16 16) u80 80),Z3196,Z3196⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3207 u125 125),(R (R Z7430 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z612 u80 80),Z4402,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1392,Z5136,Z1392,Z1392⟩,⟨Z2187,Z6022,Z2187,Z2187⟩⟩,⟨⟨(R u20 Z158 20),Z3462,(R Z7577 u64 64),(R u20 Z158 20)⟩,⟨Z981,Z4688,Z981,Z981⟩,⟨(R u93 Z1496 93),(R Z5287 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),Z6354,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z347,Z3726,Z347,Z347⟩,⟨Z1134,Z4863,Z1134,Z1134⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5538 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z495,(R Z4092 u103 103),Z495,Z495⟩,⟨(R Z1248 u84 84),(R (R Z4998 u56 56) u120 120),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1871,Z5712,Z1871,Z1871⟩,⟨Z2893,(R Z7094 u64 64),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3300 127),(R (R Z7450 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z696,Z4463,Z696,Z696⟩,⟨Z1412,(R Z5170 u103 103),Z1412,Z1412⟩,⟨(R Z2240 u108 108),Z6114,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R Z193 u84 84),Z3530,(R Z7731 u64 64),(R Z193 u84 84)⟩,⟨(R u20 Z1000 20),Z4744,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u93 Z1530 93),Z5426,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6434,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z372,Z3773,Z372,Z372⟩,⟨Z1154,Z4906,Z1154,Z1154⟩,⟨Z1762,Z5587,Z1762,Z1762⟩,⟨(R u113 Z2603 113),Z6840,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z511,Z4140,Z511,Z511⟩,⟨Z1309,(R Z5031 u103 103),Z1309,Z1309⟩,⟨(R u102 Z1968 102),(R (R Z5748 u56 56) u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u60 Z2961 60),(R (R Z7193 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3351,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨(R Z772 u80 80),Z4547,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5220,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u60 (R u44 Z2261 44) 60),(R (R Z6234 u16 16) u80 80),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩⟩,⟨⟨Z281,Z3591,Z281,Z281⟩,⟨(R u29 Z1050 29),Z4799,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u93 Z1581 93),(R Z5456 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6510,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z401 u80 80),Z3873,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1180,Z4930,Z1180,Z1180⟩,⟨(R u44 Z1820 44),(R Z5625 u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z6933 u16 16) u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z546,Z4202,Z546,Z546⟩,⟨Z1344,Z5062,Z1344,Z1344⟩,⟨Z2035,(R (R (R Z5819 u56 56) u103 103) u120 120),Z2035,Z2035⟩,⟨(R u60 Z3008 60),(R (R Z7305 u16 16) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3413,Z7506,(R u1 Z101 1)⟩,⟨Z927,(R (R (R Z4635 u56 56) u103 103) u120 120),Z927,Z927⟩,⟨(R u29 Z1468 29),(R Z5250 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z308,Z3637,Z308,Z308⟩,⟨Z1108,(R Z4830 u103 103),Z1108,Z1108⟩,⟨Z1637,(R (R Z5490 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u113 Z2516 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z465,(R (R Z4033 u56 56) u120 120),Z465,Z465⟩,⟨Z1200,Z4972,Z1200,Z1200⟩,⟨(R u44 Z1838 44),(R (R Z5668 u56 56) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2760 u38 38) u56 56),(R (R Z7068 u16 16) u80 80),(R (R Z2760 u38 38) u56 56),(R (R Z2760 u38 38) u56 56)⟩⟩,⟨⟨Z565,Z4314,Z565,Z565⟩,⟨Z1363,Z5109,Z1363,Z1363⟩,⟨Z2133,(R (R Z5895 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u60 (R u44 Z3068 44) 60),(R (R Z7409 u16 16) u80 80),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3243 127),(R (R Z7434 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R (R Z616 u80 80) u108 108),(R (R Z4408 u56 56) u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1396,Z5142,Z1396,Z1396⟩,⟨(R u44 Z2198 44),Z6046,(R u44 Z2198 44),(R u44 Z2198 44)⟩⟩,⟨⟨Z172,Z3467,(R Z7622 u64 64),Z172⟩,⟨(R Z986 u84 84),(R (R Z4696 u56 56) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1502 29),(R (R Z5294 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),Z6378,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z351 u103 103),Z3739,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1139,(R Z4877 u103 103),Z1139,Z1139⟩,⟨Z1712,(R Z5560 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2556 113),Z6795,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z499,Z4099,Z499,Z499⟩,⟨(R (R Z1252 u84 84) u120 120),Z5005,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u102 Z1953 102),(R Z5726 u103 103),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2927 113),Z7122,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3318,(R (R Z7455 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z720 u80 80),Z4496,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1416,Z5178,Z1416,Z1416⟩,⟨(R u44 Z2247 44),Z6130,(R u44 Z2247 44),(R u44 Z2247 44)⟩⟩,⟨⟨(R u65 Z226 65),Z3538,Z7770,(R u65 Z226 65)⟩,⟨(R u20 Z1004 20),Z4758,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u93 Z1534 93),(R Z5435 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6450,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R Z378 u16 16),Z3818,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1161,Z4910,Z1161,Z1161⟩,⟨Z1788,(R (R Z5594 u56 56) u120 120),Z1788,Z1788⟩,⟨(R u113 Z2613 113),(R Z6855 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z522,Z4152,Z522,Z522⟩,⟨Z1323,Z5037,Z1323,Z1323⟩,⟨(R u102 Z1972 102),(R Z5766 u103 103),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2979,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3372,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4567,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u60 Z1432 60),Z5230,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2298 45),Z6246,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z285,Z3596,Z285,Z285⟩,⟨(R u93 Z1077 93),Z4806,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u93 Z1591 93),(R Z5465 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2502 49),Z6546,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3877,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1184,Z4952,Z1184,Z1184⟩,⟨Z1825,Z5633,Z1825,Z1825⟩,⟨(R u113 Z2708 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z551,Z4226,Z551,Z551⟩,⟨Z1348,Z5067,Z1348,Z1348⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R (R Z5828 u56 56) u103 103) u120 120),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u127 Z3038 127),Z7318,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3427,Z7519,(R u65 Z115 65)⟩,⟨(R Z932 u84 84),Z4652,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1474 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z315,Z3644,Z315,Z315⟩,⟨Z1117,Z4836,Z1117,Z1117⟩,⟨Z1645,(R (R Z5499 u56 56) u120 120),Z1645,Z1645⟩,⟨(R u113 Z2521 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z476,Z4041,Z476,Z476⟩,⟨Z1204,Z4977,Z1204,Z1204⟩,⟨Z1850,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1850,Z1850⟩,⟨(R u102 Z2777 102),(R (R Z7072 u16 16) u80 80),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z573,(R Z4338 u103 103),Z573,Z573⟩,⟨Z1370,Z5117,Z1370,Z1370⟩,⟨(R u44 Z2152 44),Z5966,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7414 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3255 127),(R (R Z7439 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4427,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1403,(R Z5149 u103 103),Z1403,Z1403⟩,⟨Z2229,Z6070,Z2229,Z2229⟩⟩,⟨⟨Z180,Z3495,(R Z7651 u64 64),Z180⟩,⟨(R u20 Z992 20),Z4733,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u29 Z1506 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,Z6394,Z2382,Z2382⟩⟩,⟨⟨Z356,Z3759,Z356,Z356⟩,⟨Z1143,Z4884,Z1143,Z1143⟩,⟨Z1736,Z5566,Z1736,Z1736⟩,⟨Z2575,Z6807,Z2575,Z2575⟩⟩,⟨⟨Z503,(R (R Z4108 u56 56) u120 120),Z503,Z503⟩,⟨Z1278,Z5010,Z1278,Z1278⟩,⟨(R u102 Z1960 102),Z5732,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2939 113),Z7146,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3325,(R (R Z7462 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z745 u16 16),Z4508,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u60 Z1420 60),(R (R Z5188 u56 56) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6170,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩⟩,⟨⟨Z244,Z3563,(R Z7845 u64 64),Z244⟩,⟨(R u20 Z1008 20),Z4769,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1553,(R (R Z5439 u56 56) u120 120),Z1553,Z1553⟩,⟨(R (R Z2459 u16 16) u64 64),Z6462,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z385,Z3830,Z385,Z385⟩,⟨Z1170,Z4916,Z1170,Z1170⟩,⟨Z1800,Z5601,Z1800,Z1800⟩,⟨(R u113 Z2617 113),(R Z6873 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z536,(R (R Z4174 u56 56) u120 120),Z536,Z536⟩,⟨Z1330,(R (R Z5043 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u102 Z1976 102),Z5772,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2991,Z7242,Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z87,Z3382,Z7491,Z87⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4576 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1445,Z5236,Z1445,Z1445⟩,⟨(R u45 Z2304 45),Z6278,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u102 Z289 102),Z3616,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1095,Z4815,Z1095,Z1095⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5471,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2508 113),Z6606,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3984,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1191,(R Z4958 u103 103),Z1191,Z1191⟩,⟨(R u44 Z1829 44),(R (R Z5643 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2720 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z557,Z4232,Z557,Z557⟩,⟨Z1353,Z5090,Z1353,Z1353⟩,⟨(R u102 Z2071 102),(R (R Z5839 u56 56) u120 120),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3045,(R (R Z7400 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3434,Z7533,(R u65 Z125 65)⟩,⟨(R u20 Z941 20),(R (R Z4660 u56 56) u120 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1485 93),Z5263,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z325,Z3680,Z325,Z325⟩,⟨Z1122,Z4847,Z1122,Z1122⟩,⟨(R Z1655 u80 80),(R (R Z5517 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2527 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z482,Z4054,Z482,Z482⟩,⟨(R u20 Z1212 20),Z4986,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1857,Z5691,Z1857,Z1857⟩,⟨(R Z2782 u120 120),(R (R Z7078 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4353 u56 56) u120 120),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1382,Z5122,Z1382,Z1382⟩,⟨Z2179,Z5982,Z2179,Z2179⟩,⟨(R Z3182 u64 64),(R (R Z7421 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 (R Z3261 u125 125) 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨Z671,Z4450,Z671,Z671⟩,⟨Z1408,(R Z5165 u103 103),Z1408,Z1408⟩,⟨(R Z2236 u108 108),Z6106,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z189,Z3510,(R Z7687 u64 64),Z189⟩,⟨(R u20 Z996 20),Z4739,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u29 Z1510 29),Z5420,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2393 45),Z6414,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z363,Z3764,Z363,Z363⟩,⟨Z1147,(R (R Z4894 u56 56) u120 120),Z1147,Z1147⟩,⟨(R u102 Z1751 102),(R (R Z5573 u56 56) u120 120),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2588 49),Z6823,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z507,Z4122,Z507,Z507⟩,⟨(R u93 Z1292 93),(R (R Z5017 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u102 Z1964 102),(R (R Z5739 u56 56) u120 120),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u60 Z2950 60),(R (R Z7188 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3335,(R (R Z7477 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z750,Z4534,Z750,Z750⟩,⟨(R u20 Z1424 20),(R Z5214 u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6186,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩⟩,⟨⟨(R Z270 u38 38),Z3574,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u20 Z1014 20),(R Z4776 u103 103),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u29 Z1564 29),Z5447,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6490 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z392,Z3860,Z392,Z392⟩,⟨Z1175,Z4923,Z1175,Z1175⟩,⟨Z1815,(R Z5609 u103 103),Z1815,Z1815⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6900 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z542,Z4184,Z542,Z542⟩,⟨Z1337,(R (R Z5052 u56 56) u120 120),Z1337,Z1337⟩,⟨Z1996,(R (R Z5779 u56 56) u120 120),Z1996,Z1996⟩,⟨(R Z2995 u124 124),(R (R Z7294 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3393,Z7499,(R u1 Z91 1)⟩,⟨Z883,(R Z4627 u103 103),Z883,Z883⟩,⟨(R Z1462 u124 124),Z5242,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2313 109),(R (R Z6302 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u102 Z293 102),Z3620,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1101,(R (R Z4822 u56 56) u120 120),Z1101,Z1101⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5484 u56 56) u103 103) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z6714,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4022,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1196,Z4964,Z1196,Z1196⟩,⟨(R u44 Z1833 44),(R Z5655 u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2755 u38 38) u56 56),Z6992,(R (R Z2755 u38 38) u56 56),(R (R Z2755 u38 38) u56 56)⟩⟩,⟨⟨Z561,(R (R Z4239 u56 56) u120 120),Z561,Z561⟩,⟨Z1357,(R (R Z5098 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u109 Z2115 109),(R (R Z5853 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 (R u44 Z3060 44) 60),(R (R Z7405 u16 16) u80 80),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3455,(R Z7563 u64 64),(R u65 Z129 65)⟩,⟨Z956,(R (R Z4678 u56 56) u120 120),Z956,Z956⟩,⟨(R u93 Z1490 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z332,Z3689,Z332,Z332⟩,⟨Z1128,(R (R Z4855 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5528 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z488,Z4071,Z488,Z488⟩,⟨Z1229,(R Z4994 u103 103),Z1229,Z1229⟩,⟨(R Z1866 u108 108),(R (R Z5703 u56 56) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2812 u56 56) u63 63),Z7084,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨Z593,Z4382,Z593,Z593⟩,⟨Z1388,Z5131,Z1388,Z1388⟩,⟨(R Z2183 u108 108),Z5998,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3197,(R (R Z7425 u16 16) u80 80),Z3197,Z3197⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36875 ok36875)
