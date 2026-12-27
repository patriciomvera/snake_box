import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s32961 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 1143997876691763224) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172896167502018) (lf 7527172400960118521908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 127556100358206) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187370117) (lf 1144021517937393688) (lf 110511187370117) (lf 110511187370117)) (node (lf 1053944578863022218) (lf 756691601501437980) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306155323533) (lf 14966439950) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 7674728333653995716650) (lf 1957999) (lf 1957999))) (node (node (lf 7600770206283894702214) (lf 13423108168) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 401425) (lf 92369580261406) (lf 401425) (lf 401425)) (node (lf 1990867) (lf 96766418878476) (lf 1990867) (lf 1990867)) (lf 1040507)) (node (node (lf 1237015) (lf 7526983229984559317008) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957843482) (lf 7527109343968265453608) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 614427) (lf 12617678868) (lf 614427) (lf 614427)) (lf 3473695))) (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (node (lf 126455112851618) (lf 8264898033328603856920) (lf 126455112851618) (lf 126455112851618)) (node (lf 44535120437257) (lf 123157785346106) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 134156257230956) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 123158389325852) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577771) (lf 927833887449874460) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405666967695) (lf 116011094556710) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976881) (lf 8707800048277673082928) (lf 7449976881) (lf 7449976881))) (node (node (lf 10035389090457605734408) (lf 1008913531397734458) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1466419) (lf 9371720695450234617886) (lf 1466419) (lf 1466419)) (node (lf 729171) (lf 8707628891700623392780) (lf 729171) (lf 729171)) (lf 14093884496544902529118)) (node (node (lf 84122774184073) (lf 7600833256674315042832) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227823600260169882) (lf 9371900844932887904296) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321693) (lf 1098981673104474132) (lf 6510321693) (lf 6510321693)) (lf 3244351))) (node (node (node (lf 13221798021) (lf 9663963152) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 7822230218754297856024) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769540) (lf 139651667968076) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108474212521) (lf 846774597486788644) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 42334217805837) (lf 954870334661230632) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 918833285130780700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223439) (lf 846753704886501384) (lf 6510223439) (lf 6510223439)) (node (lf 16443662515) (lf 1062963873886077008) (lf 16443662515) (lf 16443662515))) (node (node (lf 936845489248239752) (lf 5829855753602429288464) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64324987412517) (lf 123155906297886) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728711) (lf 93468018163726) (lf 1728711) (lf 1728711)) (lf 1835200)) (node (node (lf 12550627467) (lf 116557896908816) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705567) (lf 123156845821996) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827023) (lf 104464745218086) (lf 1827023) (lf 1827023)) (lf 3391821))) (node (node (node (lf 13745036271623) (lf 10200834072) (lf 13745036271623) (lf 13745036271623)) (node (lf 128104984289445) (lf 8264979098121896673304) (lf 128104984289445) (lf 128104984289445)) (node (lf 1679437) (lf 8265096210403906191418) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 8707655927592038826022) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080514063) (lf 864790088797028387) (lf 2080514063) (lf 2080514063)) (node (lf 4228210703) (lf 1008908577555300380) (lf 4228210703) (lf 4228210703)) (node (lf 123709085573265) (lf 8560027915313891016712) (lf 123709085573265) (lf 123709085573265)) (node (lf 134706416484532) (lf 9003074071839315427408) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 46731190509573) (lf 810727101253779472) (lf 46731190509573) (lf 46731190509573)) (node (lf 846776247694688404) (lf 9371900839435329765406) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510288921) (lf 846770197963816974) (lf 6510288921) (lf 6510288921)) (lf 3391763)) (node (node (lf 999886538786652302) (lf 9371846788543219826704) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 614467) (lf 105565196386356) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 127555160834096) (lf 1876163) (lf 1876163)) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 86871619387416) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 7822338320538517733428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 114362363281476) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261177481) (lf 107214463729692) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926672416811) (lf 864777994168942620) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306960629901) (lf 14966620196) (lf 130306960629901) (lf 130306960629901)) (node (lf 1040495) (lf 9003083058147849257002) (lf 1040495) (lf 1040495))) (node (node (lf 927828394254614662) (lf 13825761358) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362477609) (lf 7527028273677414498334) (lf 4362477609) (lf 4362477609)) (node (lf 102762974726248130400632900) (lf 129751768203276) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114816755)) (node (node (lf 2080563207) (lf 92368640737296) (lf 2080563207) (lf 2080563207)) (node (lf 103916399583387) (lf 9371783751342576058408) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056413) (lf 6567779561946705330196) (lf 2056413) (lf 2056413)) (lf 3326245))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 7379472332187444281368) (lf 1384489) (lf 1384489)) (node (lf 99135754527523827993837576) (lf 113262583201856) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040911015) (lf 8560036937906308562980) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403045515) (lf 878300893987373086) (lf 10403045515) (lf 10403045515)) (node (lf 130304812884139) (lf 810742494416699420) (lf 130304812884139) (lf 130304812884139)) (node (lf 8191291231262545068174) (lf 1098994319367241776) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315726417) (lf 8781713125362212110384) (lf 7315726417) (lf 7315726417))) (node (node (lf 97316511015049) (lf 954870336271843392) (lf 97316511015049) (lf 97316511015049)) (node (lf 102816485367955) (lf 7379508364282998194206) (lf 102816485367955) (lf 102816485367955)) (node (lf 680007) (lf 9002803818478277361676) (lf 680007) (lf 680007)) (lf 17114816759)) (node (node (lf 118757524684948) (lf 6862999522521609830416) (lf 118757524684948) (lf 118757524684948)) (node (lf 106115557138605) (lf 7379508371979579588652) (lf 106115557138605) (lf 106115557138605)) (node (lf 761933) (lf 93469494558756) (lf 761933) (lf 761933)) (lf 3506497))) (node (node (node (lf 2617368583) (lf 878307490117713936) (lf 2617368583) (lf 2617368583)) (node (lf 57727112224777) (lf 105563317338136) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 123159530176596) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108541313192) (lf 936852087592583204) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 112711552835723) (lf 11543085091) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288686631) (lf 12482723868) (lf 3288686631) (lf 3288686631)) (node (lf 6510223437) (lf 93467615510536) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 1071984267280367720) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 83572547584016) (lf 10403094675) (lf 10403094675)) (node (lf 7852171285) (lf 7527109338470707314718) (lf 7852171285) (lf 7852171285)) (node (lf 1826967) (lf 114358739402766) (lf 1826967) (lf 1826967)) (lf 3260675)) (node (node (lf 1279072873654468628) (lf 7379535378184181071888) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 140200686117051) (lf 7600896322462261133356) (lf 140200686117051) (lf 140200686117051)) (node (lf 12986944728738600517712) (lf 130853024677926) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359055))) (node (node (node (lf 40134926016521) (lf 837759151089598488) (lf 40134926016521) (lf 40134926016521)) (node (lf 1044931881915957412) (lf 7600923333064909127704) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100344237589254090412032012) (lf 8265060189303468556360) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 893005) (lf 1098981674312433702) (lf 893005) (lf 893005))) (node (node (lf 43432789794827) (lf 927840490224205876) (lf 43432789794827) (lf 43432789794827)) (node (lf 7449600039) (lf 927847081589604380) (lf 7449600039) (lf 7449600039)) (node (lf 123709085524113) (lf 846770197561163784) (lf 123709085524113) (lf 123709085524113)) (lf 974963)) (node (node (lf 99516071190675) (lf 900799095143366672) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098981675319459988) (lf 7600869298665473605672) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101272277) (lf 8781442890692871716878) (lf 15101272277) (lf 15101272277)) (lf 3408153)) (node (node (lf 8191210140077751713934) (lf 9371873810140984098832) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 116560312827956) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 12617924658) (lf 1892547) (lf 1892547)) (lf 3375457)))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 7600770210677578252312) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503794375) (lf 8265096207105371308084) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 127557308317776) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454313395251101828) (lf 107214866432028) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941055082509) (lf 1008893184392282140) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 14966718512) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773452495) (lf 936852088397889584) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 44531361898509) (lf 14228676692) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318390276241) (lf 6641602572536254922782) (lf 97318390276241) (lf 97318390276241)) (node (lf 134704738771093) (lf 6493992581253686394892) (lf 134704738771093) (lf 134704738771093)) (lf 16846250171)) (node (node (lf 10671546515) (lf 7822176171160722800656) (lf 10671546515) (lf 10671546515)) (node (lf 138001528610987) (lf 7822320299542938452008) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056395) (lf 9002776801278559600660) (lf 2056395) (lf 2056395)) (lf 3457325))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 8264916047727113371672) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614601) (lf 112163608428616) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 8707628904894762926116) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 918841536971112478) (lf 13624500363) (lf 13624500363)) (node (lf 130304812916909) (lf 927836086473162780) (lf 130304812916909) (lf 130304812916909)) (node (lf 1712209) (lf 127557510332520) (lf 1712209) (lf 1712209)) (node (lf 1657385143260479568) (lf 9003074055346641010738) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 114908697043081) (lf 1144024269602144328) (lf 114908697043081) (lf 114908697043081)) (node (lf 1089970077883973778) (lf 8264952079822667284510) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 581655) (lf 936852085981970444) (lf 581655) (lf 581655)) (lf 17114783935)) (node (node (lf 1269787) (lf 7600869285471334072336) (lf 1269787) (lf 1269787)) (node (lf 105565801316524) (lf 8264952087519248678956) (lf 105565801316524) (lf 105565801316524)) (node (lf 15101305037) (lf 104464611000356) (lf 15101305037) (lf 15101305037)) (lf 3342661))) (node (node (node (lf 13355786375) (lf 1144021517400522768) (lf 13355786375) (lf 13355786375)) (node (lf 7046766601) (lf 116558433779736) (lf 7046766601) (lf 7046766601)) (node (lf 7181295691) (lf 7527136375461634375738) (lf 7181295691) (lf 7181295691)) (node (lf 16040960235) (lf 8707718976887310499876) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835717) (lf 837764093187670060) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288653839) (lf 13825064988) (lf 3288653839) (lf 3288653839)) (node (lf 53331750363153) (lf 114358336749576) (lf 53331750363153) (lf 53331750363153)) (node (lf 958549) (lf 1099009163579523182) (lf 958549) (lf 958549))) (node (node (lf 7748434236364146507923) (lf 7526956208386795044880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460787) (lf 7379562407478526738462) (lf 134702859460787) (lf 134702859460787)) (node (lf 9076798002143725928598) (lf 134149948997646) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3350935)) (node (node (lf 1302559) (lf 7379562399781945344016) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 8265042159511796252716) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 114360618450986) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3539279))) (node (node (node (lf 110510650499207) (lf 900809545872900120) (lf 110510650499207) (lf 110510650499207)) (node (lf 1400875) (lf 7822320290746845429784) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 8265069198701746569292) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 9002803834970951778346) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 87420906365067) (lf 954870335466537012) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362477613) (lf 954873077803057180) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322158224) (lf 1044938476770623496) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17114783975)) (node (node (lf 117108257235077) (lf 1143993478645252112) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362412057) (lf 105564391079976) (lf 4362412057) (lf 4362412057)) (node (lf 15101272217) (lf 1062952875682791438) (lf 15101272217) (lf 15101272217)) (lf 3391773)) (node (node (lf 417827) (lf 810731499300290584) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 7527109350565335220276) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 13154877508) (lf 1925283) (lf 1925283)) (lf 3490145)))) (node (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 8412526037914533249156) (lf 92369177608216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 109963645616186) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 129757942218856) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 113262784528412) (lf 1006739467) (lf 1006739467)) (node (lf 11068532859376786292748) (lf 837761893560287260) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100949364644900102929465414) (lf 13154017348) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139654017663182) (lf 1098981674983522352) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 44531361882121) (lf 17046986878) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318323159184) (lf 7527046288075924013086) (lf 97318323159184) (lf 97318323159184)) (node (lf 8117540287063797563540) (lf 9002749775282748817420) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 208915397509212)) (node (node (lf 1677910037) (lf 94567664025616) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 8265060171711282511912) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810525) (lf 846774596413046804) (lf 1810525) (lf 1810525)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 107212047613968) (lf 11074117765) (lf 11074117765)) (node (lf 2751782921) (lf 7084360455804573614104) (lf 2751782921) (lf 2751782921)) (node (lf 128106595131529) (lf 139651399532616) (lf 128106595131529) (lf 128106595131529)) (node (lf 860201) (lf 7010555471708161441828) (lf 860201) (lf 860201))) (node (node (lf 15944059559941) (lf 13087604776) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739076749) (lf 12080021532) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523155985) (lf 1062977069569114216) (lf 44535523155985) (lf 44535523155985)) (node (lf 1657384043480219696) (lf 936856487249707076) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 936828446616682632) (lf 1008919579315667022) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3557187621) (lf 109961766567966) (lf 3557187621) (lf 3557187621)) (node (lf 1827033) (lf 8707800028486463782924) (lf 1827033) (lf 1827033)) (lf 2080992)) (node (node (lf 10671579283) (lf 105562780467216) (lf 10671579283) (lf 10671579283)) (node (lf 4362592287) (lf 109962706092076) (lf 4362592287) (lf 4362592287)) (node (lf 778319) (lf 130852890460196) (lf 778319) (lf 778319)) (lf 3457353))) (node (node (node (lf 11208417415) (lf 774708756306296856) (lf 11208417415) (lf 11208417415)) (node (lf 97318121824393) (lf 7379535382582227583000) (lf 97318121824393) (lf 97318121824393)) (node (lf 13758980235) (lf 9371846811632964010042) (lf 13758980235) (lf 13758980235)) (node (lf 16846282987) (lf 9003074047650059616292) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891648401546) (lf 1008913530458210348) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449485327) (lf 900822184887795740) (lf 7449485327) (lf 7449485327)) (node (lf 123709085573325) (lf 134149546344456) (lf 123709085573325) (lf 123709085573325)) (node (lf 134706483601589) (lf 8707800059272789360708) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 15944596496389) (lf 9371630615761105649680) (lf 15944596496389) (lf 15944596496389)) (node (lf 103915996881045) (lf 7600959365160463040542) (lf 103915996881045) (lf 103915996881045)) (node (lf 729173) (lf 6494001589552452780046) (lf 729173) (lf 729173)) (lf 3244301)) (node (node (lf 10551960982613777367054) (lf 7527172381168909221904) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575601) (lf 8265069181109560524844) (lf 12953575601) (lf 12953575601)) (node (lf 106994141370981130044981282) (lf 12617908272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490133))) (node (node (node (lf 84122371432581) (lf 927831143637172248) (lf 84122371432581) (lf 84122371432581)) (node (lf 837764100167843978) (lf 7822347312344609701912) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323589) (lf 116011094310920) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 1071960076816597034) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 113810124972175) (lf 13087752250) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288670225) (lf 954876376337989660) (lf 3288670225) (lf 3288670225)) (node (lf 942163) (lf 6493920523659648335884) (lf 942163) (lf 942163)) (lf 958569)) (node (node (lf 954846693886673028) (lf 86871082516496) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1405158271601672216) (lf 116559507521576) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 761883) (lf 9003056021156922195982) (lf 761883) (lf 761883)) (lf 3522845)) (node (node (lf 1466531) (lf 918817891967795224) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 7527136372163099492404) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 15973449838) (lf 1876069) (lf 1876069)) (lf 3309923))))) (node (node (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 6198817661073102192664) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 7822320306140008218676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 129755123646526) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261111941) (lf 107212987154460) (lf 110512261111941) (lf 110512261111941)) (node (lf 1417261) (lf 774706000279355420) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 116011094360078) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960527) (lf 8560172049193664806954) (lf 7449960527) (lf 7449960527))) (node (node (lf 927820697673220230) (lf 13422362691) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288703017) (lf 6862945487022662680606) (lf 3288703017) (lf 3288703017)) (node (lf 1728659) (lf 12617613324) (lf 1728659) (lf 1728659)) (lf 1007723)) (node (node (lf 2080579607) (lf 7600770206279531741200) (lf 2080579607) (lf 2080579607)) (node (lf 11585104749883086422042) (lf 7600896320263237877800) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1007643) (lf 104463537258516) (lf 1007643) (lf 1007643)) (lf 3490079))) (node (node (node (lf 1409392645) (lf 3473789) (lf 1409392645) (lf 1409392645)) (node (lf 1035920284480454790) (lf 6641602569237720039448) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259970569) (lf 139650460008506) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 134156391448686) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403029131) (lf 139648916504604) (lf 10403029131) (lf 10403029131)) (node (lf 95119232770189) (lf 954855485616750620) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532717199) (lf 792726998475997226) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449944145) (lf 9002947953457562779696) (lf 7449944145) (lf 7449944145))) (node (node (lf 79724190736521) (lf 900825489529700416) (lf 79724190736521) (lf 79724190736521)) (node (lf 11289668610479358230546) (lf 98966650126366) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 729159) (lf 6567833600744187363340) (lf 729159) (lf 729159)) (lf 14093884496544902398014)) (node (node (lf 119307280490633) (lf 8264916043329066860560) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115557187765) (lf 9371954888128416448552) (lf 106115557187765) (lf 106115557187765)) (node (lf 6241820749) (lf 8707800032884510294036) (lf 6241820749) (lf 6241820749)) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 10939924496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128485) (lf 8264952076524132401176) (lf 57727649128485) (lf 57727649128485)) (node (lf 7969930299079227113608) (lf 116562057658446) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108541542600) (lf 8707664933691781955620) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81000834017446539126980612) (lf 1008898686447255592) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 927840484519739420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412305) (lf 78074452492296) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846348531) (lf 1071971073140834384) (lf 16846348531) (lf 16846348531))) (node (node (lf 3422724115) (lf 6198790635077291409424) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412501) (lf 139648580960286) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023635) (lf 96766553096206) (lf 2023635) (lf 2023635)) (lf 3162371)) (node (node (lf 837756402512576650) (lf 123154966773776) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8523341855) (lf 139649520484396) (lf 8523341855) (lf 8523341855)) (node (lf 2089183) (lf 114360350015526) (lf 2089183) (lf 2089183)) (lf 3440973))) (node (node (node (lf 13745036271621) (lf 10939990040) (lf 13745036271621) (lf 13745036271621)) (node (lf 128104447385737) (lf 9371783742546483036184) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 7600959383852160712768) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 882808892198256678) (lf 1941613) (lf 1941613))) (node (node (lf 43432789811215) (lf 864790095440904244) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449600043) (lf 1144016568389681180) (lf 7449600043) (lf 7449600043)) (node (lf 123709085556937) (lf 6494001586253917896712) (lf 123709085556937) (lf 123709085556937)) (node (lf 1103514964915290292) (lf 8781713156148537688168) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46732801187861) (lf 9663905808) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098981675319574692) (lf 94569274638376) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 729161) (lf 8781415869095107444750) (lf 729161) (lf 729161)) (lf 3178773)) (node (node (lf 999903581552459926) (lf 7600977371862391160848) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1614019) (lf 109963242962996) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 129754184122416) (lf 1876131) (lf 1876131)) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 1597573) (lf 1597573)) (node (lf 99517145063557) (lf 6862900447727854010392) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302198343) (lf 9371864822732938641460) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 129755526299716) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261243017) (lf 1335324) (lf 110512261243017) (lf 110512261243017)) (node (lf 24741897609229) (lf 900806791724777500) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 14161330214) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909391) (lf 8707664940288851722288) (lf 909391) (lf 909391))) (node (node (lf 1187857) (lf 13826023502) (lf 1187857) (lf 1187857)) (node (lf 3288670225) (lf 7600815249972386922526) (lf 3288670225) (lf 3288670225)) (node (lf 102762089264516544363790356) (lf 130851279847436) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114816747)) (node (node (lf 10268893331) (lf 6862945479326081286160) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393259) (lf 7379562412976084877352) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810587) (lf 846766899831537684) (lf 1810587) (lf 1810587)) (lf 3227943))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 7527046284777389129752) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877768) (lf 116561118134336) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 6494019616045590200356) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 10940039198) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 11543085084) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297806) (lf 116011631607876) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315726385) (lf 9003074054247129382960) (lf 7315726385) (lf 7315726385))) (node (node (lf 114908697059465) (lf 918844288233209928) (lf 114908697059465) (lf 114908697059465)) (node (lf 133603213615283) (lf 7527082316872943042590) (lf 133603213615283) (lf 133603213615283)) (node (lf 974931) (lf 8707664920497642422284) (lf 974931) (lf 974931)) (lf 17114816751)) (node (node (lf 972861642219094152) (lf 7084360451406527102992) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105565801365684) (lf 7527082324569524437036) (lf 105565801365684) (lf 105565801365684)) (node (lf 6241755165) (lf 96768029491236) (lf 6241755165) (lf 6241755165)) (lf 3522881))) (node (node (node (lf 9597689991) (lf 900827137522073616) (lf 9597689991) (lf 9597689991)) (node (lf 3288670217) (lf 109961363914776) (lf 3288670217) (lf 3288670217)) (node (lf 8560262142083443753096) (lf 139652204838996) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108407095464) (lf 1044938478649671716) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 95117487743109) (lf 11544059948) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228259883) (lf 12885426204) (lf 4228259883) (lf 4228259883)) (node (lf 53331750395921) (lf 96766150443016) (lf 53331750395921) (lf 53331750395921)) (node (lf 958579) (lf 1099005865044639848) (lf 958579) (lf 958579))) (node (node (lf 12013707411) (lf 6862873421732043227152) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 7822257243650597011486) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023623) (lf 127552879132686) (lf 2023623) (lf 2023623)) (lf 3293443)) (node (node (lf 1279072873654468620) (lf 7527109330774125920272) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 140200686117023) (lf 7822257251347178405932) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 96768432144426) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440975))) (node (node (node (lf 40134926082057) (lf 878304192119652376) (lf 40134926082057) (lf 40134926082057)) (node (lf 1044928033423917192) (lf 7822284261949826400280) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947084) (lf 9371864833728054919240) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 892973) (lf 846773498377797674) (lf 892973) (lf 892973))) (node (node (lf 2080497671) (lf 954862082686615587) (lf 2080497671) (lf 2080497671)) (node (lf 7449403407) (lf 954868679756480540) (lf 7449403407) (lf 7449403407)) (node (lf 1008921229322191048) (lf 8560081958509419560968) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1040503)) (node (node (lf 117108257235091) (lf 918813493921284112) (lf 117108257235091) (lf 117108257235091)) (node (lf 532533) (lf 8264952085320225423400) (lf 532533) (lf 532533)) (node (lf 14564368585) (lf 882808890587643918) (lf 14564368585) (lf 14564368585)) (lf 3424537)) (node (node (lf 303139) (lf 711652306021744664) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 123157382692916) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 104465550524466) (lf 1892515) (lf 1892515)) (lf 3408225)))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 7822131139562495524888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512007) (lf 9371900851529957670964) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 129756331606096) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454317793297612932) (lf 107215269134364) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926672416805) (lf 1144001175226662940) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854107422429315212) (lf 1540179) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144045712696983758) (lf 1044938479454978096) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 26939175854089) (lf 15033720928) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751766673) (lf 94568603549726) (lf 106114751766673) (lf 106114751766673)) (node (lf 134705007206549) (lf 6567779557548658819084) (lf 134705007206549) (lf 134705007206549)) (lf 1144052310303654074)) (node (node (lf 10671546503) (lf 8264898028930557345808) (lf 10671546503) (lf 10671546503)) (node (lf 102816351084699) (lf 8265042157312772997160) (lf 102816351084699) (lf 102816351084699)) (node (lf 1663131) (lf 6567833605142233874452) (lf 1663131) (lf 1663131)) (lf 3162419))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 3288670247) (lf 9371720692151699734552) (lf 3288670247) (lf 3288670247)) (node (lf 128106595147913) (lf 113263120072776) (lf 128106595147913) (lf 128106595147913)) (node (lf 860263) (lf 9002776810074652622884) (lf 860263) (lf 860263))) (node (node (lf 7453250302387237781643) (lf 1008913529518686238) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 954857684640038940) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523156041) (lf 127558315638888) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657385143260479536) (lf 882809993186279486) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 114910844559501) (lf 954875284275494988) (lf 114910844559501) (lf 114910844559501)) (node (lf 8929061900174174208146) (lf 9371756724247253647390) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 974871) (lf 1044938477039058956) (lf 974871) (lf 974871)) (lf 17114718399)) (node (node (lf 2080612379) (lf 7822230214356251344912) (lf 2080612379) (lf 2080612379)) (node (lf 1564735) (lf 9371756731943835041836) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 114360215797796) (lf 14832804045) (lf 14832804045)) (lf 3375433))) (node (node (node (lf 10134610055) (lf 107212584484888) (lf 10134610055) (lf 10134610055)) (node (lf 97318121824421) (lf 123155503644696) (lf 97318121824421) (lf 97318121824421)) (node (lf 99740291179273090748661770) (lf 7600923351756606799930) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846266603) (lf 7674728330355460833316) (lf 16846266603) (lf 16846266603))) (node (node (lf 774698310208405636) (lf 878304193461829676) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449485351) (lf 14227767324) (lf 7449485351) (lf 7449485351)) (node (lf 5436416017) (lf 127552476479496) (lf 5436416017) (lf 5436416017)) (node (lf 958517) (lf 8707746012778725933118) (lf 958517) (lf 958517))) (node (node (lf 1220629) (lf 7600743184681767469072) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 7527136360068471586846) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 846766899428884494) (lf 1777753) (lf 1777753)) (lf 3514795)) (node (node (lf 10551960965571011592206) (lf 7527136352371890192400) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592305) (lf 8265060173910305767468) (lf 4362592305) (lf 4362592305)) (node (lf 15101305041) (lf 129753781469226) (lf 15101305041) (lf 15101305041)) (lf 3391829))) (node (node (node (lf 92919001325703) (lf 900803493190197272) (lf 92919001325703) (lf 92919001325703)) (node (lf 3959791659) (lf 9371846792941266337816) (lf 3959791659) (lf 3959791659)) (node (lf 130305886871749) (lf 9371900865823608832078) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 936852087995236394) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113809185431691) (lf 1008905283517022260) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288702993) (lf 1008916274136809500) (lf 3288702993) (lf 3288702993)) (node (lf 1008921229187940496) (lf 78074720927756) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 139654554599654)) (node (node (lf 117110136316053) (lf 6198817656675055681552) (lf 117110136316053) (lf 117110136316053)) (node (lf 532521) (lf 109962437656616) (lf 532521) (lf 532521)) (node (lf 14564270233) (lf 1071960074937548814) (lf 14564270233) (lf 14564270233)) (lf 3440925)) (node (node (lf 1351843) (lf 10200776728) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 7600896326860307644468) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 13960183888) (lf 1990851) (lf 1990851)) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 6862945483724127797272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 112162668904506) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 130857453863016) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 116559171977244) (lf 2885787659) (lf 2885787659)) (node (lf 11068532859376786243596) (lf 864783491727163420) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100948774286038799349235726) (lf 15570108499) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139654017630414) (lf 8707718983484380266544) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 44533509398541) (lf 17046683715) (lf 44533509398541) (lf 44533509398541)) (node (lf 105564995944592) (lf 7600833264370896437278) (lf 105564995944592) (lf 105564995944592)) (node (lf 9003002018649834406036) (lf 846767998806310924) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 208915397443676)) (node (node (lf 1677910025) (lf 6862963493724590800912) (lf 1677910025) (lf 1677910025)) (node (lf 9224227824150620029082) (lf 9371864816135868874792) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321749) (lf 8707664924895688933396) (lf 6510321749) (lf 6510321749)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 878294295977984016) (lf 13221601413) (lf 13221601413)) (node (lf 7046766631) (lf 7379508360984463310872) (lf 7046766631) (lf 7046766631)) (node (lf 128107668971721) (lf 113263388508236) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047028777) (lf 8560081973902582349860) (lf 7047028777) (lf 7047028777))) (node (node (lf 24740957921293) (lf 900827139132686376) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304812884109) (lf 837768490630152220) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750412361) (lf 1071984262045827155) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679219) (lf 1044942878306795588) (lf 7852679219) (lf 7852679219))) (node (node (lf 7674638247921714299016) (lf 1008922877850550356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3557187605) (lf 112160789856286) (lf 3557187605) (lf 3557187605)) (node (lf 1777863) (lf 9003074034455920082956) (lf 1777863) (lf 1777863)) (lf 2080960)) (node (node (lf 10671579275) (lf 109960827043856) (lf 10671579275) (lf 10671579275)) (node (lf 8523358271) (lf 112161729380396) (lf 8523358271) (lf 8523358271)) (node (lf 1040479) (lf 93469628776486) (lf 1040479) (lf 1040479)) (lf 3490121))) (node (node (node (lf 13356032135) (lf 878296495538143256) (lf 13356032135) (lf 13356032135)) (node (lf 128104984289447) (lf 7527109335172172431384) (lf 128104984289447) (lf 128104984289447)) (node (lf 15772278987) (lf 8265060181606887161914) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 846770199574429734) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891447050372) (lf 12080930868) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228210727) (lf 918836583665713180) (lf 4228210727) (lf 4228210727)) (node (lf 114912858316945) (lf 6125057697579801018376) (lf 114912858316945) (lf 114912858316945)) (node (lf 134705544077493) (lf 8707908152260916215888) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 29139004497941) (lf 711647907975233552) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859460773) (lf 9371846796239801221150) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973385241) (lf 846767998940528654) (lf 5973385241) (lf 5973385241)) (lf 3375377)) (node (node (lf 86441664369572064459407374) (lf 7600959357463881646096) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559217) (lf 9371873825534146887724) (lf 12953559217) (lf 12953559217)) (node (lf 1892581) (lf 104465416306736) (lf 1892581) (lf 1892581)) (lf 3539285))) (node (node (node (lf 92918464454789) (lf 954870333587488792) (lf 92918464454789) (lf 92918464454789)) (node (lf 1053944578930204834) (lf 9371873814539030609944) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912724033677) (lf 122608164077576) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307833036972) (lf 1098981674580869162) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 113810124955787) (lf 12886237248) (lf 113810124955787) (lf 113810124955787)) (node (lf 401449) (lf 1008919572671741980) (lf 401449) (lf 401449)) (node (lf 679955) (lf 90169349013516) (lf 679955) (lf 679955)) (lf 958553)) (node (node (lf 954862087250813074) (lf 6862900443329807499280) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1531963) (lf 123156577386536) (lf 1531963) (lf 1531963)) (node (lf 680011) (lf 9003083042754686468110) (lf 680011) (lf 680011)) (lf 3359007)) (node (node (lf 1351717) (lf 927825091356753944) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 7600923348458071916596) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 16376103028) (lf 7047258149) (lf 7047258149)) (lf 3342691))))) (node (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 99517413531813) (lf 6346391613663047041048) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 9371846808334429126708) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 130854635290686) (lf 6778560549) (lf 6778560549))) (node (node (lf 92919001391241) (lf 92369915805724) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941055131685) (lf 810734797835190300) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 950356288330924052) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927759) (lf 9003056036550084984874) (lf 7449927759) (lf 7449927759))) (node (node (lf 927828394321764490) (lf 13423370312) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4362477613) (lf 7084306415907579953182) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 104463000387596) (lf 1744981) (lf 1744981)) (lf 1007675)) (node (node (lf 1677910023) (lf 9371657637358869921808) (lf 1677910023) (lf 1677910023)) (node (lf 103916399648939) (lf 7822257249148155150376) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608356753915930) (lf 129752305074196) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 1035920284480454790) (lf 94568200896536) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729796874249) (lf 109964048269376) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 6494001601647080685604) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 139651063988252) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125925) (lf 1008898681950502940) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532684431) (lf 950367285326413872) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449944113) (lf 8707908134668730171440) (lf 7449944113) (lf 7449944113))) (node (node (lf 97316511015053) (lf 900827140743299136) (lf 97316511015053) (lf 97316511015053)) (node (lf 11289920815357093109794) (lf 6862999530218191224862) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 974937) (lf 846773496364531724) (lf 974937) (lf 974937)) (lf 14093884496544365527102)) (node (node (lf 84122707067016) (lf 9371720687753653223440) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115557187757) (lf 98967589650476) (lf 106115557187757) (lf 106115557187757)) (node (lf 761941) (lf 9003074038853966594068) (lf 761941) (lf 761941)) (lf 3375425))) (node (node (node (lf 1006706695) (lf 9664225296) (lf 1006706695) (lf 1006706695)) (node (lf 2751766537) (lf 9371756720948718764056) (lf 2751766537) (lf 2751766537)) (node (lf 8560226109437932765320) (lf 123159127523406) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108541542568) (lf 9002812838871671652388) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 95117487743115) (lf 1008913530189774888) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 954862082686615580) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465169) (lf 90169080578056) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 1098992670905106512) (lf 16577880243) (lf 16577880243))) (node (node (lf 82814444134824463330082835) (lf 6346364587667236257808) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3557072917) (lf 7084387480700872769566) (lf 3557072917) (lf 3557072917)) (node (lf 1728663) (lf 12617629710) (lf 1728663) (lf 1728663)) (lf 3227907)) (node (node (lf 1279038238836817932) (lf 139647641436176) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732696719620923932702) (lf 7379535393577343860780) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1826975) (lf 127554489745446) (lf 1826975) (lf 1826975)) (lf 3457357))) (node (node (node (lf 22541666230281) (lf 10201096216) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104984289417) (lf 7379562404179991855128) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928551661581) (lf 8265069192104676802624) (lf 59928551661581) (lf 59928551661581)) (node (lf 893035) (lf 936852087726800934) (lf 893035) (lf 893035))) (node (node (lf 5301739535) (lf 918833290969448500) (lf 5301739535) (lf 5301739535)) (node (lf 7449436175) (lf 900825483422728220) (lf 7449436175) (lf 7449436175)) (node (lf 114912724066449) (lf 846767998537875464) (lf 114912724066449) (lf 114912724066449)) (node (lf 134705476960436) (lf 9003083094431732973676) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 83417800140907063963435012) (lf 837748699420655632) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098981675319574676) (lf 98967321215016) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 5973286937) (lf 846773496498749454) (lf 5973286937) (lf 5973286937)) (lf 3277077)) (node (node (lf 999903581552459918) (lf 8265060158517142978576) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630403) (lf 112162266251316) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 130853695766576) (lf 1925351) (lf 1925351)) (lf 3490139)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 99517413499013) (lf 7084261376612771282968) (lf 99517413499013) (lf 99517413499013)) (node (lf 6912811079) (lf 7822347327737772490804) (lf 6912811079) (lf 6912811079)) (node (lf 15638241445) (lf 130855037943876) (lf 15638241445) (lf 15638241445))) (node (node (lf 6198790635083801870468) (lf 1597468) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926403964965) (lf 918821190502694940) (lf 59926403964965) (lf 59926403964965)) (node (lf 8117504253868195217548) (lf 14966669354) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735119) (lf 855787295105073200) (lf 8523735119) (lf 8523735119))) (node (node (lf 9346855575561) (lf 14227767331) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477585) (lf 7822176178857304195102) (lf 4362477585) (lf 4362477585)) (node (lf 102762974726248130400632852) (lf 134149814779916) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114816699)) (node (node (lf 10671562903) (lf 7084306408210998558736) (lf 10671562903) (lf 10671562903)) (node (lf 105015911276715) (lf 7527172394363048755240) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056403) (lf 9002749779680795328532) (lf 2056403) (lf 2056403)) (lf 3260711))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 2751782949) (lf 7600833261072361553944) (lf 2751782949) (lf 2751782949)) (node (lf 99135754527527676485861384) (lf 123158187999296) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 846770199440212004) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 13087522846) (lf 13624270987) (lf 13624270987)) (node (lf 97318390243469) (lf 837764092583575580) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125265038) (lf 122608701374532) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315529777) (lf 9003083061446384140336) (lf 7315529777) (lf 7315529777))) (node (node (lf 114910844559503) (lf 954873085252239432) (lf 114910844559503) (lf 114910844559503)) (node (lf 837768498751226002) (lf 7600869293167915466782) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 679959) (lf 855787292689154060) (lf 679959) (lf 679959)) (lf 17114816703)) (node (node (lf 118757524684936) (lf 7379508356586416799760) (lf 118757524684936) (lf 118757524684936)) (node (lf 105565801365676) (lf 7600869300864496861228) (lf 105565801365676) (lf 105565801365676)) (node (lf 761885) (lf 97867541135396) (lf 761885) (lf 761885)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 918841536031588368) (lf 10134560903) (lf 10134560903)) (node (lf 7046832169) (lf 112160387203096) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 139653010145376) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 1062952877159186468) (lf 7315742795) (lf 7315742795))) (node (node (lf 112709673787525) (lf 837764092583575587) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288686607) (lf 13422362652) (lf 3288686607) (lf 3288686607)) (node (lf 5436448785) (lf 12617580552) (lf 5436448785) (lf 5436448785)) (node (lf 7852679253) (lf 1071986466303623276) (lf 7852679253) (lf 7852679253))) (node (node (lf 12013723795) (lf 7084234350616960499728) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995749) (lf 8264979101420431556638) (lf 103915996995749) (lf 103915996995749)) (node (lf 1630359) (lf 129751902421006) (lf 1630359) (lf 1630359)) (lf 3318163)) (node (node (lf 10478164980977407000588) (lf 8264979093723850162192) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200551866527) (lf 8264979109117012951084) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457348696) (lf 12617859114) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457359))) (node (node (node (lf 79791760605864921497911300) (lf 878307490654584856) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044931881915957384) (lf 8265006119719660945432) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100344827939107644646129676) (lf 8265069196502723313736) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315497005) (lf 7010555475006696325162) (lf 7315497005) (lf 7315497005))) (node (node (lf 43432789794823) (lf 954862087988478004) (lf 43432789794823) (lf 43432789794823)) (node (lf 7449600015) (lf 918844280247222300) (lf 7449600015) (lf 7449600015)) (node (lf 941365585509941392) (lf 882808890184990728) (lf 941365585509941392) (lf 941365585509941392)) (lf 974951)) (node (node (lf 117110136283283) (lf 927820693310242832) (lf 117110136283283) (lf 117110136283283)) (node (lf 434217) (lf 9371756729744811786280) (lf 434217) (lf 434217)) (node (lf 14564368537) (lf 936852086116188174) (lf 14564368537) (lf 14564368537)) (lf 3490073)) (node (node (lf 319523) (lf 756688302966538264) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 139650057355316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 129754318340146) (lf 1990891) (lf 1990891)) (lf 3440993)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 8412526040113757855906) (lf 9371657641756916432920) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503843527) (lf 9371954894725486215220) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 130855843250256) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454317793767399558) (lf 109964249595932) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59926672416781) (lf 810740295393411100) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898083468) (lf 1728700) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654017663206) (lf 1062952877964492848) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 44533509398543) (lf 15033983072) (lf 44533509398543) (lf 44533509398543)) (node (lf 106114751733905) (lf 6862963501421172195358) (lf 106114751733905) (lf 106114751733905)) (node (lf 134704470204565) (lf 846766899294666764) (lf 134704470204565) (lf 134704470204565)) (lf 1711434936395595868)) (node (node (lf 711652314142883974) (lf 9371702673355143708688) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 138001260109995) (lf 9371846801737359360040) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056347) (lf 846773496901402644) (lf 2056347) (lf 2056347)) (lf 3309875))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 98966247473176) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035269) (lf 116561655005256) (lf 128107132035269) (lf 128107132035269)) (node (lf 860261) (lf 6567833613938326896676) (lf 860261) (lf 860261))) (node (node (lf 1155085) (lf 810740302842593320) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 1008900880973791260) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412365) (lf 1044951125986181200) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657385143260282928) (lf 1044939579771912254) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 114910844559497) (lf 1008918479804039244) (lf 114910844559497) (lf 114910844559497)) (node (lf 1089973376418857106) (lf 102265185058846) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 103367511432038938879508502) (lf 1062952875548573708) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 9408965512754617893054)) (node (node (lf 3959660571) (lf 9371756716550672252944) (lf 3959660571) (lf 3959660571)) (node (lf 4362592315) (lf 102266124582956) (lf 4362592315) (lf 4362592315)) (node (lf 123160135106764) (lf 127554355527716) (lf 123160135106764) (lf 123160135106764)) (lf 3408201))) (node (node (node (lf 11208351879) (lf 878294296514854936) (lf 11208351879) (lf 11208351879)) (node (lf 92919941079177) (lf 139648178307096) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893214411) (lf 7600959380553625829434) (lf 13893214411) (lf 13893214411)) (node (lf 15906726091) (lf 8560172045895129923620) (lf 15906726091) (lf 15906726091))) (node (node (lf 918813498284261508) (lf 918841537910636588) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228259855) (lf 15033171996) (lf 4228259855) (lf 4228259855)) (node (lf 6510223377) (lf 129751499767816) (lf 6510223377) (lf 6510223377)) (node (lf 7852433461) (lf 8707908142365311565886) (lf 7852433461) (lf 7852433461))) (node (node (lf 15944596496403) (lf 7822104113566684741648) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702322573477) (lf 7600923336363444011038) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288981) (lf 7010501416418004992014) (lf 6510288981) (lf 6510288981)) (lf 3178761)) (node (node (lf 10551960982613777399830) (lf 7600923328666862616592) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028272) (lf 9371864818334892130348) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101272273) (lf 130853293113386) (lf 15101272273) (lf 15101272273)) (lf 3424597))) (node (node (node (lf 110511187370119) (lf 900827138058944536) (lf 110511187370119) (lf 110511187370119)) (node (lf 102815948431499) (lf 7600977376260437671960) (lf 102815948431499) (lf 102815948431499)) (node (lf 130305886871693) (lf 9371954912317672259668) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307833233612) (lf 1044938479052324906) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 87420906365063) (lf 1008913530995081268) (lf 87420906365063) (lf 87420906365063)) (node (lf 401453) (lf 1144024264971190300) (lf 401453) (lf 401453)) (node (lf 696403) (lf 846754804666581004) (lf 696403) (lf 696403)) (lf 974965)) (node (node (lf 117110136283269) (lf 6346391609265000529936) (lf 117110136283269) (lf 117110136283269)) (node (lf 532505) (lf 112161460944936) (lf 532505) (lf 532505)) (node (lf 761931) (lf 1098981672701820942) (lf 761931) (lf 761931)) (lf 3473693)) (node (node (lf 1368227) (lf 837753097467166744) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 7822257255745224917044) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 15570796648) (lf 1990819) (lf 1990819)) (lf 3539297)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 10847144904496058220550) (lf 7379454317788934766616) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 40136939708425) (lf 113262180548666) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 134155988795496) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033271307) (lf 116561319460892) (lf 5033271307) (lf 5033271307)) (node (lf 97318390292645) (lf 900812289282998300) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465358) (lf 15838576723) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976937) (lf 9002866888664269963312) (lf 7449976937) (lf 7449976937))) (node (node (lf 10035389090457605750796) (lf 17047249022) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105564995911824) (lf 7822194193255813709854) (lf 105564995911824) (lf 105564995911824)) (node (lf 9002984002601856041108) (lf 6494019602851450667020) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 208914994790492)) (node (node (lf 1677893641) (lf 7379472327789397770256) (lf 1677893641) (lf 1677893641)) (node (lf 9224227824150619963546) (lf 8265069178910537269288) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321741) (lf 9002812830075578630164) (lf 6510321741) (lf 6510321741)) (lf 3506491))) (node (node (node (lf 11074183301) (lf 810737552788455440) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 7527082313574408159256) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035209) (lf 116561923440716) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047028777) (lf 8707655926492527198244) (lf 7047028777) (lf 7047028777))) (node (node (lf 42333143965709) (lf 918841537642201128) (lf 42333143965709) (lf 42333143965709)) (node (lf 6936768500368374268044) (lf 864790088797028380) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465225) (lf 1071986467847127148) (lf 5436465225) (lf 5436465225)) (node (lf 16577896691) (lf 1071964476071067716) (lf 16577896691) (lf 16577896691))) (node (node (lf 936845489248256140) (lf 1144030866671910996) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 7852171315) (lf 113260301500446) (lf 7852171315) (lf 7852171315)) (node (lf 2023641) (lf 90169483231246) (lf 2023641) (lf 2023641)) (lf 17047486656)) (node (node (lf 12550660251) (lf 112159850332176) (lf 12550660251) (lf 12550660251)) (node (lf 4228341791) (lf 113261241024556) (lf 4228341791) (lf 4228341791)) (node (lf 778271) (lf 96768163708966) (lf 778271) (lf 778271)) (lf 3244363))) (node (node (node (lf 7305658333200028598407) (lf 810737553325326360) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 7600896311467144855576) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893197963) (lf 9371864826031473524794) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 846773498109362214) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891648401540) (lf 13087703092) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 2886000655) (lf 927843783054671900) (lf 2886000655) (lf 2886000655)) (node (lf 123709085573321) (lf 6493992579054663139336) (lf 123709085573321) (lf 123709085573321)) (node (lf 134706416615636) (lf 9003056057440805912656) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 46731190542357) (lf 756683904920027152) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859460757) (lf 9371864810638310735902) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288969) (lf 7010510423617259749390) (lf 6510288969) (lf 6510288969)) (lf 3490065)) (node (node (lf 87421577519247) (lf 7822320286348798918672) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115624304816) (lf 9371900847131911159852) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925349) (lf 107763951239216) (lf 1925349) (lf 1925349)) (lf 3359063))) (node (node (node (lf 110510650499205) (lf 1008913529116033048) (lf 110510650499205) (lf 110510650499205)) (node (lf 1053936882281627786) (lf 8265096191712208519192) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306960662733) (lf 1062926485121818636) (lf 130306960662733) (lf 130306960662733)) (node (lf 1067481769849749676) (lf 8707718980185845383210) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 113810124955783) (lf 13087801408) (lf 113810124955783) (lf 113810124955783)) (node (lf 4362477585) (lf 1144027563506122780) (lf 4362477585) (lf 4362477585)) (node (lf 1745107) (lf 91268860657676) (lf 1745107) (lf 1745107)) (lf 1693418338862825560)) (node (node (lf 954862087049461892) (lf 7084261372214724771856) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638576115755) (lf 139649252048936) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007699) (lf 90169885884436) (lf 1007699) (lf 1007699)) (lf 3408159)) (node (node (lf 88255274414894044227608610) (lf 954846689523630104) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125908377247941) (lf 7822284277342989189172) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 107764890763326) (lf 7852630117) (lf 7852630117)) (lf 3285391))))) (node (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 6641539518842936737816) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670170696942895236) (lf 7600977391653600460852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 134153170223166) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187435657) (lf 98966985670684) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131661) (lf 10603446300) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 14161313828) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735119) (lf 9003074050948594499626) (lf 8523735119) (lf 8523735119))) (node (node (lf 927828394321764486) (lf 13691805772) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3288702993) (lf 7379454321087469649950) (lf 3288702993) (lf 3288702993)) (node (lf 64327135043605) (lf 114358605185036) (lf 64327135043605) (lf 64327135043605)) (lf 8523833403)) (node (node (lf 2080563219) (lf 6641584550441164013584) (lf 2080563219) (lf 2080563219)) (node (lf 103916399648923) (lf 8264979106917989695528) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810635) (lf 6493992585651732906004) (lf 1810635) (lf 1810635)) (lf 3309861))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 126455045701766) (lf 6862963498122637312024) (lf 126455045701766) (lf 126455045701766)) (node (lf 99135754527527676485877828) (lf 112163071557696) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911047) (lf 846768000416923684) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 756694358199435294) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059277) (lf 1144006672784883740) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092566125297862) (lf 1062965522348212272) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449747505) (lf 9003056039848619868208) (lf 7449747505) (lf 7449747505))) (node (node (lf 114908697059469) (lf 918841539252813888) (lf 114908697059469) (lf 114908697059469)) (node (lf 11289920812058490978322) (lf 7084360459103108497438) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 729111) (lf 8707655913298387664908) (lf 729111) (lf 729111)) (lf 14093884494345342271550)) (node (node (lf 972861642219094152) (lf 98965710602256) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 103916399665325) (lf 6862999537914772619308) (lf 103916399665325) (lf 103916399665325)) (node (lf 6241820701) (lf 91270471270436) (lf 6241820701) (lf 6241820701)) (lf 3408193))) (node (node (node (lf 2617319431) (lf 13087408144) (lf 2617319431) (lf 2617319431)) (node (lf 7046766629) (lf 102264782405656) (lf 7046766629) (lf 7046766629)) (node (lf 8560262138234951729288) (lf 139651802185806) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1049465172316979368) (lf 882808892064038948) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112709673787531) (lf 810742495423397932) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709976289488437388) (lf 1144013269854748700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448841) (lf 91268592222216) (lf 5436448841) (lf 5436448841)) (node (lf 16846315699) (lf 1062977068025610344) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 6641512492847125954576) (lf 10134659219) (lf 10134659219)) (node (lf 7852171301) (lf 7379535385880762466334) (lf 7852171301) (lf 7852171301)) (node (lf 2023647) (lf 104463134605326) (lf 2023647) (lf 2023647)) (lf 3252619)) (node (node (lf 10478164980977407000588) (lf 7084387473004291375120) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691405471) (lf 7527109346167288709164) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 129753513033766) (lf 1843297) (lf 1843297)) (lf 3490125))) (node (node (node (lf 40133852274697) (lf 13087473688) (lf 40133852274697) (lf 40133852274697)) (node (lf 792726454291169416) (lf 7527136356769936703512) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100344827939109294114947140) (lf 7600977402648716738632) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893029) (lf 1044938478783889446) (lf 893029) (lf 893029))) (node (node (lf 2080497675) (lf 918841538447507508) (lf 2080497675) (lf 2080497675)) (node (lf 4228177935) (lf 918839882200645660) (lf 4228177935) (lf 4228177935)) (node (lf 123709085556881) (lf 8560036922513145774088) (lf 123709085556881) (lf 123709085556881)) (lf 2023543)) (node (node (lf 83418980840614172431630340) (lf 864770297587531792) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098977826827436180) (lf 7379508369780556333096) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729113) (lf 8707655914397899292686) (lf 729113) (lf 729113)) (lf 3293461)) (node (node (lf 999903581552427150) (lf 9371864802941729341456) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1663171) (lf 113261777895476) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 134152230699056) (lf 1990887) (lf 1990887)) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 7379409281792660979736) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893181639) (lf 9371873829932193398836) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 134153572876356) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379382255801213173892) (lf 102265520603164) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403964941) (lf 927828389891653660) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707800064226900869260) (lf 14161412144) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773485263) (lf 882808892869345328) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 26939175854093) (lf 14227767363) (lf 26939175854093) (lf 26939175854093)) (node (lf 106114751766697) (lf 9371702681051725103134) (lf 106114751766697) (lf 106114751766697)) (node (lf 134704738771141) (lf 6272631652368769122316) (lf 134704738771141) (lf 134704738771141)) (lf 16846315707)) (node (node (lf 10268893319) (lf 7527028265980833103888) (lf 10268893319) (lf 10268893319)) (node (lf 105015911211163) (lf 7600959370658021179432) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728667) (lf 8560054943508725055508) (lf 1728667) (lf 1728667)) (lf 3391789))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 7822194189957278826520) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 139650862661696) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 7010528450110397169700) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476885643) (lf 837759151492251678) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577765) (lf 918828887084204060) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092016033906830) (lf 127555966140499) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7047094321) (lf 1098981675117740082) (lf 7047094321) (lf 7047094321))) (node (node (lf 97316510998665) (lf 1008916280780783688) (lf 97316510998665) (lf 97316510998665)) (node (lf 1089973376486105250) (lf 7822230222052832739358) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 974919) (lf 882808890453426188) (lf 974919) (lf 974919)) (lf 17114783983)) (node (node (lf 118757524668552) (lf 7527082309176361648144) (lf 118757524668552) (lf 118757524668552)) (node (lf 103916332548268) (lf 7822230229749414133804) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101305045) (lf 12617809956) (lf 15101305045) (lf 15101305045)) (lf 3293509))) (node (node (node (lf 11208302727) (lf 1008913528579162128) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128457) (lf 113259898847256) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302231115) (lf 7379562422871689527354) (lf 5302231115) (lf 5302231115)) (node (lf 7315742763) (lf 1098981674178215972) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552868493) (lf 837764099630121004) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485355) (lf 13690830876) (lf 7449485355) (lf 7449485355)) (node (lf 6510223433) (lf 104462731952136) (lf 6510223433) (lf 6510223433)) (node (lf 958565) (lf 1099008064067895404) (lf 958565) (lf 958565))) (node (node (lf 12013756563) (lf 7379382255796850196496) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995733) (lf 9371783745845017919518) (lf 103915996995733) (lf 103915996995733)) (node (lf 2023575) (lf 130851414065166) (lf 2023575) (lf 2023575)) (lf 3326211)) (node (node (lf 1279072873654419468) (lf 9371783738148436525072) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 139650796044446) (lf 9371783753541599313964) (lf 139650796044446) (lf 139650796044446)) (node (lf 1585320401457348688) (lf 104465013653546) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490127))) (node (node (node (lf 84122371432583) (lf 900803493189935128) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044931881915941000) (lf 7600959361861928157208) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912724082885) (lf 9371900862525073948744) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 8707655929791062081578) (lf 7315497005) (lf 7315497005))) (node (node (lf 5301854223) (lf 954862082686738484) (lf 5301854223) (lf 5301854223)) (node (lf 1450033) (lf 927851479636181020) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 936852085713534984) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114783987)) (node (node (lf 99516071190661) (lf 1008885487810871312) (lf 99516071190661) (lf 99516071190661)) (node (lf 434201) (lf 102265856147496) (lf 434201) (lf 434201)) (node (lf 15101272265) (lf 1044938477173276686) (lf 15101272265) (lf 15101272265)) (lf 3375389)) (node (node (lf 352291) (lf 774702701744455704) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 7379535397975390371892) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 12752224318) (lf 1925315) (lf 1925315)) (lf 3473761)))) (node (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 8412490009117514285188) (lf 6641584554839210524696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893165191) (lf 105565599039546) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 134154378182736) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454317793767399556) (lf 112163272884252) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926403915789) (lf 11274616860) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 14161526846) (lf 1695823) (lf 1695823)) (node (lf 131407344877774) (lf 1071960077219250224) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 26939175837705) (lf 17046683683) (lf 26939175837705) (lf 26939175837705)) (node (lf 105564995944616) (lf 7379472335485979164702) (lf 105564995944616) (lf 105564995944616)) (node (lf 9003002018649834406084) (lf 8707601870102859120652) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 208915397509228)) (node (node (lf 1253401) (lf 6641602564839673528336) (lf 1253401) (lf 1253401)) (node (lf 7010609527555859234970) (lf 7822338313941447966760) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956932425629850) (lf 9002803822876323872788) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3277113))) (node (node (node (lf 10000375941) (lf 878285499884830736) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128487) (lf 6862999526919656341528) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912455598217) (lf 123158724870216) (lf 114912455598217) (lf 114912455598217)) (node (lf 860233) (lf 846773497975144484) (lf 860233) (lf 860233))) (node (node (lf 15944059559947) (lf 11275624488) (lf 15944059559947) (lf 15944059559947)) (node (lf 130304812884133) (lf 1144008871808172060) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465229) (lf 1098994321514725456) (lf 5436465229) (lf 5436465229)) (node (lf 1657385142991847472) (lf 1098982775300456510) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 792713258540826760) (lf 1144026468625399884) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1482805) (lf 105563719991326) (lf 1482805) (lf 1482805)) (node (lf 1777875) (lf 1071960074803331084) (lf 1777875) (lf 1777875)) (lf 17114603713)) (node (node (lf 3959676955) (lf 102264245534736) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244511) (lf 105564659515436) (lf 35738356244511) (lf 35738356244511)) (node (lf 794719) (lf 129753378816036) (lf 794719) (lf 794719)) (lf 3424585))) (node (node (node (lf 13355835527) (lf 774702701744513048) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402149) (lf 7084387477402337886232) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772262603) (lf 8265042167208377647162) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 8707908128071660404772) (lf 15906726059) (lf 15906726059))) (node (node (lf 7527046280383705464964) (lf 954870334929666092) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600049) (lf 17046683676) (lf 7449600049) (lf 7449600049)) (node (lf 114912858317001) (lf 130851011411976) (lf 114912858317001) (lf 114912858317001)) (node (lf 7852433461) (lf 9003083069142965534782) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190509587) (lf 8264825971336519286800) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573461) (lf 7822284265248361283614) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973385289) (lf 8781388847497343172622) (lf 5973385289) (lf 5973385289)) (lf 3326217)) (node (node (lf 10551960982613777399822) (lf 9371810759746200797200) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575613) (lf 7822347323339725979692) (lf 12953575613) (lf 12953575613)) (node (lf 1013431976714764496) (lf 134151828045866) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473749))) (node (node (node (lf 110512261111943) (lf 918841536568459288) (lf 110512261111943) (lf 110512261111943)) (node (lf 129205167038635) (lf 9371864807339775852568) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510062301381) (lf 639585919447449608) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307833233580) (lf 1062952877561839658) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 113809185431687) (lf 12483584058) (lf 113809185431687) (lf 113809185431687)) (node (lf 4362477609) (lf 1144026463994478620) (lf 4362477609) (lf 4362477609)) (node (lf 680003) (lf 8781289767206029213708) (lf 680003) (lf 680003)) (lf 974953)) (node (node (lf 810731505810817156) (lf 6641539514444890226704) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 335897) (lf 113260972589096) (lf 335897) (lf 335897)) (node (lf 1007709) (lf 8781587005880947834894) (lf 1007709) (lf 1007709)) (lf 3490077)) (node (node (lf 1400995) (lf 900803493189877784) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 7379562419573154644020) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 15839232108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3228003)))) (node (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92370185240710) (lf 7822176175558769311768) (lf 92370185240710) (lf 92370185240710)) (node (lf 57729796874309) (lf 116560715481146) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 130857722298476) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033517067) (lf 123156241842204) (lf 5033517067) (lf 5033517067)) (node (lf 97318390292621) (lf 918826688060915740) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929432590) (lf 15973736558) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976913) (lf 8560226095687728234544) (lf 7449976913) (lf 7449976913))) (node (node (lf 10035389090457605750792) (lf 1008908582051905594) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 864788446778294416) (lf 8264916051025648255006) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 9003002017000365523092) (lf 846770197829599244) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2089087)) (node (node (lf 10330573011789929414664) (lf 7527046280379342618640) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224218816401005428890) (lf 9371873823335123632168) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 794717) (lf 855787293226024980) (lf 794717) (lf 794717)) (lf 3522875))) (node (node (node (lf 13221666949) (lf 878300893047848976) (lf 13221666949) (lf 13221666949)) (node (lf 3288670245) (lf 7600869289869380583448) (lf 3288670245) (lf 3288670245)) (node (lf 128107668906121) (lf 123158993305676) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108608430249) (lf 9002803831672416895012) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 42334217707533) (lf 954855490918711336) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488486564) (lf 900818886352863260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523123217) (lf 76974940848136) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846332147) (lf 1044949475376562256) (lf 16846332147) (lf 16846332147))) (node (node (lf 936845489248256136) (lf 684626310076760080) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 29140480991253) (lf 116558836432926) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777815) (lf 91268994875406) (lf 1777815) (lf 1777815)) (lf 17047486656)) (node (node (lf 12550627475) (lf 113259361976336) (lf 12550627475) (lf 12550627475)) (node (lf 8523341883) (lf 116559775957036) (lf 8523341883) (lf 8523341883)) (node (lf 1843423) (lf 12617826342) (lf 1843423) (lf 1843423)) (lf 3375437))) (node (node (node (lf 1122313) (lf 878300893584719896) (lf 1122313) (lf 1122313)) (node (lf 97318121808009) (lf 7822257240352062128152) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634004080183119200394) (lf 8265069188806141919290) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 8560081975002093977638) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 837768497676632116) (lf 1171471) (lf 1171471)) (node (lf 7449436199) (lf 954865381221548060) (lf 7449436199) (lf 7449436199)) (node (lf 114912858284177) (lf 846766899026231304) (lf 114912858284177) (lf 114912858284177)) (node (lf 134706416615604) (lf 8781713142954398154832) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46732801155093) (lf 774698303697944592) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 9371873817837565493278) (lf 134702322458773) (lf 134702322458773)) (node (lf 794713) (lf 6494019603950962294798) (lf 794713) (lf 794713)) (lf 3522833)) (node (node (lf 105014032031887) (lf 8265042144118633463824) (lf 105014032031887) (lf 105014032031887)) (node (lf 565315) (lf 102266661453876) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 114361021104176) (lf 1990885) (lf 1990885)) (lf 3424599))) (node (node (node (lf 92919001325701) (lf 1144003925751349272) (lf 92919001325701) (lf 92919001325701)) (node (lf 8633913990596238000266) (lf 9371900836136794882072) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510062301325) (lf 1062965519932293132) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307430383788) (lf 9002866885365735079978) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 711647915559436422) (lf 13422362659) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 532529) (lf 1144030862041055260) (lf 532529) (lf 532529)) (node (lf 1728707) (lf 93467883945996) (lf 1728707) (lf 1728707)) (lf 2056315)) (node (node (lf 954862087250813060) (lf 7379409277394614468624) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11585104751532957909018) (lf 7379535391378320605224) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1007691) (lf 96766955749396) (lf 1007691) (lf 1007691)) (lf 3440927)) (node (node (lf 88255274378863047984037892) (lf 1008889885857382424) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289221) (lf 9371810779537410097204) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 114361960628286) (lf 7315693637) (lf 7315693637)) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p32961 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x417622a85968f530ed43d447f18b26124a3d4c7f10fe61ea47ef4feb8b6e167c3808fea8fa716943e9505b82c6169c36a8772a0b31ddc3f988248fa71c0437584f50ab21b443e950578e0a1b4c38c5055a0461bf277ecefd03a9414e3248df4a0a315b40d4504f8b12162c1cd504d82a60722825c4f520931b4428650478b5a159c3688ff4a08b15b4804504380f20692820c571035140fe0438f168fa714343e987d9103e1fcc408882d104a1bf4390903d8d3a1c5281dcf13102140e603c806f003d40de3828fd29f8b1bac7e24fbb8b6e157c2cf8fba8f37207c3cd47dd90561f7429a50358dde1bc42fb47ab8f5a1eaa819c8310f9b201c3e65031817a3422817c55f0b4217327f5c7231fd61732816c5c5079a3bca28dc1730a3540ae2dd83c31fc117262ae84cf0b9140a607c8f02a04f14042cb5025814e007a811c52f085540860ad81c8a03f183410a4ff78b8a3fda80ec55d09a2172a80dc5470a9e3fde1e38ef29fc716847f1477b8f4a1ea441587f30ef61fc47fb81d4a0331a2435b4f8b89fa3e2a80bcfe303061fd40ea87858f5a1e1280acdfb068e36ba809c5b109ce175a808c7ed0ed720543b5481d903e207438d4ff19fe21dea807c03702ee3fb600a80da8f071e0c7f683d4a01b170c38683cd0e69402e07c84a8a01313f42d9851aa00f13f428d451787e6145a802c7a91f6e075a801c6070ced400622684929fff13f428b4ffd8fe61fc27fdc14b06593fe60da81c88ed31dc43b440978826154204ac0950006025a7fbc5270b993fd60ae877389ea1dca7f9c7050e313ef62dd8fbc9fe320ac3f44fbd8b9a1fa4415877b10523ef27f7c1bb01e207827f6c7f30f513f067e087d29fd71fa47f4c82b10513f9e32d8e0a9fcb06f42e28ef3073606441984fc782c63f1a7f1c5610b993f8634487249fbf0bfc1ea4fdd881e11227edc81f10393f662de83b7036e07527ebc8210faa14327eac7eb1ddd3f4e3ec87f3104a1c627e8c67b1f9f02f47e6c6691a113f2e3e9881f0f693f267848eee8fab20543ea4fc78b4e13d42aa850d1e2a3bba7e2c5bb0e023ec43918fc3903a3f0640f882c9f7f1f4c40f87689f7b075429987228ee714343ea88150ee607227ddc7190b9a3c26784881c9f731b2438c4fb78fe61e0a7dacf0b03911dc640f87709f67017c08f48178fe21fcc40b4fb18e021c627d7c1c91f5b1dec415876e9f5706347794f478b7e3d1a7d4c1bb03c507fe01681fe9f4f16cc1f985189f4b117477f4fa38c5a18ac2a84fa18cba1a52112c1f50c5a08927cfc03701b51db63f9876c9f3b15342214f9b8c2a14543724f998c0e19127cbc6090c893e560fb80a5054e09fa7bbc6251eed0376057859681b3036400280dc892b18a432e8495044d3e4e32b827a84b7181c312825b0c893e360fc8f8c9f23185436f4f8f81fe014c2a84f8d82960d5c7a74f8b8b5e146a7c4c0ab04f93e1e1ef846507e11ebe3f387ae9f0b181c3c5447588ea12242cb4f838826007a7c0c5e70bbe19127bfc56b0aa13df601f851502f9089602d82248cb700fc32d4f7b8ca219da7bcc1c1037e007a7bbc055044d3dd60a581768e871d0c0004f73837e0e6a7b8c6130ced3dbe32f85968c070f7c301850707e13db60f9803d06b2086a3b1c7630f2720643c9440987c610227b5c05b0aa13da602a82228ff707cc020861904311e2e30f86448e8f1d1c3c547518bb21d443fd4f6787ca015c252862708313d9633a8f638ca619542cb4f618ca21a527afc01504ea0cca7aec1f30c2e1b0410d800706613d6e36086de9ea3094c0f98f5b042e176c2ee8f509eb7000c00282230bca09f27acc6250c893d5e32b827c9eab0f8c020861908091d9e1f180410c32101a3a6c1670e9a1d9a7a9c5b309153d461118495801a09f2247c4950b0e123a7a7c6c106653d360f980410c32085a7a5c661016209fa3fbc7470fee17627a4c65d04f93d1e2d785690bad19fe15d867b8cf6177433f4f458eb63d0e415877a9e83187c3214f3f8c16190a083c59309190416082800d020d3cf636083550dc5276679e84d3098e276279ecf3d13b212dc4ed4f3d899a13146334f3b86e60dd450c49e386ee29224ecc9e3097a276279cc26d04ce18343214f378162165a79ac6c11e67182436e4f31815a165a797c0ab0cae0a02796c6370c722c1a3dcc8070f713cae2df856f09d2175a325c637141d192632585db0c913ca62df84fd0ad21542793c23704563382792c5bf09b211542544f018b823c02791c0a5053e034a790c65d0d2d3c7e32f827c9e3b0e7c387c7110e1e17da78dcef903d23c660dd801e889710442098226888b112c29d84448cb70f8c28a86150811196632d86590b2d3c5e2b981ac9e2b1fac789c81f0fa53c460dd80b29e1f071c786c7d5102a1dca785c7711e13207c3f54f0788ba12ba3e7c5c30aa21ca42cb47538ea61f3a782c17303553c0e2e0840f08aa135c2544f01881e12b277fc40f0b7e1374254469b99c608ec67546998d36179434c4efd8e463bee3c187f3106506be0da837e834b06bc29f81a487330e24057827e872f0e642ca83969df306440dc81e89def082432082689deb18243214ef3837a078a778c6a30d3e3b1a777c5b70aaa166c2e64eed8b6e13542b085d0814f028c05385969dd7052c1984ee983d607fa773c03701a9) (ReplayFast.packedGroup 6 0x1bac7f5511d806a100a88dc6d1223318dc82a51178a5e1bf288ac301023d444e3078676a223028406d510f8b5a05747879048a21b060c0d981d2a217166c3688eef1e2a1422884c5a10b9a06cc3f48f4303a5441e78987eb0b9944161f5850b08ce1ef43eb50e78b361b5487351038fd6172a880c68b21ff126435890fd8ea6202287dc40b20c543e60c8801ea1ef1bac87150f5a0fa1c62879c6690d69204e3458812a1e3208438c50ef8c2a1012876c455094d1b96345849e8dc31b942ef86e0a1d7160424d50e98b361b44873c5cb1e2a1432872c74b0bb1438e3448726a1c3182c20250df8b5a3fca86ec56702ba41247dfcfbf033d436e05280daa0db41b437e50b98dd61c0485c50d58c6e10b2863c0410c32086a839c40d084d41b62978426a05f113c24c47e58ee21f92810cfff200e05d4202501d8afe1c6a800c03f08093fd634487209f2711542544f8788e2165a7afc70120553c9e30584009e37102c077880c9e0b103c22049e382a64022415c6c90e29207e01880350a3120660288550902b054c28e48138b724002406c5b921a9201e2b690c68ffb169c7fa477b8b6e1dea3fcc5c51e351fce0db90728fcb16b481047e38b6e40720ffc60503fd1f862db902e8fbf07dc7c947c58bfe3e1a24ac1f709291f061b989e2846b08d479347ad802e3d7a2e8c56d1e09075e2de81d6864f16dc2e841f183e20c9a192c1f106490c8e0f8832287db0f7c1f643ef87be0fba1f8c3df07e107f60f581fc840707ac101449b8b72126a286c4f50a19142627a85088b9f16dc2e747238b761c8a0edc5bd03b5074e2de81d283b316f40ec47258b761c92390c5bb0e41127e2dc849e893316e424c449d8b721272100c1eb04011e7e3d6879e8b0b1fcc2c2475d8fe61d723bbc7f30eed1eee3f987ba8c3b203430e47bd900e1f123c8c8070f2114d640a85348f6320544094749903e1d220a2c81f02891e8e40f87c08f1f207c3c7474f90561d3a3ccc82b0f311e5e3d187b08ecb1ff43cb47618ffa1d923a1c8190e8517663fc85d88b0b1f942c2474f8fc216123a4c7e30b0914d63ef853488a71ef422941458ec20512000c74f00011d163a480008c3b1d14000421d8dd61c1c0db906c83db18740f6821c8b9316dc2e450d98c121b7a0eac5bd03a9172e2db85ca8a2f15ac2d98516a02706340f147278b761c9a7fdc5bf20253ea62e28fa88c0707e47fd402b8056180a7bbc1f51eed3e260fb8f889ed307d47b44f2f83ee3cba79ec6171e793d3e0fc8f4e9ebb0d547ae444b83ea112a78fc1f71e3d3c1e2e08f06843707cc10d421983e60862200c3e30801101e1f18406873307dc1cc41518a06054210ac1f30429085e0f98216842707cc109422783ea089a13cc1f704f1175e2df85d6844707d4111422183ea088210fc1f5043d147e27e851e8a3313f428c451d89fa147222fc3e708bd100e1f18402880b0f8c20244a98b8212a220cc3e508310a060fb828084f707dc13d427f83ee09fa13ec1f704f912ae2e084aa894f170425344ad8b8212b2257c5c1095d1cd62e18734866707e4199433583f20cd2198c1f906610cb60fc832c865f07e41974eeb83f23baa0f3c5c503cd07862e281e09de7171477941e38b8a078a0f2c5c503c942fe2b790be9e9707dc7a54f51853a3d4277cc5c51df1435e0c581a683d317140f450d583a6160424d50d3881e137c22450d188aa1242867cfef003d433630486dd0bce1912865c5c1081e1542864c79b0ef9431e0d481ad02d640e27f7c5c51fdd32a62838ca89faf1b5c7eb50bf8b7e42fa862c30b0d6d42562d68ff88f6f42543db50c3904a1f1e3f987c69faf13d42d68fd6a1831f644124fd78e32058c7eb4fe38b6e3f8a078c0f101ea007a824c5670b5a412285fc5b109c6175a848c5ad212117362db85cca17b153422450bb8e0a3eea839c18320e542e61e18efca16f16c426c848aa16b204437e50b38b7a060c0ea50b1899e1ada80fc1f3203d42be1da83d4a15b054c80350ab82a606a2854c4db0915429e40a87b68ef31eb43bc4829905616ec4148722a14b20ac41490a38e0e428a3b9c5a70aae1dca851c3bf1fc316ec7f04fbd9f7a149c2928efca14302f468350018d6212643319000a017171420784df2015419638385bb20c9427e066801e8a1713d4285506b8dd61c1c835509d817a072a84dc7ff0d6d4266205842a8eb71f243ad509789623d1a82fc5ab20bd425640a8802a127169c3b9509182c61dca847c163039142361a181c88fcf1e543a5c0010fce1d2a845c5a10366405e2de90169e9307dc7a4508988b2165a843c999017a2eea842c4f502a614323ecc7f30fb11d7e3d6875e8f9320ac3e45083805e034a840c5bb0dd642027abc1f71ead420634486b70e4e41fe7f487fea0fb160c2bb81c8a0f713d42ac81630daa169c286451789fa145a83cc0bd097204727d3c4fd1f4d201640388049f570f342e18faaa0ef135435b5075831a17140f081ad035203c483a469b9cbe094434d507582d240e2839c7050dd641b2838c15d0391146e27e851aa00b16f417e80e1200a0f52837cfdb0f4d41b61e08efd8b763bf2835c55f0b6e16842e687e9105620a483250698e02419a824c4f502ba41220b6c17502da007a833c6d31f7541961df8722a0c718dc2155061836a408282fc0bd038d)) (q (ReplayFast.packedGroup 6 0x54c7d352e18b3a172a96fc3cb01e14b7601d80a101a94b6e05280d4a5b300f428f52d78b1648c428e52d5807a010428c52d38bd217bc34b52d18bc600242fa81770dbe401a967c61f0c864b362ee8696a597089c37886290e694b2640286b4a58f19ac3348baaa58b102c071877ea2db16a48b652c38afe1262960d0bf17c545b638086690ad216bc7a384b1089e453441687a31fb6119c8b68714a39b113c343846b239a1c8295cc5690b5e4ae43608eeb25754afe30786dea57b15a42d792b79ffe4adc80352bb8dbe185428c52b9a00e3ffc0a592b7807e05da95ac5890b160e72959cfa3044d4ac62788fa709dd4abe22e801ea55b12b4255854d0b2607a27d3c56b1f4d4aae8f18200a5530b446e452a78bca190a952c03700761462078d29101e145ae1ce916b072d03c60788f19a522079c0f281931e31491e01c9246a547028408152a1860e378a94fc5610b994a762e484c909aa130451d8a3d128e40a451f529b837a079294cc53f0a9a111a94bc41701ee12a2717c2931c5d4a562f686e2a52737a46c0833f1b5d4a460dc819103c5441e2cd9106a51f478c1f6528d878e0792945c7eb1fc54a2601780d4a50f12d4942c44f09394a0e198839aa5030384180811ca4ff06fc198527d8d8e0cc287cc19321f149ee2ac856314e149e63758ad6a4ef1a2c63952758ade13a422452738c6e3012938c6690e3549be33487050e3549b622f8596a41b48340ed526b8da642ea934c5851049499e334844f21fd458e20591629fa716943688fd30a1949963858734a4c719bc38d5261857a3cbc163525f8da61b446085259a4b2498492f8e6aa4c30a141488d1ea4bf0a2c69252599c6e4964716525d850a0a4c73b525b851a3a5292cc2871a29495e0a38194a4ab00f4929c617043549461e183bf1669493e31b9080a49b157c926516380ce458a926c5590ace29f2925c6230c421542924d2371bf520a641485caa48f184c15c821aa48b17142e183cea4870fac2855241a1823ec2769c66f07d63b4a91fc6eb189548f63758a54a4770e6c78f8396a473001413e52379bd20d046d7523585563d5a919c30f058d48c629f81e2a45f06d42d681ca998733cc66181171a8548b626a85cea45716842af91b8a40f481c22052298e020f0486f8fc30e4520a641487e89fab3c5483d417f8ee23f520bdc17f000e05ea913c625044d42e60c181b321714896002808ea4471cdc59051058aae4412910c03901a5487e31890198602406290ec0ab003d486e03b801e88a71fdc22940018ea2018400052198cca439290bceef0fd63c4c82452158e023f5a7b8c6571ee1484e1e18fbca4234254907cf0b1fc5483604b849ea4171dac0cf5209814a09f2903c035081148161f38596a407185c36e520181de074a8ffc50923fb0fa424651fb8fea1d7c08f51f98b36172a8fbc1830e021bac89951f58602038408f51f38cc202c413e51f1877a075a8f7c63f0c8217da8f6c64107ea11028f5c70d073545e6071917909393fd63808ff4a3d3038c0e951e7836e0ef485951e58cd22aba8f1c7970f114786348868f0bed477e3088404a3bb06ec07d81e0a3b719a48ecc67b1bed475e2b1840b0b7206cc071849f0f961f448d787850a5a074a8bac6870e023fa48ba872501be0ecc0f351d5903e06928e9c1b303a9474620c8550a39f206c38a51cd8f8e20ca8e5c509207740ec37e51c98e0a1d3a8d7d0a70a6a10ac0c091aea38f06340d451c58dc21b5c0b18da0a3871dbc7a187c922fb45f40e951c1814e034a8dfc6091dea46f62f386dea377017c88d479f86fe1e7c41351b99e1617328dbc6bf0dbd46d60c78090a367028406951b18e1a1cd28d7c05f035946b620784a6a3573fbc40351a980e6063c0d351a78fd643d63b88fdb21e946962d990090a321b241f4906ca34715fc23551a18f62429c836515f8cd2457c233519f836607228cec44f0e9d466e2a781a8a333164c248519781ee007a883d1070a194656203861109211936326874e8c7b01a431e9054a327198c35c5191810a06928c7c663092546360a9918b80be06928c4c0850359461e24f81130d6d446e85387b122351b9620586e4a30b18642044f3586c23cd41b451838a9e06b28c0c7cd0fdd45fe0c681aca2fb14c424d517b8d0e127c24e853122f316040e95177881e13ba8bacfe90f9245ce38086870e4214bc24f51718ca219e28b7c04f04d145b61f486c91ffd44fe05e913e9fa303647e8516b8d8e3baa8b4d0c10e29459e24c90330e41459640f826ea2c7060c071819f0ed61dfa8b0c40b01c645843bf4fbf9f7e14328b0d0a70855457e2bf8714a2bb1594364851f07d21be4216515b8b22124a8acc035011d455e05a8492a2ab03840e9515388d645463de8774a29f012c047514d8e0245163759144a297023c8a4c00f02ed025e3e6878080a7014c04b50858d9242128a3c7010e4145163438720a28700d4017848ea283122c01d8406a27f16ac3b887a3038e1604234513d806e034a89dc82d1fb6437a89cc7cd093944de38091358dd61c82899c0e10786076477d8722a26306f40f4512f8062023a896c01502ed44ae017848ca253182477a91278bce1b72406c0ab1e911dfe3bf87cb10191d4e3a98824a24b1c1c7f050ad8d9242b2891c6590946117a890c40f0951447e22c848c9fd7) (ReplayFast.packedGroup 6 0x466e29e919aa7fb063c02e4d959d1e3a642838d949b3f367c75985071d6d4ea604393c727514fee224844327f3182c204489b9136227400f53f7911a222c00f42498c6e09229fac173232147260db91c8a2d315648b453f386d20d843608334a7e322ac456801ea7df16f44db89bf24de1c140db844f24d14fb60c78075034d4fae04581a4a243137c89053e98dd61c1c34391668f8712dc22786690c6e1f0a9f3c6ef066143fe3348637098e113c20590fea7cb15bc26e85d68f87158c2d486d107d646843e18466a7c7079c0f2853f0b16175a9f0c5a90da20fac7f990c10a114f7e29d85d6a7bb13842eb853b0a7e12a42c981e0a487168c92153db8c7218dc50e53d98b5249ba84ec5ab2139439e2af90e6a00b0ee480246798cae19e2634c4c118d106460c881e09d130d24744525b850a496a885c5552215467e2d0919e828b13ec0a25355809a4d52995c0a5265549ee2b3927aa7af02ac13c41ff83d607fa3e2c0270f891b1636285ed0bce1a5c36387348fa716ec3e953d5831a3fda9c9c569272549561af9254869b0c841c1827105860d3416053d38ab23f5a9e8c78303ad4abe25684ab082e4aba9e7c5c9099e1fbc9c5c8050d713dfe27e8f7ea2473d0c2de87051fb206dc296874e815b165c0569122885f01442178418a0b74e2c1b44fd7a0b6160c7eb511580ce44529e6c18d035a3fbc81c53cb89be4e729dcc3e307ca17a42f0856b27714f2636986d111e14f1e2f485e10c893f4e2aa8fd2a78b19a433588d4a78720b47ed8714a39b12dc8e653c1905a3f6c7d850b787c60f9c85b53bf8ad216bc7ff53ad87ce17bc1f285e909c24eb29dec3e307ce16c4273848aa7770f8c1f285e90bc215bc27493b98882110c0448644a76f13949ce53b587c617cc2f0856d0a323ffc0b986dea767430438b53b18e26165a8b4c6d122d14ebe0d08550a75b1a5425353ab9b120ce46c648758d2a12ba11ac25f042d08c631b8874845f08c411782351c52090467353a987c60f942b98446a74f4a6478b531da63a39ca9d2c3c10e464e8e29981d4a7430e3c2cb539fa66a0afa9cec3e307ca4e6e0438573088508be1188ceb1c7608bc72f4679854219e29ccc205061e09ba9cbc2f51cdd1ede25e90990f6e1ae29cac0f308ba12a28b4c5a522d21432879c4cd21e54e4e2d78518a72302ec05e8b18a4af495c0a3800302ed1ff62ad87fc8e3b0c1c9c847178e2e15dc38e53918cd61ad2874c55f21d13ef60d98fbca71f173c7f881d6a71b0da4307938b86c21b0436e412180be04829c4c003000a04229c3c35307354e1613c827b000a4df291ac0a524694e0e2f2827ca7030bc45b1537f8c1a085a985c03926154df62ee8216991b32346444c91814a09e2646cc91050a32329bdc60d26f300e410b53778c4a0882859c1b721654dd6306826326e700cc10b425d84ba4d929b8c5e50cf11cf61e8873c8933113c38084989903038c640536f8c5208829b6c055043d4dae0188090a6d3013c1115367809e087a9b2c04f0c4a088a9b0c5c10b861a2c9b0536396fa0f0c5804b0b81ca038458553618d122e7a7dec7011f794d7e3148222a6bb012c084535b8b8616fc39c473d8b8616fc39e5359836616840e353578abe0c9a8fcc55523f13b5e2e085c30d313ab63148f689d130d147274e7f9cfe3a7473882e31d5939fe7448ed7059e39fa744c2cb05ae3a229aac1a124ad4d4e32b82a11f113ba60128ee8a6a315c47fd534f8d820cc29a6c345067638d29a5c3450676390a633c4c918cd31a625b84bd18d1319e26084cf18cd4d263288674a68f129c257812b09e54d1602681a126414d0e1f584c71db13c362868f0d20bd4d062ae84bb0b954cfe0a480a9003d4cf602a92ca8a4b158c31b91a089331304343933d0e42149429785cb2302126299ec83110661f347fe84990a46172a99dc56d00f205c40d353398aba133c41453379a4a38dc14b8e94a66b09ec14080a5058d4cce01a860b08721012998c6570c260a9433c532f8c7218dc5c9532d9c3e37943558e1aa6570a8c01c80daa65318dc44a52f585020af2671c55f19c60c9a964c8050fdd338e96487ee99bb106c3214b678012005c069424f8c722e42124c639153908de31b8b66846308c41218237049e336a118ccdd049208c46714cdda5ea3372993ce4b1a660a44749532599a637141178db4a64718e45b153218062024a98fc01506614c76724828b1a614c6e1b4814b06694bf698d92fd1a3e0a3468a52fd851e4bf298dcd351c9a0a2c73b5319824a04cc2545317800a00540bc53158006003c0bc531391ee23e481a53118032002c06d530f8c6e24ba986c011002640d2985c613042d24e649784bd1271421e8438aaaa6131d7c3fa5307817a0482982c61704294c0e06080bb13954c067248d3105223a4297fc0c1017626f297ec2971c594bee01c8212a207029c89e4fb59e16072a72cc771220538fe7da85cc9c6738cc72c82891c7d346668c8e59052a38fa97cc65d04f54bde03f8073003d4bd611e8e24a5e70ce46d852f1802a05f2722c0a7254a034a6cecfff02f936266ce8e45069236226cec347068a3672977c55920b54bb607c8696a5d700dc0be41cf8b5603040e641c5838a15e40e752e98c421bca973c71f24794b9626a84c912a14a7694e85ca8aeb12742ba85caa5c7))) (q (q (ReplayFast.packedGroup 6 0x46fc8048fff2a1611bc321803f0b2e492c7bc818f24ad54460e8810517c6269c31b80e11a95543e2748f46aa1b15c42eb550b87fa4efaa84c0a10281541e2cf85ccaa0b1adc87e849eaa0718dc6fa55018d2e46c2a7ec36b17bd3e4628c8f91200d535607789b0856353b41b594d5056219a47a384b129fa258418694ff0f4e0ee41ea54ff8f463f6ca7d94bd0e2d53f63348f47096216bc2708f2b15862afc227840b0c6e4402a6ac36b056253b40d985a91e8e15a425894d50d923e2c9df815307d207243ba87790f7a209c33494fb8b521c6c2bf8466a9ab3d1c0d985a929aa269c33480bd0e2e53e682c81caa9ab16a427084e917ce2f8c33485630c6e535438b54f7900a208a8e1c0e3089e470c0e554f587a21ceaa79c1b3200953c6a0489b2a9df1b446fd54ed87a21d02a75c4c720d953a631b8e1ca9cf1564a72c6d529c9454e05e915321390ac6a7186d10dc20f446fd83b10cd2388415882ff1bcd53960d99090a9c70dac5f454e186d60dd451a54bf8b8e1d02a0cc5630c6e0dfa8e5c37316f1465e33485630c6e465a405c6b90ebe202a8cbd4d524dd093e31b824ea2470fac3e3506d8b460fac31b84fa9e4f081416347c78ab2168c28444f989f2165a3a5c2a3232d1a0e226941889f7158c27d4635881e137c9fd45d98ab2472a1bfc6eb036e0f043838fe1105a20bc3cd87b10dfa0cf41bf452b88c2296452f8637098e3c9a27dc5090fae3c4c3dc881120d913e63868f37073a117e330845e81db06dc1db8ff310363d0c891844d297e075a074c4b70cd2113c2d485bd036e1c147f991cf1036209441085210a5214ac27c84fb0f9252bc3e387b10dfa126c342868308ce11ac31a80e901da1764013874aa0df0edc83754df8d72533c40054dd94be1f0c52e54db8c6e19a42d4926f27c2535453c4f2787d63c9aa6cc6812361535e29981d288db52f423654d58816113c263881b104a208c3e487c70f76201424d846b21321ae406f80b500be0bbc09b54d38ad23e2aa68c56f081e13742214f8387ca3e0aa67cfdb0e2d53363688990a9331b4ca4c54cb86de2f82903c4dd081e15bc9038ed8a99318443038440a98f3d0c8f354c5899a02fc336846aa9873d1408e4f279c123c9c70854c18a521d22a5fc0df1dfd52f61f486c9277d52ee3038642a84716a4a1154b98da21c62a5bc7a70b062072a5ac6f10e693c0626f8f00a96718dc26386b6a96312dc0779380812f12dc07781db012e4e02a57c44f0f921d3c294902ea95b178c2fa86dea9570a0416051bd8bb646f23cfc79f1fe552a62f085f30dbd18a611384150c5212baa53c551287a1bcca29c5db28a552962f494a38be61bcca0054a18bc617ac321549f8bc217a4321549da496190aa4dc2671eee09baa4cc6d1182521d62f483e50bde0f9c43a5497831e089aa4ac5e30bd607d40f9864304d1524e0509491809603fa50fc3c114b1255650f806912a946160209184a91f17742f28644a91b00f410c548b887a1922a44c2f51bc54c6e98d8362a90f028407f548582960cca03bd16f00ee09baa41c63728d152067aa93bea267060c899547f8d7a1b7c2ed86f2a8fb087c11080591f4551ee2b48f8b21de4e4aa3cc437103e1012a3bc307017e349aa3ac0b10501104e2098f7e9e973d2c2cb547383e607dc15e547198420f04626546f84de099c3128ef4a8db2944a35c37716f10e361c682bea8d30c048405467a0fe1ae29c5d38b104551961908382a8c70f741e48738a46708149194711a8ba18442cb87110ce908de31c8236a1c310d4870546182960e6aa2fc5592095517630886550ce9516e3098218a8b3194c39a54578cae19d2a2ac6070c86514e2f28674a8a31afc389544f8bba17b436f544da87a4afa8dbc6bf0e2617748db544b809602329e1c701278551263348e20a88f1bac5be54458bba17b436e54439b0a067466a5431a862290c1b68a20a66b4cd415f540f84d2503c13753358bba4cd2a17d43d285d366e19c8d9aa39f1c148e491cea7874f0c87b5441856619ea29cc5390b2d50fe3609412a87b177c2f68674a39316f48e4543b896a4b82a1cc6130435465e05280d681e703cc8cb543784ea0e72a1ac663058550ce30b8218a8630dbc1bb8b6aa85f183c36e542d8d920c841b2542b882e12ba8b7d16f04dd50a660c8067136d509e7848ff2a84b1b443698be890530efc41454238e0a498aa10d399040a45be8b7808ea83f0f04892541d8bb6089aa0dc0f903c945de22391770889506606f84aea82f103c9ca5415809e0242a09c6170dbd4996307934924ca19d279bc5c30e1a3cdc1ce541180ce4572a07c04f044d4a562ee9294a81b07cc1b0540b84e60e020d3c81f034d50260db9004a80f1a2c9c090fd0d695016266868b270243f487953818d164a12837c5a924de3f7683783d49dc3000c00280fe9db315bc26e8fdc86130c249c04da39dc2368c2838ed8a34715dc38d47238ffe20047f487a30e4615de2bb91a2a43715bc26e840f0882112401a921aa8071b4c65ec6690e2d32e65908bdb01c626925fec6d30da22ff2653cca719721a9465e540187ca13fc2a853ff8cda1ad29b8c0c50196007a86bc56d02d6435a743cf990c0e4dc2738c41709d538ce19481509a5338cc6948293050a3a1a694ceab051a39c267ccd290a0e33e20a8c18b02a1) (ReplayFast.packedGroup 6 0x26dc60c8c1d0c6e102c0718fcb030206948dd877e81db15c42d885d709b24d440d987c302e6402436480ec8f87270460f93d1188503b62b885b10bae13642589351217e16b40768763876e3fcc40d88251e861ddca8940ed936e307c60c8c1d2726158c31b840b01c60fa440785250a661dfa074c5ad036614ac3b184f50ab21b44849815301d21f0c47f8a5d27de26dc07693e113751f0e8c8952310e60dcc5b740e98a561d8c36881b309ea16b425880e911fe29743e184dd27dd23fe60d89bd076e3fcc1868fdc8f871b4452e906d137503a625885590da206cc8498153232213a427095230da241b460c88ff120603a46194763836614ac15887632a3230f452e89c08f2b15c42d781730f291d8e2d6873d1e8e307c4398c3c8e7b13a42708043183e30f461a91971885010e2b885af02e64754a3d40298a561cf42b88029217e16c49a885d7096213645688acd29fe258a014c0430e7a14ac0cb85050da200a2191c16f27f605962a681ac80530dec1588901066e2b3c3348df71c420d741a8835b1b0a37b46db802902860c8c3b181648e7b010c36885590a0a14ac2b882b107a206cc84981530f8642fc2d893510bae12c426c873b0e1a382c4848c950e7a06a40d2818b031e0dcc962820500fe416c2f085e32112007a962c6492a062dca705c5710b62175c26c84b126a242fc1d38909835206940c0805f0da21564484866b0e2e206c4108f432236074c4dd80e3186524262ac899917722ef488d92c48f870ac42958043036607441e8873b0a0a1b4448085710ab2424c0a987c30bae382c48483a71bee37cc0d481a50a9a0dcca93952513b1549e2c384a9094e1ccc95a82752921382e28286d1120246440d2808700f2100c705952386e62dd2705c6691c160dcc1f58b728f87141436889010ab2424c0a981a50f8624241d38df706e6548ca92c08b0cd22dd2a91c3a70cd230c45ba8637040a3cd46fa490981b2242497f94a18cd63422484c99914ba2eea3e1c50509d213848c880790262100c3e14901a85e19ec1d38dfa8f87192448083a70f8624245c6926f8cd63862484c66f01823422480c6491bee37d46818df108ca2e323e1cbb917761f0c5de404380862b4c021852b24de4d44a8f4043856214ac39e83d109fa3d1c2d781732a4a1cec9da93930e1a11bc2cb81c11e8e05cc9c9847b0ae216bc27184d909ce0744a9181a9031e010c08089012942242431b80e31a95548e7a38173272611ec27385af0ae2210c021818f0351547ea7989c0a4df54940d9852b0ae20ac461e866914ba2704a9185d72a3e161c26384b7186a49bc6215523987a06cc52e89c109c2548c62155258a560ac4a8cc1731e8e16bc2b88795a726401c30a947903491d363a68794aa0b1c7c39d4e179e4a29ea295ce170a5553fe31b830d2a3141be34595049c2f385c802c37513e5385e1ba94ff217e41bc8028a511292292c36884d30c6e385a802c4d92009536637394d8aa4302ec0e5506f836653fc85f84e720de29445258a4f0da218dc25e8e179c2e44a4708506f9ff614ec273845520de12a2a7fc37513e63d1c26c84e720094f4618680e3076e4f42802c1b3200a548c4a9480f8dfa203c40887c91fb6126c2bf8718808707047bc816d07fe207c02154dd8cd61c5a295c3750a55536e02a80fea34718e46fa4fdfa54a0352233c467297a1c521fdc3fb103e4a94021d2d5008514ae4f983750a5629323c1c78303a914ae1ba81b30a5653fa52ec6690b5a02f426681cb0f8f1dd43bc87bd104e468a295c3751fbe06cc3e3852b09d23cac2c3887314ba49be890906f81be0ee4a9048738b5a06cc4394a5d8cd2297c52e86d1096e21be709942f1c2d14ae2d681b310de13842958873876e41bc93782ef103620947a1877703ae072c06f80b5027921be93d94dd29b621cc4378a6f14e21b4407447c78cd20dd47ef85ad03660ac452886d10e2e20943bb87d903961f1c1f58463149613a4a8fcdf32a3e384aa6ed4dd14b13f7e0d98f471fbe0dd4802952312a2138453a5523877203bca90c2ff27a153fe80289489fbf0ee47a384b10cd253fc3d38fdeaa3f0e9c33d551d8abe541aa8dc1532a2b1694a2f42b187a20ac439d4fcb8b4a102c2b181a9035a054c02f945f1f9610aa8ffc7d9089a47faa78c5410b2d53561f9856b1f0601c42214f8b8b4a3fca5f8c12d1d4d2e3631c863717192fbe0678140856353b4158836b1f160ee45f78bf129aa1b445fa837514824d44a7854d585620dac7c583b917de1b845f88e070e66388c17f868b27be30345f985a528131c147ee8718a7bf16c426c93df21d92fc65f88c090e0a16943688719104e1eac7ef4bef9e8e12c4158836b1f160ee4a8a90bf09ce136417f8bef036e5024a6a93d097df2fbc4d48bf30c6e5466070868b08165412a8bc30d01c64f42a8acbf1036e502417f89af27a213840778c06aa2706cc0ea81c924af06048554f8b9f1653b2844cf7921113e2e386836b0b86495ca8986d129c616c485f86c909fa3d1c2b48f8b277e12c427384d9007e11bc2cb81bf02ee1be437a8be3134e2f9c55c868b23ad544e1b582b117c9495e158836b07722f942d892570dc2381c3998e2306ea28d4345857117ce544626c85d6a4af0ac41b58be50b6242fc38685c303a213f47a3856909ce1364a88949f2942)) (q (ReplayFast.packedGroup 6 0xd649c355d5a5964cf40c981e883371594298819b0855146e2b6851a87f715ac1fd55d3904e1c62a96c5ad0ee23f6c84a952d1fe557463b7881b212a437ca96c1532a594aee2b685b325764022ae7cf0921bd573632b86530739572e25384ab082e03fa99bd5cb266e0a4469a55cb852e0a4c6924d159c9a345499b55c99f464742ae3c65f04f557161d283dcab87063478b55738f923d0cab94f0589ae3c128cec59d0996173a83cc5b90b3a46723adc44f0972039424e875b20f157060a4817687770eec87155bf81163b62abcc4d12af14f7607c93dd0b0e162c254854d03c156f60c681e6ab770a94a1c55b98bce089a848c1b5212141d683a81b9279956de32b8f88ab6b1b4485d5203a4060d92ad9c5a10b9956c60a995af833a4572ad6d1672b5715ec8d755a981b240c21dbc1b7076e075a2bac7c91e865612291c7810aea1f34291849eaa5f1fac7ed945ca8eb004400b80fea8bb167cac75381896e4e02a13c47328b9490e2ab9242a7db15cc9f6419183720642330c66128e9475e25f91d6a35f158c8d751a58ac646928c3c4c5230d3c362d38f0c9c8b13f472252d180364b4231ec5630c79446e2ab911aa343158c8d04fbf8ab63efa7f2d04b1fc94e96a97848ca747167ca139506a2f306dc7f48f430e0e4e92393c3c30d121c9a875c0e3098643ac2e783b30fd21cd47a187c90d0245e2875c4c30b9e43ac3f447278fd23d0c7f487250e4e160c9d14d15852a34524c8c99100ce2e42ad3c60d2b4300f410d5011a022067a28ac5152b4156961f383e30925568e380871aa8571154a1555a1a226124aacfc3c317d943ae3e48f4301c607640eb853121d5532ea658a48a82f137ca0b50d587d643523a5c0390e9506ae2b99299035556762cf9056ab371164059520589fe4812901d20306c1566626a8326824302d409055978c6e1ac2acac493091e11542784e7b9d9e39ec1448e98a81b07e4a06559388aa12aaac8cf090e3553c622a94f1095d563e382958d8cd61c6a82ec5c120b9562e26180e322fb1f247a185830afe45f2ac4c3ff0a3145ee071917aab071a0435a5179ab06130c8bc558581c65612872c6cb0d9e4392ac3c067223156168bc95838a62127a88ac0e122295606335957f860e1ae281ed03d0df955f636886fca3e306dc8f8557b88aa135c8d6557980ce047aabbc4c30b3a172c3f48f430f9255d2813c5f70e1e409aabac44f2ae7038c8be45758f023d0c3e687e90ae947c607091f0aae30ddc5ba53cf8c6e4f3aaabd557105946e62d091b926b140ee81d850caadf2af41b68a9aaadb021c0d250258a8a063c812556b85f642027eacfd51ddd4fee2a693fb007e110aa58d4b10fd1460e29e9182aad31bf41a481c8aacf05742865565877a305aab1c3bd2115558605380daaabf0674216555d81120c445f7555ba00e147c2b58f54aab30ffc28f55578f360e02aaac6110811554e1468dccaaa3017c215554fa6e204daaa6c30507a9552e14b8de28ef71dec1ea50b18c6e42c2877c51921de401a719c1691c65552609b814109be0422aa3c36b157155162b9817107f554ee8269006aa674b2435b552d8d92534a1e9c3d31bb1440637c86b8a09707e40fb839697df13945f74323864654b49a8874097170f0c0eb43238052309c8808741005254b4a9986d1064653ac5c543238ae216a42748087034a15640a9904b0faa2084191953a971754cc2ac86d12a5a16a488080290cd22e2c8c881532766412aaa1c2051bd92e2e3688649171618e470e942f1c31544ea89903eaa83030469c47b98f724262a96d52d00522922a67c6fd299e2042a9fd0c120f554f605a81ccaa77309ca018be0aa7318443078ffeaa6b00dc0bc552d80521d04a9695350366411c7fd85691855483625e840b01de4832a9bd4bb0c0e548aa9ad52d0366411ca99c029185644063a080291e8e12c427484e12a6230946138637220230a2a98c669184d52c63e494b0aa5f184433b552d80522b2aa95c20506220b1a880c44f08164402a94c66b1bed4546a9388ff22a215daa93c5ad0cde23fca92d0590e353e4e26d8f92a41f483c91755238bca19daa8bc4cf09823152a89c54d27f5540e41794ff8f621bf2836c5e303e617d483654c38cae0e627e0d0f71f825452a2fc66b1d9d4fbe4128ffd2a394f862f88676a41b0ef4345920ca7a31fec249537d89ca0fcc24652c5904a3ff42e45257862a0f7280bc59f202d475631b8c36a3770c4c1ee5197900a1aca8cac6d129d5457e1b98a96a11316a48af506d8dba0d9a7e5c63713ed38ce0df8e329c1746542464ded810a0c440d6826f04ce063c91349bd80fe24260b781a49207492c77a490189ce3d1a47fc5ab0182072a439c039014a0a8c9be827c901f530c0eb47c38b4a1e563688ff28e9b050c3a647638bc2007a295c6db07fa147a158c45509b61242101c5fb040503a6a6787ea80530f443a080e9005214ac2b882b115921b442d28ff3103620947a187d91fb2495ca2f473d86e62a62158c0e9005214ac2b882b10e7a1d8c2d885d709b21f0c0db83b715a2545c4b1476381d21d8c158852b01d21e5456947c3805203a4564473d8e7a1d8e7a38ad28e7b13a49a880430e7a03b62d48c3c81d300a42d6852b0ae20ac407490bf0b624d442eb84b109b203b436887630ab21b440d9909302a6) (q (ReplayFast.packedGroup 6 0x10496c562f9bb658b61ed8deeac5743e42a85629862a021409b5263881612fc24f450b8b5a498a0c2c15d0a1501160228185033d57ae3689106a18740b41e6870d0a9e57ac0f24775a1861c6a236c7750ef21ef4413871b0e2e15fc23655678b4e559a878c7d50b0643c2b13c02f011e589600680d4a27f0fa489f51559e864552b11c5b109b21232a05c5a702ba071a8aed15d02a6067c37c819a971703845c551c3877e20b43cd940a9f1704742e745858e0a13d43688585104a3e2a25cc1b3017a12e48e153a7a74e1dbaa6ac2731b994b2e10292caa6fb1b2485d50c9830206a21fbd0c92bd905261fb85930b1613947d3937d25da0524ae080c729aa05b21fbc5930b1613941fb80cd09194b7623d92dcac43128434c561fac3e0ef41df8b0eac3f2c0c1e18b889eb7185c1cb83551eb555d60c69574a91b185ca46561d837a1c341e6839ca96b08849b794b4ac37181c33a5619878640ac77d91d2ac2f022c78b50c58c724312b0ac10d033d584e277851709e1584605180d49d630ce4758560f8022005c081560d83f207dc1d0560b8c9209940d2506f81ca41bab04c30113812636014897886130c245db8303060e2632b03cd01021a332ab02c3b9076a2cd240cc18f1031497692e8daa9c570a3c71555238bb6548a92ecdcb0516340292dd4452225409636889c09de31b443698b2e8cff120433f4e4d8316409271bce371de23afc34e8ec09c6f3b0c76486a91d9938b6716925d24b639aa716ce371c9a0a2471656038da2437c8609514ab87022cae15601848a08e471355ff84c2407a965c30f273209a402792caabfb01d40409437803e3de4a1b508f8b4e423aafdc4c50ae93ba630082971dd11bde2b184bf214e1bdc84c55e38d0e578c8a655f98d0e131438090f30ffe57de3e48fe9205e14bc39055118b625442ac6c5ad2b19449e2ed9126abeb428c7e193d8abe70ef42d68705036a42cc3be87710f363f6c9178381051e1c6aaf8c2ef07520f72af7c7992bd94b8678492e09c9f187c7278694a423056c908540b836a502aaf6c705281506be38281ae87771bac1dd4feb8abe3faaaf5c0ad0e6955d62b89555ab7a4cfc0f1479f8e0a1e7a954c18f00ea3c5a83ccffd0fc13d6640f90ee9d5f16bc40f947a81930324068801e93bb12d497090790fd10f4e1e98dee93231ccc34c43499b020d246fd495592aa2644035806513b925564aa8a709c9f17743224e419bde0df46e6431785060c5a6ccc60d1eb10896112822300b215421a5c34b1bca4aa46a7434b86960b641758dbc8697350c1698d3e8687034c05181e0868300340028090867f0cfc6c58e4f0686390219fc33f1b320d046d0433f86960cfc75755498222340235dc00d000a02320f8c6bb03e117ee2fd8200a80f15cc7c1801f00ea110a9eec66905fe501a9e6c04b25454f2e0c681ad279a04ac0dc81e0a74f1f247a181b32ae94e7627093dca71f063c07a81e0a5db021c2b985b307e63e9c2729545088605ac7c180c7223d46d60d491b5034942461ab8eea88b740d422d84ae9f73003c00a810297df1c3439c4b97972e1f4c5cd48838292070a204d4531f31025e18980871e2e062c204818f1f724ea49b881372b86069404b8bef2a920014055817d07520af4161820f2aaa514c4414fb9810e069478b818b012e15ccaa18ded188b081c0be49b38cd22c2244cc6d72121102604b808706262fbc2f185eb0012229c2048883810e19149d34097810e0c4c04b88a72a1e220c44c48a783e607d4133489983e607d42f585e3118619141174883810e570c04b8087062607cc0fa85eb0bc615cc78b81a504ce15340a98645089208bc25888a71cb2221204bd50f010e0c4c5f789b3002617a400c85ef273a4f2c2588f17034a570c8c1818102a64ed44798589122a22b439c95490d2e02d439a83b3188a22440db8883112e025c44c49b3810e435c4d99371031e40fa622c5a126b21dc43f585ce9367021c189814109be13a4258813701be2fbc78b81a52b8606040b988f31366311272cc55f0b4239648cf49b393660ef45648c211e17157c88449b39e1616b44d94c4596762cf459193810ea6500a4d9cf0b036626cc6228097187d3c2e5688acf159206dc04b49b383664e3a479c3a528c523a68ce811da612047241fcfb929a5189e313853d0e6e06341e581e3107e23d4479933e907f20fc313855f0b5a466c0a985cd11cb3c2c84a483f8c4e14f40c683cb03c6221c444933e8c4f189c55c483d8abe18dc2e48817902e1bf2313c73717d620f431383cb031a078c472883f01f22fa4a128be721be13044128ffd23f120fe2d6883f13661b4486f88251ffa4cfc2e48573135923962af80df2a0e1fac3fa84d50ee21d7c84a8153034a0c047d9483d8c4e1cdcaf588f28c4f06341e581e30b2a1cd42c7858b1f524a4439b85c50ada069c2a884a51ece189c7c185e30be217d4479888711d21b7c976855f0982145c41e95df11c957aeada88eca67f06b40d4804b00624cfa3b1c1f30ec60862af4c0330c1a0862af3c50309fa05f299cc707077e4ce2af2c7350e71069e2b68171034d578e819849eabc303340a055df8b5202f472c922ea91b0d7ca4655dd808a0084086806cabb7498401e945b04320b0c2ee95d981560a0299bc0050205345699b8d14abaf149c298842aa70f) (ReplayFast.packedGroup 6 0x198c2b5892b08160ddc45e8c9904fe235414a828f19461bd40cc87dc99330ea479349dd9fb61dc42d081b50e0a48bc4ee871b08ca32628c7c5a10abe172c3f58fdb0ee20f8c1f387052bbe48bc43b871b016a16cc8c7569fab6a2442b4ecd3f2d37350416f8d4ead330f2c80948bb8c6e18e445d569781c6108c42552ab87c64df428e4c7d8e0a1ea636890b48f2b23f4005801d0032004c3ca87a927ed1e569558795277624523cad2ab11fa242c3ca8847122a5a5400585ef0032178418684c52d2631f448356958016007400c801327ed5a4e2b783e300160f9c1f280190b62138c24684410886122c06993c704ca0aec7484c7d8b5a06d423080bd0cd247dc06a867518f95a469c993bf2b33054c3648fb59f6a437a3cad2ab11fa1e54acc85a10fc21fac3b88ff902a61fd43d58fdb2d2242bc4e0569187c615ac28e86c921bd56662af889d107256643f58fdb27b2167c7f986c90a2e225a3cac90b0b3613042e787eb1fb61e52b47c7e10fea1eac85747a98f521f82955c741293e23f448583e300160074b4796930a0a4e4c9df817706be0d7419b969106ea06d41f182311c963aec65785ad005a18141b991f725560fc2b49d49f0be6178436e8375046221ec3688e1cad230dd4429568facfa5a3a8fbc7050b72113c8fb568f920a158c31b89110ae216fc005801d0032004c38286d10b4a42d43738029280206349f853aba75621527a9c5ad0e0a0f8c1f390df0e361b443318f5312755a362d993b490531bac383855f10515a2e3688928ad130574b0156878e0e4512b42d39324aa4efa906c1b7241942d638c8fdb216935de3458d76a30f13142b186370816461ab41c10303c14eae0338065117536269d5833d1b115a0644b9351107159fe0a98fc0a40b17140de9204abd7157caf5567d8b5e4ed2b3dc3a924654bce2b692f2a757362419d93aaacf317a40099678abd3098caf45553aaa636bab3cc3150445484e0d992129f7b0f0c7de5579819a01f40a0411d823a172a984d3092af159be0c1966e93cf030405d89e6a34f3d8c80150bd807a0d641094f179e2e15cc85e4efb9fc6056c8d3445389aa3bea206c40b081a114aabec5570c6e55f28c3d187213132fe0878cbea66f05f40019336a27743dc368913aa0a305cc82856779b02067466656758d8a0cc2913c267244e09bab2fc2271e7157e634395f6aa0b2edc1ba89eea983102c83754b3899a597a961c40b097a1a1c9619134a7f7158c87d53918d323852857c2fd215d455e3319156a5e705cc28e50fd81c24422817c40b09660bfc34594b321fa40ba710c737176d118e2318bb9217e4bcc89c867b27222abc4af8669099a384c39b85d31c422ada9c8d0bf2272036433d9391133e19a48438d08a72342fcb3a52f3aa0a2ee4231939125e63fb458953919772118c85f92f327224fec4ba89a51f560eb48ed53fba17e4bcc9c880d9217e19ec7e78aaaa7232edc5ea8b19133e3eac1d6830d06363762979c029176d49a69798dea93431c0437584b7089e453434389a122cd488e07183c1036e2e2caf1853103b544e6a879138a3ef49a49ec5139a17e15c42748087035a4fec0d2510f90364f627f6c18d207d3f369f489a1a98220b2231ca2508c6268276fc0371fda05e24d0c375176d118e5dc8aab1f9a16ac85f867b08c61cdc33489a114661c043758edf01b2251405e84cd239a34e426e8a2c9dbf19a4274939d145a12dc70949a1a17e19ec39b89a109d2543c9ce8699178619a4b39868917ae12dc76f49a18cd242fc06c9031134a59cc4e085af22da4f944d04fe78d1244da7e6d0bf1775388637586690e0216a42b793e50bae3cac55884b112be36168a6844f0d0e4734afc8831021e44e2231caab144a3f3491190bf036647dc39b867b17aa19a44d284e92a1e384c5ee815d221e1b446c284631fce38828fbd0bf0e6e19ec9c88bd49f9b3f3485c89752a1e59cc58e4fcda17e47dc7e65675977619ec9c8c6692b513f3608580d927222c6433d8fccace705743e9567183664e9e9d3905e807f00fc88e81a4a2c312fc8b05253a5aa494ab37c56500ce4582b36c637162d59ae0fa81f304d159a62d39070ab933dacae455a9821656a2b2fc1b301c2597ab33c01d001605dca3d4fad8366467c7d681d4a1231b0484856659b8a091c6d3530586b64c12b31d37519a11da63b4819ea29700c48a5566181c22662b2fc301017a203a0cac013003a0654a004ce5ac023392b2ec1d30fd2149c2e5565b82a655b2201ce5d1aca0b74735403f807e100ab2cc2fb1bc1595e110936d043e17a40018f18acab006400e81c32409594e3289112aca3572c08250e188f64382b27c6f91bc1593623d80d8ac9705f40bb96498ada3ffab23c08f2c8b0034069564382660c6ab1dd63b1a05554eaa98df6846b00cc11a51df806a477ab20cdcd051636bab1fd63f017e030449f563f92a202ec4fc563d9c421be470c563b9bee0a3c6e64da98da6258267fcda919fe0a1467d4da985220a1c6d45639850e3732b1bc2830cf558d614180d8ac670d6c92951e3a3c60a541478dcaa3c7374c1438de28ef706cc2d0877aa2e73d3428e502ba0ae3ed682c90949df716840da80bb1f6a173a5c5c785106a1e043e680e322e50fbe5c58efb2055018e30283ef23c607fa000c063000158c640c936aa5b3))))) (q (q (q (ReplayFast.packedGroup 6 0x4e9c43b449f87c64efc48886d10e6e242c2f785e90d261a2c71141d98bde1784409410987c6127c45081090d921b449df889c8213461c27f890b0332455c084849f114212ec29a80ef03b1126e36f83a307b9076644b88950966102c4298183089e0f8c00c877f09361f543e891230f0a22740e981d927264efcb3381b10766326229ac109112e242c27f88950966102c0cc849f114212ec42981830ace07442dc800b0032004c0808839011e038c033877f0dee31dc29a44ff893e228408488970332074448585ef003217840098675277619a4080883901c6353225dc8970bde17cc2f0967d09761b7433a944889770f8c36486d30da22224979889c893f242c0848199112e157ca58943a8213455c0cc81d112160f9c27f801900262294450849f10a654740c187e91e86042408088391e4e47a464085b303622fbc2cb4109914a228448584c1114a22840cc849f03a2242c00c801309762254272810901de352225dd51d0fd21f247a1885303063c6a24fc8a51142167c0cc890b001617cc00e80190bc2004cb4686dd11361b4479393b7112a12ec9a087e90fd61f247ed80ef112a102c24f849b0afe1c54994949f0d423b745f88d789e4f004c00c801d0016226c36885f30bc21b740cc81d11216040441c8cbb81c63542452c461230e066448588a52d0242fc39b80e3231522968c38199121617bc2f488530ace060c39b88a50d261c048a28cbb106220cc9dd87cd1f6e20e42628f26a31f1a1c49b5163897e458a8c3c89322f700a40cc4f27a2f620e265dd49f0b724ca445288950d0e1bac20587cb197614d246ac18301de3c2a0ccc19911aa23e249ec36f11e9235679388d5037a0064009893d2466461a8c5c8a5112a1a1c8c75187a402461c473493da402242c46a9187231614fc7fd93bb25a61a2c49e892721fe249249ec5f30bc20f1c49e86dd24de4f24711526fa93e0e8c92b88bb1c3548ce081928ca40353d446a918b0a9e17bc2f483cd2a01462e46a918723163fdc473518f881644dc41887cd097a127a8c5d18706ea219a8c3c8d50b8a06348c38f270ae25292793cf271229461e46a8fab11aa063479385c5033217bc2f089210ae2500498985e9031a17142b894a28f971f2c41792c29e4f235479394bea2af066447c4f2783323c9c47c510f9ffe0d7c28c510786a60d5428f5071a95205dc28f501b9a2a2d8a7a9c3db2c3a1ce2793c3c72036171c69cc5ef0bd2540439c493d837a3fdc29f83c707c617bc00c8933074624f2651c3e307ca11040958446993b1b44488493d93ba326449e851899330e8c1ab91bb247527761d183e30bde00647ff893da56a46ec13e493387c6002c00e817729521472496c15d220d239e436837511f9236680688d78a9e40b246ac00b003a006400993f090274ef446c881290774eac41d48bd8366075a05fc0bf1a71213e39b89268933167424c481387c60f9c27385b109191f963f287ea8aeb060c0d992008a4706f494644c38b4206cc26180e30a4615d4b2e419983325a523cac5a120e1066640985a112161e542af84c10b961fac7ed87710bd217840cc87052b1e567486f86d10e36235c4788663075248bc05a92330c8a468c49641999216204c3ca88bd0b42157c26085cb0fd63f6c2e385ef0bd2178442786752b1e56749ec88d511ce21dc1d4819906260c3c34b84ef0c8a38da497c30f07b9213e26085b30b42157c2e587eb1fb606d4382958f109e463c38d885b106e198c06795a4917b204c45e968d2d3d24b6ada88c0917b242c409892d10261684485855f0982172c3f58771117924b62d0855f0982172c3f583e313ba56d449948bd8ada16840da81c902a64aaa427cfe312561faa409c8130f2a242c005801d0032004c427892d117a159c497889b0e6e0f8c9df86c90b5e15a445286eb229a20bc3d885d722da1bf444b84e3265124be485884f125e1cdc3ca492f8e0a06d41f196910b5a16e449e914d134220b449985b1125524b62dc967d113a06d42d68737127a1a1c8a689a1105e20c449990a70f9a20149a890bf1382461c49648bd87c621ecb488852909f1e54485884f0e0a1b4445e885321be206c7f491450e6e220245ec5050be6178436e86d10f2a242c2f785e92d121cdc45e484f8b4a14142f985e10f2a1b74485884f0e6e1b4448585ef0bd222f634988a50d0e388a427c6d10e0a17cc2b884f50b7e0dec2f781b521be47dc40d8fe9228a1cdc3898937294a16c40c696549027242c34588a10b5a1c1440981b5121616e4427893b2d1a24d425b94af221d213e45085ad102606d448584f50ab21b44b0191f721be054c49a881b104a208c7a187c90f762014427930f127224bc8c5909891671b4449d484fa76e213c2629585218a22ccae188c49027242c45e887d11420f8c1f387052d1224ec2d98813193220943bb922f212a02d40a992b10919326645085ad0e0a1c647a986c92c25204e1f183e70bde1784409848b091a23660678676902716b425884e5293e4c3c4978813019e120493788d89027102c1f183e70926198c38d881b10461f244028812925716b41f183e70ee23f6c0e591570e3522f645081b50bde178449a85ab0cea19a464e91f6833316843f5877120c23f6c3f4855f06f616e41f185ef0032239c38290bb2b6a48bc84a86c90e3624cc05a81530a3a) (ReplayFast.packedGroup 6 0x3da42d687090e1a165437f85891fba3fc4b4c8737169a1b4c0d98719104a1ddc3ec907b18c241347584ff19fba1c341b7873714c13f7637f90669ed31c347b48ac89ed70db454c4f6995723da47b54fd98b961fac7ed959c9ee33204a8e4f6ba4d62b527b4c7370e9a2b2a79bc36f15713cce2ca858903c64a4429f92b69e4f182c3048ffe8fc74c243f14f1b800e02423f1c5a10fc53a267ee871a8e9b1c341b583d107561c3474483b517bd050e0a180230e9a07c277dc40b0c76499a76ec5691f213ac62b68f909d5f16b437f85890ee23f6c0e490ad0e313a263968dee9cd74e9433d4e5f8cd22c62718c4d908aa45048684e298cd24e2c9ec4e25836a47da704cbd70d0e2f72154c2a90fbd1e3628084fd0db91d963b2878c9b7709a429a8b629b17140427e8f328c8f106c3234d798836192229bc5450a6e06b2015c7870f5e00aa6bbc13502620b026a6c60b08852ebe3688bae9a73194434b4d25806e579a690c031171514e629b85389a2f3a54692828f1cd5343e6878291052a0a1c7184d0f9a1e345c1428d209a1f0a241498d0e99ff0a0c18d4cfb9eaa52347ff4ce7868e3ac265dc1b307df1c041f74ca386e62c0264ec5db0bba1a5264cc013003203fa640cff123e131de7448d8b068e36825f8c00f002a03fa1c8c39127412e2e0a58178864f0c9c2cf959093bb33fc92e493d837a47aa49dc6d1224524e631b8cd2926f0bfc18088489263132caef487d898e21f242ac30110a91e160168784925b1554496491189ca55e2031c02d00c506162ad8184921715a475743f18c0a0fc2482c2a51ee123c6328900291d3049c96e48e78246524a46ec55b2acd21d643a810091ab4eb408048bb8552530a452c2b92615117e058845e913b42dc08048979ed217947c448898ac6561a440c30f284121f62ac90d490f7156481d48778b7252ba03bc00300ed2156072940490a31704a78484d83823cda2d1c5a322090fc601683f08e431c84819926290971adc96491f8906f491411380591ed50fde1de83f6906b132c47447bd8b561ef42c0857f2a4a42723dec5ab017a11ac8a987bd0b06208c38d4817817a16a43b88fdb213a07142c18153107d20560d995209027063499d80f08fa300bc8d947aba60a45ca3c2c605251e07fa3bfc293052a33ea37bc23f1b4d1a6e2d995888abb157434d824d0496339a2aec233047608e467545358a6a08b4119823b1c7514d629a823f048e397a29ace25049a38a228ac5c50b2e15140f144ef83ee001400c80ab1e31111e9eb84468987384c2328e0889734cb4259c4b30d421a9470c44b39bc61a746f0449f8a3a16d2223c1e5037609e21eac3d51b920b3c6dd43d585a60b246ea43b7878e03e494d42f186ea0bc4b4789c085e329440da85a1121a243c1788b3f0fc21fa43f58f430ee23f641db8ff90396061c0c4809900461d143b0836b02cd0bc60da85a1031a0ed481f8c350aba17343f587f50ee21eac0e583d5016a0bbc17e82f105ee27045df8b79010a04dca7180f5040a489a0ccc4e727c506560be801f031e201a084c5a7017205840e34101832a52fc0ca810122f6239a080c91512160664084819503a217cc00c85e1002659f436e83230202111c49488490da232ea223c323108e16b425c8907064617cc2f0967d0dba13141869693293e244448286d129d106562598195093e455c2f785e90bc20f2426184470746518c92b96792752191445d86971c3637141748e00888f065408484470332242ca5483e311ba3f5426089111cb215b440a44c38212111c8ab81950332242c3f087ed0f621fac7ed87e90b42157c38681b3108e130cabb90eb2b161b9c483903d2d1a3272223c49f1229065624f810922ae065464e85f3249a178436e844709de17842f4864510aa18e470e44478bde111c1d1800b003a05e492685f30bc21b741b482050cee13bca2f885a89df24444968914888f49349e4844709de24ec47885a11df513be496893c888f21f443d8fd510bd08c61028f34832b127c8ab83e300160f9c2f783e500320654118856b12660e8c22393c728c60c3c13280d3088613bc95896130b661452223d1570ad624cc1d1849f07c6002c1f385ef07ca006400984470882023427792b12c2616cca31830f01a61452118c19903a2004c00c810112160f8c005808f293e13c41188cd11c223524b4b8e088463242c2608938832b455c29a83a309660f240ca9257278d065625985c3033207441f183e50bd2004c118856b2772328c22381350112088c0ca872f069508c68ab853509660f2424f82311a7214f44ee461d82aa1872118c90b0332455c084849f04620f24364810922ae34e437389150abe205c3f04231a61e23541184535a2ae12cc1e4849f126614f469c44b38e72127e48585ef0be617a42f0849f0dba12cca8781d90e6e527c349868b0bc217bc33a8e1f265a0c4c9e244b38be6178424f83e30dba4e4c0a9967d0d92066408481d1121617bc00c85e90026040439b8693096614d407184c51aed14d641b90b910a113fe0c19618896704240cc81b3121612c425984e309fe212c42885630c6e1f2c37594fe89ff12ec49888810ac6458a25dc0e32bc62e2c29891e8896712c408481990366242c2598183097647a4b388785231e24dc41a9136897716e442688510b5a2682259c1b3106e)) (q (ReplayFast.packedGroup 6 0xfc42ab8fd68dff0f6c3f886c10d9243d418786ff072a2a5c6d783451e9e16b438c80b5104a1ddc0e24f4f87b64afc16247f1a1ea0f6c18783971bde0a8414e829f252649247a79363209e1c347cd87f107353d3e1ed90f5072e0a74949815306260c3c7a7839b0362455439b8b7b16ea26248ce87eb0ee2417c54b515789aa13244c7515587b60c3c8a9d3631bdd3d3e1ed8def0e1a4d8a413d15306923d3c0038826a2a700f4a4282198bbe086287ac30f16ca0c3cb168b6f20e21cdc9358b7a8f3f06d43cf507196de0efc5be4939972a019c49c4e3b858e0af43079456849709141258e3a9183060c7f1910923721fb4086920a917f2a5c8548b7b117e2dbc0c683cb03ce41c431348bf96de063482883cb03ce5a640dc81bb0e0a43d48bf81a902a63f4c018804b118222fc00f50f5831a41442d683cb2d32165429e85730e6a1a0485d86d11722093c2e484cf0fd61fbc7ed880528ba1adcaf88b62a16f058c28650ada72a2a82854ca9716f62dbc854951d217656d43f58b790ee24254a8e87ed214e1b242af90d516ea145c2d98b730a361eb450c50a9a15a42a45bd50ad96ca2dbc54b8b010b5a415c40d8fe9283e2df439b836b16e142a65b290718abe1b4c9d18b6ea0c315cc869503b8c9215cc043903f2306153439a861f0c8a17746a684df0d2d40ce7dc9336a05719a42d493c2a0031334334832e9edb000c18a820b244d3da62c9858b019a136c07c848d006a04e27a5c45521511c0e97b81a48c9b1c0c326871a9e67451c83f86b090fb463443e4eaf8e1a0e8271ecd0f1c7a39bc1458d2698c318dc26986b68d4f1a7c3538de2982305ec5c58362981309f48f9827b0382165a1ccc3991e952e762a7853d026a06b2598d6052aca2cda58fc27b109a09f249ec4d5172612fc5ce492b82da3e9a477c5ad21e923ae9df900129a5236e7ed87490e32113436484930ece0da2431c3cd1279209e1aa94328bff17fc01383ec8eeb02ac081470b9bbe334408b8d068c373cec5b84615824a4a8a2fec5b320b9130e2618d06856f184c15b8f6c865f16042c1877508d50b660da8a5c82b70f2ca0d41558db6401a000c00111b640ac000815b1ed231840aa873712250556908886280033da4000815518c216b4413906082ab056c39b8001205631849358a5280030b640ad8737205631847b485ad0e121c2c2c886ff0b120cbc30a80011482157c36895cf253900060da85ad0ac23f8c86a87eb0fda1fd460487711fb6429c3af892b0392072c3ca8ff30e36055405a85fd0d96198c332849309220fa42588001180618dcaaf4001896223ac47784e507ea135c4e085f7181a0c0405b861b01ca000408f461594865a24608432f82b642b416c815b07963da463081b50b2a0cbc30a9231206526b60a989ad099e56ba30ac589205641c40ad83cb18c21c242ca8591128e4b7c2af81e31e66435429f92bf0dbe185451e92a509250cbe1e581b50b2a48c475742d98e5a0cbc8158c610e161c3458f8a070e560b6258fc72d065e056c7b48c61036a16b4385870d0dfe1624395873705b22cc42b3968921aa3eeca8e8b2f16561b243f587ed0a2e1dc48538b2903921eb626795b085b30ef416c8dda86670ef459142d99c0a0b3c16c8dcf2bb2351a197c15b07b61cb458f832f05420cca21dc2db1b7d0cce3958def1bf20b8c6e6432f82b60cbc199902b1ed231840da87090b121eb439587371bee37e48a98dfb0df237d4324869f1be610ec21a903b1ffe42da8a9c6df0c121a746fa47ad963e454c81587090e161c348aa9413058a0a043d68be1252545566fd8349290a0cf46f45153963e1c2438680b5055a454c3649237290a31da8a9cf6918c245260da85ad29f2437a604cc09208e28f258fc3332056056c7b48c61163e1c34385827b29aa318258fd14922822c449088737163d45265029141877a37ba896c569256d448e0ce8a22865f1c34385815b061e09ec6308709065e3902199c15b18c21c24385870d0b2a0f2c1ed929103ca0ccc8914d4d9a9a1922891d5d91c8339046f45105a366000c9515071803a002c1f19070a1d7000c8a450b7a16e06d482383bd2116304285bca432b6a29027d7c1b51f5e47c281ec9c303024622815cf6918c2056c81e90b70b121cdc38490eb20563ac2875cc4902c6580a85bcc6124d640f2757c4d51d5d41362e48b38a07b3da4630815b0e5a42dc81e83bd2099433e32484b8a09b162439b85952d3206d42af904d219e42ec3648fff21aa2cac1f98b29099e40ea86ac4c925c24f62867d5b5165d41362d685730ada2ca4778904ca07b1cac0da86ff1f7658bc70294250d4e40f285bc15b215b1cdc5f5509dab1e57bc40d504da58a437a81ec56d1d5f16b42e78eaf0fd540ae2d68153205540ee37f8b3126ae3eec3f58eaf1de140ce757928a9d6f05fc3ca4be1800a44b2536d41329011d369c790ce82b71c341d58f6918c21d340ad8be10e5a16b438485950b12404c369905727a620943bb909502a63ac43708b57077a3ada0adcf6918c206d42d6874d0dfe29b4819815b104e0722819ca6d1ed231843a687090b1216b482b93d3104a1ddc830909514d6054c76e4a6d8e9a2f820adc15b20ce29b2413c779104e415a7f8c5ad213a19a405e87c698c31d34630870d182d31863868c6117bd3f768aa876e98c3) (ReplayFast.packedGroup 6 0x5cc82881a5281a062c45c82a1117e1c34afe42a1829e02340b981a50ada1f1400b873706260c3c8da802f006a1a6c279878509862dd2046c7c507b21cdc0a783a906260c3c177808d0e1a0a845bd8fab16f23bbc3f788052bd6054c0d2919b068246c4a48868105b610160708d4485b73cb483b42a19172412c71992a92bfa06948258e3302a605bc15088c5286d0a86af58b78811b1cdc45f40178e6e0f640a783a906260c3c1778663055e005c046836902a60a848c1817305b6264caf589c085b705cc0a9840516f65474af587ef170a20148d884d52b050a860a783a9055e02341b480170542198c39b8313061e0bbc3e282db080b10140a98705154a16b4a929094880b1c142cf951d0fd61fbc7ed88050e2a1be426a86b885b7054c33182db080a14445c38a1b0d021a2c26a8eed2bd62e0c3f58b852af615ac2048b81153244fc8bb4405ac3a28645bd85671602230454b42db8c920b6c66c86f919a50b6e33182db00ce2dca16dca21143a167c9e7408d802e0a84331873707b2053c1d48313061e0bbc364860f011a1a049a484050f8a1c240fc86c106ae1b747d386bb0a2258749b782db107647845858105256224f46a442db999e332416d8cc68d7759dc35d4709872e3904288c7f1170d10160d28357072e22fa046c60f002e0f640a784a50dba02341fdc17303490236187814f07b21cdc00b860f0f1a144415082b3055e0ea418987c5011a0d5c1cb8e4116dd023630784a50dba1b24a0687090e1a58748d892b5073a14f42a7854b0de206c428c8f9907c60fa42fb8671011a0fec2248f790962017406f84051602074c0c18a18880b1df47a187a31fb61fa49ab90891731023620284f30f0a3b840464709a7e64a4485445118c1e129436e82af029e4d6c1d4830f296a51f410f870d0a22003c9f946bba1762882046ccd11a0e04346a44017861e4d9c046860f07b2005c25286dd05420abc0a783a906260c3c38486bb02e641448cd818b23624fca35dc7370d76512ca488007190d24ae0258105020606ec80986ba8e1306843848dc105da34fa384c1a105d65a72252c7090d7a1cd2046c01705420acc157873707b2053c9ad83a906260c3c1b48363029600c40fc808d0a7a150c2a587290dde51f498d961d256a0e744268593292212bc08081a1094a05ccafe84f11c1627646ff82e91b8512960a783a905420abc159830f26b6150c29e947d06c60da418987c51716584c2528cfd1a7e04446e144a585d6351c16d8d40834337546e482dd1a9d02368d887350e124c6a00bc2a1055e0f640a7935b07520c4c187872f0e56023400b83690346068425288190aa24dac20890cb1a711296280858f073a4c6a00bc14f05660c3c18983a926b60abc150808d07b21944395872f0e6e4994307878d094a005c4958f031912068cb184c89a71a15b42d98c8892571a5c49585e70dba15b42d981731913207c8da4017802a005c00c845906823c44afe90a8894b0f641878313029e0ea49ad82af05420234395872f094a005400b801901520d04afe96990ae64fcc9aa90cb0209129602583d90e5e1cdca48810325223d4c0c684a527e6068c2a8408d8ca21cbc39b83d9012a1aec04692650c1e24ac781949128964a44643cf5300624fca495c1010d2e179c2f584110dba24ac0268f7e811b1aec04a836906c6052c01881f91f0602340268f7f26292c261ec814f075237ba413ce010df2381a3f8c4d519c50fb63f883ed0e3e209c85f86891bf2263e64e878b12731a6464e920690df19a4ab848278fe20fb404a8649104e334c31b8b72904f25540ce87d287db0fb439b882687db42fc39b8ba117360fb436884cd10aa2e7c26e886e8eb71a2c3ad47f185de1cdc7a387f1104e42fc26e8b9b10aa2e7a413c0950c9224e23f8c689226e1a247a384b11062201480c86370fe243cc5ba47f1a17e2dca3e2c313061e26223c2c4d509a62e4a289d5750ae2004c005810122fe144c2eb477382f61b841a4465b8b22196c80a8f8d1e9d196e41385919bd20ce419e833b1bf636bca468d80829f0f640a7451389ba02420a7c30f029e2d92251c6d30e021a2489a85ad27810ff6334898e83ff0e5c93e839c829f43d41ed830f029e4a440ff829d072e4d3c1fe41ffa1ea053c1ed830f037a4a4418990151e9e4d3c8b5904f07360a8414f85911a063df454b849303fd0fb63348b9a83ff262405e8b74829f43d41ed830f0fe20ff47748f4f029e144c370414f861e0f6c87a87f107fa053c7748f4f0cb6052c0a98def0d920c4c1418ead05420a7c13a83950726340c0ff94db07da35142518973017a2a02251c3c301c2257405e89950e6e264c8ab8e5887db0fb454f41ff9e9e054c0ff8c871912369c2cb845f05ce0ba469e84a31b7107fe6f88df703fe11943c38a9f16121e143d781b30ee61f12756c30f07b637bc6e682e31bf20b6c6df8ead05c235127a7cdaf068a3602774c30f07b61bfc1fec349202a052c14e87fb007a4ad4b25414fa1ea0f6c187814f202a0ab4157829d0ff63ba495a915b0739053e1fe87f1029e4d3a774c5930b160ab49e843fda1ea0f6c1fe86ff853a3d6a1fec7f10d8243d41ed83130dfe0e74150829f22aa1cdc37086df09fa16cc1fe905d091e424495843ed9b5e340c6fb83451dd200943008d810f0e3df43d78df107da))) (q (q (ReplayFast.packedGroup 6 0x177434995392a1e240c8674a6da2da2dd2481c5af1e8e24042b4950f062a29b45d68903186623ac2ed8f27062a503a619cbad0db651e4a374903aa1e15a42d7890114da2eb418a87371e8e138425884fd0b7e4e4c9df86c90db20d74a3783dd026204ac1d98e3b0cf6345448193550a4630cc5e185ad0e021a24392882d1fb61c5486f8669178d240e668890304d130ce55b8aaf08ce2ac25d6cf55221d29b6a8785af062a30047a384e1120215a427e85bf103a30cca3d8c872a1e24042b485af18620c5440e8c3328f62e146008f4709c213f42df813114da2f84ae08bad191235dc22f8f6f05012eb62d78b851e8e12c439b877f17562ecc2338bac99a357247d186f294db3d1ca8789010ad216bc18a881d186651ec60084e109fa16fc5364c8784de29b67aa8c8714d9300648085692a1e010c40e8c01062a3342600d50f12021cdc2d78f4709c230c40218b85103a15a45e58b6d0b7612c46718b8d1802301c37587010f961a1c20595ac8af715ec8b34ce3aa1e240439b85af1e8e13846188043170a20742b48bcb16da45b45f34b6d981e49cc6058c0516da19a42b18e57047e09143db4c3b82e2410a619d2d522c930c66738ce30da63d1c27084b11202543c61d8637186645b46184c3b8dd61c047998687187616a438a88210f621bf42b18c3299cf338c37586d32a1e24047a384e10cd230c461d85630c6e53fc3e54ce38e6e338c1b68b7c99c7543c4808337103a1cdc2b4831506de2954668d189010a063c137826d2b7229b240ec5af0ad246fc79388ea8f7f207441644678d0e1c042d48669089e57dc3df881b08cd325e22f859699130c544808c890b5e543c5c28f4709c213f42df83a5057e117c1c883dc99133d1c27085af0ad2543c27e85bf1eaa4b545369393190f4efc2f686bf03d52f2e96a8cfb2866556a5d8c17103292ebe2f194ad11d52e2eb43844f1f992e162b4944d2a7223aa5c1c68b21fd2e062d8905c963b496415e8b62961714d42ae803328b52c260fc81f3067d28861178e2d16c5276694b845501b521be43792ea93271af4379433d867a264c1498ce6867b0ce419e8d189327344c71a82951c85036e001800d01b524f67bc839e918f0a1c73a48c59b5e23066e682851bb122fe1f283e7094e040245cc3291ee520ee052883a916f48e410b42899a2e0a2445b82871a6922de73b8289852a0a2468f486f802a001c06d483b805e036a168c2d11cb5209e004801b02f9068e0d195e7275d180608080f08483090430047f1842642f482147c58cd61fc43e28de28fe319ac6e947c5850a36da3bfc7c50efe36dc1488d088f8b36acaa58d00868700bc3e883428ea3343c3a847af836a1e223c6c27927ae02bc0f047898e0e09cc1df955720c91e1e5e583c116391e169298ffe8ea338f43a882971c551d46688828d1a391c261df8bde8c03180471c46fb85264d2c6cd46f185260ce469546bb8d760d1419c8d928d774d346c3460f802a001c06946019d360a3473643f1800a4bc2121c0a51f3d09061208e51050a39f2120c2891c5d08ae019821283fb013479441eb97c25704936402587b6378a00bc3c90d76005c70180251b6237bc1d283a307b6376c0f58e072c664954a1f80331b0606946f5860f199d07ae36486d3175e209c35092c70c1a381428b8f40804b0f241158e01002e380c30081eb004a08a435d8def074a0e8c39b962f0482381c1a38baf03fa231c5d885050f0e1e2437d86cb2a3a1ab43328669258e1ebc3f687510a2e0fc48539073175109060fd90d9237a1b8477a86c10a0a106c93480631bfa0fcc963422b8792005c70186ab2c5d080e04683dc804b1aec1e480251b621bc46ed820316c60e946f742038456090c12082028de30f240128db10d761bc40468b628de3091c1168245040738046e09365199d00961e4962d0d760f246ed83dd074a0e8c5b1901f049a380200bc3c9004a0e9400b8db1055e0f7200bc02507920e941018e01002e0f7212dc3c90c8a1e2c37891b0802f005c12d822d1b81080e1e48025074a0f741238016804b1aec1e48c970e1a170c33d84610e1236c43c28657246a302433b90032226341423e84830bf2380470380250da637fc6fe8203083e4a3a3c2c3c91b9e1e1447896530792209a3c2c3c90e1a381416f82e51b824cf46a3470987921c3430989050cee373c3288e0505be0b3c6e08ddb04a652d235dc3c90cd6380c35d89050d760f243358e030506325c6e787091a0a0a1cb17470987921c342e18039114a491c1d19257256a470235dc3c91b621aec6e782852c5d1aee1e48db10cd6380c91a8d05052258ba307c33b224514461bb808c8987599411d822d1b69102666682511be90fb60d4818b27e50d5e0a9942c8543019c583414f89aa47ec776408d829e0ea415087c5011a0c4c187819707da1ce2150c3d9029e0ea46f7808d061e0a8216dc5b12a190a8650c936327aa41c2046c30f011a2864187814f0752005c04683d905b61f141778409116e595ca8e84d50fd61fb43f78f130f62429c40282a111122dcc1ab8b0916ea21bc87982e91b8d0d5e1d48a97217641245b78b7910c6145c1ab8fa688130c3c39b8b7a85b702343e28737061e2dec50c8b0101c2060c7858a968543440436886c90df221bca368df50a2e1922046c3d90e6e053c1d4830f011a) (ReplayFast.packedGroup 6 0x1bac3828d218b5a1b4c85a4b6d96da2cba487cad312aa1c14690890e97bb5634a7b871c97af16b4ac749038ae2118c5ee8e0917ae18dc37585bb0816240a690c82d1fb656320a1c8db0286347e39b8c4a82872b4c0a183d5177d344e0da8d129a331a1c3904d17836a16b484e4d138e0a34462d6958d20b254821eac7072386428a0a1c3d511b616c49a885710e6e175c85f84b109b233f439b89c10ae2175c258814318de31cc687c6370a27102c180906e82871cdc4e08143061e1a2418086991d2d050e4e08197049e144c0a183c1167d050e892882d0ee21e6c0a145138ae2175c258818d22fe06a49b580110a260ecca344cfd95fe2bc457c85bb0dd618dc3e5840b2b564fa2671c3011bb10f561ea89558e6e236e23088db18910f5662583d519c629421eac46111b6312485f837b12aa033c189939d09ce0f7409e89910d12379470a86ad0d5e387c70d8f2f1eee0f524aac9c112aa0ecc1808c3509a6493a671c7f3167d324e331967a86af338c41685ad06ad2fa6269948292ab0f74187809512aa0efc6674b6d86de284a101c3770405236e56982d785ae52fa3cec5a1245910e63d390ae85af2fa416b8c3d18621e7467d818d0796079cb4c85930b1606d42d085b70e0a1f849358fbb0fd6189c3b88fdb075248bc84a871b192602d40a986630df2069446d8493087237d23cec2d717d2065c83c88250f3a1f843f5877116da2cfa67dd079104a1684ac78bbe990341e44128c810b420c4c1d483dd0e661c146ec8df90d421c6a1abc79b06ad32063f094252b9d1d860da8ff92ad2054c297955103491c6664087e0869b0d341b343579fb61dc438290950e320d5c0da8761070533ae1de8ce78fd21fac3cc877102873f6c0a14ce3a1462d825f4c2d705e2168452892111fc61fac3b88fdb17d21c14917945d0e3602d45df86632cf651b2487d0a318951d86138876085e30bc461542d795a60b5c60f46e581de1b9216bc2d7297d24362c795c88e8b12bc08042d78e8a0b5a3f1c7e310351d863b88fdb03961c6c05a94348e8b338c0b393d5167d059e62587e10fea1d7c3f587710abe1c341e4890d121e16840cb8ce7066e0e8c67589c10602038426a9109023e3e2c0c38189004202dc3a2876102ce467a675d25716f240ec8d14ce79fb62fa4a1286e129ba23bc1b68bbf02a62de41d2830f2322582474c4ce3a7aa1a3459f4ac586de2b12670c7eb2b65334638f8c318b8e1ce2600c7e90fc73fa47f3461d82b218723bdc3b905fe1dea346c5a11f790b5e61e8bf505ae52fa2bac0c7213d0b5e60f8a510ac2541c3f788050fd61e3c3f48f4315a60e8c16b8c4b07921c34a368575167e06f4b0e88632baa495c1388c0113822efc1808c308aeb15840c1908b221215d416a82ed216230d22bac561030644242ba80df1e06310a16bc5612a0e1fa47f4859f15a60e8c3809213167e0f1ca359257138244dc7f5868105ae1a341768c430fc655ec61a4c898cce4862643d5210b065632618c66b01760a62600c30f040a4b2c79a8d2104cd2fd65288bcb86de2fa25c7c36f17e92e36331834d06c92db61de814296d30ed40a14b1d804a37da481d5ad0f9515f618380bb1a4d15ee2be857a912f021c8304143836a06bc2d690df212a48bc84681428d2702148bf424b89a6038488a81a19e8a4432027d50f0ad216bc4808903009e2eb45e5404faa1e240c324873711aa3d1c2708901009e0f64096813502660f6c189867b0342092c0fa8f190d26288479688970b7a2e3412486370b5206cc5c789a1172928867638e4b052e34ca44bc24704a2331236cc66f17191a4e3248b632646334c1228db48497543c481804f0626092ca878903009e0f647a3812d02662404189867b0e6e23541ed81a125fa07dc78c9153045f192426141a18cf63d1c27085af2a1e13f42df8005045e092c97e845f04f209f478f85970bba17b41c988eb03421b7a125c64909862d8a117c56909fa16fca3e41a182ea0d82027d50f0b5e240c48085690d26013c002881f254a04dc0d0824b045e077e16381df0579092e2d7822f074a0ea45c2944f295508be324867b112e1d445b19323044b092c675823f19c106862d78569009e207c95281370d26543c481864918623d1c2708737120208bc0d086d90cf636ec3a893d70746089236cc737075208920d0cb1d03420b1c0efd53928ad068633d901a809f543c480947b0d26240c3248c010e6e3d1c0d08131268a024c02780511e52264ca3f945306ba0b1c68a8dba8343543c480947b0d2616bc4818c311e8e138439b856909fa16fc11286db06ba06841ee947d144219ec7b28e3b0146220c0ef86d8944316fc27e950f0ad21cdc7a384e112062404a3d8693186208941ae947d0c922da46dd8a2121b634525b4d50f120251ec34987371e8e13846188903044a0d742b484fd0b7e38ec093947d0db33d1c270873709371a641a542258b5e2e1411241a1aa1e24042d78f4709c230c4481869309360e9432487370ad213f42df8e3b07ba51f4093822f14da2df42df8569120613f4a3e8f4709c21cdc34c86890341126ea3d86490e6e16bc2b484fd0b7e19ec11286d90db60d7424d947d144229b622f8390844b19242b484fd0b7e46f4a3f8b6d044a08bc5368b689867324468a46938ad23d1c27087370b5e2404a8788eb0bb6)) (q (ReplayFast.packedGroup 6 0x17b434b483581f23e4a3d3c4c90d691e9617f86691d111a4e8ee80fd003d0eee34580e524c50bc617880630e750bc63e38063106a0bc434989c10776065c59f8fab183e42bc3d38fdb0ee21e943cc8b69183d1a4e1dd8b3f239615c4349477b8c7238a21ddc3232a3d0bc63e3883500c6312417887e10fd23fa41dd8c4b1f561dec59f48db81ea017225dc4bb27b11d6e180875a90ef1c1c2dd8b8a8c6b18d4816483594a20dd43e342f1983e0bc462447c780c630aa24ec6b50ffe20043e48fdb203a1272391d57b081e47b48f042cf89a61f2c85382ce8c6b14fc7fd42cf8ace019c87d424f87b6349a031c06315a5059e2b980870c69050e31c956a80c70b3c03193d5167e018c16781430d1a059a0a1c7c710ee312412787231382018c16793d5028630f433488db076620d246dc2cf0286571448748358cd216aca598b611de24f0a127c0632272050c61e824f062a0c4c324867b0cd20f6c46d424f80c644e42b88143187a48fc41a9453297627f41278221161624224fec0852312525c79c4835828630f4334806322721b8441a89fd049e192448482fb1d4927f62b88085232246240a0818b25d521de3e3887713fa1c8e4e08063059e4f540a18c3d0cd2243c04684cd0cd248fc391863914262d843448f3294270f0c62549fd93820b3c1d1806327aa050c61e83dd076619a448789fd0e462e8465d8b0c8e471334185872293fb26f410289a128a6503ca2a92a90116489a4d0c2052cf6255696d82be921f30f44e0867b2b5121de3e38063059e31241d18143187a44e443b83150626192433d866911b521de1d18c490f7e15c471988772a861924aa1923f187a093c48482fb1d2524263348ba117221a242638f3291d3063c0d64877987a19ec33488770c92236e1278ec690ef19a491f88d50ae2525404291912312063c00f922724aa20d4a84813e906b12c427088db0d3220d477286f91e651c8e91f80bd0cd218e435c872318951f1e39b8c4889ff157c49842cf983e050c61e82cf09fd1e1e3e381cc859f1e1c1678063031a050c61e88770ae244e439b939d231231bc46d8c731742131c77d4877828630f43558c488f7f01e448444ff85b22702167c2cf028630f42d584ff16961c0433487be89ff1e1c167c143059e270460f82d918790b3e60f806309fe050c61e887716c21c143558c75227231bc26383bd0cd24f6440d88230f3220141c095970c6e0b3c35c48778e6e31246408cfa8d5713249ab8f0927b10d5e37584cd0cd21c042d48d8480c7018c56940ad80065892031ca51028630f448789c1099a02f443b8357015a0f1c77981930a9a148c39b8955074a268403185870ba64ad485084a7053e3e8491a861f1bbe384c3558e1080c70d5c05688770a461cdc1e38ef30326243c0a18c3d138202f44aa89a101f614fc14185d727ca588462586891a16589c47480d50072335c7068db900ca019c03149a191b61a649518d0a92ab27047e88c3c921f02b40a1835710ee1cdc9ce88db0a46037c61e8c4b188612dc94287cd106244da46dc68924ed21de056814310ee284c61e86690b561cdc53f87010f7f1efc7af41a1899a02f407081a1250121de59f88772172312a43bc737015912ee25d881a86af02b41ab8143187a347c43b89c105b2307a43bd39d183e050c61e81b50b7616ac4d08c42906b31cc5c18c6e8f0f050cafa8c3c89771a2c43b435786ae284c52f8143187a4f6440d8fe9283e12ea27fc1b3036a2d2a1abc143187a12ec1ab89c105b232ec5a54357828612ec41a87010f0e236c189835709fe2d2a1abc71f0fe60d5a46dd1db18791e1e0a1883507520f5c3c3483596da1fcc5c74787987a19ec2d587010cd21c6c70188250f0e1ddca93890f03662d2a25dcd1f015b02b45694499817a20d2056c143097616d446d895514fa30f42d584c9015a270405e90011fe102b61e381bd0b8a30f494d81e3076e151453c849914fe1c3405688d892ab12ec46d8143187a16ac6248fe30fd21fac3f787c90f463f6c4028955138202f42658669060215dc35c86f90e2925561e3929b076e037c9c08c4291ff19a426687bc91b7236c528450b9fb61dc447f85830a15236e0a18c49187a3f8c3f788050ac22cfc84581832212132433488da921f06d447f44bb9892050c61e924d0975240e33484c90fde20143f48f432116443446dc2d505da1ad225dd0d5183d050e25d88db217e050c2d88737167e3fdc291853f01be3fec2eb89c109b2312c91f8701186a34646214721a03241fc89b44bb91b642fc2d8873712064d442b889c10bae136425d8aff15e22be448787010dd6038c39044bb9382312c0d984bb1885240e4818ad2921f1a0434393df15f1240e52888db02862fd439b81b30746240c4e083ef1895240e91f818306ee312c0d987011dfa2de41d992568977131425d41438286307a476c0df2c511d861b282c302a654f20a1c955121e236c2d8814313fa4d442b889c10bae0f5c38290bf096213644818cfd07521d8447685ad20ae206c7f49687188523b637581010ae2300c4768c0d0c6e55d434391d7165d1d866378c132932158c31b85ad21be209441087770f761ec43b049fd921e050c52089fd15660ea45624a4191b6050c4878955217e2efc5178a71075249ec31b8d2b14812efe0a1890f177e0ea45e54d2b94fe) (q (ReplayFast.packedGroup 6 0x2345be804f2c2e2714aba8c3906020f5c31b8e93237e3a62704c52314aa291c51a8e07877e2d763698dfc96b72d748ca8b5a9c0b15c485f951112f22cf402b8b389bff16b438090f71bfa20b43698fdb24e22caa5afd0bf2a222d6c02b8b5e9bfb16b47e24def8cd2299a291c5230e760e940278b238dc253bc03145238e760e942918b4309462c8a291c3c7037a4f542918ff7252214fc0c981ff0eea54444a488ff1499372636486d10a360bc26c1c6d11bcd2ec604290d717624642687d5fb098a426a65ec10101f221d265bc0d90b663912209c4fd082639c42a84cb58b66146a24bc005092d30362d69056980740247aa49fd8e025632391c6c90b7305d42d9955880a7014ca7641c78ef2071a2d5c5a70b5630f22c2cc9d16c1143631b8dee889b1564368850c80a700a46fe805313fa11342c29351196a15c40c6837322fe06a404281532c062dba2c2c44d12f215c40c68c0d136d11361ba89491b924e741ba86d10b4e156427a8a47149e06d43e183b5213a16e44128a250b0a1f648fb844d0a121c8c52649fda9ea37f4029837513fa3eac6019351196b1b4459d8cbd104a1f64a8a837302a646445804c0386ea27f47d5897893fb252450483cd037a4e7431a81e501be293c6018a4c8e4716c427380cf23f9014ea79805289f7134c88d449d8cd627f440a449788b2382a02bc4c51a1d014ea7a8dfd00a60c3402b84970da2169c59a96052811014e6fe94f500ae125c18683731602169c6158b3b115622b41b58b23093a16c42b8810b0b4e16fc26c845509f6360cadf87231dfe18fc32085010bda1bbc770902700a63de227dc6d10c6e134c27d83e90916198ca6f449d8216041459e84c50d16039424e866b16260e9c6a2449785fa06347d585710b4e30ac6068c1b0b6242fca8885d70962125a606d0ab2c05125e60c8c1d0c6e530202bcdc900ae0dd42d386d105fa3034523405786ea0bf42d380571856293202bc6d106ea3cec1b58a350b6206f438685a700ae125c525863709a6144c52784d920ba32d46c58cb6892f1c342d89205037a0f34b06856f09c6125c527905d0a021c8a24bc497098a1a2c072849d0cd6289453e83a704ee3b1476191270d2d37f602b82f09bdf1a1c35b87ff0f923fa49614d778c6e2d6a538d14b121522fe6bb89b88f5722fc95745ffa17a1eaa153c70d14e1090e153824288cb11942ff47d182461f421aac355287d06162d3818495d7018c5754c6f8ada31ba6f5c03b21c137a62b1915c9b27412cafe440d87c21032236c5a908d92226269888899471524726498d83ea595a25fc4bf2cdd20562d6881480af0f446f58057064637a46c993f51945015e6f58057131937ae2d785691bd259f40c681a71bd62404a878fef21de05cc0b58baf032937ae6f4818d00ae41446bb4de980ae3d1c1ba89491202543c2708a4d149640bc5274cc38b7e42fca8895c8997f330cb038113197d361648581a4887316bc2b482c7057e02947ef40579e8e12c42d7802900ae361421c851b02e61b249c983e91baa37a49f58ca29bd32cd486f88210a4a2ce26eac18d20a1373e3988f188873015c21c94fc9b0b015c1ba8439148d015e08583d11b9e375439d870d00ae36140b993930b5e38cc0148f470ad216fc27e8c6f08de165c0e08ca323524fc26eacdcf07a21cec7d580291b25373ea7083d102161cec02b80291b930dd450440578b5e16fc27e80571a3d370e3608eb09b83029c7ef4db99f4e0d7428b4db18ee254826cdc1c108b2409a6c9c36b1645361e31b84d3234910a631b8563085136162d68c2b29e62cea6c1d4f3167135de1b589a69a9f3c9ca4e4467936226bc23389b49a8f431cb424057879a06f438685af09fa015c82e8c489a8351e49c94d3f869e0d44a6940578b7e16bc27e81bd0e1a165c22b8459079a5834902856919fa43e400f913100ae3ca49868d3d8db6542a695c59708de4efa68fc1bd2185342e793864299fb05d434d483f9e8657420e2c5ad0ee23f6c0e2883e99f706348d544ad81e612b2670c2c91b7d1d161f283e70e8932068ee84ec98eb0c44aa7479f8b5a1e7a202c1050809278e36489e298e7297c00f4c6f82e21a6a62fcf79003e09d47574c4b872e49fc1ce4527a33e3eb43b8852719c110e6a96843898933ee477c4c438b5a30ac6054c35812a3332606c3b5281112d625a8c0d250d30ae05e900114b9307e2c581b12a75304e27e95391ec905460a8801e981b46042e7415182d60542601c4b727b92fd6254810087f30fe428e43278e0a0c9a3d3c6690f4d2f2e6fc8dbf05d635125dfcfa72b32145a5d0c67125e92e467b18676948329042eb41c582a607125c7c6891c352d2e5a5836297170a5c6814b83928e253c2ab921496f300c49134b6d831e01bc0d64b69a552007a5b0c5b11c612d2e842836091bb136487647fd8b4e1ff487888dc965f13a4222450da4821432586c5712a852c2e411879105311b9625e86e495ff1a0453c4af98b621364868460181f21802283cd811be2141c6fd4a7994f24032562c61f259a1e2a53ec3a72c3929e61e6854f226129c61e681bd07410d06017834101a9297e007818b23a1006e0fc8009003607cc0bc83669213179c484434d8cc60d32528d1e1020929062c581e0942704d424749fda0b21c5a487d51718ae545c25e8c5e9213) (ReplayFast.packedGroup 6 0x1cec251850d10ba217c23380630b56205c89c8e2a902f0a0c06c92c70cf6080c14180d90dc226bc81280c11a75119e0d98283009e351c7a380d9096219ec4bb89af0b5a030440b8467039a13740a98d8490bf21742b893512a221c04ac6881b104a3fa43bb8815228a26c242ec85d29ce018a42ec85f050616bc0278d4701b219ec4bb87012b1a206c7f4885d27ca45144df49778176310a42fd0bf26a21c04ac688250eee205442ec7011c3626ea286c50d0e0238440d9804f1a22251a286c50d10ba018c0bd86e11a45217628682830b5e013c06c867b0cd6080c42e895127ca45b44a9450d8366143402790bf176621764a786eb0e023812251c4a310ba217c4bb82830cf64b1c03186e113063bc459580c1232a34ec594913901b1260e141867b258e4f541d786d11d9d25de42e8e0c90bf21742b885b126a242fca8885d709623834380958d1036217c0c6917517cd2176141804f1a8e217406c867b13ae260c4bb92c70405260e1418d47009e217406c867b13ae3d1c380866b2b1a206c7f482030dd638148a2897f09ba260a101c0bb060e080a4ebc28327aa0ebc68a92fd07b2111a42fc85f12ed21760278f47096242fc2b895110e02563440d8fe910ba217c8a2898290bf1c04ac68823100a2f74ac086870c6e2d6242ec7012b1a206c2b895111e8e12c4027818d22ea26fc7a384b113ad128e25180630b4e05ec14186e1170619ec691885d10be281c51e92c70e021bac36885591bfa03048ca90b5239a0ecc69d8a3b0c6218e451f929101b2505c90d8a169a470a0c33d81630da619ac6d24c5da18224ea5c1c0630b4e42fc5c18a3b0e021bac3688559182b18dc85a4b8380c642fc370817b02c61b4c6d083db1b2e0c1c5c18ffb0aa64852251c04f0506305406c963f0cf60bd425192c70405311619c8d229887340c1ed877e982b013c2b484a3128e1c0485f95111476044c51f4bff82964baa5d9c6d316172ecc40a49d78e021a245ee42f380a602ec06089d2849f075412782f318991b5e06388070316063c2ba42f38dae275c58582f318ba526424e89b485e70bcc585c5710366013c7a384b1161626d440a8c431a221dbca88857f2ae6303a585c5af0ae206cc1418b0b0da616b433594dd104a1ddc0e681531b823ac4a6985ed24a6444c9a54b5f87b619fc6804b0b809e02ec4e249d7948a1b5c36982f3009e12744ac48178cde11b236bc05317fe0c8c4eb86d30939093e5f681d5189a1cec179824f0e76013c2d68c23138a19ac82b8307017609cc58541cf865e073a127c73b049e0bce03186d702c654543ea882129b9093e39d804f0ad20a0c52a93d5130a02ec179866b16be19ec06c8203849e34d20eac20303aa42e4622820303aa370c60a81b3208e018c02789b50b5a06cc070910d0efa1dc440b81c91816054c7d3824b1809370e1b781d499c703844e24c458406075485c81d500a60dbc5ff4b5d9bda062c622440587220b0a0eac40503aa2f0243ec3c1227521de43e924283ab080c202887703aa2d7403148ed816a23b25aed4e717d50756202820303aa51c46268b5d17d5075643b8203080a338c626856d074a2fac0d986eb07860db45bd90e3061e20cc6ec8fb7060240f40ea4dc18ada370c8034ce3880a294a43bc4050e7d155e27e8dc0880b1cec202820310ee018c67184630aae48545d24e2b8e021bac22685590da2054c85a9191046d338e37080630366338c36886eb245237ec1d28bde90ef21dc1014e1b8dd6381243bc04f197621dc4d34e1180c61b441e18dfc9c1b018c0b185a7089910162028bec98bb4d4402791391816018c8ca8c04880b1cec52a84051c1a384262cd60318b2465462e4e11938a4d4403181632a2a1f5441094031881383602789c4880b080c0d9850d040615c420284630b5a30ac5ea951100ae2f6a202c4050b5a30ac6204405a17e15c4a8884051872311c07185ad03661b4c2b1863718461c14ae890b51e86535a202c10b03a20e942024e0b8c6e4692704cc2b18a1381e8bc95d09a330c8c4dc4ce38dae423c5d9d059181921de1e18b5c8e1315a4a884523896e21da167c675273d080e291873b0e72080c1b78b330b5a1c2437587010b5a159c2b4804f12ee0b3c6158b2b0a2e0fcc7d386c902a623bc85a882d0c6245347828b2c859f013c4bb85690b5a2ca461582cf1656544459649978da21ff2101c36f17da2e942d682030e13018c0ae844c8407013c0cb82030e12265c4d347098b5e4a4489686c90e1237f24cbc3d707b2338a101c3a5078e080a2ddd0a52ba114369778062822718dc2b184d30dd634643e5840b0a1a429c089842a8af71bac34385bb081615ea2ddc6eb0b7618dc3e5840b235d148e2918bc10a46381c0298bb708c6265c031855717864854384913b174d265e0298bb708c6013c7048bb3132e1c245f44e0989462f0a703c053176e28949ea846316222c8420d85630dd61c04b368d208f0f133480087869c0b158c31b8d209bff45345274c0d8b5a3ec248cc56d276a4cfa291c523123231345f58e071841246648c852314a64f545a049198a46014c61645238a461cec7048919168649446fe8ef1009e38146ff491992321bac2518bdf0e12419489d882d00c63f6c02793d9134e2f945f492c09233308c48e8bed123206343698c0d104a1f6483d836d00c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ab470389648b7724fc4f589f5140227bc1e0866b060e3a6a127c24f0b7625d44c28b4f1a262c824bac975134a57cc4e7497591fe25d458e8bce92eb06cc2b487052ba234447a18bd5221a544465c45bba17216ec4ba83d512f516ee2dd8b151c0f19ac1838024849f093c5198959163b19ac1838b1c849f381c50283d5141508762918569035a060439b85c707f6065c127821d12c60e9439b83fb0b8e065c1278569035a063c0d281712cfa16bc1ed85bf1556222c3358f79100e4a8210eca8715ae0874564452380c61cdc2e3852303aa2c2c7b1c5c703aa16942ac86d11e5e1ea47d8863119b2206c76c8fe9229a27ec1b78ac29e5f2b1c1b78a0099b33f2c31b836f157d2c2e03181a502a61f4c56b452380c61cdc1ed83a30752336479785590cf6169458586d11ebe19ac9508717104a1f64a8a850902a60fa4a2194d112a258fc4ac894b12a6148c25b832e99b30ea41d180630e6e42fc7978b0ba4f61b447af866b0e2e20943ec951502a62c2c0ce944324b63362585c6d10cd61c5c40d8fe9161627ac500941f13e92c2e368866b0e2e20943bb85a5161618dc3d48a15102a2562585c94f14e62c2c5074f5f8b4a118c31b87a91466265c55b4f2f834a054c1d483a30b4a1b4479795150faa208438b8ff30cd62f3a7adcb5100ae2d52682c5dd254d333e6ed8d05022e333a403c4fd100d2ba619189670ae242fca888ae894730dbc59347fd97fa0bc43fe93d314713d561e08ac89ea7203494d4f45a766412279dcf3b277d3d066289195189d0a9e0de82a723e6165a79fc3071bcd2ba6572805715d13cee1378267086a189479f483f92fa20fc8594a659e8e42fc26c8a6500ae29a26bfc67b1afe0d7469d4e0783661c04703894b1a22289a797c1a502a605cc3e980629e23139caf04f0982a61e1a782ca671856253277fc66b04050c7e18f8d269df746f434b4ee98c6e465a772c05313e53b1e5668db915a53b1602995469d73014c75c8029150d3ae673e878380a640123bdc4cd0ef50c1633583052a9a1e0c2bc94b685ef014c17b4eb18c6e131c714471d8f463f6ca7d44c58d0e131438e4dc38cd2370a756c36b150902fe266866d017d3176a6395d094ff298c5398a3314fe3174a1145d18302174249dcae712762b9274bc7c10c353a260ae81cc9cfb15c48bf4e7780a600a44f54e758b4a52e2738c66b19a938be02980291505337e2ac87a88ecb060c2b0910886f31d941bc4c69890238ba210c42118d10a9632b82a50c2622da660ccdf198134c609193cc99d3183c0e14c699d7e33bc2118eb898cf319c6344cdf99d20a2c66f4287850e34c25fac3e507ce2fd2736c00d2449396e7258d33051639d272cd6411a05366612b8d98859b0b346664e5780065912728c28304f9100e05282a324410b36681810d1a89011e16684028043011c0104e4d9a3608e46604119999a340c08c8df2842b085410985dd247139262c4915a99db162c8cc467f8cde19fa168c2d11f1d33966729601045a337a210c4211d7610946764421883e10846784e439c86392c1288cde9c8709141238cf09ac3088410f85db0006085a6a9c21f044200349c1428d9aa60a346b0445f9d82392414b8d3085fb003400280928503117c536828085ef0bf417b895c9c7b18343c542d18b8a58aa0f4d0f903d10b361668d610592356a166c2cd05a1205e1ca86c7066901b640b826e804300840364e3b8da2018a71cc29d0cba22da71ac65d1c630a7c9044e2f82660acc06c4e2b886a3d526f6c613055e08d227cc70d09f131c618082ff12cd31b63448dec98d331a463684c718e1386e0b9890a85430a84507806914050a8603282a09c23384407080ef13a938464be80e516a9383607080ef12d9381631b8a8a9bdb1a2c57e4dd795ee0fac57a46618cae1984140c0dd05011e9638285a90f49370e2d495a29b8319a45a94da58d1228024c0c66b23c90e66335866917a509fea22945104fe16fc1cc80ab0ba604f243ec0bb01824c0c43e89809b430d6c1ac955a9b0b15c46c29511020134ee69d93be9b0b15c4aba95bd2a22583a6bfd3931a7711e47a34c158ab21bac2d386d10f523054914864a8e27177c2f686768cbf197c38947a98dd61c043d44c158dd629643808c149a47375c6f382871a19310e1ad94450f8a3e543bf4bdd86462d125d9c08709d2544a0e6c5a72a2a1f6c3ea8779104207342c194b89717054c5198bcf02e62e0eb0182f08f0f16b433480bd0f0d29ae8d08820947f1b445354a1780a60b645a949d78ae2471a4dfc05312fa02f45a949b18c3e09b24c1c1772b8251824bbc2911b5d217e6fb8b8b1b5d21760179646902f00bc8b741d583aa093c1c48739032e1cec40b804f10b9205e39d8197102e21760bd806302ba360240bc283032e205c5f0913d1a8e15a42d782831b5e340c14b96411bee195ca9c8676902f0a0c6a385690b5e13f42df94d31f22513c35f91131c8a302497e467f818234d22d5c48f091a164c5c84389849e07541c4828307620f6c031815d032e05ec17a8d7e871316ac0ea8beb05060ec41ed83af0b7e16bc2b4804f1a8e3d1c1c48cb70cfe0e2c3e2438989fa0a0c4ee877f0712201ea9c8b908b570dbc127422b8456084c01e81a48a1b0a0c1d744a38316201a127c24f0e71119e2b690c724a65922127c24f03aa) (ReplayFast.packedGroup 6 0x1c04226842f07521cdc1ed803908c6106c04a86eb0ac618dc7af90b500c61b242b485af1b42207c9df933322dd11361d4842f07460f6ca8c806301b219ec2d6844d08c61f4c26285d582a6275a262c9fd10363fa489b866b0b5a15643d4887d0d4a349a226c41b0ac618dc02187a900c510be1d483db007242fc2178e6d06b2420c03185a7217e1cdc38096730dd649ec36887d31cea3d7c85a8153104a19ac31b87d9129e142418380bb0406496c67c442f8b6215c42eb84b12a220f5c6c290bf07520e8c38085ad1b9210bc6068063103620840b98d7f1fd24e4c8a283e908f614942318eff13b510be38085591cea1ea440d86371fd245145ac941f18a907ae2df84fd14e215a42d78f47103e4f9421b93bf2726513c8db81ea83fb42fc2d885690d36534c9c98edd2a22023c8de842f0d7a07f21bfc5690d36351ca6991bf22dd0d6604a85bf09fa15a469e8cfd011e0134a4e916f06b60d64a69434f8ae216bc7a3881f09da10dc21885bf277e4e4ca3f81a28533118c8ca8bd4849f158c2bd863715860dfc547424b8af645344b48831100a1312120c57108c615ec558421d96a246545ab41e18e0a13d42d286d11cea473c8ff8824827f593c6f340399d7200e45658039043a1cdc0278063048204fc7b183a30752092c4c0867b2886054c0f0424b827e42fc2ad8ad7159a16941254241809e2c2a0f0c7d322d21c14571413f94021c0414c40398482065c01c821d1d721cec09f824f0c6a06f41e688d92536532c1d38bb70cf620343359443069e3aba09fc21d0072090439d81970b7e0eac1d6844d273a1e4430d8311040a099c913949b0326079c09f81e10e621754274890c8f23065c3e0444d8072087475c824f86462cda120ceb90072090473e8a48848300e410e8eb9049e09042268791076223f43d7870d034a15c40d68147031e15142df83110ffa229c2d78171176231d47bc8f308ffb06942b88b5d03591ebe1918b2706da2c123c8c1a526a215c41fd816f05e22ecc19186d116a253ac5a9444d834a054c1d58bdd07f62e0a127c0390e7509061918a0c8037178c2fa86dd003500e601c85c70e6e07541d483a3043a013c03183db048219ec0ae844d032e106c2748463028219ac76f94428483139c0a080b51d1100e610e873707b60f5c01c8e7d009e018c2d385c703aa0ea41d18241049e15bc2748f2b028204fc2c5911103c600ec7ce424f8b4e1fcc2ac87a90c6e292a120ce7d11aa3fec78890bf01e221fc1278870807308741eb83db0b8e1cdc0ea83a307521e4402780630b4e13d43d78141027e036c88887bf007600e420d94d108c609045318a771c4a29ea120c9fd10363fa46ff4039828200e42e381d5075219ec1d18f6d1922087c32485351b76587c12047af89d21ebc60a87f394fe29da3d7c1a502a611362d3844d18b11e4602780630e6e3fec9a890bf0aa6169c3c88a6314e648f431b8c7c8f23169c973824f0da2283c9148a58849f154c125c6370f5108761258eb9043a2b2a125c24b043a3ae42e3824f07120eac7d594ca849f087475c824f13711de6b4482f0849f08741258eb90b5a39f4615824f05e215a46138db92a22309425fc0571851093e4cb8a488497087475c8acb0496087475c824f147212fc1b789aa897f065c47f836f0ffa2fe42b490bf2a222fdc5fd8637097d093e125821d1d7222fc59b824b043a3ae412745238ede1de48be95d2849f06cc52e85ad049e299c53287fc849f06cc2b881a5035a054c0c08fdd0391092e10e824b1d722b2a125c21d049e3ae439d824b132e0bc429183a7176e35fc18d866b2911148e4be837d938e0ef441f424b932e0bc42b4837d04962d1450b90bf2a223d6a1bec5af0ad216fc1d3870d176e39146bf80bb2941092e47f8c5d18a242fc1258c4e849f087475c8a4907f6069417881532a2a1f6c3ea8779104241f473a421d8e6e087412785c703aa3cdc73e85c703aa27ca127c3db0e6e08741278e7d0a460ea41d18aab0cd60bd4383837d12e22b8c382916900c635fc950437d87521c1c3e9837c8e0f0674665452387520e8c49f89f5140227bc33583070e0e0a641bec0631afe009214cc5a5297215643d4881b0c623f2c7f48ed9229a27ea127c24f07521cdc1ed837d132e018c6bf829913890df612783a9074608741ed83d72ce6018c7a38d7f05322664335944306b20d7422393bf2c9a1d4214cc5af0ad20a644c284628533106c31b80671996335466986a11a16187c66b424f87520e8c10e8e7d0e6e093c51989591a26298a127c6eb07520e8c10e8e7d0e6e0f6c1278d7f053225143d7894a86a3111c3a84299930a15a438085ad0dd6118c31b8563022642d451686c92a22534c7848a2a849f1c042d683a900c652e42ac86d11036208c7af87a91bfa3fa43c8866b0c6218dc31c9137229a1a94127894f1db2254a127c3a9074602ec79f829906a20d6c92d8e8b04de0df450d421d8e6e0f6c1eb8523043a093c2e381d51e5e1bac7a384b10e021fcc1d2897506de25848998a8492eb3cbc4f889ef0da6537440d8fe91b4a44da3f9cf2f075e25d41b78abb0fe62a124bac9f1127e27ac4fa836d0782507c4f68ccf10620ad4402921f04dd093e29183a91afe0e8c10e873707b60f5c12785bb139e25d44b88e07156d273e4ad8a83130b19ac95049758fe6)) (q (ReplayFast.packedGroup 6 0x1ddc17b8acb057719ec5db82f30576022c184831e869f07ac1d3801b176e19ac39d8fab007216c41a783c112ce2bac28d81731b724e4c3648ae507d21c5c31b84d314d50f062d8866b003600e402f8dc905e21c5c0b98db92726209441083e90eee1eec3d882bb0ac618dc1bfd11708510d3e565805f176e19ac368871710420bdc41287771f5642fc15d42f7a236134c4dc42bb93a220545a841eb807207ac02982bb069e375417b8adb15be465456c808b0e790bde1ac837f01160bdc0298c3d13821dec551437f9c36014c61e89c115e20c3475843598f8620943ec85d52a290d3e0c680530ae200e402f85b1217e175c258905106a20d3c564435180a62b4a1a7c0530f86208488d8acc857707ac0298a87005207ae00d8acb03d6063400d829920a20bc214ccc1704ff1754b0141eb803607ac14c82f10b5e372413f42998da209fe4dc8241229226e405e8c2683d716c46e48571003600e402f9511217e175c258827f05e205cc9c981a907d2060461285630c6e149441090df03d62d148b08c5284ff15c42d885d7096242fc6e4801b0072017c13f911b184909fe41090df182d093e9a880871c3502fe5738bb7017e259a125c66b05e63422120c0530b5a38220fec48b057612320f5c9c700a625920cccb5100a62a2a083c9d100a625a200dc73707b600e42e381eb009e018c00d8389020e2b1c797808506da2a9a083c6e10ab21c042d286d10f5239d431b881b1fd244dc8a286a50d463a8c27084e915dd006e0f5804f00c61cdc46a83d700720e8c1d4819900362b8c55b85a50da21564ac7866b104a20843ec8509020e375c0449139154e07861bb8a00820f1564451805f0b62139c7fd90bf020e14ec57a8a932236078425e81231e4a2bf200dc19907520e8c0f5804f00c61cdc46a83d70072006c2ac85a709ea013c36882990cd61c5c41287d90a1207f482483e914c629dc3f981b523ee02242b784e91e5629ec2c3840f094e393c22041fd810e30e41f58c4080374d447fd90bf003614ec083935109ce16c42ac805f0da207f43358717104a20843ec904914c629cc50a911b03c212f40918e1683fb28ccb448bce833307ac02780630e6e0e8c1d481990ab20f6c01c87010b4a1b443d48e750c6218dc40d84631fd219ac89b91450d021a9435181fd0cf6329c7558ea106b604c413f875083fb42fc35e4199875200e41eb873703d60e8c0cc867b009e018c2d383db0e0215643d48e750c62206c7f484b3226d0666027806311aa4d447fd90bf0036041c2a985a72ce61b443d48dfd0c6e287c32541079ff614fc27385b1273a066407881e31a6200d408341eb8e6e00e402f85c706a20e240f58ac712e20db43698f2f154e022c57a85630c6e134c0fe8af72806209441087bb0f6241520fec73703d6171c1a883891e5e00e4563836d154e022c57a857112e2544402b8afc83d71cdc2e3835107120f6c1eb80390e0207f412083a5049607ac03186e10b4a15643688e750f52206c7f491370d4a379a125c24f049625944ad8da912d60f04815424f8ae2404c4eb818d2b7a4a442c5803102fa175c1a7891909ba2eba125c05f0496022c1278dc310363fa41ac941f150a0db454043599ed62aea127cac106da2a7a125c6eb0e02092c2668dc3103620947f487bb049e2b64a0f8a8a849f16a42b18637232a42d421694bd00c5092e5608adb151a5064576424183fa1c0439b85c706a20e241ed83d7075e19ec06c89810dd60904125879106de2b04a3b89608497260406c93d50496256c6d4896b0b520f0c9e1424b930219ec18394771d360f0c54642419552118c55786d30ac618dc2d490b483fb1c0439b85c706a20e241ed83d7007242fc12083a50496452c0fe8358849742fc2d885711b0a54442eb84b104962594127896884971c041258ad91516488c577424b849e044c56e4241a17e1c04120824b012a452c1bf835980c616942ac86d10dd6336485a424b8cd642fc2d885712a22175c25886eb04962b0c57786d30ac618dca674241955209041b789ee86a31cdc1ed803900be0ea41a88359156e25c4335842f0cf60364a3b8af6885f0c1c33590bf15ea158c31b84d32b021edc4018afd223654442b4806286b30d441d483a30e6e0d6433d80d9085e19ac4f38d08885f2f3c4d282d917a90d661a883a907461cdc1ed83d70072017c85f842f06b2018c226866b132e1b444ac8a730e2e134c88d8820889b118c2628a32885f42fc2d885711b0a54442eb84b1085e19ac6e48717104a208c3bb87bb100a11344f493fb13c1159e2b19062889b20546bb9580885f065c23189a517162c845ed85630c6e41040c0916086a310bc1d483a30e6e0f6c1eb844d0c3619ec06c8981155616ec3c8856706a11e4649f947713f116ee1d4898101b20e8c2dd856700c616bc6d0877e8acf159c28285a50f5218c4621963c8c370f5c1ed873707460ea4217844d0e0200e485f835900c6169430d866b0e36206c4108fe90f621bac89b91452afa1a0435ed3df15dd186e23189ef098b15947af444d8e0215c422689812a32018c2d2871b10363fa43e98fe102a6471c7aa8a86889b15c42d890bf1b0a54442eb84b1048219ac125896d15ba2bbc5478307283e18dca3342418ae216c42eb84b12a220902217c42f0fc627f21a8c0630b5e36841a8442f8b5a) (ReplayFast.packedGroup 6 0xe8c00d82c11462289c4a288570b6e13543f0855f036a1c14ada90bb064e1fa43f587ed00c61b3c36586630cca1dc48538db90b6648bc51480b5016e18dcaca83e9084e14a4206874e85830ea41d1801b0582268c4cd87e1217656d43f587ed00c61dc48538db90b6642543d6899c85830ea415d8eed0fda265c0318db90b660a645dc42bb8752006c5e0429989a6019c3d890a70ed60a62125c2030746006c15d824b0b5a0b0418fc79d0fd61dc47ed8c868583006c1d18d1314c10aee1d182bb0b5a19ac16082bb07b619ac1d4818700c636e400d89df0c6e19ac184c2f505ef0094a9b8de085e71eb40ce902310790b067f187eb0fda1dc47ed90a72b1e563438b907d0da2018c6dc85b30f5a272215dc30701760f6c1d4866b004a2d7ca918ddf09a6135468083a900363a241bb80631b722174a5d8b9304de0d6c09f42a7aa3a42ec26880670fda429c3b58de8853337a4444424b92ae092c4a5424faa5e3f8a101c3a90746006c06c867b0406018c1ed824f133e2f4c5e3951d09aa42ec3f586c90ee242540a9829909e615ac28e8435060204fa14cc3011bbd093e335857d13962794125d3ef28b9080e1d4867b01b20e8c125866b0406061c4a8424b94565a245e3424181c20c046b3421da8061d4c94241eb8e0a06d43a741cfa8de3cea0e2ca8f06ae2a4a0e1d159225505560288f2481db169407641318172023a071c669177502fe3808724817301340288f2880eb06dc1f740398c6e2b3200dc01b06ea006c03a8ee48037006c565801b00ea532c00d873b017216fc05f81550386038c1d38bb70cd6061c17884fd0b5e347c335801b00722d4c060846d0b5e15a42d6950f1e8e3d642588153039d038e0e18155017e006c39d80b9007216fc1d681c5273a040407182f109fa15a42d7881f2a1e3d1c6d08f59026204d41ae93bf11d6477c2ee85e3058203c4396828081c7006c07181c2838b37045a28b53030e4f6417888250eee42540a9890b01120ddc58241c382aa02fc00d873b017201d401c8a0d14ce37bc9ce8a69096e066452b83a7079a4a6c5db867b0fa204acaa04199896e16b438281b50975055605f801b0e7602e40aa8635166d05560aa80bf0036240417880e3ad12305a05fc01b0e7602e403a85bf017e0e9c3868bb70cd6066433d82f301b231fc071818705e216bc69f82a712fa40c45a94199803602fc1d38bb70cd61cec03a803902aa061c1788d7f0331061e3688f4482ab006c03a8a48817f02fc00d89b90b5a006c6158c2681c716b478240bf80361cec05c8075007216c407180bf132e0bc42b4881f1b72453c0478011002601340288dcf1e5102fe39d8b45017e1de2071c01b149102e605c837500ea02e40e88e768173006c56580750036532c00d83230036038c1d38bb702aa1c340d980750072017c2df8187030602e417885690b5e35fc722824b033316bc2b4881f09fa16fc85f8d3d011e0134028949d1e521cbc18d84b8830f253405d88ff093a19ac53386c9147e34ec9df8f4708f63422071c0e300360c8a071c1550366006c0e880750072017c524818301720bc405f805f03a206cc0c180b905e20df402f81b3030602e41788c5d048102fe2d78569103e13f485f8d3d1cda023c007804d00a2070c3e78f2908ae4c3205cc55b2cd205743b44075817e006c1d5873b1f5601d40298ead005201d603a8039010a02fc00d83ab2ade02142e381d51f561eba03ac0bf003600e41d883ab0172017c03a8abd12ce2b9c369940306da1334412882115361eec3d8808b15ca158c88c40758e763eac07182f10b5e15c440f807527ca43bc0a988bf020f1e1c61340e381c6274c4d5953f280501d608085710b7e16bc40f8f4709da10c403a8437277e4e4ca56816b2122068c3988c5e81c715640718b27137e058c0e640e391fe53945fc40b9817e006c1d5873b1f5602e45748a88817302fc00d873b075600e42d88fab0ae2017ca8890bf0bae12c405c897d13aa041c20585630c6e10ac3d987c90dc902e62b890bf2a223eac7ad85b10ae2017c7d59511217e175c2588199103e13f408085ad0b7e06cc05c8bf71246318c36980e30a4607240a992bb0bbe179c2f686ef1b36206463940b98b6215c402f8fab2a2242fc2eb84b1033218dc05c8bfb0da604147088d51237e352a05cc6370ac606cc2de85ad01c642648b087b30f6a14b42998187031245f43a795fb038a348485a83e1013a114434280b911c243920ccc2f10ab206645938b5516a241ec31b87b90fad0666178855917fa06cca72909317f62fdc0a98637219245820aac01b0e7502fe00d80390e7602fc042808726a2093c191815500a606647d5835100a60d6439e419983322cfc8ca8a8c82ab0c8c1279351010e05547d587c70b4a1b4414c8f41206e24ea0aac21d16a502fe01c81eb074e02fc02982bb02aa0bdc045915e85ef386c1a841558b6200e40f583a7017e0aec029805f06a2146c0b993930d920fa476385630c6e05543358717104a20843dd87b106fd0aee029805f0da20554335871710420dcc4b18a97011613ec566415580a62aaa05fc01b0e7607ac7d583a70ae200e45db866b069e036433d82f705762bac05f85af02e605546a042bb8ae20bc42d7881f02e63724a3d8717083620943bb82ba85ef03645db866b00be1b4438b88251042))) (q (q (ReplayFast.packedGroup 6 0x42ecada82f71b92018c2c585b32d32397a04ec1b30b7a16b41d483a3063e0aec2af82730fc255b48c881a50fd21fac3f686492646017c3b88fdb214e326c0e5864d176a23245dc90d521764724267842b0d961b3c04e840c8687054c0b9960300c50c7e0d985ad07520e8c15d82730fc21fac3b881cb176a56d485d80630d924114843427382a605cc8cf817f00c5088e2d6831e824f049c07183a30036088c570859f0cd609cc4b2835100c605cc9fa956d15320d0c56c43518b3e1b4438b88251ffa1f642e495152cb62b62139c66b0746006c570855f0b3e13542e587eb0f463f6c38d87170afe1b441ac806284471c141ad812700362b520acccb500c5049e0ac80e30746006c09387bf044609cc1ae83cb031a079c7f6905101f2018c080890f01e20d44874435d874605641118b3484e72d34490891f25bd088e07181270f7e1c141118273079606340f3905101f2018c0808fd301e20d460a981f920d909ce111870501c6049c0ac85ad0746006c139806302e64fd4ab690a9167219ac1a1c303279d09ce7e994b902a62094ab68ffd2099088e07181270f7e006c11183cb031a079c07c8101122603c2111c223024f056407183a304e60d0c0939699036226dc170c5ad05c25472093c12712f50d0e1d1801b169a2734490891f07965a640c681e70cd60c1c2c58595267e372429e85730e2e1cd462b88230d023ba2139c35d04e50b866d887ea84e7056407183a907460b84031827307f50b86b018153034a09ce00d8b41138606343c68343060e02ec13983db1a3905660e885ad01c60e8c00d815906a20b843f087eb0ee2467c0a9956d232242a43358303279e3062170c3a300363082111c0e307b60ea41d1801b0cd60b8403181730ada4fd482883fb2ada17fc8548649009a4cbc29a83030446548c75242e18cd61414368960302a655b48c8932f215219241818ea524b63a9a0acc1b30b5a038c1d181590fc21fac3b88fdb0a1654841ae89cb0cd60b8438b435d8fc21fac7ed8bd682b3038c1d1801b02b2273447f849d18b60b866e486d10b66018a0acc01b13861c140d98d1081c7038c0ac83a9155506de36486d10b72018a0acc15901c60e8c00d81b713fe27ac4fa855f0b3e517486a882513f23ff42e585c909aa13044fb893f205227ea0dbc0e3036e0b821acc3a300362b8418394c5279e2b6c6dc8ad8836f1c140ac80e306b6006c548801b1142227c1d483a3036e25bc96f800504f209cc17a83db1b9506de33583a9060e009433d835907b606da1acc01b1b7216cc579863709a60a644019580836f018c92d8d8282b3038c1d1801b02b227fc4fa81b72a3a1fa43cc835886b7167c1ae4359877a57b20acc0e302b20b861d18ac88407548c7cc4159836e0fdc8f3412b8b5247da093d51d0fde20143f58fdb0cd6135438b86f92afd038e101812701c60ea400d8a310abe216c42c83a3144e4354515812b140a4b7cada90bb0e46018a095c3a9003628c42af83a3144e0d9cad940e3824e080c0ac837307520e8c2e1899700c613f407188d3119e2c5496f83cb088e05d41ed82e11b7216cc12580cd19fa0ffc29f85ab0a3e0ddc0f3812b06b651bc5b142e18cf62f1c334835881c70ea44cb80631fc61fb485387eb0ee216b438290bb212a48bc17b86c902a602d417088cb0cc6038c2d995a50a3e0ffc96f40e38752038a1b9c12705750d667018de30596374a170c669163236e42d987ad162d0566093820307520d642b08183221206cc2d68fe30fd61dc40e58099233e05643f788052116042c1d183bd11a2233417680eb01de0b54170861d179242c43ac8bc50186505c26f84c904f237421acc183036616b41d483a300362f344cb870523ce018c3be87711fb6072c9ec871b016a2f4c3318db90b662f44158920d17b104feada8062824f0e8c1d48203027e0f6c1ac837307ae19ac2d6855f06fa21a44358a0b25be111c17a93cf14b2244433d8a5b1d3639bc06084c905c2349c75081271acd0df62d6945d21aa20947fe85c90b9613041be8a4d14120dfe07c88350a9a079a1bec879020228445378a7512224b7a1b9c01b14a50d661ed85ad027e0ea41d1835906e619aca8e82f50fd64f3c6f18fdb14b219ec38b8db91c750d6609f83a300360d621b9d51d06cf56d4675435d8cd60bda1acca6106a30ef468b42f7ab22547209fc20305ee16b41d483a32a3a265c3f580630ee23f6c09f83d707b60d641a884470cd61c6c38b85830d92072c05a91e313ba19ec0f986130b6619dc96c85ef01e10d662b083a90746422c0c1910906b20bb41708dcb25f237921acc5612116060c16a910886a354743f690a70fd6142c7ed8771169219acac68db90b661c5c83e87ad168d04fea8e87eb1fb61dc43f487990b5a0ea40da90bb0e0a48bc84a86c90e360a3c0a9829507060c841b383db0e0e4dd409f42f787520bdc230866f061319ec1a742f78746006c17b8c5b0cd6061c031801b074636e462b86370cd60ea41ed830885ef0d440da904700c636e41d4866b05ea0f6c00d91d505ed0d461d4801b0cf60e641a7c2f50049080e1d483a30036080c1a783511462289c27f894486a3006c1a88fe30fd63f6c47f93d913350d464d182d917990d3e1d4820308c219ec06080d90cde3422160c56b07f1092e2d9852a8407080c12585ad0752) (ReplayFast.packedGroup 6 0x1840a4856103d62f7c5f281b5064d0876030814908c23f8c3f58771043a2f7c5df831e843b3f8c23087ed214e1fac3b88bdf17c60c7c85d90950b661eb20f5cbf321aa301a0a4c24f18620f2c0a481eb11b20edc94d86810576037c527821d149907ae1278c310b4207ac0ad859320160caa0f5c24f0292168415d824b03d50c9e095852121a9092e3558a468293093c0308c3107964a442e2837f029206f446c902d0a7e15140bb832705c105de2d986591df64ada0a4cc3107960dfc080824f00c24a44125835b0a2e3e9c1f9856b09ca52b40bb8031088605242a681e286b7093c2d0832b948e292c194d2c520ad0c9e2608a4e8497168412586d30faa20847f98a4683d707ac52d42e180c6092c78a91f8857713242608a74849f018451a424b8b42171c031924d0da642da0f5c55f1fb1079604e952a80c30184a5f414f9e9a441a090c7051fc220b43b8879b1fb60e0205bc32106c90196897922680c302dc12784d5186202749ab87f50fde1d7c4028061061e0814032830101fb0fdc57f812080cb093c1808c310796093c05b80fd00c20c3c2d084d526ae1fac3b88fdb036e08142b087ef100a1fd43af87ed0ed63c4c085809d0b8e0fdc0908ef90d02144c3a2815320920bc447b81750d1630740329307033e306c0c0942b0ff101961e592ad11ee1d14102830f0b8a017ca149399244e099c225957b0ad619040c9845b082501860f280fd049e02dc61883cb03d6018404682ef00ca053c06f929a80c30c0426a935706ee02743f788050fea1d7c38f805307d607447468e5d078a0b9c17487a1023e1adc3a3806103d907ae0f2857f01f9079607e824f09aa4d5c3fa875f0fd63f6c3b880b718620f2c2d0835d21be0bc4364832703ca0bbc06f811f00ca023207ec24f016e30c407e8301040a0c3c26a93570fde20143fa875f0796027409083f71d1a0bb46b241b7a45e1c1438d80b5192503f6127830103d6093c61880b7148e29f450c855f013a218c194870d09aa4d5c3f788050fda1ec41e58639218a1ae443386810d1619a439a8a79149e29342a786e701fa0d6c0db86fc83d7093c26a93570fd63f6c3b887e90f3230c41e5809d036a425486f870502a61b241b28321035e0e0c4c6843a816f30c412780b7079602742968223176902de127879d0fda429c3f58fdb0ee21fa426a810b0b42114c16c8705245e425486f871b016a02dc0a986630cce19940f5831f17762efc2d9824a83d7171c2db88571456157cada86cb145e2efc2d98a292b2a18dc1f484270a5210340f5424f849e156c7f187ed0ed6429c3d8856118620f2c04e841d05c2081415d8843108e26dc53e870d10c60f8413b92cb0656017c31891ef1376133caeb842b033e14bc0a986fd0d920da215dc205061e0aea170cc310ab6093c20e85a8849f156c61883cb013a15f427b824f0a5a3f8c3f58fdb1e261dc42d0899b05ea19acac690490a164f3c2c1907d05e20b8497189c88afb156c2be85a986ee2622127c24f133115f661883cb013a14b42be857f86ee2dba2becc310796027429684472522014c72081f9066a1b042ef85f30d8a4b7c0ad8f6901f2162c2c981e7201614fc810835d0f8d156e2ad8949186210761e5841c8ab730c404e855b079614b4523455b98620f2c04e837b2522111c5128e410cd60cd43898df68a5b23647a9961c83d716b40f542f78b3e0bda295c4b72bf1149e0518ce88a47027498d4513813a4fca286c01b1bed140e04e850c871302741c444ff93b2395a27bc09d24ad13d604e90d886cb02741b24369813a0da21b1c09d06c50d8604e8360875f02741d743b1813a0ec2279c09d1a4913b604e940c832b06540bb44c5813a268219ec2ef067912ee2d78b848463027411844b5813a2d2a259c50314bd068e01881a2891702743f8432f8af20cba23dc09d240511b604e938c88af027479a4451813a416a226c59d096910de2698512885f0cdc32d44298b5e3b721d4c05322bd066e7f187ed0ed6429c3f58f130fd215842db84cf0c6e066c1d443278e0a3f8c3f587710fd21e642b0809d036a483c84a8327016a054c5c643f989aa0fe220ec09d2375102e1bb8b7c87f30c0409043818e0202740da81af1f62568c1c083210d92198c138876087c30f1c102830f244e526c1f043f781be3ecca4d41218d6e1ad4318866304de048416343eba6da087c1f0c19322610f067e189fc823b168405d84d502390eb61118948875719ac70143a989ea05740c287dd083a067a1d3c18d2aa90e8e616805315a90b8617089ca80f701ec7b6437d87b627721aec55506b90dce3938eee86cf1354414409d813a05621aec15d03e32394a8341899baa018a0acc01b0e71027e0da87050b6e149cad993a30fd21fac6738f430f3205640b0815723a60e040d7809f03e206243f342d78cd60d6438b8fc905ad0d6e0fb921d0ff10d6633580c1099245421a8c4c10d16212a18fc31f05ad0d363359396863f06d43ca42bb8e0a06d42d08fe30fd21fac3cc87711fb6425491790df0e36054c05a86c9069909ce1f084f703d5092e5129411177107960f281e70a7e307a0acc4f50b4a1d22093c1730495027604e80e380361d0204ec01b07460ea40718127013a2ad455687050abe43545578fbb0d921b440ac409d813a0ea400d8bc107520e8c5da87050b5a)) (q (ReplayFast.packedGroup 6 0x6cc0ae8183221a5854a05409f813e04740318145140e3bc4496414580c616842aa80270b9a1fac04e81450b8e518c187835a828b3c4c824811d04462812013c14500c640947e38027134e05160318fd500c657ac0ad802700c6054c0d280870289056e03195eb00c6009c0ae8a34828b1b840a991910da2192411b8e1c81d70c4ca314027828a009c0ad89c507920514013815b00c603ac77789c50e1a1fbc40287ed0f62155442088450da257ac16b815302c2055c4cc80e7131208c496540e78c72039c37e40eb804e03aa0adc02700c60dcc075c11d12f1009e668814500c615540b38eef0fd23d0c01380eb01e706cc0eb40eb813a1684031855502ce3bbc3f58f13064a38cc3df87ef100a1fb485380eb07921c3400b94b507ba0c4c17780630b421b44af582d702a62d8cab6960b0c722ee46e282e902b503ae5be863905f60d4462380eb0d023274858878b112e30e2075c91d01e63c043d58c3909b621dc6204027828a3344075802702cd0b5e0d982d6804f018c19b837b06fe295448b891b004d03ae0b3835d00c63bbc3f58f1320920f240318eef0fde20143f687b10aaa21844328a190c721b44af586fd02c2055c073c6e70a661bb437491b122121a0417d80eb01ce3224359435d881629520b3c09d0b8e059c18a946282cf0d7471987bf013a018c08e85a1168622ac4568b0102ce0f24340868b07ba46c459e854b173a12b21aec35d00c50dfe1e484f686bb047490b8a0886b7047450483771601075e8c884f702a60ecc8dc88ed03ad0cae04e88b882cf22b4455863905f60d440ad8b3d167203cc7818166864b07e40f984b48337047459a4145827e05144db80631dde1fb4af581532ada069402f8c19099e446a0c2d18d2235051604f8045827e06cc0318eb7148d009e0228026813f018c09f811d242e282a04cc3b321162184432809e804f3bbc3f6876b0fd63c4c3b887e91e8606cc2aa815d125a060c886940b030a0ddc0134045925a1bd40cd40278d9a067c02280992bba009c3aa87930e860c940a2424b8c72596210ec18d0e9906e63348f32823f0c04072811e83632554163415b8b92133c31d9532823b52fc030c15b186201849ea81b1023a06e403188f7031a5a642c583cb1232079a0dcc16321ce13544db411d82b601849ea818d023a237c8288116823b056c03093d517be018461883cb013a0f74177855f0362056c0c681e701be5a642c593d5136e23e43ce84d5023a37241d387ed176a15cc3d890a7011a18f460c41b180c2063461883cb03ce03e4080815b27aa23dc60e8327102613045ef806302c6439a0adc061031a30c41e581e72d32162c2d081b10c4e056c031856d123252b49158c1e836301840c6905100c63bbc3fa875f18620f2c04e83dd05de079c06f9699037606e40d8832b09aa047c02f824a83ff3fb432481ff043a14d2195c18d20a2045c19393d50686211c0d285130e060b8601982e0864f06340f387bf0c01078e82881a503c6003c28993730bbe0cd423d42e183ce1a4c495424f9f82308a125c061031a16840d681a50aa6054c71f421d80661d8a0ffc18d1fde3fb40d681a50c9215b42ae8827043e0656001800f032907f62f185f5116a1b8c58441e3835215cc04880070066144a0bfc14313890526a4687fb007a367208bc1f90bc607cc2fa86dd06c503ee2f391270a450186a5f806106de045a030c1e30d02045c7f187eb1e264124031817f00c230c43f7880501f600040a48223037a0f2c5d283a510c6092c18f830121e62f920f1cc3111b203ea0bfc0610292269a07dc11706de045c0308c31029205fc1bb921700c607fc07d808d03930f2c1ee40fb80c2045c7f1814902fe485c03181ff01f601840a4811702fe23fc5f240fb8b4201840e481530fd61dc41ed80fa83931fac3b881c9036a2f7a07dc5b300c230c41e5800103c614fc2a789331f221a6c96887350bce17b487c8f1901f61a5a0f1cfa70b66135427e806118620f2c00081490b8a16842e381e303ce06c42c981cb016a0874a2791bd237e093c3978f670d2e1544250850f03f9093e25c84a5257d08767d385b32012147c29e83ff0e6a453c38584a12c2507fe7f187eb1fb6088c5d390df27b21b245d585170b663f8c3f6822305322ea20bfcfe30fda429c3f58fdb0ac226a40f890df27b20d744d78063177e16cc4d6417784ea07fa08bc117037a01840bb8001078e05240bf879d09aa1fac7ed824f05c20874431824b063e500c526431f89fa17f2125cc492ce908761d281eb875a28920bfc149129105de52a906900c2291460087e0822f052408b81770b42171c0bf894b0da6419c47f87e109aa160c52d87eb0fda16cc3b88fdb11de072c38b8153016a198c7d3959514b20fa4292417fa4d6045a0bbcfd500c5056e0b185a102fe3fe208bc14900c228dc4a3815b00c605dc00083cb217654742af86c90fd61fb43f781f112621dc4853880502a628f491790090b662efc29e851f14761cd41f484d10d0242c431b8117085905de0308a4520d628da0adc0612b6a28da0a4c5c70e8205241b7806118620f2c0a492910b8a056c0de88d9205a0edc94d86810a7e151406f81eb02ee2f942268be683d7485c031415b80c230c41e58149252207ac0ad80f90b16079c29f8fe30fd63c4c8248063256e4df45ef41eb843a) (q (ReplayFast.packedGroup 6 0x8c00b8c3101de02dc09f83fb04be0da43648108827f0f240a24109808a54743f587f51fb61d7ca6e899909aa03848fa8f0b00be174205bc04501321b2405b85332a3a3c2c3f58fdb29ba5982077c70d079205cc2768e330ada027427e87bf232255b41fd814516da466cb0594b5013204d4094812f23621b6c5fa9653042e007c261884d16c616cc51086d91bed02de2af951d0fda1ec437e863916c612744c4409986d202641b2401780e2008c618813f011a01140b9830f012a0f2438694b5008a18e482880171b8a06041738f0a812b192412d85db021101c6038809503d602740d985a1202e4a7c3b283b30fd60f743b88fdb063202dc02f825f01de054c1b496610d921c5c0e582971b5d02de04e85a1253e1fac3b88ccd033a467a04ac071013a008c02285a102b602dc1e4870d07ba023418794b502c2025402f819b25ca059a0cdc5171f4e1b6c1af825b0985059e2e787f50ebe47d44a44161813a0f241ee830f011a059c11c824504a2369c0b08dc482cf331c11d822d19a633140b0c20f04b5056e04e814f8046171c2889462823f412ca1b410984b63e5c16040718366008c03883b30792405c05bc68d14a901c627b8023013a30c4386832b296a011409f8313029e01c408484c308120bf408f823480e3412c02284fd02b604d4038807d2772007c42694170b6602dc15d8df282b701142b590d3016e102450c414f86261c34a5a809d008a192412d856b0bba3c9c95a827d1f12505c562809d179504fe011809d0b8e518a08fc5dd04fa4ad40a78396816f168494f87e91e8602da084c1b30b4228642b08183202e4a7c88487ef100a0b5417690b116e502de8868377016d03ce15e82c704ee19d2077c5610306404494f40df86a6300c28e40b781de2dda04cc35322e5008e05b809900461aac08e8b3a816f047459a8099816e065c06f8099008a141408e951d24d60ccc67340df8132008c60d8bdf017754743f58fdb2805026605b8099032e01142828ceb2a39026605b80450ada06cc2d080bb2a3a1fa43f58f430ee2142c06f89b7099602f482f86691fb61e8c2bb882b0131037e02290510302474c1d9814506262ed205dc023183502de01180b72ac61aac52640b7948e1f840118903183502660a9851d07d21c72011c0b7017606cc04c8023008a2f7c08f8a470ada1f8436987eb0fda23bc3d890a702a613547d38e0b183102de05b80ba81870cec6d640bb823a2cd405d80c3008902ee04c8023008a16cc08e8bbf24d62ca41538a06816f1c6401140998046011404c856d016e1f843f680450ada05cc2d9851b1f4e14641f486c909aa149460c4099804602640cd8a470ac2060c87e409981760cdc06f855f0131037e04e9140817701140118bbf023a042c04e85a10176037c7f187eb0ee23f6c0db82a11869037e08e8a0881770474084920f01762c4a04dc2e31bf1008e09f80df004626dc2af95b30fda429c3d887eb0ee201142b680f30136467c60c815302af133c70540f38abe56cc3f48f43008a31bc2b6809d024e05cc07983ed2192085c8e983130766051209fc0df004604744bd811d008a22bc9768b470ada16842e48637099e1fac3f687b1214e46940a98173164a1b4c47740df808a008c061c56d016f157c09f409b8a2e52b49764023818602dc01189b70fc21fb485387eb0ee201142d985a101be026c60c40df8fc21fa47a1910d01be060c3f6876b0fd61dc42af8045023a171c7d384e502a64d640cf8377016a017c85483150275026e04d919e8187008c52340b7823a2cd4011c0230abe56cc3f48f43008a14148f38cea8137133c31b855f05e5008e2af80450b66047404d80230fc249ac5df815b2175026e2af85b3023a250485d8fe3177e07c43f6815712fd008e38281b50abe01142d984610b421f845df90bb03e20bdc3f586c902a6198c3b881cb016a0ac405b855f03e206d42d087e10fd61dc40e580230fde20142db87e904e61e6485d86cb0d9e1c1417b811d035e0e0c0f7809b051e193c061875905c60b2c3fb90b10c662d64260809e82b707c43f68a071652055e85387ac828b02741ee413f83e2278c9d1411f8fca3f8a084c11d1416114c50240e7801e3c6a04fd5330b9901160318fd501ce018c2aa85a1004e027c08f85cd0fde20143f587a3008a042c08e88a904460c0458883a5028a0f2438686e11de2442c09f83e9165215cc0ab840f02122cac78184d717e2364c2214157823a042c596810501ca35d20a2c11f023a018c2aa85a10b9a1fa47f48fe71665047e0738063004e027c6188045079238cc04e82230aaa16842e687ef100a1fd43af87eb0f461c3408e88ad162657ac885830102a60fa408f8b3d027e2ce42b9840f1b26042422184d7167504fe3f788050fda1ec4abe94d92161047e18084d500ae047c1a88b3900be18c40d5410989aa168405e86690f4e126423586810d05027e04f80e7808a018c01385550b4217343f587f50ebe3c4c26a91f500be546c0d2409f823a04fc59a404580c61554013809f1dde051402280e70fd61dc440a8a23074a1b84a7740e780c6155401381b31dde05143f58771102a056c04e81090fde20143f687b12bd61b44885837302ae0f7c52a83c907ba023443080e682b7018c2aa80271dde05145124045808a027a0a2c7ed0ed61fac3b887e91e86) (ReplayFast.packedGroup 6 0x7c456b8639077e3f04107c063212e42020e8c167150d01a6038806903132a5c0118b7a80d3059c038806900462d0461081d107660f2c62681d5227606220e8c18d122624546109291074e154c2b680632c0622640a98beb034a0b84289406982ce01c45648ad5150e167c4458963111a01a41d383cb06ce2b5a034c59f0abe15b42b98063159a01a426885cb22361fb20b3c07103a2059c04681fd2151059e0b3801b0c72083c0688df4841f18e403186d11bf643346fa41fd80360f740dcc737079d048609081d482e316b4090416780e2059c0a2802305de0744610823507b258ba0b3c07102e2059a0bfc36d17d505c617d802303a2308411a8ddb07ae37620b3c071028b2b2456a8f7112c5027e2e381d4812b1a243904071812a027c9ea83a500e202349b19463028a171c0ea80e6828b15b40b9951904463e9c8da40e792ba2a9c87b830117d21a244188a9d100a42fc8798a9e81a316bc7a3856d01cd01c61d2809f012a03442b684fd0e7216fc7a385af28fa0f6403884c301cf3e04324948b086a3c9c1fd86df1ffd03462b684fd07ba518c7a384b10b7e51f41d9817f060218e46de8de10472086204ac09f074a0f24386820f296a412c1ee808d00e2130c04a93c70c9205ac0b88b6880e31bfc0388144813f027c03193d501a202340b38a8701ce2d0c4bc81fd217e06e20fecf2d02ef169c66f41678e6e039e54380451681034604f80d1074a0f741e483b300c64f54a3180e7161e25cc5f485a50da22c1c9e190bf1365039e03181670b4e039c1178b4281cf15c42e38063217e54444bc8649020a32fc9b38b430a6a00cc14f409f81ce034403183a503fa0bbc046809f0542023412681770da206cc2ac8c41138a0db433480bd2b3e3c346848153055e11b2150cad7049b0f0c0b0c55902c107f603183dd07660f240fe80ed0b4e06cc5be83ef07fa53349e140ed954e2a7c07686d10cd24f0a0fec55902ce05840bbc9c5296631020b3c55915ae058631c81c681cf034403193d5074a039c177808d013e1ce485f857107b21924a8881050c7238040b38d4a813f018c2ac93d5074a0f243868737041e52d404f8045122a270c31c94e501c22fac71981611b2652443248d4a813f258c2d2855915aa57ac0a9919b23621354340809e81cf15649ea83dd28c60ecc1e490bf0ae216c4a8885d70962039c0fe8fc1038e054c0bb824883fb26545ca8057173d05de15881812081039e082869902fe32fc9b3834a81a34f54073808d02ee03440fe820f16864f54117c97903731bac59d86390d1213340dc40d182ee034403193d5045e169c022824d16860a7e3758b41217e15c479691b502a61b4443d424da7aa1cdc5a0422fa7aa2a1a0fac70d1ef20e720bbc0e7074a05dc0fa83d9209505de9ea80e7055a02b410f81fd016a018c117808d074a0f640e081770542054c22b84c2845f083c156808d07b202b410f948715ae0f0c11780e112c508be6ae822d1aa9083e1d283c90e1a047a0fecee7251206920fac0e7055a0a7c159808d074a03440fa90bf113a15c41ec8649236a0e5c0a580c9031e06b49b384c283eb1ce407382ad053e02349ea83a507921c34a5a839d037e07d411792a9290e3c0a0fac10101924aa411740e7874a039c2f185eb03ea07cc08b88270c8a14d40fe40e7874a0f741e483b300c64f5407380ad043e23cc1268b43015a521c15d81c50b4e156436881c72786083c4d941c5951a07144ad424d91e6039c031824d015a4f54a4383a507ba0ecc15382bb857659fc0d242bb86823e9494442a7874a0f741d9967f074a0f741e48699015a087c9ea9487076606948209289030209d415382b183661bac3808efc854f38341538aa112ba0d5c54f42a785f6357c6ac82df1ad1093647980e7074a0f741e480b500c609340a98ad7054306cc2d38f0f2a290936056821f27aa521c1d283dd079206941a092891f4a126a0b2c53b02c9083e11d824d1b79071e37586d12a0643da073c0d1074a0f741e480b500c64f54a3190bf0ae219248da8153038e039c0d6855d031e087a073c0b5217e15c4a8880d1236a054c0e386490b7e5054073936b25d6014429a820f0b1e0a8440c41c7a88e071a107c1530d32192409f80b5041e0d4c1518f1d0c5e0a8637381c78b4a1b4443d951504923cb43ed81b3038d0a761c68362851f2b549358ac884ef1abc6fa427389d2263c8d64235877a2d02112c4c9153d088e1068005003615a42d78cfd02b5027e31c809e8433522c66541f185f2258a0f7c627157507ae4a1836f130d075e031817b2389072e05680f28103020421894a7036106de6078855181506be3348af6835716fc9f28c9682ef00540bb414f981e26d402b8c04823f006408f41458ada053c0a2411f801a001400a811e833f2dec0228a968337130426a896c82cf0f0c671415b9fbe077a0a7c7fb291a50cc28c8007269e413a0a2c56d0ff6592428e904f02e20864775413f993221d2084d611182503be01183a518620f24497802318621c341e483a5002e01142e39463011a03bc4c1803d000e053ca5a84c31f02096c3048a3506624922077c08d0e1a0f241d28095296a130c37f87fb053a4ad428f40df879246ea05bc639044901c671981730ada027428d92f306d20d942c483e3041a037c9f6811e802f01c402281730ada))))) (q (q (q (ReplayFast.packedGroup 6 0x584495e944d0585011e85f801b00c61b8449c9207015a075c02386d10d12388a059d0bf0ade006c2df84fd1e8e16bc95c8c1309ba29b478e82c3237a035400a92bc815b018c3708939240e3cbc0e281050da238343448d7a80b701a4187801b07ba0ecc39b85c704d2503c13791bd0c5618b4081817b18ee016c04fc1d50241016e00d90bf0106514c0d8405180d20c3c048801b07ba0ecc01887370b8e027c875805100b646fc0ea83490241016e04887370b8e42fc05681d5012242fc2b780690c620c3c00d83dd07661cdc059858b071e175c1618435289a4efc06440518062027c875800f000618c4034830f0122006c1ee83b30e6e03fc8df92bd18ee018c0a580512936099c02d8f2501e6053a028c25d00960144792849a829751540d840ff803642fc32081ca813f024439b85c703aa01a4187809100361cdc1ee83c7027e0ecc018809f03e6081c13182571ef202ccb2f861f0c460d2c082948701fe02ac46e94550585040e95e94d3028e3ca2079d27b038d02ce034820903e6024400d830f0e6e0f741e3813f217e18fc38780b30dc2362c1aa85af03560e7a059c091217e01a4318830f00360f741d980c909fa16bc0d580b28193018c7978559038d027e00d9227013e44bc8df814a813f097400d90bf01063bdc31f81b101e6586c32b943d01aa028c2f8931f1e39011e0db89b4806301a418780910ae201cc00d873727aa04fc023809f006102ce7a3801b02cd011e1028e33137a489c0459495003e09d415f82bd01925154a29940e806301a4048857100e6006c187873727aa04fc01880472cd646f4370940f0412081c1aa80b280e701cc47440b39ef23c7413a8150808f01a41878091006259ac00d873727aa04fc1ee83b302e2082410381af15ae06b40c7818b003e09d402381a502fa23ac0648102808f01a4048801b061e1cdc9ea813f006259ac1ee83b302e2082410381af15ae06b40c7818b003e09d47bc854d039215c42df82550346534c023827500360ae4059943d28a60cc478e40b38b62544424b8471020a02ca023c2c311ce011a0d6c30f00360f741d985710b7e41040d681532bce01cc7e081b8835f59ac09f83b3003616fc85f95bf01164aa4b0b8f17253207140828f790302151425885d307d249e47068a6d0e220b0c05a81af21c620b441987a31f6e076c2bc858108d22b3a0d7c971035e09020e4c30f00360f741d987370b7e153c2a1919b2306585c0a9807302ea06e60318f470b5e4efc475816b019234ec237840482eb3f0456b4171803616fc134940f04de18ac316808b0346052a018c01b00d20c3c39b93d5027e0f742df8031295a46f4370944f237e362c304870f0b5e17dc85f93e5255255143608a6d127900c600d830f0e6e4f5409f8571006207cc1038263034a06b40c7818b003e05f413a8f4702cf4efc6f58e2b020734ec16140318b7e15c4081801b061e0f741d98031031e489c0459355029731dc090c961158e2fa455f40318ae2006c2df830f2082585c0d6803100e6068c3118419297654440d841038a9e150c97496170bbe5272073c705036a081404e830f2cf60afc05a8271229248bc364876f06c61e64a3240918e720244081809d00d20c3c0e4409181ce024401180690206081404685ad0242054c5a089c31f5e3082090c36106d20c84364879f1841040e0738103024205265f5814586de294a090c09101ce040c4e181210ada2fac2d68c2111fe1b4c82b8fb5187e20944108153177e1eec3d88d87186d048603193d317d5040e034830f11e6008a07ec36902960d8a077c00316f1039e39c8ad50b3e258c03480e707960c3c26a888b111a0c042af85cb0fd61fd43f78fdb0ebe20140778ac920ae2ae404e820507f20fdc340868b1df22b4428981532bd6018c0ba80fd0a9a105c3fc40fd9e0e12bc2c981e881df0c0418783a527aa27cc07e82051e6d039e0488145150d02fe0b983ec812301a418788f2811b08d4610407593ea280403a89ea81031a2480c907f228d01a6048801b00d202341ee87370766020405f842f16de2df40b88b64817f01a4046809100360f7439b8081078e2c044c48cbb16f90206048801b00d202341ee83b30e6e039a034c377010203bc048806914aa25245238689077e02fc4168fdb27b2293485f8be91495020604080ef012201a41bb8a5512920c2c65d868914123fdc29f91371062201486290f3096229342d885d681df1cdc048c09116f6040c0488069024204749b180ef21162c02077c11d01de280a090c091152d040e048808d00d223cc85483cb07ba0274a188023152d03461c483dc812302040348091023a0342048c06901020244068c37714a50246077837714110206034807186ee27ca034c06900360244046873707ba0ecc2e3816700e203444eb80e7037201a403881670b8e0244046801b07ba0ecc39b80d113ae054c73e818d0ae216fc4c58b891f822fa40318b7f09fa37547a385af02d642fc0a4808081a32c0c5408b0f0b5a0482048c1d100d215c42df85c700e203444eb818d0e6e054ca528091076618e417d810303730d0c0ea41039846093c107409193ae39f4018818d202655d4ade8fa90b16004408193e501210346038816700d207440dc801b0e6e2cd45a1863924a244ec75a80d100c50746034807103a2275c39b81531592) (ReplayFast.packedGroup 6 0x274048400f801e025c028809d062601dc8c88085292a01ec15a80c5244e004c0ca407780a20f5c0078051013a00041d2801b062652d403b818d1f524a440f380f9010501de028809d001e025c1d2801b215205fc028809d074a008c03b80908107040407a81ff031101ee0078097013a000418980852c52460c1eb8735267a26c479c40598b665922028c00f062601648dd83c7079632f405f807b015a027c02780630766020c02880b3017205747e0800f017e013c0318083016601648dd83cb078e0ecc189807b197a02b404f8051081602e652a81612276286a059c00f062601648dd83cb017e0f1c65e807b015a027c0278051076602e204fc9d71cfa06342b890752796021452081232bb501ee007831300b246ec1e580bf26a20f1c02780cf09ce04f407a8141217e16c424b807b0066024c0288031001e02fc027831300b246ec1e59351078e033c273813d01ea050485f85b1092e01ec019809300a2018c1d98f2f1f82027c0af80b2813f003c189805923760f2c05f9351078e013c06784e7027a03d40a090bf0b62125c03d80330126014404f89f0817f003c02c91bb07961ce2056c5e303e617c4167408d896e14ac34387ff0d6101ee5d082c680cb133c566405b9e56161c1394059817e003c046804f06260f741d980ad00ca020c02c806306ba05847e0815d143101660078313009e081403d805900b6503c8948c11046102fe007808d009e018c18983dd010601941e7800f0ae22db4027811711aa1efc9a883131c66007c9b88275058650bca7740ad815a003c18983dd00ca0f3a05cc00f009e018c54b80b906ee058450040b9801e013c0318a97012e4d4412492790b4a1b440b08dd70bb102b60078313011a0f740278063010601940568a97040a2c3403d805900b6503c77a94bb053902b61508a86811b019439c407589be4ee2032c0830e6e01d405680b900ca02fc5a08c210b5a1c1407386630e36206c7a1808d216502fe03280b90e6e0ddc8544065817202b404180bf0e6e294c0078313012e019205fc0b9015a1cdc00790a914a618e404b90528173037c00740ad8e6e01d4007831328c6008a03acad5015a01d4a8e87e91e8627cc54391e7159102b6041800f06260f74a318733015a2b52032c20527ea0192056ca87001e0c4c3df8097015a4fd482883fb2152092432481810a9a063c0c58acd15924fdc17d84cf241a3a7c56884db08ba4d1a056c0630b3e003c04b8acd0b92133c3f6818521d1020e04187370b8e003c027806306260f741d980ad03aa02ce2ac8ac70b4a1b440e393c30c7218dc3348a95157e557456040ad81061cdc04fc5c703aa003c02780630daa0c4c1ee83b3013e3cbc37590e30b4a4f0204fc00f009e018c18983dd0766003c04b855902ea054c8c88249038e2b5a041c07501062fac048c0231571020e03a8083028a01d40418739001e0c4c04b83dd0e661cc404891bd0dc246fc27e856d106e003c1898c370c6e3a4c76482d31ccd024600780970106011c0078313186e1b4c31b8e991da23b2c1698d991cd1020e011828e80ef2b24566859f065101d6075800e80db03840728a8e80c331340308ad680d351d464c8a5080cb03ec0324051840a027407d806500a2503a018c5c70e6e0752007c0910062003c034820500da01d42b484fd0b7e0c3c11180831a7a01dc7a390bf039e2204a4e804d225d01de27e820506c2144c7d3814d293a220203ac569003602fa036c069001e0814018809100360c3c07d8065281e42fc11880ef00d2081418784c5287a50bc2914047a492180c63b400f81221cdc018801b0b8e01a4187804700da01d41ee80771e8e020c103809f09ba2074007409f8b5e15a49688933013e2f8487595c121f25a0a04fc5af0ad213f400d85bf0852534c2f686bf287a0a042ab82c2810716bc2b4801b015a00140ad40778ee6075455c406d808e024439b8031003616fc2e38069061e15c40fe83dd00e6275c73e818d0766054c045807f294a5254036816b1e8e320400f406d80c607540ba404781221cdc018801b0b8e01a4187804700da4ae41ee90bf0766027c03b8209040e003c8df86430c42188c081407780ca46f492440758e6e171c0ea896315720dbc03a406d80d20c3c0488031008e1cdc00d85c700c61b840bd83dd217e0ecc04f8c770ece05ec0ea8d950602258a032d40f0c8652ec99a40478b621cdc2df857103fa42fc2eb951100e6275c73e818d292a040403f95e7008e05ac00f81bb00ca11642f285e7276101962d885bf08321544a3f86f30d8634aa023d033032205f2018c0910062011c0348205061e020c03285690b5e088c4408d0b0c421894098826680cb01a4102830f00ca4e6403b806d225e11b4b3d4065840a08c498a8064810701a4102830f0ade020c11190bf015b16bc00d85bf087204240ef408380d20166102801b061e01649cc8083281e016e2ed91271822114202cc205061e1cdc028c231262a489c31f856f003616fc2198083182205e46c58993028e1542023c0310122006c034830f0e6e014402d8207008e2c8c007c4fd0ad2003c8de947f015a43ac05c947b04da016466140ad811e597a007c56909fa16fc95e94d3001e051c8a592b304d9011e03480910062014402d820704120c3cb35801b0e6e0f741e3813f217e011c05981bf071e)) (q (ReplayFast.packedGroup 6 0x36619c8e8a81af0a4437840d58df61aea069c00f075d0316007867a812f025c05fc07511f5025e03a836b012d02ce0fb81f328e6496402140ad857e38b4021407580ea0f6c007804303ee07cc3e285f10bc6003c33b4075801e010c2f881f703e6178c33b955280d3176c966406180360f347f24051801607dc90e4019882e03dc9fe4011802201bc00b81a48027003c18a9191010a005c0098019244d008e5f38bed0af62f8a00cd41d2b41005e005800d0329004e13695a704cd0026004800b0ae6222c0c685c71fda585c1d38963152e0ecc1e584d502860182004c0090dd64f5400780431592004c2bc87888013171c00b8061031a4f540078009137a05bc3df81e28013002c0c696990b16069c03183cb03ce003c9ea83af000e0024002832d03de1b840118153067e1c0c11540178b8e005c030818d27aa003c1e59699075e3ea40f392910b1607bc19680190ada119c00583a7295a011a00cc00b001e05f43708b09067e1c0c109401780160634007809d1baa018c00b83cb022e3ea478c80f125220f74349831903361c0c0a990e8802f3754031859b24f22bd4368883c80272b2499c8acc8017014400581010bde17a42f08675002e004c3218069124a249c26386370cd2006476d406980a65a5200cc4e10e81004e00980750201005e0058013002e59f43a040178bc201442f786750016004c1f18019002e4e4c77380e501be0dd44938fcf1125014600981010e12005e3a0800b80a2005c0078043001617bc2f0867d262201a445089350cde030469a83db013a0ebc0738d27295223d410d8385067901a600983e300365a1405f4051801e004c08083e3001617bc00c85e10b66014403480d2802f005c4464051802617bc2f08050802f003c009810107c6002c2f780190bc2005c98880d30b6601a633b8f4a802f003c00985ef0bc2005c028c5b30189005e08e800f0086002c2f785e10cfa014410d809d002e19fc4584051801e02fc00ec3db01d5004e00980d7015a014c1e88051003617cc2f086dd020217bc1f2867501de076405988dd00d20aac15987332c3a03546388e9d076a2242009c0d700a2006c08083e300162274009949f278e4eeca68826304ca06c2009c0ad00a2227402985e10202481c44a8051113a241c05680530016007400c801301aa53ac44d40d781ae4f142f085ef0cfa143402840d780a217bc2f08677113902b60568e3b2d1602b606b80ad01de036449340ef80a204042f783e50bd21a5446e40ad80a2006c2f985e10dba17bc07781d9113a02cc33b80ad05663a62077c0d7109e014206bc5e108c217bc33a80510be61b7408083e301b2035c33493bb29a2481c49b93c704ca3aaa06cc5e10bde19d4028801b0be61b7400793c51d9d035e494919512490146028874081ab002c00e801900261b4444d405181e6228400780430cd6014400785ef0bc219dc005801904fa035c06a831507b603ba06bc5ef001e006402885e10cee09f402185f30dba040400583e707ca4c6406b8d290436027476740d780a20f9c1f28101263217bc00780190bc219dc39c827d0086002c2f480132792027417a834d1c5a089c10b8e6109ee0b7c3998ea880a3003c2f785e10cee03cc021800b0032035c069859f02020f8c24784d71072014444a40d7801e006400580d70bde178433b80d9001e17bc2f086770032002c06b804307b609f4b1d40f3801e010c02288b300c617cc2f086dd00160074079809d02fa23d410d907b02c61f546c681cd10420a5c38b40f3801e010c02288b30be6178436e85ef0cee517a034c1010be60f942f088dd00d23c92077c217017d03ae007877f0085039e00785ef0bc24c4433e80d481cb21b4029885281bf20e4029884881b309f406ac00f0086002c2f080b90ea2027410d40c9808a0752062c6772b4902fe2f7801904fa025205dc27d01730a241618042816704041f183e72c4502b649b809f801e0bd40214095858a4bf40214081845a399a021c08100862aac0ea80811556014c5db8737178102062af8aab00a62edc02280432b661fac3f687710f62429c5d2836f144a15b4833907d02a602ec5dd8fa702ae2ee2021c0431556014c5db8bc1023a005c5894043955602042b88053176e010c231873717861bac8ca957d17761ec4a8887cb177902060298bb7144a02543758080812b010c8248f13102255f423140818e6e2f0a021c09f012a15a42318043273a3fec0278bb700a62ac48178aae8087010c0408bb700a6257a04ac09f1c5e2edc040c043009e2662021c0ad01022a0c0408095015a15a40298bb70e6e2c8423187010dd618dc20d85631a42044c58880431635020604a810b0ad216bc00d85bf09fa0634231841b01021cdc5db8637061a0c6c6a78e92810302547a384b1031a171c040905103a902062318ab724f218dc040409588c6025439b8bb700a6541204ac63709a602cc04a8a32816702cc05c810b01b219ec55b8fcf17a902e62698637012902ce2b485af2a22015c5ed86eb053220bc7fa4043aa22010a056c0ad155606cc1f78bc2815b00a4710409f80c62edc0298ab2812f238c029888681230fc47a44083986638b203dcf4d221d01de863878480cb16cca9c40518cd60c1c9e7402380ca439a007c05102b2003c028809d0036052402883a50036008c1478051074a) (ReplayFast.packedGroup 6 0xf741e590a881234d442e1801d001e010ca31870d013a122c00380970022067c00584fd18de16cc36b8f790ea2165c0758459012204da076caa7008a2e8a075c00b0156128c02840a3802e028a06ac3dd0766007403180d50e6e03b206ac01d154a0024a3190a88147003c021866b05ea3a5204cc3dd004f0ecc00e913926a2013c39b80630da237f45cd91951729005e005801d001e010c18a80e7002e009c09781a502ca054c0b4801f0146035410e83d90e6e02569b183aa804f002c00b806301ce0c5400e800f004e054c0b4801f012a059406a913926a200fc0758a9f0132260454e84b109c2168c2278aa081d74d4418a801d001e010c3358d3501822dd206ac315003a0354031801d154a43a425884c1215902560138153062a00740078043010e04d404a935101ca1d9c22f80d5153a133c55240d5808a2dea04ac135010e018c18a801d001e010c88e8099008a035404a87370cfe2e5a06ac135010e017c18a800f0086117cb318df70db23afa04cca9f153a19a49a1402780c60c5400e800f02160694ab6813501aa1d9c10b937501ca185c04c80ef004e03ac1248ebe81df02541cc8da28133018c18a801d13ae0f6439b93631b3d02565c984c71731005e00580e7062a00740078043009e0fec6ea856d02e641440438135025e42a404c854d03163de436d801f26e64e541b0845f012a205c63385b3002d039e0058315001e08ac073812f034a03bc0b5801f014a00b2077c12f034a03bc0a9800f062a08ac00e806317fe1b8492495eb16d503ae013822481cf003c02183150456217a058c09d001e010c1b4846d288a02c471640d38cae14dc0d2800f26a63d5c09c847d07e24d6c1b18817181102062f193e0803b03ac0738229001e00743df808126ee4dfc67240818c7203ac07380811cce08e4678408181d6039c114800f1ac2034c725401d810203ac0738229001e08ac00e8e4281a70914678408181ce03ac008800f04524bec021821f01ea0204b0080d31ce103be0079351009e21ba00ec2290c9244e4a478f81003a003caff80eb01ce010c1ec81a5207e3bac2a2854901de4bf47c491f304f609f409c91210382413c27284f90e7103be007900281d7007407580f301dd03d6123823b1c4d03ce04382290c9103be6f682290986003ca9193688103020472540eb81ce030e0618df681d3002c0fa40e787b60072072c12f14250366114824881a73e6474386490822121c240939a8163003c904401d801e010c00e80b1045208ac3df82170c2654a2058c01d0452003c02180d3015a3454052827d0bba179432280b081a708a40079523040602c61108534803b0f5c114800f0916007429a800f075e006c39c870d29690076114800f0916007400d83af0e72192412d8573207e1394043854d1a99024625190388107003c041804280630cdc01840599e920252016c00f2aa6010a00bc00b0a9215142cb8ca301620252003c00f0086005c01690030cae01641be800f0e260274a1c800706610166069800f005a400c32b86550ca61c4c27a88f1002e0f5c1ed8025013a198c1d0858b00b2431c15b848d01b212c473f80e50121016600780588123027400d925e805b00b400b83d707b6003c38980250086027400d8663075e4afc39c80010122431ca1c8613056e036400386770caa0cc41d0858b091a12c4072925f1a45039603191f90da203a2048c00f005a005c02cc37d008500b6154800f0cae19dc3089113120a005c1ed95230e26009404e838500b2362401695b7281e4da409b8cbf016e261a02cc025001e195c33b83d700361ce402c91b10a7a019404e83f11ead01661c5800f0cae19dc30891131176241400b83db0e26009404e880d01ca125429a8269005a02442d9851700b214e48758471264204f465f81ea805b027406c802c81cb003c32b8677120a0f6c0128065092a00b600d802c8123003c04e8090805b14d4134819e802f48d400b402b8a86151c23a4017813a491c012848709020f6c00780e72226400c33b85f9002e0094230802b1bba36ac6ef802d1b2e3a9c1a280de805b0d1c06f8de080570094230800f0086039407582851ba20a1411f802b1b1e36441a380de805700b41a280df040200ac74240eb9b661abc6da40e581ca39543578e5281cb0a1474186af1d01005e04e801b002e000439c40178016003c1d784f3006e0274923802509120f6c04b80e5002d039e04e800f0e264afc0058653004a1224007871307b60274923809f075e194404b80e501ce00dc2798017a20611d400b8f7881cf0f5c04e9247090e006c33180d900c6039c23a83871b1203ac02281d52362466c0c38a4281d7027455c40e7994a32a464240e5801e323402140df8c0a00b4123841f251e17ea06cc5b3257e147a06bd29b0a2a077477940d5801e217c02140c3801e030a012c00f004a030e3358042804b003c1848042803b031400e80c501860094007804301aa02d4007809d00864b1c80780d7288620ec3e240d7813a006c52189f1147a13241978358804b030c007809d258e031417780248187030c1ed80c5001e010c06b80d58f8a090c41d81a481870f6c062800f00861dfc0078043018a034c1ed80d901aa0e1404e900f018635f206cc0c507b6003c3e2804281ab0e1406a40d7818a007206ac0d50486035c06c82971889))) (q (q (ReplayFast.packedGroup 6 0x1ea03bc28300ed010e9308042823f047c021400f801e010a0bfc1e5008505f6141852c82ef0a0c42e41758506548a0b8c283210505be141821482db0a0c5b3416b8506395a0b3c28326e50596141852682c70a0c6a9416185061c4a0afc283227905761418cb682b70a0c7ab4159850622da0abc28309fd05461419102829f0a0c910414d850630220a5c2830c1d05261418b1e828f0a0c22341458506400a0a1c283192104fe1419652826f0a0c735413585064412098c283234d049e14188f082470a0c8b841218506431a08bc28324b5044e14195c682130a0c8f941038506444a080c283247503fe14187de81f70a0c9ba40f585064dea079c283270903c614192f881df0a0c40640ed85063d22075c28327ad039e1418f8881b70a0c7a640d985063d7206ac2831e3d034e338804281a30abc02140cf841a010a065c283043503261518042818f081402140c38506085a060c283063102ee141827881630b1c02140a38ce6010a04cc2bd0085025e141867681230a0c1d8408d8622010a043c0cb0085021613a80428107033c0214079834a33346c08dbf033a08e450c40759bee36bc1498dd880df197400d400b80160b42032c00b19f5016e005857480b3002caba4055801643e2027c00b280d01160058f78807f002c0784027801647ba012c00b23c1007e005816c803b002c81a401b801617da00cc00b003d005e39c8013802e013c03180130032198c0c340198036030a009c01d0026006434c8315009e018c00d8009001e009427386491c6e496c9ed86d11d95009600780430cd6006c8ec401d8032005c027806300360024007804309d242fc33d801d0cd600947608a77096e29ea012c66b030d007600d8019217e003c33d8699008619ac3448ecc8033004c18a804f003242fc02d401989c24e7400b8013062a013c0318009001e010c32480250cf600745ad803f0c6e00640138b9a807f29cc635815d01820732013c6390b4e006453b815d00d6060c3688fbe803b004c0278315002e018c004801d004e59cc50e40278c6e05da00ec63902ed0066263866d1db5005e0098315001e005c00c801d004e00fc270939d0c9203644c0867b1db60f6476a83c3151a131c545403f8026009c00e8019002e0c5400789810cf61a6432480d90d123b8a013c01d0032005c0098315009e003c32480d9004a1a645c74025a7be32747bd8b60803b004c18a8a968033005c0098315009e002400790bf1302016c54b837713f227ec38086390119005e0098315154e00240f04013809e018c00d800907ba006400980c9003a005c5be800f00860c0c3688e98803b003ca22925b003a009430b821726f2001405d4025801e010c0588d14803b003c021931724aa09f471640198026013c0318019001e010c33585a700121564368818729ba48f441288210fb21ec4284957d0dfa0fa4539863101122cba00cc01b07ba004c00bc3b3001e0064021401395ae006c1ee83b30d12003c021804f00c61694380866b0e4a20b47ed86d10e29002600480850a6e0c54453800f0086005c28183dd003a491400987bf004a4fd439b872d004e00fc0a0813701721394a91965f00aa3ce201fc00b001e002418a80850a6e010c00b8503003a0f7492288a700261efc9fa80250e6e1cb4013806325be4644063888308ea020c92a800f00861b4473d40278cf616d4ab080b8804b02141e78e7d0e71007664893d7026d005e0078043002e006c9a8867b2a51005e004831528c6027404288a7002500462c8901521223d3a004c0090022013c39c4009801200440078025008a034400e801b0ae24d445b6867b01921efc08b8016803b011400e800f008603b446189fd0192206c1938fe926c643da012c011003a00946188aa4804b002c008801d154e22140318009001e010c89c93512aea2a7433d803f153e2a041e18ed2801300740048027152d00261d98011003a003c0218a97001203b400cc3c121ed0026005800f003a002427e856d16da01d461d8f79003219ec03285b3004a4d845c84019987601d42b68b6d0031009600585b318de15b45b6800f1ef200644038ed7193d00661eb80a28013002c008801d001e0064040867b26a242a467d80ed004a00245524025801e010c02283d5170d006600783af004a4d4400c40258016003c1d7801d215206343c6802d03e608ac6b087bf20ea028c29d806f11b5006602783d901320352008c01d00220f2c1e487372151004639b8097010e009439b83dd001e19ec021870d209652d400887bf002e063c9548b6d00de036c00c853b0a7a06942758c6700ba46c422f880d06a60e5a008c087004a412c1ee800f0cf608ac00880e7000a01e48219183006e0162043c0eb079202441ed904b0e1a003ca5a80ef0f7e021c00b818f16da01bc29d853d00ba46c40968125101a33b41ce408781de1efc07583c901221c34a5a83db2096003ca9180d301d2241404340d396da01bc00c853d1a7246c2043c00b001e03ac33180ef1c661efc1e4809107b6412c1779351003a3de4074801f0aea573433b9113024e034c0438135092e16645bd8045279e2a72077c09107b603ac38683c9001e08ac00880ef0e26312c7ab801503824a0a077c3c92096003c073800500f203348c1805980b246c2075d351012f00740c44091a6a200740078091075e) (ReplayFast.packedGroup 6 0x4c1ed80a1290e057c0be801f007a00be28380628057003c00983db2aa50006011801307b20f6c0078027005e554c00783db07b2004c0118027026a00bc01896350b8605d46348489090e34e401587350b1a16540008131066e11846f98df11b5e037c6fa402bac6a153c394802b03ce0592018c16b029658d40b6839701d200dcaa981751a7246c429e93e70d3611b2017c00f2c6a029471a8e311e46057c02a85dd007614f434d806308a24a5428340278e72008c00983db001e171c39b8031005e052ca9480270ae215a4a9a846d03a900c600780312c6a42fc26c93df1e8e1612018d44102ea3d849ef402f87b60f6400980230e6e00bc0079635217e05dc636816b0d3203043358ecd02ea06bc113826a805f003c060802f0ae201cc01386152b7a003c791896300da06da013d4410b6212042eb402387b20f6c0078077004e1cdc040963702ea01042b880592a2234e4082802318da258c0368d72804701dc013800f00f2195c08180c1008215c4039817507b60f640098737035a58dca8882270102016408285b10bae12c40cb81af0b7e08a4018802300a237d41e88ca1008a320a011c363004501e601380410ae201dc00781750b7e06b4b1b951102c21cdc1ed83d90026030469c86f3096601cc04081af044e09ac03f80190832016408285c71cb6566c03c858f038207542a89355013901e60828c6d1c0a383467b8d570516358a028c65700a20532020c077001e009c0d681af0182004c1ed807904d639b4020407982ea089c006804182b63962013c04100ee003c060801307b202040b0817500f24aa40459183044e09ac093802728b21ce203cc077008201e400983db00f7003c72c865702b6025c08180050c22145c0318c110a0d0106007801307b6010472c401f8102040c08b944f003e144a020c07900ee0f6c007865726a601ec24185b3028a040c03180951bea141c0a980630082107caf586d113be34340888d50812b01dc03c807b08fa0f6c6f9407b80ee003c07f8bef00ee195c0078109026e13c4258810302c2056c05783d9002a0f6c03c935301fe198c00982ef07360c7c42886810d6a200478980630662546c1b44079818a01de007801307b6217a02ac7352362044a024c109028e13bc06a80d6808b012402a4003821207dc07580ab2ca2011477980030a9a129c3ba405586f201ea020c6f91c1d004e007801307b20f6c17795291b9a58bc0c3809a807b4b5c28f401387b20f6c00781090082015418a80db01e6004c01e807701b20e5403c8ef301ae14fc24f4079801e015418a80f302de01dc06c83db07b200f443980db00824cc47a880bb00f2176c2ee8211012a003c728800d01ce0c54009800902120f641ed82ef16ea2dec2ce80c323621a047909121012604e425885cf0fde20149ff40c38a7a150c28e85b5029101e60078f5100aa0c541ed83d9007a059c03c40bb8cd606e203bc3db07b2015418a803d001e03cc0b78365209e185c0ac8e390bda1b7400780770a7a46c400b403d801e0024079803d0176030c2ee8e51015e0e6c3868016817700f41a98f7480ab01043a5933107b637dc681800f0cda4bfc5674041801e010439b811b120a0304201826115f21a6402a4041801e04247a883d900820c5406d8873054a03cc0b784931c92162c9c380e5062a0f6c03c4041801e010427e85b326b6037400780c104c20f641ed80cb01da02ea065c4fd109a1ce205dc00f02b601561ed8df71bea1a746fc40459de613bc02a4041801e0f6406080cb008a010412f918323621ce2022c0cb001e0f64060825f022601048c195e48083003c20180c104be010405d80eb262e06ea020c063001e0f6c1ec8403021201040d5817b0242124c8278f3d0a0d010600780c103e60f641ed820b00820d4c98b9315008a0402020c3d9001e03049ad8063019601041ed840304be042407780f11e7a0e5439c87350a86165c23b850681e30f641ed800f032a06ea077d35b001e162c2c7859507260534a2283648197003c1ec840301da02bc00280f101de0104060825f120a06fc34c8c9d09ae032c2038e49270e06940dd41bf802a001412f83d907b61cac1cd81bf034a0d4c1f841bf82f2097c0ddc3db059a59dc4a44041801e0f6c1ec84030182097c13081bb0b66241424786190082101c0df80ef1e06242436e963d1be61aa46fa41bf8b1206fc224854b2bc906fe29e95e48377042448284908373371c0dc81bb045a03ec6db41ad835a003a0ddcdc7047233520dccdc7047638620dbc28d1ae106c6084839101bb042408980dd017506be0ba94ba833f067c55e41ada17e58da009c3170e6e004c060402f805e00dc0d241ab82b60014add41a381fe217a0cfc0531571011e07e804680c31c34030407b847607b203bc07b00ed0676004832280a31b1c028406f83ee01ba08dc73700250456728800e8133496404c409d813a0fb2058cd150161023e22a85b1011d01461ca865e8097012c028410f821e0454679811b1a85045608a9548833737644bb8d02832b02ac08080ea80df187c037417d879a05f208ecc2d023a2b2a0aac1090921023e0aa81c3011d055602581548323106c049418f88fa3e1a087cddf1a0e043c6a4418980a62b22003c00f0cd6001c1a741878c2606020c2c2832c8506061418f7a81030a0c040407b8506)) (q (ReplayFast.packedGroup 6 0x36406784230121024e04980af0846035a061c4e72c6d010603180410846030a078c1b101e1020602e84230195014609e810f01d9012602482e500a101fe03f8081083e0312003c445000e044a015cf47005503d6207811281db03d4029896281cb15bc08940a98152014c547400f83f207dc07280ed111d002600780088027003c009401f801e007a08ec00f023904d6007819e8263003c0c2412b801e54c2090c00f0745047e0078d188237003c5984119801e30ba083c00f184d03d600789b881ab003c53440a9801e2d52050c00f1851023e0078c648117003c5244087801e2cda03bc4450225013e0458112804b42fc089401b881e3c0c2b785b10b7e1a44347872f0e56002c05080a921a22e04a6485010049002e005804f0a020fd400d402d801e1cec85f802c80cf46b40894065801e0c8a01cc00f159500b60078019005a2b2a00cc019005a00e4032800f05e25a245244065808a00e4178827f003100e6007802d008a044c2b485af007206340d380651372019ca88806b801e12fa033c00f28f6054c0834065801e16bc0c681a726a251ec0b984bb2a62009a01cc00f008a00b401c89b9273a01dc0328019036a044c033806b020a309c2d785690cd2009cb1b945528a612ec0468bad281d019e007811314ce29a433486370256009ca2a80d48073003c03b8065003200b40898067007101de0078065005a044c0438a670ac601da043c00f00ca00b40898565184e01de0228f47096201942d78569003216b4382811327b219a441280270f7654e447586c90c6e159c29790b480cb003c00c8045005a24044dc80652ba21f2408984d300ee0eec614407789b2023c03b4065801e00b40228901137215a408980670c6e10dca888a6880730b64533402d80a6011400c81130f0615c401c802d26a254444b1843715a100b602980391116044c56784c7232a38a4569830d00ca258a00cc00f003200b460b4061801e305a016c189003300640228fab0f06003c7d58a49001e044c46b900d0d0226e403384d30c6e0c0435b880910061db43dd87b109f622243e385af1bd1006608b8045079a039407780e9037a1c349ce863501ea40b494d88d9007e4a44aea8087032600b479089090032514c03080b102fe04a400b8104822f003c0c48c16822b003ca5f41138226014c5664113801e3092088c00f1d2d0426007873a820b003c54b805316e1040e007873e800f001c210402f800e00ba001c007000504060038e5a81ff001c66040fd800e3932059c0070165010e003804281f3001c08f40f5800e05f2079c007023103c600381488173001c05c40ef800e218a076c0071c8103ae003964081d3001cb0e40b1800e02c2073c00707a50396003904a81c7001c99340df800e4c7204cc007013103760038d1a81b7001c69940d9800e32ca06bc007196103560038cae81a3001c69640cf800e32b2066c0071a5d032e0038d6a8193001c75940c5800e3a3a061c0071be103060038eba8177001c73140af800e32aa056c0071ad9029e0038ebc814b001c761409f800e34da04ec0071bf1026e0038e46812b001c0564093800e31e2048c00718f502160038ebe8103001c749407f800e3a4203dc0071cc901e60038d0280ef001c6774075800e356a039c0071b7d01b60038dd880c7001c666405d800e35ba02dc00719e901560038e7880a3001c6e64049800e351201dc0071be500c607a80c8805b03e49674027800e37da004c0072a5200b4b1a80090e1a170c24480a7004d00b6003802d19fe00c2016c007005a241467f819a805b001c67f802c804f053c67f80270075011e0039300808b003c3a0400d81820032020c0071be900f600395288077001c4624037800e217a000c001062d004e00980d080330cd41988085019e0062017cd33118e3a4a007c001013e00bc01b803b246a378c052800f2656053c08a865d1bca12e434f8d0509ca377a01dc001005e00dc0078027800e009a01bc02f0002003c0039529018a12046ec88c11b5e373445280071be63384003825704ed00be000800f000e00bc018cd032c723762017c007001e00040168905033500b66fb8dd9052a340a015d185217e1d9a013d23500e9008e052911e800f001c0714017a64a091c00b401f86d62b2a00bc23b04a2336a009c261062d00460008cfe801b003c18e400981223252001ce73050e3a42000c003002e0002001c00102360c5400983d907b6003c0018009291e38c40a2885e801337d400780090286068a004c5c3062a0024007870d0022217c0ad865726a658dc0068005002a02bc081901500f6024c11b813906d2063c27e817880231c3408481f7025e04cc0928e351be612ac02a853d0a9e152c0b180110892017463382370656016a001c00100260f6c007800302663962001c001062a004c1ed800f000600b40ba8d391f3237d46f986a31bf1000e00983db001e396400783db07b2004c0008315024a055caa99441010205d4ac98f03019a016c7cc813f01d2011c07e82371be90006000802300260f64007963502d6115400f80a51c6a38c40b8957b0bba17940019487018218a4321826a8007050c024929b08fe000a00fc0270002008c007963508aa17041ed802b18d21224243801f0952564c29d8541027e1cac0ae8151005d007e011800f2c6a121c1ec816b0296) (q (ReplayFast.packedGroup 6 0x604034810526be005a00dc03500ba175a001c109000600b4022400380020064001801b0046016c01280b30062028c069801d2362007c01b861f19b9009600f80428047000400d80250002006c022807b0b62006400080ab1e8e01449ae401b80020064003801b091e02c401191430c3216cc02f401b8036026407d8637005d006e32b8905028a018c02340038e661cb400c86370b86000402285b10046000c22a90ed091a150420a86110036337404c802f003d008e05c81550061000e0228081003200040118003097a02841ba800a804700040118025803e0262011c0a3008a16c439685c300020094011807d26ba01ea012c019000211cc00d84fd00be00d49c4805a80370e443304019804a0112000c079003200040258006800301e43358001004e181c0ba8cdc8033006403c400180f2000400cc06d000d000603c82f50cd6000400c84870c6e3a9200cc07905ea01fc000c0010042006c03b400180f2000400c4047808e015420f80e280cb105c03284a8806302c400fc073003e00c203ac3cd022d01ce0638071875200e2007c07500890016002800e803f001400f4039800a00e2031c611012d0176072856900bd000e02389050005014622a90d10146123401a805e809b039407a805c8097008400c40139f56045a006c105001a004a024c6470c46187c87640339af233740ba80688037121400d4031800a04d200dc0870089006608280138036006401980950062092c1148e3d2916004c3538de50d5a387a019c2fb0032372c0248dbd049608a416f8f851bc900c600c80491992332c1648cc680330064031801b809208e403940198032012400d86f71b79006e119822d1b550066024801b0032322c1198c8e803708a41258d7900350066114824b006200ccaf4860d26b60064026808b0096522c028404d849608a40c8804d0111006612595e9045200c4019801900a2012c045800500e1022e0b4818b0351022692586468093092c6cc824b0c4a08a417d8dab048a4da4665403f81ea00fc024408781ca00242eb408386e2041203ec07500f201f2040c07505b5017602e93f900910036085800c80fb0504076407b827a03b201fc03f01d9008601080ec80f3020c076407589ce03b2037c4e101d901b609780ec80d30234076406581ee03b2030c12901d9017e20d840680bb112408940538882044a024c443022500fe26f811280430224089401b887e044a00cc43d022500560838053159d002e06a805313f50016002800b00320422005c053000a0474005939d01421a2c05f90bf09d2041c25b819900c24e449ce83cd01de03a481688d9007e1b142a6806900de01f493a400b81da014c0058107099a04ac3de400b800a014c016811c8013138c0894005809200240108053000a022c845812100160194010400b8042014c07694b300d9001602480090042014c05f81150242017c08f819d00ea32eca5980a10232041c26e800b2af6001400a801a8093044c024802100a60172024c009004206cc02980ed01c20c0408a84d3296622f44078121020e1e0405a87cd100a017c37280490141002601081b300a60ecc1e1811b02321c34022805f00f6044c03280ed0012015c18084d301f202840408107025602f403c408181da134c18080e10ac616c426c84552b961a0463087ff10123d0c3dd875d03a64a0429880b523fa109a03dc045217e014c010807b020e068403280ec80f7011402980210786046402f811b0e1a0ecc05f808b023e0674180800901f201d4050800b020e04ac05e84cd00f3202c940400b881e13742b785c31e0655ec3978ee117e21a3c348800a80eb0c043458d0e80bf008402986310c6e18e4089810500be028408f875b00db42fc083405f8042014cadf8ed909ba022c02f818321ba3d1c178405d8216047a02dc13b01d90156066809b05220312024d19315f1010626e8112806f09bc05b810480432a1c02980868027384c70a86a11bbd004605680a505d601ea003c011000e049c01e401180da0044010806d002648d404e802702661a7c01d4021813a01b4008801300da04940244007815e004c0368131000d004e0678013004202bc0208007018600dcb1b40418026008432b8144806f195c057847d09ca044c048809301e2040a009c079002603aa010c03700270364057806d0026033c010800701fa09840824021896201b417781fb0042198c009829b0f1e200406c80dd025a016c17586b4802701b403180d90042010400980af00da001c02a80cf025a020202ac6130226004409684e500ea19e4091969a8083018c010861301b202bc08680ed00ba027c003804102261394091807305d60b7402a4041815e010204fc021002601b202ec9050043018c06c80af01ae01b401380070082008405d80c10022044c09684df0d3a032c17380a713220322010c1130022042c09684df013e11943cb875701a2017403a823d0041034623287970eae57741148000813f016c06d80dd0d3a0b9c04f899101a1035e06b806c81b301b4129800081af098400040af807a02bcb1b80cf12020112057c0af0c22035c3b384070802001423c848308e6056c08980df01fe109409b8d050201035e06b84792c6d035eb1b80d7015e03cc07640d789063cac02240cf802201b2057c4872c6d023e047805315f501b617a806c8123) (ReplayFast.packedGroup 4 0x1c80010072000c00382ff008a00140378dde800b005401c866900060bfc6f180171a7237943458004800f00540048017008a131c25b84b1000a002c00340058072001401480a8800f039401f800700423e62004c039002a19a417f8de3000700e4001800900d20ea2002c109007201140008003001a039c002806900b20442006c01500720ecc3d280748013000401c400781ea0104004400182123b14001800d018e1e0c00a8669004e00440228029003226f40078001000e004a000cb3f10aa4654054804f00820002005c611284e002c03340018002013200ac001002900660009518802f0004a294011800250f2007c001285d002e000934880070004b1b803c8003000400c84d3000600ea004c0e500a5001e1bd852280070114004800109b201ac000802900ae00b40544001801e006400180170002181c0194001807200040018019000e133c25e808f010200b400580a90772060c18280690105001e00b80010006006400d806902ea001c69c806104b2004200dc1050c76021200bc00300e200f403440018006006400080170036099402486070c16123a00dc01700060064000801d091e182c00d401d802e000c00c8607003701240038068802f011400185b1000211542468af90c22006c032802b27be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32961 : (runProg 6 (evenMask 217) (s32961,get4 s32961 0) p32961).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h27 h28 h30 h56 h60 h62 h64 h78 h80 h87 h91 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32961 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z907,(R Z4920 u78 78),Z907,Z907⟩,⟨Z1778,Z5617,Z1778,Z1778⟩,⟨(R u49 Z2529 49),(R (R Z7372 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z182,Z4120,Z182,Z182⟩,⟨(R Z1094 u87 87),(R Z5057 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1985,(R (R Z6108 u16 16) u80 80),Z1985,Z1985⟩,⟨Z2787,Z7612,Z2787,Z2787⟩⟩,⟨⟨Z348,(R (R Z4478 u27 27) u91 91),Z348,Z348⟩,⟨(R u56 (R u23 Z1211 23) 56),(R (R Z5196 u27 27) u91 91),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6920 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z512,Z4776,Z512,Z512⟩,⟨(R Z1490 u30 30),Z5365,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2310 45),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z984 u87 87) u91 91),Z4947,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1850,(R (R Z5658 u27 27) u91 91),Z1850,Z1850⟩,⟨(R u113 Z2603 113),(R (R Z7393 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4172 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1125,(R Z5081 u78 78),Z1125,Z1125⟩,⟨Z2032,(R Z6366 u30 30),Z2032,Z2032⟩,⟨(R u56 Z2844 56),Z7674,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z379 u16 16),Z4536,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1254,Z5221,Z1254,Z1254⟩,⟨(R u43 Z2210 43),Z6967,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z3232 u64 64)⟩,⟨⟨Z593,Z4806,Z593,Z593⟩,⟨Z1518,Z5407,Z1518,Z1518⟩,⟨(R u45 Z2333 45),(R Z7263 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4001 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1001,Z4985,Z1001,Z1001⟩,⟨Z1884,(R (R Z5686 u27 27) u91 91),Z1884,Z1884⟩,⟨Z2670,(R Z7435 u30 30),Z2670,Z2670⟩⟩,⟨⟨Z267,Z4292,Z267,Z267⟩,⟨Z1144,(R Z5119 u78 78),Z1144,Z1144⟩,⟨(R u56 Z2057 56),(R Z6722 u30 30),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u113 Z2928 113),(R Z7783 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4734,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1316,(R (R Z5253 u27 27) u91 91),Z1316,Z1316⟩,⟨(R u107 Z2232 107),(R (R Z7055 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128)⟩,⟨⟨(R u109 Z664 109),(R (R Z4843 u27 27) u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1588,(R (R Z5449 u27 27) u91 91),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7312 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3672⟩⟩,⟨⟨⟨Z146,(R (R Z4073 u27 27) u91 91),Z146,Z146⟩,⟨Z1028,Z5007,Z1028,Z1028⟩,⟨Z1943,Z5738,Z1943,Z1943⟩,⟨(R u113 Z2726 113),Z7508,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u23 Z308 23),Z4429,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1162 23),(R Z5143 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2084,Z6788,Z2084,Z2084⟩,⟨(R (R Z2995 u124 124) u126 126),Z7838,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z477,(R Z4755 u78 78),Z477,Z477⟩,⟨(R Z1354 u92 92),Z5302,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2249 43),(R Z7098 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3403⟩,⟨⟨(R Z772 u80 80),Z4875,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5588 u27 27) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R (R Z4925 u27 27) u91 91),Z922,Z922⟩,⟨Z1782,Z5626,Z1782,Z1782⟩,⟨(R u113 Z2550 113),(R (R Z7377 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z186,(R Z4140 u78 78),Z186,Z186⟩,⟨Z1099,(R Z5063 u78 78),Z1099,Z1099⟩,⟨Z1989,(R (R Z6236 u16 16) u80 80),Z1989,Z1989⟩,⟨(R u56 (R u23 Z2796 23) 56),Z7630,(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4486 u27 27) u91 91),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u56 Z1219 56),Z5200,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2176,(R (R Z6928 u16 16) u80 80),Z2176,Z2176⟩,(R u109 Z3143 109)⟩,⟨⟨(R u43 Z530 43),(R (R Z4787 u27 27) u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1500,Z5372,Z1500,Z1500⟩,⟨(R u109 Z2316 109),Z7191,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,Z4957,Z989,Z989⟩,⟨Z1861,(R (R Z5665 u27 27) u91 91),Z1861,Z1861⟩,⟨(R u113 Z2614 113),Z7406,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4204,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1130,(R Z5089 u78 78),Z1130,Z1130⟩,⟨Z2044,Z6486,Z2044,Z2044⟩,⟨(R u56 Z2852 56),Z7682,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z385,Z4568,Z385,Z385⟩,⟨Z1286,Z5238,Z1286,Z1286⟩,⟨(R u43 Z2216 43),Z6980,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u128 Z3238 128)⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4827,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1556,Z5434,Z1556,Z1556⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7294 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4012,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1005,(R (R Z4992 u27 27) u91 91),Z1005,Z1005⟩,⟨Z1888,(R (R Z5693 u27 27) u91 91),Z1888,Z1888⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7455 u30 30),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z283,(R (R Z4321 u27 27) u91 91),Z283,Z283⟩,⟨(R u23 Z1149 23),(R (R (R Z5127 u27 27) u78 78) u91 91),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u56 Z2063 56),(R (R Z6766 u16 16) u80 80),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2946,(R Z7788 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4739 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u28 Z1323 28),Z5260,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u107 Z2237 107),(R (R Z7062 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3323⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4850,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1602,Z5457,Z1602,Z1602⟩,⟨(R Z2456 u64 64),(R (R Z7317 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3680⟩⟩,⟨⟨⟨Z160,Z4078,Z160,Z160⟩,⟨(R Z1037 u92 92),Z5014,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1965,Z5791,Z1965,Z1965⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z7537 u30 30),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z315,Z4442,Z315,Z315⟩,⟨(R u23 Z1166 23),(R Z5150 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2093,(R Z6809 u30 30),Z2093,Z2093⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z488,(R Z4759 u78 78),Z488,Z488⟩,⟨(R Z1359 u92 92),Z5345,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2269 107),Z7115,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3433⟩,⟨⟨Z776,Z4888,Z776,Z776⟩,⟨Z1731,(R (R Z5592 u27 27) u91 91),Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R (R (R Z7344 u16 16) u30 30) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,Z4930,Z929,Z929⟩,⟨(R u107 Z1818 107),Z5638,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),(R (R Z7383 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z190,(R Z4148 u78 78),Z190,Z190⟩,⟨Z1107,(R Z5068 u78 78),Z1107,Z1107⟩,⟨Z1993,(R (R Z6248 u16 16) u80 80),Z1993,Z1993⟩,⟨Z2830,(R Z7654 u30 30),Z2830,Z2830⟩⟩,⟨⟨Z357,(R (R Z4492 u27 27) u91 91),Z357,Z357⟩,⟨Z1239,Z5209,Z1239,Z1239⟩,⟨Z2197,Z6934,Z2197,Z2197⟩,(R u109 Z3151 109)⟩,⟨⟨(R u107 Z551 107),Z4793,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1507,Z5384,Z1507,Z1507⟩,⟨(R u109 Z2325 109),Z7225,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z993,Z4961,Z993,Z993⟩,⟨Z1870,(R (R Z5672 u27 27) u91 91),Z1870,Z1870⟩,⟨Z2628,Z7419,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z239 65),Z4224,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1136,(R Z5095 u78 78),Z1136,Z1136⟩,⟨Z2049,(R Z6582 u30 30),Z2049,Z2049⟩,⟨(R (R u56 Z2861 56) u64 64),Z7728,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z392,Z4620,Z392,Z392⟩,⟨(R Z1304 u91 91),Z5242,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2223 43),(R Z7003 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 Z3244 128)⟩,⟨⟨Z618,Z4831,Z618,Z618⟩,⟨(R (R Z1571 u78 78) u126 126),Z5438,(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u109 Z2357 109),(R (R Z7299 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u28 Z1009 28),(R (R Z4996 u27 27) u91 91),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u45 Z1904 45),Z5709,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2708 113),Z7464,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z292,Z4327,Z292,Z292⟩,⟨(R u23 Z1154 23),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2067,(R (R Z6773 u16 16) u80 80),Z2067,Z2067⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7794 u30 30),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z455,Z4743,Z455,Z455⟩,⟨Z1340,Z5268,Z1340,Z1340⟩,⟨(R u107 Z2241 107),(R (R Z7066 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3328⟩,⟨⟨Z724,Z4859,Z724,Z724⟩,⟨Z1625,Z5476,Z1625,Z1625⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7326 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3688⟩⟩,⟨⟨⟨Z174,Z4086,Z174,Z174⟩,⟨Z1042,Z5023,Z1042,Z1042⟩,⟨Z1972,Z5818,Z1972,Z1972⟩,⟨Z2770,Z7576,Z2770,Z2770⟩⟩,⟨⟨Z328,Z4448,Z328,Z328⟩,⟨(R u23 Z1203 23),(R Z5159 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R Z2100 u120 120),(R Z6851 u30 30),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u107 Z3042 107)⟩,⟨⟨Z500,(R Z4767 u78 78),Z500,Z500⟩,⟨(R u28 Z1430 28),(R (R Z5353 u27 27) u91 91),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u107 Z2275 107),(R Z7141 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3452⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4908 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1756,Z5600,Z1756,Z1756⟩,⟨(R u113 Z2517 113),(R (R (R Z7363 u16 16) u30 30) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z933,(R (R Z4940 u27 27) u91 91),Z933,Z933⟩,⟨Z1833,(R (R Z5654 u27 27) u91 91),Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R (R Z7388 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4164 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1119 u30 30),(R Z5077 u78 78),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2017,(R (R Z6265 u16 16) u80 80),Z2017,Z2017⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7658 u30 30),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z366,(R (R Z4510 u27 27) u91 91),Z366,Z366⟩,⟨(R (R Z1250 u87 87) u120 120),Z5214,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2203,Z6944,Z2203,Z2203⟩,(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩,⟨⟨(R u28 Z568 28),(R (R Z4801 u27 27) u91 91),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1514,Z5392,Z1514,Z1514⟩,⟨Z2329,(R Z7239 u30 30),Z2329,Z2329⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3980 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z997 28),Z4981,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1879,(R (R Z5679 u27 27) u91 91),Z1879,Z1879⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7426,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z258,(R (R Z4268 u27 27) u91 91),Z258,Z258⟩,⟨Z1140,(R (R (R Z5115 u27 27) u78 78) u91 91),Z1140,Z1140⟩,⟨Z2053,Z6674,Z2053,Z2053⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7776 u30 30),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z401 u80 80),Z4656,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u28 Z1309 28),(R (R Z5249 u27 27) u91 91),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u107 Z2227 107),Z7023,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128)⟩,⟨⟨(R u109 Z657 109),(R (R Z4839 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u23 Z1580 23),(R (R Z5445 u27 27) u91 91),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7304 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4062,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1021,Z5003,Z1021,Z1021⟩,⟨(R u109 Z1925 109),Z5724,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2718 113),Z7484,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4352,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1158 23),(R Z5139 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2077,(R (R Z6777 u16 16) u80 80),Z2077,Z2077⟩,⟨Z2982,Z7819,Z2982,Z2982⟩⟩,⟨⟨Z470,Z4750,Z470,Z470⟩,⟨Z1350,Z5278,Z1350,Z1350⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7083,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3375⟩,⟨⟨(R Z749 u16 16),Z4868,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u128 Z1660 128),Z5489,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2505 49),(R (R (R Z7334 u16 16) u30 30) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3713⟩⟩,⟨⟨⟨Z178,Z4094,Z178,Z178⟩,⟨(R Z1089 u87 87),Z5036,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1981,(R Z5994 u30 30),Z1981,Z1981⟩,⟨(R Z2783 u120 120),(R Z7602 u30 30),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z335,(R (R Z4472 u27 27) u91 91),Z335,Z335⟩,⟨(R u23 Z1207 23),(R Z5172 u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6905,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨(R Z507 u78 78),(R (R Z4772 u27 27) u91 91),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u28 (R Z1434 u27 27) 28),(R (R Z5357 u27 27) u91 91),(R u28 (R Z1434 u27 27) 28),(R u28 (R Z1434 u27 27) 28)⟩,⟨(R u45 Z2301 45),Z7165,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3458⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4913 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1771,Z5609,Z1771,Z1771⟩,⟨Z2522,(R (R (R Z7367 u16 16) u30 30) u80 80),Z2522,Z2522⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,Z4921,Z908,Z908⟩,⟨Z1779,Z5619,Z1779,Z1779⟩,⟨(R u49 Z2530 49),(R (R Z7373 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z183,(R Z4124 u78 78),Z183,Z183⟩,⟨Z1095,(R Z5058 u78 78),Z1095,Z1095⟩,⟨Z1986,(R Z6134 u30 30),Z1986,Z1986⟩,⟨(R u56 Z2790 56),Z7613,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4479 u27 27) u91 91),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u56 Z1214 56),Z5197,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨(R u43 Z519 43),Z4777,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1491 u30 30),Z5366,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2311 45),(R (R Z7180 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z985 u87 87),Z4953,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1853,(R (R Z5662 u27 27) u91 91),Z1853,Z1853⟩,⟨(R u113 Z2604 113),(R (R Z7395 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4186 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1127,(R Z5082 u78 78),Z1127,Z1127⟩,⟨Z2038,Z6401,Z2038,Z2038⟩,⟨(R u56 Z2846 56),Z7676,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z380,Z4554,Z380,Z380⟩,⟨(R Z1275 u27 27),(R (R Z5235 u27 27) u91 91),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u43 Z2212 43),Z6971,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3234 u64 64)⟩,⟨⟨Z606,Z4808,Z606,Z606⟩,⟨Z1546,Z5411,Z1546,Z1546⟩,⟨(R u45 Z2334 45),Z7279,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3613⟩⟩,⟨⟨⟨Z87,(R (R Z4002 u27 27) u91 91),Z87,Z87⟩,⟨Z1002,Z4986,Z1002,Z1002⟩,⟨Z1885,(R (R Z5687 u27 27) u91 91),Z1885,Z1885⟩,⟨(R (R Z2675 u120 120) u124 124),Z7440,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z270,Z4294,Z270,Z270⟩,⟨Z1145,(R Z5120 u78 78),Z1145,Z1145⟩,⟨Z2058,(R (R Z6732 u16 16) u80 80),Z2058,Z2058⟩,⟨(R u113 Z2930 113),(R Z7784 u30 30),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4735,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1317,(R (R Z5257 u27 27) u91 91),Z1317,Z1317⟩,⟨(R u107 Z2233 107),(R (R Z7056 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3317⟩,⟨⟨(R Z665 u78 78),(R (R Z4844 u27 27) u91 91),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u23 Z1592 23),(R (R Z5453 u27 27) u91 91),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7314 u16 16) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3674⟩⟩,⟨⟨⟨Z152,(R (R Z4074 u27 27) u91 91),Z152,Z152⟩,⟨Z1031,Z5011,Z1031,Z1031⟩,⟨Z1956,Z5754,Z1956,Z1956⟩,⟨Z2734,(R Z7532 u30 30),Z2734,Z2734⟩⟩,⟨⟨Z309,Z4430,Z309,Z309⟩,⟨(R u23 Z1163 23),(R Z5147 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2086,Z6794,Z2086,Z2086⟩,⟨(R Z2996 u124 124),Z7843,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z478,(R (R (R Z4756 u27 27) u78 78) u91 91),Z478,Z478⟩,⟨(R Z1355 u92 92),(R (R Z5315 u27 27) u91 91),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7104,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3412⟩,⟨⟨(R Z773 u80 80),Z4876,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5589 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z7339 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z923,Z4926,Z923,Z923⟩,⟨(R u43 Z1789 43),Z5631,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),(R (R Z7379 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z187,(R (R (R Z4142 u27 27) u78 78) u91 91),Z187,Z187⟩,⟨Z1101,(R Z5064 u78 78),Z1101,Z1101⟩,⟨Z1990,(R (R Z6238 u16 16) u80 80),Z1990,Z1990⟩,⟨(R u56 (R u23 Z2797 23) 56),Z7639,(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨Z353,(R (R Z4488 u27 27) u91 91),Z353,Z353⟩,⟨(R u56 Z1220 56),Z5201,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2177,(R (R Z6929 u16 16) u80 80),Z2177,Z2177⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 Z542 107),Z4788,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1501,Z5373,Z1501,Z1501⟩,⟨(R u109 Z2317 109),(R Z7193 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,Z4958,Z990,Z990⟩,⟨Z1862,(R (R Z5666 u27 27) u91 91),Z1862,Z1862⟩,⟨(R u113 Z2616 113),Z7411,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4206 u27 27) u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,(R (R (R Z5090 u27 27) u78 78) u91 91),Z1131,Z1131⟩,⟨Z2046,(R Z6574 u30 30),Z2046,Z2046⟩,⟨(R u56 Z2853 56),Z7683,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z386,Z4592,Z386,Z386⟩,⟨Z1287,Z5239,Z1287,Z1287⟩,⟨(R u43 Z2217 43),Z6988,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u128 Z3239 128)⟩,⟨⟨(R Z615 u92 92),Z4828,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1568 u78 78) u126 126),Z5435,(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u45 Z2338 45),(R (R Z7295 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4016,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 Z1006 28),(R (R Z4993 u27 27) u91 91),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1889,(R (R Z5697 u27 27) u91 91),Z1889,Z1889⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7456 u30 30),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z285,(R (R Z4322 u27 27) u91 91),Z285,Z285⟩,⟨(R u23 Z1150 23),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2064,(R (R Z6767 u16 16) u80 80),Z2064,Z2064⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z7789 u30 30),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4740,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,Z5262,Z1327,Z1327⟩,⟨(R u107 Z2238 107),(R (R Z7063 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3325⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4851,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1608,Z5458,Z1608,Z1608⟩,⟨(R Z2457 u16 16),(R (R Z7320 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3683⟩⟩,⟨⟨⟨Z161,Z4080,Z161,Z161⟩,⟨(R Z1039 u92 92),Z5015,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1967,Z5795,Z1967,Z1967⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7569 u30 30),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u23 Z317 23),Z4445,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1167 23),(R Z5151 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z2096 u120 120),Z6824,(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z489,(R Z4760 u78 78),Z489,Z489⟩,⟨(R u60 (R u28 Z1426 28) 60),Z5347,(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R u107 Z2270 107),(R Z7138 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3434⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4904 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1742,(R (R Z5593 u27 27) u91 91),Z1742,Z1742⟩,⟨(R u113 Z2514 113),(R (R Z7345 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z930,Z4931,Z930,Z930⟩,⟨(R u107 Z1819 107),Z5642,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),(R (R Z7384 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z191,(R Z4152 u78 78),Z191,Z191⟩,⟨Z1108,(R Z5072 u78 78),Z1108,Z1108⟩,⟨Z1994,(R (R (R Z6257 u16 16) u30 30) u80 80),Z1994,Z1994⟩,⟨(R Z2834 u120 120),(R Z7655 u30 30),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z359,(R (R Z4494 u27 27) u91 91),Z359,Z359⟩,⟨Z1241,(R (R Z5210 u27 27) u91 91),Z1241,Z1241⟩,⟨Z2200,Z6935,Z2200,Z2200⟩,(R Z3153 u126 126)⟩,⟨⟨(R u107 Z556 107),Z4794,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1509,Z5385,Z1509,Z1509⟩,⟨(R u109 Z2326 109),Z7227,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z994 28),Z4965,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1873,(R (R Z5673 u27 27) u91 91),Z1873,Z1873⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7421,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z244,Z4236,Z244,Z244⟩,⟨Z1137,(R Z5096 u78 78),Z1137,Z1137⟩,⟨Z2050,(R Z6584 u30 30),Z2050,Z2050⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7769 u30 30),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z395,Z4628,Z395,Z395⟩,⟨Z1305,Z5246,Z1305,Z1305⟩,⟨(R u43 Z2224 43),(R Z7004 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u45 Z622 45),Z4832,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1572,Z5442,Z1572,Z1572⟩,⟨(R u109 Z2360 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4052 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1016,(R (R Z4997 u27 27) u91 91),Z1016,Z1016⟩,⟨Z1913,Z5710,Z1913,Z1913⟩,⟨(R u113 Z2712 113),Z7468,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4328,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1155 23),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u56 Z2068 56),(R (R Z6774 u16 16) u80 80),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7799,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z459,Z4744,Z459,Z459⟩,⟨Z1341,Z5269,Z1341,Z1341⟩,⟨Z2242,(R Z7073 u30 30),Z2242,Z2242⟩,Z3337⟩,⟨⟨(R Z746 u16 16),Z4860,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u28 Z1630 28),Z5483,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u128 Z2475 128),(R (R Z7328 u16 16) u80 80),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3708⟩⟩,⟨⟨⟨Z175,Z4087,Z175,Z175⟩,⟨(R u23 Z1044 23),Z5028,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1975,Z5842,Z1975,Z1975⟩,⟨Z2779,(R Z7599 u30 30),Z2779,Z2779⟩⟩,⟨⟨Z330,Z4450,Z330,Z330⟩,⟨(R u23 Z1204 23),(R Z5160 u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R Z2101 u120 120),(R (R Z6885 u16 16) u80 80),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨Z501,Z4768,Z501,Z501⟩,⟨(R u60 (R u28 Z1431 28) 60),(R (R Z5354 u27 27) u91 91),(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u107 Z2277 107),(R Z7142 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3454⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1768,Z5601,Z1768,Z1768⟩,⟨(R u113 Z2518 113),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z934,Z4941,Z934,Z934⟩,⟨Z1837,(R (R Z5655 u27 27) u91 91),Z1837,Z1837⟩,⟨Z2575,(R (R Z7389 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z200 1),(R Z4166 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1121 u30 30),(R Z5078 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2018,(R (R Z6273 u16 16) u80 80),Z2018,Z2018⟩,⟨(R (R Z2838 u87 87) u120 120),Z7663,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z369,(R (R Z4511 u27 27) u91 91),Z369,Z369⟩,⟨(R (R Z1251 u87 87) u120 120),Z5215,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2204,(R Z6950 u30 30),Z2204,Z2204⟩,(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,⟨⟨(R u28 Z573 28),Z4802,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1515,Z5396,Z1515,Z1515⟩,⟨(R u45 Z2330 45),Z7244,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3988,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z998 28),Z4982,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1880,(R (R Z5680 u27 27) u91 91),Z1880,Z1880⟩,⟨(R u56 Z2647 56),Z7429,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z261,Z4280,Z261,Z261⟩,⟨Z1141,(R Z5116 u78 78),Z1141,Z1141⟩,⟨Z2054,Z6677,Z2054,Z2054⟩,⟨(R u49 Z2902 49),(R Z7777 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z402,Z4676,Z402,Z402⟩,⟨(R u28 Z1310 28),(R (R Z5250 u27 27) u91 91),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u107 Z2228 107),Z7032,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128)⟩,⟨⟨(R u109 Z659 109),(R (R Z4840 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u23 Z1581 23),(R (R Z5446 u27 27) u91 91),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7307 u16 16) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4064,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1022,Z5004,Z1022,Z1022⟩,⟨(R u109 Z1930 109),Z5727,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),(R Z7492 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4422 u27 27) u91 91),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1159 23),(R Z5140 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2079,Z6779,Z2079,Z2079⟩,⟨Z2992,Z7833,Z2992,Z2992⟩⟩,⟨⟨Z471,(R Z4751 u78 78),Z471,Z471⟩,⟨Z1351,Z5284,Z1351,Z1351⟩,⟨(R u43 Z2246 43),(R Z7086 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3392⟩,⟨⟨Z750,Z4869,Z750,Z750⟩,⟨(R u128 Z1666 128),Z5493,(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u113 Z2506 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3715⟩⟩,⟨⟨⟨Z179,Z4100,Z179,Z179⟩,⟨(R Z1090 u87 87),Z5041,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1982,(R Z5996 u30 30),Z1982,Z1982⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7603 u30 30),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z341,(R (R Z4474 u27 27) u91 91),Z341,Z341⟩,⟨(R u56 (R u23 Z1208 23) 56),(R Z5173 u78 78),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6917 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u60 (R u28 Z3068 28) 60)⟩,⟨⟨(R Z508 u78 78),Z4773,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1466,(R (R Z5358 u27 27) u91 91),Z1466,Z1466⟩,⟨(R u45 Z2306 45),Z7170,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3460⟩,⟨⟨Z883,(R Z4914 u78 78),Z883,Z883⟩,⟨Z1772,Z5610,Z1772,Z1772⟩,⟨(R u49 Z2526 49),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z920,Z4922,Z920,Z920⟩,⟨Z1780,Z5624,Z1780,Z1780⟩,⟨(R u49 Z2532 49),(R (R Z7374 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z184,(R Z4126 u78 78),Z184,Z184⟩,⟨Z1096,(R Z5060 u78 78),Z1096,Z1096⟩,⟨Z1987,Z6186,Z1987,Z1987⟩,⟨(R u56 Z2793 56),Z7625,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4480 u27 27) u91 91),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u56 Z1216 56),Z5198,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2155,(R (R Z6924 u16 16) u80 80),Z2155,Z2155⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R u43 Z521 43),Z4783,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1497,Z5367,Z1497,Z1497⟩,⟨(R u45 Z2312 45),(R (R Z7184 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z986 u91 91),(R (R Z4954 u27 27) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1856,(R (R Z5663 u27 27) u91 91),Z1856,Z1856⟩,⟨(R u113 Z2605 113),Z7399,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4188 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1128,(R Z5083 u78 78),Z1128,Z1128⟩,⟨Z2041,Z6466,Z2041,Z2041⟩,⟨(R u56 Z2847 56),Z7678,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z382,Z4556,Z382,Z382⟩,⟨(R Z1276 u27 27),Z5236,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u43 Z2213 43),(R Z6973 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4812,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1547,(R (R Z5431 u27 27) u91 91),Z1547,Z1547⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7288,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4003 u27 27) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u28 Z1003 28),Z4990,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1886,(R (R Z5688 u27 27) u91 91),Z1886,Z1886⟩,⟨(R (R Z2676 u120 120) u124 124),Z7442,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z276,Z4296,Z276,Z276⟩,⟨Z1146,(R Z5121 u78 78),Z1146,Z1146⟩,⟨(R u56 Z2059 56),(R (R Z6764 u16 16) u80 80),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u113 Z2934 113),(R Z7785 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z429,Z4736,Z429,Z429⟩,⟨(R u28 Z1321 28),Z5258,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u107 Z2234 107),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3321⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4848 u27 27) u91 91),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1595 u27 27),Z5455,(R Z1595 u27 27),(R Z1595 u27 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7315 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3675⟩⟩,⟨⟨⟨Z158,(R (R Z4075 u27 27) u91 91),Z158,Z158⟩,⟨Z1034,Z5012,Z1034,Z1034⟩,⟨Z1962,Z5769,Z1962,Z1962⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7533 u30 30),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u23 Z310 23),Z4438,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1164 23),(R Z5148 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2088,(R Z6797 u30 30),Z2088,Z2088⟩,⟨(R (R Z2998 u124 124) u126 126),Z7849,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z480,(R Z4757 u78 78),Z480,Z480⟩,⟨(R Z1356 u92 92),(R (R Z5340 u27 27) u91 91),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2251 43),(R Z7109 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3417⟩,⟨⟨(R Z774 u80 80),Z4878,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5590 u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z7340 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,Z4927,Z926,Z926⟩,⟨(R u43 Z1792 43),Z5632,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2552 113),(R (R Z7380 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z188,(R (R (R Z4144 u27 27) u78 78) u91 91),Z188,Z188⟩,⟨Z1102,(R Z5065 u78 78),Z1102,Z1102⟩,⟨Z1991,(R (R Z6244 u16 16) u80 80),Z1991,Z1991⟩,⟨(R u23 Z2807 23),(R Z7652 u30 30),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z354,(R (R Z4489 u27 27) u91 91),Z354,Z354⟩,⟨(R u56 Z1221 56),Z5202,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2178,(R (R Z6930 u16 16) u80 80),Z2178,Z2178⟩,(R u109 Z3147 109)⟩,⟨⟨(R u107 Z545 107),Z4789,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1503,Z5382,Z1503,Z1503⟩,⟨(R u109 Z2323 109),Z7200,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z991 28),Z4959,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1863,(R (R Z5667 u27 27) u91 91),Z1863,Z1863⟩,⟨(R u113 Z2617 113),(R Z7414 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4208 u27 27) u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1133,(R Z5091 u78 78),Z1133,Z1133⟩,⟨Z2047,(R Z6576 u30 30),Z2047,Z2047⟩,⟨(R u56 Z2856 56),Z7685,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z389,Z4600,Z389,Z389⟩,⟨(R Z1301 u91 91),Z5240,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u43 Z2218 43),(R Z7001 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u128 Z3241 128)⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4829,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1569 u78 78) u126 126),Z5436,(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7296 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4020,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u28 Z1007 28),(R (R Z4994 u27 27) u91 91),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1890,(R (R Z5701 u27 27) u91 91),Z1890,Z1890⟩,⟨(R u49 Z2687 49),(R Z7457 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z286,Z4325,Z286,Z286⟩,⟨(R u23 Z1151 23),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u56 Z2065 56),(R (R (R Z6770 u16 16) u30 30) u80 80),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u60 Z2949 60),(R Z7791 u30 30),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4741,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1338,Z5263,Z1338,Z1338⟩,⟨(R u107 Z2239 107),(R (R Z7064 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3326⟩,⟨⟨(R Z696 u30 30),Z4854,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1614,Z5459,Z1614,Z1614⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7323 u16 16) u30 30) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3684⟩⟩,⟨⟨⟨Z164,Z4084,Z164,Z164⟩,⟨(R Z1040 u92 92),Z5016,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1968,Z5797,Z1968,Z1968⟩,⟨(R u56 Z2750 56),Z7570,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z318,Z4446,Z318,Z318⟩,⟨(R u23 Z1168 23),(R Z5157 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R Z2098 u120 120),(R Z6849 u30 30),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z495,(R Z4761 u78 78),Z495,Z495⟩,⟨(R u60 (R u28 Z1428 28) 60),Z5351,(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u107 Z2272 107),(R Z7139 u30 30),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3437⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4905 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,(R (R Z5597 u27 27) u91 91),Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z931,Z4936,Z931,Z931⟩,⟨(R u107 Z1827 107),Z5646,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),(R (R Z7385 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z192,(R Z4156 u78 78),Z192,Z192⟩,⟨Z1111,(R Z5075 u78 78),Z1111,Z1111⟩,⟨Z1995,(R (R (R Z6258 u16 16) u30 30) u80 80),Z1995,Z1995⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7656 u30 30),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z363,(R (R Z4496 u27 27) u91 91),Z363,Z363⟩,⟨Z1244,Z5211,Z1244,Z1244⟩,⟨Z2201,(R Z6937 u30 30),Z2201,Z2201⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨(R Z559 u91 91),Z4798,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1510,Z5389,Z1510,Z1510⟩,⟨(R u109 Z2327 109),(R Z7229 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z995,(R (R Z4979 u27 27) u91 91),Z995,Z995⟩,⟨Z1875,(R (R Z5674 u27 27) u91 91),Z1875,Z1875⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7423,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z247,Z4262,Z247,Z247⟩,⟨Z1138,(R Z5097 u78 78),Z1138,Z1138⟩,⟨Z2051,Z6654,Z2051,Z2051⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7771 u30 30),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z398,Z4632,Z398,Z398⟩,⟨(R Z1306 u91 91),(R (R Z5247 u27 27) u91 91),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2225 43),(R Z7005 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3263⟩,⟨⟨(R u45 Z628 45),Z4837,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u23 Z1574 23),(R (R Z5443 u27 27) u91 91),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z7302 u16 16) u80 80),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4060,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1018,(R (R Z5001 u27 27) u91 91),Z1018,Z1018⟩,⟨(R u109 Z1918 109),Z5718,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2713 113),Z7469,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4340,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1156 23),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u56 Z2069 56),(R (R Z6775 u16 16) u80 80),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u60 Z2962 60),Z7808,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z460,Z4745,Z460,Z460⟩,⟨Z1342,Z5270,Z1342,Z1342⟩,⟨(R u43 Z2243 43),Z7074,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3351⟩,⟨⟨(R Z747 u16 16),Z4861,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5487,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u128 Z2478 128),(R (R Z7329 u16 16) u80 80),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3710⟩⟩,⟨⟨⟨Z176,Z4088,Z176,Z176⟩,⟨Z1076,Z5029,Z1076,Z1076⟩,⟨Z1979,Z5856,Z1979,Z1979⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7600 u30 30),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z331,Z4452,Z331,Z331⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z5164 u78 78),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6892 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u60 (R u28 Z3056 28) 60)⟩,⟨⟨Z505,Z4769,Z505,Z505⟩,⟨(R u60 (R u28 Z1432 28) 60),(R (R Z5355 u27 27) u91 91),(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R u45 Z2299 45),(R Z7143 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3455⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4910 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1769,Z5602,Z1769,Z1769⟩,⟨(R u113 Z2519 113),(R (R (R Z7365 u16 16) u30 30) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z960 u27 27),Z4943,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1841,(R (R Z5656 u27 27) u91 91),Z1841,Z1841⟩,⟨(R u49 Z2579 49),(R (R Z7390 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4168 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1122,(R Z5079 u78 78),Z1122,Z1122⟩,⟨Z2020,(R (R Z6277 u16 16) u80 80),Z2020,Z2020⟩,⟨(R u56 Z2841 56),Z7665,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4512 u27 27) u91 91),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1252 u87 87) u120 120),Z5216,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2205,Z6959,Z2205,Z2205⟩,(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩,⟨⟨(R u28 Z579 28),Z4804,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1516,Z5398,Z1516,Z1516⟩,⟨(R u45 Z2331 45),Z7246,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3998,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z999,Z4983,Z999,Z999⟩,⟨Z1882,(R (R Z5681 u27 27) u91 91),Z1882,Z1882⟩,⟨(R u60 Z2648 60),Z7430,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z262,Z4284,Z262,Z262⟩,⟨Z1142,(R Z5117 u78 78),Z1142,Z1142⟩,⟨(R u56 Z2055 56),Z6690,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u113 Z2921 113),(R Z7779 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4692,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u28 Z1311 28),(R (R Z5251 u27 27) u91 91),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u107 Z2229 107),(R (R Z7053 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩,⟨⟨(R u109 Z660 109),(R (R Z4841 u27 27) u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u23 Z1586 23),(R (R Z5447 u27 27) u91 91),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7308 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3665⟩⟩,⟨⟨⟨Z139,Z4070,Z139,Z139⟩,⟨Z1025,Z5005,Z1025,Z1025⟩,⟨(R u109 Z1931 109),Z5731,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),(R Z7503 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4424 u27 27) u91 91),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1160 23),(R Z5141 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2080,Z6781,Z2080,Z2080⟩,⟨(R (R Z2993 u124 124) u126 126),Z7835,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z472,(R Z4752 u78 78),Z472,Z472⟩,⟨Z1352,Z5291,Z1352,Z1352⟩,⟨(R u43 Z2247 43),Z7087,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3397⟩,⟨⟨Z761,Z4870,Z761,Z761⟩,⟨(R (R Z1672 u80 80) u92 92),Z5498,(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,⟨(R u113 Z2507 113),(R (R Z7336 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3716⟩⟩,⟨⟨⟨Z180,Z4104,Z180,Z180⟩,⟨(R Z1091 u87 87),Z5042,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1983,Z6085,Z1983,Z1983⟩,⟨(R Z2785 u126 126),Z7608,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z344,(R (R Z4476 u27 27) u91 91),Z344,Z344⟩,⟨(R u23 Z1209 23),(R Z5177 u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6918 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R Z510 u78 78),Z4774,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1477,(R (R Z5362 u27 27) u91 91),Z1477,Z1477⟩,⟨(R u45 Z2307 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3462⟩,⟨⟨Z905,(R Z4915 u78 78),Z905,Z905⟩,⟨Z1774,Z5611,Z1774,Z1774⟩,⟨(R u49 Z2527 49),(R (R Z7370 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,Z4924,Z921,Z921⟩,⟨Z1781,Z5625,Z1781,Z1781⟩,⟨(R u113 Z2549 113),(R (R Z7375 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z185,(R Z4138 u78 78),Z185,Z185⟩,⟨Z1098,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1098,Z1098⟩,⟨Z1988,(R (R Z6234 u16 16) u80 80),Z1988,Z1988⟩,⟨(R u56 Z2795 56),Z7628,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4484 u27 27) u91 91),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u56 Z1217 56),Z5199,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2175,(R (R Z6926 u16 16) u80 80),Z2175,Z2175⟩,(R u45 Z3121 45)⟩,⟨⟨(R u43 Z525 43),Z4786,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1498,Z5368,Z1498,Z1498⟩,⟨(R u109 Z2315 109),Z7190,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z988 u87 87) u91 91),Z4955,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1858,(R (R Z5664 u27 27) u91 91),Z1858,Z1858⟩,⟨(R u113 Z2613 113),(R Z7402 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4190,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1129,(R Z5087 u78 78),Z1129,Z1129⟩,⟨Z2043,Z6478,Z2043,Z2043⟩,⟨(R u56 Z2850 56),Z7680,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z383,Z4560,Z383,Z383⟩,⟨(R Z1278 u27 27),Z5237,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2214 43),Z6978,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z613 u80 80),(R (R Z4826 u27 27) u91 91),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1550,Z5432,Z1550,Z1550⟩,⟨(R u45 Z2336 45),(R (R Z7293 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4004 u27 27) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u28 Z1004 28),(R (R Z4991 u27 27) u91 91),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1887,(R (R Z5692 u27 27) u91 91),Z1887,Z1887⟩,⟨(R Z2677 u120 120),(R Z7454 u30 30),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z277,Z4319,Z277,Z277⟩,⟨Z1147,(R Z5126 u78 78),Z1147,Z1147⟩,⟨(R u56 Z2061 56),(R (R Z6765 u16 16) u80 80),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u113 Z2937 113),(R Z7787 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4738,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1322 28),Z5259,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u107 Z2236 107),(R (R Z7060 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3322⟩,⟨⟨(R Z693 u16 16),Z4849,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1601,Z5456,Z1601,Z1601⟩,⟨Z2435,(R (R Z7316 u16 16) u80 80),Z2435,Z2435⟩,Z3677⟩⟩,⟨⟨⟨Z159,(R (R Z4076 u27 27) u91 91),Z159,Z159⟩,⟨(R Z1036 u92 92),Z5013,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1964,Z5789,Z1964,Z1964⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z7534 u30 30),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u23 Z314 23),Z4440,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1165 23),(R Z5149 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2090,Z6801,Z2090,Z2090⟩,Z2999⟩,⟨⟨Z483,(R Z4758 u78 78),Z483,Z483⟩,⟨(R Z1357 u92 92),Z5343,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z7114,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3418⟩,⟨⟨(R Z775 u80 80),Z4882,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5591 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z7341 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z927,Z4928,Z927,Z927⟩,⟨(R u107 Z1815 107),Z5637,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),(R (R Z7381 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z189,(R Z4146 u78 78),Z189,Z189⟩,⟨Z1105,(R Z5066 u78 78),Z1105,Z1105⟩,⟨Z1992,(R (R Z6246 u16 16) u80 80),Z1992,Z1992⟩,⟨Z2827,(R Z7653 u30 30),Z2827,Z2827⟩⟩,⟨⟨Z356,(R (R Z4491 u27 27) u91 91),Z356,Z356⟩,⟨Z1238,Z5207,Z1238,Z1238⟩,⟨Z2195,Z6933,Z2195,Z2195⟩,(R u109 Z3150 109)⟩,⟨⟨(R u107 Z547 107),Z4791,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1506,Z5383,Z1506,Z1506⟩,⟨(R u109 Z2324 109),Z7222,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,Z4960,Z992,Z992⟩,⟨Z1867,(R (R Z5671 u27 27) u91 91),Z1867,Z1867⟩,⟨Z2626,Z7415,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z237 65),Z4210,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1134,(R Z5094 u78 78),Z1134,Z1134⟩,⟨Z2048,(R Z6581 u30 30),Z2048,Z2048⟩,⟨(R u56 Z2859 56),(R Z7703 u30 30),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z391,Z4604,Z391,Z391⟩,⟨(R Z1302 u91 91),Z5241,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u43 Z2222 43),(R Z7002 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u128 Z3242 128)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4830,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R Z1570 u78 78) u126 126),Z5437,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u109 Z2356 109),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4032,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1008,(R (R Z4995 u27 27) u91 91),Z1008,Z1008⟩,⟨(R u45 Z1892 45),Z5708,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2688 49),(R Z7459 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z289,Z4326,Z289,Z289⟩,⟨(R u23 Z1152 23),(R (R (R Z5130 u27 27) u78 78) u91 91),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u56 Z2066 56),(R (R Z6771 u16 16) u80 80),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u62 (R u60 Z2957 60) 62),(R Z7792 u30 30),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨(R u65 Z449 65),Z4742,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1339,Z5267,Z1339,Z1339⟩,⟨(R u107 Z2240 107),(R (R Z7065 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3327⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4858,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1624 u87 87) u91 91),Z5463,(R (R Z1624 u87 87) u91 91),(R (R Z1624 u87 87) u91 91)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7324 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3686⟩⟩,⟨⟨⟨Z172,Z4085,Z172,Z172⟩,⟨(R Z1041 u92 92),Z5022,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1970,Z5806,Z1970,Z1970⟩,⟨(R u62 Z2754 62),Z7574,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u23 Z320 23),Z4447,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1201,(R Z5158 u78 78),Z1201,Z1201⟩,⟨(R Z2099 u120 120),(R Z6850 u30 30),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u107 Z3037 107)⟩,⟨⟨Z499,(R Z4763 u78 78),Z499,Z499⟩,⟨(R u60 (R u28 Z1429 28) 60),(R (R Z5352 u27 27) u91 91),(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R u107 Z2273 107),(R Z7140 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3451⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4906 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,Z5599,Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z932,Z4939,Z932,Z932⟩,⟨(R u107 Z1828 107),(R (R Z5653 u27 27) u91 91),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),(R (R Z7386 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z193,(R Z4160 u78 78),Z193,Z193⟩,⟨Z1114,(R (R (R Z5076 u27 27) u78 78) u91 91),Z1114,Z1114⟩,⟨Z1996,(R (R Z6262 u16 16) u80 80),Z1996,Z1996⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7657 u30 30),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z365,(R (R Z4509 u27 27) u91 91),Z365,Z365⟩,⟨(R (R Z1249 u87 87) u120 120),Z5213,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2202,Z6942,Z2202,Z2202⟩,(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩,⟨⟨Z565,Z4800,Z565,Z565⟩,⟨Z1513,Z5391,Z1513,Z1513⟩,⟨(R u109 Z2328 109),Z7236,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3976,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z996,Z4980,Z996,Z996⟩,⟨Z1876,(R (R Z5675 u27 27) u91 91),Z1876,Z1876⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7425 u30 30),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z249,(R (R Z4266 u27 27) u91 91),Z249,Z249⟩,⟨Z1139,(R Z5101 u78 78),Z1139,Z1139⟩,⟨(R u56 Z2052 56),Z6666,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7774 u30 30),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z400 u80 80),Z4648,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1307,(R (R Z5248 u27 27) u91 91),Z1307,Z1307⟩,⟨(R u107 Z2226 107),(R Z7006 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u128 Z3300 128)⟩,⟨⟨(R u45 Z634 45),(R (R Z4838 u27 27) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1575,(R (R Z5444 u27 27) u91 91),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7303 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4061,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1019,Z5002,Z1019,Z1019⟩,⟨(R u109 Z1924 109),Z5720,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2714 113),Z7479,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z296,Z4348,Z296,Z296⟩,⟨(R u23 Z1157 23),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2076,(R (R Z6776 u16 16) u80 80),Z2076,Z2076⟩,⟨(R u62 Z2965 62),Z7815,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z466,Z4746,Z466,Z466⟩,⟨Z1343,Z5271,Z1343,Z1343⟩,⟨(R u43 Z2244 43),Z7079,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3359⟩,⟨⟨(R Z748 u16 16),Z4867,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u128 Z1655 128),Z5488,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R Z2483 u80 80),(R (R Z7330 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3712⟩⟩,⟨⟨⟨Z177,Z4092,Z177,Z177⟩,⟨Z1077,Z5035,Z1077,Z1077⟩,⟨Z1980,Z5957,Z1980,Z1980⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7601 u30 30),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z333,(R (R Z4470 u27 27) u91 91),Z333,Z333⟩,⟨(R u23 Z1206 23),(R Z5171 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6898,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u60 (R u28 Z3061 28) 60)⟩,⟨⟨(R Z506 u78 78),Z4771,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 (R u28 Z1433 28) 60),(R (R Z5356 u27 27) u91 91),(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u45 Z2300 45),Z7160,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4912 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1770,Z5608,Z1770,Z1770⟩,⟨(R u113 Z2521 113),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z983 u87 87) u91 91),Z4946,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1849,(R (R Z5657 u27 27) u91 91),Z1849,Z1849⟩,⟨(R u113 Z2602 113),(R (R Z7392 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4170 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1124,(R Z5080 u78 78),Z1124,Z1124⟩,⟨Z2021,(R (R Z6284 u16 16) u80 80),Z2021,Z2021⟩,⟨(R u56 Z2843 56),Z7673,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z378 u16 16),Z4534,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1253 u120 120),Z5217,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2206,(R Z6962 u30 30),Z2206,Z2206⟩,Z3211⟩,⟨⟨(R Z587 u16 16),Z4805,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1517,Z5402,Z1517,Z1517⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7257 u30 30),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4000,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z1000 28),Z4984,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1883,(R (R Z5682 u27 27) u91 91),Z1883,Z1883⟩,⟨Z2664,Z7432,Z2664,Z2664⟩⟩,⟨⟨Z263,Z4290,Z263,Z263⟩,⟨Z1143,(R Z5118 u78 78),Z1143,Z1143⟩,⟨Z2056,(R (R Z6715 u16 16) u80 80),Z2056,Z2056⟩,⟨(R u113 Z2924 113),(R Z7782 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4733 u78 78),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1315,(R (R Z5252 u27 27) u91 91),Z1315,Z1315⟩,⟨(R u107 Z2230 107),(R (R Z7054 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨(R u109 Z663 109),(R (R Z4842 u27 27) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u23 Z1587 23),(R (R Z5448 u27 27) u91 91),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3671⟩⟩,⟨⟨⟨Z141,Z4072,Z141,Z141⟩,⟨Z1027,Z5006,Z1027,Z1027⟩,⟨Z1939,Z5733,Z1939,Z1939⟩,⟨(R u113 Z2725 113),Z7507,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z300,Z4426,Z300,Z300⟩,⟨(R u23 Z1161 23),(R Z5142 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2082,(R Z6784 u30 30),Z2082,Z2082⟩,⟨(R (R Z2994 u124 124) u126 126),Z7837,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z475,(R Z4753 u78 78),Z475,Z475⟩,⟨Z1353,Z5297,Z1353,Z1353⟩,⟨(R u60 (R u43 Z2248 43) 60),Z7095,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3399⟩,⟨⟨Z764,Z4871,Z764,Z764⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5587 u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3719⟩⟩,⟨⟨⟨Z181,Z4118,Z181,Z181⟩,⟨Z1093,Z5046,Z1093,Z1093⟩,⟨Z1984,Z6086,Z1984,Z1984⟩,⟨(R (R Z2786 u120 120) u126 126),Z7610,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4477 u27 27) u91 91),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u56 (R u23 Z1210 23) 56),(R Z5182 u78 78),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6919 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3105⟩,⟨⟨(R Z511 u78 78),Z4775,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1489 u30 30),Z5364,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2309 45),(R (R Z7176 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3463⟩,⟨⟨Z906,(R Z4916 u78 78),Z906,Z906⟩,⟨Z1775,Z5616,Z1775,Z1775⟩,⟨(R u49 Z2528 49),(R (R Z7371 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32961 ok32961)
