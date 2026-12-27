import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s27536 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 117656804573262) (lf 155659) (lf 155659)) (node (lf 15637881001) (lf 8855419057754612645974) (lf 15637881001) (lf 15637881001)) (node (lf 14698602707) (lf 7969930271034297679894) (lf 14698602707) (lf 14698602707)) (lf 8523800663)) (node (node (lf 1155085) (lf 819754093462863924) (lf 1155085) (lf 1155085)) (node (lf 93091568025196665124454420) (lf 15234940950) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9224371956933029609626) (lf 6936768495413189017636) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178773)) (node (node (lf 963853893275631750) (lf 1008906378532208694) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126004373065261234) (lf 2056412) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 108203214782563847118798918) (lf 114362363281476) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227993)) (node (node (lf 2214780943) (lf 8486529196882861523002) (lf 2214780943) (lf 2214780943)) (node (lf 4899528773) (lf 114358739402766) (lf 4899528773) (lf 4899528773)) (lf 1957999) (lf 963869285364187188))) (node (node (node (lf 1597587) (lf 1135024762902249558) (lf 1597587) (lf 1597587)) (node (lf 129754989985932) (lf 9371954915616207143002) (lf 129754989985932) (lf 129754989985932)) (node (lf 48934106488855) (lf 90170288537626) (lf 48934106488855) (lf 48934106488855)) (lf 1040507)) (node (node (lf 2214731789) (lf 9371783757939645825076) (lf 2214731789) (lf 2214731789)) (node (lf 9002839869819446395028) (lf 1022408385884373028) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139653010940118) (lf 990893084902883376) (lf 139653010940118) (lf 139653010940118)) (lf 3195173)) (node (node (lf 10805780631) (lf 8412724203990356328502) (lf 10805780631) (lf 10805780631)) (node (lf 16980091061) (lf 7674638245168773726220) (lf 16980091061) (lf 16980091061)) (node (lf 13282160193960214593576) (lf 14899871824) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3375461)) (node (node (lf 2885984291) (lf 139646433083468) (lf 2885984291) (lf 2885984291)) (node (lf 15638012101) (lf 6789194534027151147028) (lf 15638012101) (lf 15638012101)) (lf 13577312605488510992464) (lf 100064618463286))) (node (node (node (lf 1171591) (lf 1080987064931844192) (lf 1171591) (lf 1171591)) (node (lf 7583703081) (lf 9298240000213807661152) (lf 7583703081) (lf 7583703081)) (node (lf 972895731106496662) (lf 6789149504627947126816) (lf 972895731106496662) (lf 972895731106496662)) (lf 1139548160517701820)) (node (node (lf 7674638256168252850316) (lf 9298122882434240004148) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015642841255) (lf 1022420481317765168) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709890961617) (lf 990899682509619256) (lf 123709890961617) (lf 123709890961617)) (lf 3391803)) (node (node (lf 12550627467) (lf 1008908577555447866) (lf 12550627467) (lf 12550627467)) (node (lf 4765294659) (lf 6789077437138304417806) (lf 4765294659) (lf 4765294659)) (lf 893027) (lf 3457393)) (node (node (lf 15369314469) (lf 1080989262411497548) (lf 15369314469) (lf 15369314469)) (node (lf 12249124497688531386380) (lf 6493947550754970746902) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 958515) (lf 102263507501114))) (node (node (node (lf 1646737) (lf 1135033558861054054) (lf 1646737) (lf 1646737)) (node (lf 12148170899) (lf 1022405085873045518) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 990899680899006496) (lf 1794139) (lf 1794139)) (lf 3260675)) (node (node (lf 3556941843) (lf 837769591349788726) (lf 3556941843) (lf 3556941843)) (node (lf 12416639145) (lf 127558584090728) (lf 12416639145) (lf 12416639145)) (node (lf 1876069) (lf 14899707964) (lf 1876069) (lf 1876069)) (lf 3490125)) (node (node (lf 14832378005) (lf 8412679170193105797178) (lf 14832378005) (lf 14832378005)) (node (lf 109964384813188) (lf 999887087736193038) (lf 109964384813188) (lf 109964384813188)) (lf 1958091) (lf 3441021)) (node (node (lf 7046766631) (lf 1080983764853276750) (lf 7046766631) (lf 7046766631)) (node (lf 53331750395921) (lf 7305658333195195957270) (lf 53331750395921) (lf 53331750395921)) (lf 1728691) (lf 117653516156935)))) (node (node (node (node (lf 1138821) (lf 126452897726542) (lf 1138821) (lf 1138821)) (node (lf 11879620749) (lf 8855446079352376918102) (lf 11879620749) (lf 11879620749)) (node (lf 14698569875) (lf 118757322850326) (lf 14698569875) (lf 14698569875)) (lf 7986667575)) (node (node (lf 1155211) (lf 8412535051706494795828) (lf 1155211) (lf 1155211)) (node (lf 103915996995749) (lf 1022431474957811738) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101305051) (lf 12752027684) (lf 15101305051) (lf 15101305051)) (lf 3293461)) (node (node (lf 1677910037) (lf 1135007169977630774) (lf 1677910037) (lf 1677910037)) (node (lf 1548349) (lf 16846225512) (lf 1548349) (lf 1548349)) (node (lf 1071984270166999238) (lf 14899773508) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3391835)) (node (node (lf 157232310435854) (lf 8855473085556978401338) (lf 157232310435854) (lf 157232310435854)) (node (lf 5436416069) (lf 14899331086) (lf 5436416069) (lf 5436416069)) (lf 8523735143) (lf 1035926879402246196))) (node (node (node (lf 106501) (lf 1026940570868416602) (lf 106501) (lf 106501)) (node (lf 16040468647) (lf 9298194960918998990938) (lf 16040468647) (lf 16040468647)) (node (lf 12618104419007622332438) (lf 103364428267546) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2089211)) (node (node (lf 5436088337) (lf 1008905279020564532) (lf 5436088337) (lf 5436088337)) (node (lf 31339772698647) (lf 124809335046180) (lf 31339772698647) (lf 31339772698647)) (node (lf 193520556769360) (lf 103365904662576) (lf 193520556769360) (lf 193520556769360)) (lf 3162407)) (node (node (lf 12416393365) (lf 8486529194683838267446) (lf 12416393365) (lf 12416393365)) (node (lf 140200551866551) (lf 103363488743436) (lf 140200551866551) (lf 140200551866551)) (node (lf 132506789404873) (lf 14899937368) (lf 132506789404873) (lf 132506789404873)) (lf 3506533)) (node (node (lf 12013854883) (lf 1035945568885194828) (lf 12013854883) (lf 12013854883)) (node (lf 8560262142083443769540) (lf 7231952420594004721684) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132507057856721) (lf 1026920779524898870))) (node (node (node (lf 335889) (lf 1144037459110920197) (lf 335889) (lf 335889)) (node (lf 1450129) (lf 9371981942711529554020) (lf 1450129) (lf 1450129)) (node (lf 6510288983) (lf 96767761055776) (lf 6510288983) (lf 6510288983)) (lf 1720444884832141422)) (node (node (lf 1812127763) (lf 9371927873127721943092) (lf 1812127763) (lf 1812127763)) (node (lf 855785096552530086) (lf 1022420481854636088) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1013431976714764496) (lf 990910677626060856) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3522875)) (node (node (lf 10805797013) (lf 1135009369000869946) (lf 10805797013) (lf 10805797013)) (node (lf 13624729795) (lf 999881590177972238) (lf 13624729795) (lf 13624729795)) (lf 909387) (lf 3391859)) (node (node (lf 10846928731713944436742) (lf 1135033558256894028) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12322920481182758551622) (lf 990876590483390486) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 811091) (lf 1026922978548154426))) (node (node (node (lf 7379454317793767374980) (lf 1135039055815114757) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550824099) (lf 15234875406) (lf 12550824099) (lf 12550824099)) (node (lf 12765696388194831515674) (lf 108862389141536) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3383707)) (node (node (lf 12147925139) (lf 8412553067204515938358) (lf 12147925139) (lf 12147925139)) (node (lf 833265998702641304) (lf 15235317828) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 107598678076773038304280612) (lf 13289111622) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457359)) (node (node (lf 12684796045) (lf 9371909862027747311674) (lf 12684796045) (lf 12684796045)) (node (lf 1630279) (lf 91268994875406) (lf 1630279) (lf 1630279)) (lf 7584194661) (lf 3359103)) (node (node (lf 3825606697) (lf 1035951066443415630) (lf 3825606697) (lf 3825606697)) (node (lf 132506252353681) (lf 8560117995003019984918) (lf 132506252353681) (lf 132506252353681)) (lf 1024117) (lf 125353251864652)))) (node (node (node (node (lf 1138823) (lf 139647037456462) (lf 1138823) (lf 1138823)) (node (lf 15906250893) (lf 9371972927815693402198) (lf 15906250893) (lf 15906250893)) (node (lf 7852302357) (lf 6493974574551758274586) (lf 7852302357) (lf 7852302357)) (lf 15638143161)) (node (node (lf 5301723147) (lf 837768491838160948) (lf 5301723147) (lf 5301723147)) (node (lf 103916265447573) (lf 1022413883174158368) (lf 103916265447573) (lf 103916265447573)) (node (lf 123710025195735) (lf 96768163708966) (lf 123710025195735) (lf 123710025195735)) (lf 3277079)) (node (node (lf 2214797333) (lf 8855401025763917086774) (lf 2214797333) (lf 2214797333)) (node (lf 8389107765) (lf 6051198665889813790732) (lf 8389107765) (lf 8389107765)) (node (lf 1908841) (lf 118760544075846) (lf 1908841) (lf 1908841)) (lf 3539291)) (node (node (lf 270353) (lf 9372026955618059157562) (lf 270353) (lf 270353)) (node (lf 7047094345) (lf 6493929535256949604372) (lf 7047094345) (lf 7047094345)) (lf 17114734831) (lf 1144013269854748677))) (node (node (node (lf 1155205) (lf 1135026961187028997) (lf 1155205) (lf 1155205)) (node (lf 12819161231) (lf 9372081016405773746266) (lf 12819161231) (lf 12819161231)) (node (lf 122610110881943) (lf 7969930273233320935450) (lf 122610110881943) (lf 122610110881943)) (lf 1711436586065756268)) (node (node (lf 11879456911) (lf 1144013269854945332) (lf 11879456911) (lf 11879456911)) (node (lf 11437512781245968597014) (lf 1022420480646676518) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1585320401054597152) (lf 114361021104176) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391797)) (node (node (lf 14564139161) (lf 8855473083357955145782) (lf 14564139161) (lf 14564139161)) (node (lf 4094107697) (lf 108861046964236) (lf 4094107697) (lf 4094107697)) (lf 132506789388489) (lf 3506535)) (node (node (lf 10773132748219717271556) (lf 1008926169741606988) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6107553867) (lf 990895282047123476) (lf 6107553867) (lf 6107553867)) (lf 1085498367919587536) (lf 1080963975187660854))) (node (node (node (lf 1384583) (lf 1035953267681312868) (lf 1384583) (lf 1384583)) (node (lf 16174686353) (lf 9298240003512342544486) (lf 16174686353) (lf 16174686353)) (node (lf 6510288921) (lf 101165807632416) (lf 6510288921) (lf 6510288921)) (lf 140203773386943)) (node (node (lf 14161191059) (lf 9371954894725486215220) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 16845832248) (lf 3825655861) (lf 3825655861)) (node (lf 1013431976446263456) (lf 12752224316) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3408193)) (node (node (lf 10403094669) (lf 1008908577555464250) (lf 10403094669) (lf 10403094669)) (node (lf 1613893) (lf 855768601125404686) (lf 1613893) (lf 1613893)) (lf 614443) (lf 3539315)) (node (node (lf 12282290339) (lf 1144052852273938508) (lf 12282290339) (lf 12282290339)) (node (lf 1712209) (lf 6789122477532624715798) (lf 1712209) (lf 1712209)) (lf 2056437) (lf 1080966174210916410))) (node (node (node (lf 2885787659) (lf 1144046255204073477) (lf 2885787659) (lf 2885787659)) (node (lf 33538661834789) (lf 1022420479438716948) (lf 33538661834789) (lf 33538661834789)) (node (lf 122610379350171) (lf 114359947362336) (lf 122610379350171) (lf 122610379350171)) (lf 3260681)) (node (node (lf 3691192343) (lf 963870381587398710) (lf 3691192343) (lf 3691192343)) (node (lf 11585104750433446281258) (lf 122059750137936) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 128108474179749) (lf 1802430) (lf 128108474179749) (lf 128108474179749)) (lf 3424597)) (node (node (lf 846764701211852940) (lf 8855419042361449857082) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 98531217821732469624815622) (lf 122058542530574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7315693645) (lf 3473791)) (node (node (lf 11879653543) (lf 1135032458745249870) (lf 11879653543) (lf 11879653543)) (node (lf 131956429430928) (lf 120959030968342) (lf 131956429430928) (lf 131956429430928)) (lf 958517) (lf 138546787221509)))) (node (node (node (node (lf 1204363) (lf 1080981567373705302) (lf 1204363) (lf 1204363)) (node (lf 15906349197) (lf 9372081014206750490710) (lf 15906349197) (lf 15906349197)) (node (lf 1531287650483863572) (lf 7969714100451206758426) (lf 1531287650483863572) (lf 1531287650483863572)) (lf 134155989614776)) (node (node (lf 1140973581) (lf 8264979113515059462196) (lf 1140973581) (lf 1140973581)) (node (lf 103915996881045) (lf 1022431475360464928) (lf 103915996881045) (lf 103915996881045)) (node (lf 1144037465621479638) (lf 12752044070) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3408159)) (node (node (lf 5972959257) (lf 8486484158687564480566) (lf 5972959257) (lf 5972959257)) (node (lf 139100906021045) (lf 82472767504396) (lf 139100906021045) (lf 139100906021045)) (node (lf 62129454243913) (lf 127556637229126) (lf 62129454243913) (lf 62129454243913)) (lf 3440993)) (node (node (lf 15100813457) (lf 123151745400908) (lf 15100813457) (lf 15100813457)) (node (lf 14564270279) (lf 7969714097152671875092) (lf 14564270279) (lf 14564270279)) (lf 2089199) (lf 837769595174993974))) (node (node (node (lf 122887) (lf 1144034160575987717) (lf 122887) (lf 122887)) (node (lf 130853696225422) (lf 9371972933313251541088) (lf 130853696225422) (lf 130853696225422)) (node (lf 118211661586583) (lf 14765211674) (lf 118211661586583) (lf 118211661586583)) (lf 1711436585663037500)) (node (node (lf 14026940557) (lf 1135006070466002996) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957911) (lf 1044959919260631078) (lf 101717107957911) (lf 101717107957911)) (node (lf 123710025212065) (lf 127555160834096) (lf 123710025212065) (lf 123710025212065)) (lf 3473719)) (node (node (lf 6107389979) (lf 9372080996614564446262) (lf 6107389979) (lf 6107389979)) (node (lf 175925887434800) (lf 14899314700) (lf 175925887434800) (lf 175925887434800)) (lf 16175145161) (lf 3457387)) (node (node (lf 12148056227) (lf 1026943867054456908) (lf 12148056227) (lf 12148056227)) (node (lf 44535388872717) (lf 114359142055956) (lf 44535388872717) (lf 44535388872717)) (lf 1085498367650955440) (lf 1135007170716205110))) (node (node (node (lf 1384581) (lf 1144039658604183652) (lf 1384581) (lf 1384581)) (node (lf 3959873587) (lf 1022424876948422668) (lf 3959873587) (lf 3959873587)) (node (lf 14564384921) (lf 103364830920736) (lf 14564384921) (lf 14564384921)) (lf 1148555359906676926)) (node (node (lf 12013756563) (lf 9298194940028278063156) (lf 12013756563) (lf 12013756563)) (node (lf 11511025036863824265240) (lf 1044959920737026108) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1876195) (lf 114361826410556) (lf 1876195) (lf 1876195)) (lf 3162439)) (node (node (lf 14832328845) (lf 1135009369000886330) (lf 14832328845) (lf 14832328845)) (node (lf 5167980613) (lf 6789122473134578204686) (lf 5167980613) (lf 5167980613)) (lf 2056429) (lf 3219847)) (node (node (lf 1384489) (lf 1135024762163740750) (lf 1384489) (lf 1384489)) (node (lf 62128917192783) (lf 87970996813846) (lf 62128917192783) (lf 62128917192783)) (lf 2056419) (lf 1144016568860000314))) (node (node (node (lf 10403045515) (lf 1144052852743716988) (lf 10403045515) (lf 10403045515)) (node (lf 31339638464533) (lf 1022420479572934678) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610245066907) (lf 14765260832) (lf 122610245066907) (lf 122610245066907)) (lf 3244301)) (node (node (lf 84023517546404981246148614) (lf 1080963973643862070) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11585104749883086422042) (lf 15235481688) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9003056068993060733092) (lf 999907982081310788) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424599)) (node (node (lf 990895282450497676) (lf 8486511182484352008250) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8486466154191170060422) (lf 7674737325460087685134) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1974509) (lf 100064618266629)) (node (node (lf 12416524453) (lf 1135039055815114830) (lf 12416524453) (lf 12416524453)) (node (lf 712787) (lf 107762206408726) (lf 712787) (lf 712787)) (lf 16980549861) (lf 139646433067013))))) (node (node (node (node (node (lf 286731) (lf 119855827861582) (lf 286731) (lf 286731)) (node (lf 3959775267) (lf 9298140915524447191126) (lf 3959775267) (lf 3959775267)) (node (lf 14430134467) (lf 990906277297782806) (lf 14430134467) (lf 14430134467)) (lf 8523800631)) (node (node (lf 1206973497100812292) (lf 7896026217641687826484) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 103916265447603) (lf 16845553686) (lf 103916265447603) (lf 103916265447603)) (node (lf 9224362949183415074970) (lf 96768029491236) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195157)) (node (node (lf 7896026202252887867526) (lf 1026920777310126134) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1126004373065261210) (lf 1859806) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 108203214782563847118798886) (lf 118760409858116) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277145)) (node (node (lf 1812127759) (lf 8855464078357723643962) (lf 1812127759) (lf 1812127759)) (node (lf 5436416071) (lf 118756785979406) (lf 5436416071) (lf 5436416071)) (lf 7584211047) (lf 1008905281637974068))) (node (node (node (lf 1597603) (lf 1144031962157006934) (lf 1597603) (lf 1597603)) (node (lf 129754989887628) (lf 9298185953719744233562) (lf 129754989887628) (lf 129754989887628)) (node (lf 12618104419557713788998) (lf 91269800181786) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1007707)) (node (node (lf 3288473613) (lf 98961281613876) (lf 3288473613) (lf 3288473613)) (node (lf 9002857884217955877012) (lf 1022418281489170468) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139652943790294) (lf 8560118009296671146032) (lf 139652943790294) (lf 139652943790294)) (lf 3227941)) (node (node (lf 12416393367) (lf 8855446061760190873654) (lf 12416393367) (lf 12416393367)) (node (lf 16980091061) (lf 96766418878476) (lf 16980091061) (lf 16980091061)) (node (lf 132506789404901) (lf 127557308317776) (lf 132506789404901) (lf 132506789404901)) (lf 3391845)) (node (node (lf 3422871587) (lf 981902372551442508) (lf 3422871587) (lf 3422871587)) (node (lf 14564335817) (lf 6936768486617095995412) (lf 14564335817) (lf 14564335817)) (lf 13577312605488510992432) (lf 981884783251111990))) (node (node (node (lf 1237127) (lf 1135030259721961477) (lf 1237127) (lf 1237127)) (node (lf 7583703057) (lf 9372026976508780085344) (lf 7583703057) (lf 7583703057)) (node (lf 999917878962077846) (lf 91270202834976) (lf 999917878962077846) (lf 999917878962077846)) (lf 9335178535360133824700)) (node (node (lf 1204243) (lf 9371909858729212428340) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 124809335144496) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709890961569) (lf 107764488110136) (lf 123709890961569) (lf 123709890961569)) (lf 3440955)) (node (node (lf 14698111115) (lf 1026922976333365306) (lf 14698111115) (lf 14698111115)) (node (lf 13356277955) (lf 855766402102116366) (lf 13356277955) (lf 13356277955)) (lf 893003) (lf 3482023)) (node (node (lf 15369412773) (lf 1135032458745249868) (lf 15369412773) (lf 15369412773)) (node (lf 12249124496039062568972) (lf 6789095455934860443670) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 974947) (lf 102263641718842))) (node (node (node (lf 1384601) (lf 1135033558995271782) (lf 1384601) (lf 1384601)) (node (lf 12550856883) (lf 1022425976594284558) (lf 12550856883) (lf 12550856883)) (node (lf 1558312547387064394) (lf 107762877497376) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3416479)) (node (node (lf 3556974613) (lf 837769591484006454) (lf 3556974613) (lf 3556974613)) (node (lf 12416639129) (lf 1859774) (lf 12416639129) (lf 12416639129)) (node (lf 59930430971941) (lf 127555966140476) (lf 59930430971941) (lf 59930430971941)) (lf 3359055)) (node (node (lf 12684894349) (lf 8486466146488078221370) (lf 12684894349) (lf 12684894349)) (node (lf 1026930679425286276) (lf 87970459942926) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1859787) (lf 3473789)) (node (node (lf 3288670245) (lf 1135026961187029070) (lf 3288670245) (lf 3288670245)) (node (lf 62127843418129) (lf 6789194535126662774806) (lf 62127843418129) (lf 62127843418129)) (lf 1126034062429536434) (lf 117656804573260)))) (node (node (node (node (lf 1204357) (lf 131950321729614) (lf 1204357) (lf 1204357)) (node (lf 15906250917) (lf 9298167937122211463254) (lf 15906250917) (lf 15906250917)) (node (lf 981902380672499858) (lf 14765178902) (lf 981902380672499858) (lf 981902380672499858)) (lf 16443580633)) (node (node (lf 1187981) (lf 8486322028001467220020) (lf 1187981) (lf 1187981)) (node (lf 103915996995733) (lf 124809334964250) (lf 103915996995733) (lf 103915996995733)) (node (lf 16980353243) (lf 114360215797796) (lf 16980353243) (lf 16980353243)) (lf 3326229)) (node (node (lf 2214797335) (lf 8043744286519220420662) (lf 2214797335) (lf 2214797335)) (node (lf 4094124085) (lf 5903597691702104670220) (lf 4094124085) (lf 4094124085)) (node (lf 1071984270166999206) (lf 127556503011396) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3440987)) (node (node (lf 157231907782670) (lf 9298194943326812946490) (lf 157231907782670) (lf 157231907782670)) (node (lf 5973286981) (lf 127552879132686) (lf 5973286981) (lf 5973286981)) (lf 7449927759) (lf 1080962875676033076))) (node (node (node (lf 172037) (lf 1035947770123173978) (lf 172037) (lf 172037)) (node (lf 12819243151) (lf 9371981937213971415130) (lf 12819243151) (lf 12819243151)) (node (lf 122610110882003) (lf 122058542628890) (lf 122610110882003) (lf 122610110882003)) (lf 2056411)) (node (node (lf 5436219409) (lf 1026919677798481972) (lf 5436219409) (lf 5436219409)) (node (lf 11437233557518980268054) (lf 1044959919126413348) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1585320401054597152) (lf 12752126000) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3309863)) (node (node (lf 14563877013) (lf 8855464076158700388406) (lf 14563877013) (lf 14563877013)) (node (lf 17114325179) (lf 120959030886412) (lf 17114325179) (lf 17114325179)) (node (lf 15638257865) (lf 1818844) (lf 15638257865) (lf 15638257865)) (lf 3408231)) (node (node (lf 1017911383462019235) (lf 1080981565829988428) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1663051) (lf 7969822183543728963604) (lf 1663051) (lf 1663051)) (lf 132507057856689) (lf 1080963973643681797))) (node (node (node (lf 79791760605869320014184452) (lf 1144037459580928096) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1974449) (lf 9298240002412830916708) (lf 1974449) (lf 1974449)) (node (lf 5973401673) (lf 7674674284960909033504) (lf 5973401673) (lf 5973401673)) (lf 210015244730486)) (node (node (lf 10134659219) (lf 8486511179185817124916) (lf 10134659219) (lf 10134659219)) (node (lf 855785096552530070) (lf 124807321944120) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 8302034753247350751392) (lf 14765457464) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3244349)) (node (node (lf 10805797005) (lf 1144016568389828666) (lf 10805797005) (lf 10805797005)) (node (lf 14161600707) (lf 82472901722126) (lf 14161600707) (lf 14161600707)) (lf 909355) (lf 3424627)) (node (node (lf 10847144904496058220550) (lf 1144040757645852748) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12322920481182758551566) (lf 8559982887014198624278) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 811059) (lf 1026922978682372154))) (node (node (node (lf 1138699) (lf 1135039056419192944) (lf 1138699) (lf 1138699)) (node (lf 12550824083) (lf 16845488142) (lf 12550824083) (lf 12550824083)) (node (lf 12765696388194831515674) (lf 7969930276531855818784) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178761)) (node (node (lf 12147957909) (lf 8855274924974350483510) (lf 12147957909) (lf 12147957909)) (node (lf 1531963) (lf 16845930564) (lf 1531963) (lf 1531963)) (node (lf 107598678076771388835266596) (lf 13960200272) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490127)) (node (node (lf 14832279693) (lf 8265123232001670463546) (lf 14832279693) (lf 14832279693)) (node (lf 47834058006599) (lf 96766553096206) (lf 47834058006599) (lf 47834058006599)) (lf 8389533805) (lf 3383707)) (node (node (lf 7046832169) (lf 1080987063388209230) (lf 7046832169) (lf 7046832169)) (node (lf 131956429430984) (lf 101165136543766) (lf 131956429430984) (lf 131956429430984)) (lf 8389566517) (lf 126452763508812)))) (node (node (node (node (lf 1204359) (lf 981902375437156438) (lf 1204359) (lf 1204359)) (node (lf 12684927117) (lf 9298194958719975735382) (lf 12684927117) (lf 12684927117)) (node (lf 1531287650886631492) (lf 6789122479731647971354) (lf 1531287650886631492) (lf 1531287650886631492)) (lf 16376463576)) (node (node (lf 9961593089371192508422) (lf 837768491972378676) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 101716973625493) (lf 1022418281220735008) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202833862875) (lf 8560118003799113007142) (lf 140202833862875) (lf 140202833862875)) (lf 3408153)) (node (node (lf 3825410069) (lf 9298122883533751631926) (lf 3825410069) (lf 3825410069)) (node (lf 1423205656064114740) (lf 7231790286609372577804) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 62129454243941) (lf 122060556255302) (lf 62129454243941) (lf 62129454243941)) (lf 3318163)) (node (node (lf 794657) (lf 9372080998813587701818) (lf 794657) (lf 794657)) (node (lf 7047159881) (lf 6789077440436839301140) (lf 7047159881) (lf 7047159881)) (lf 1974511) (lf 1144013270325116980))) (node (node (node (lf 1220741) (lf 1135026961791287386) (lf 1220741) (lf 1220741)) (node (lf 16040583311) (lf 8486529217773582450784) (lf 16040583311) (lf 16040583311)) (node (lf 119311441649815) (lf 999913476820959258) (lf 119311441649815) (lf 119311441649815)) (lf 14020088513050675347516)) (node (node (lf 14026940559) (lf 981883680853704756) (lf 14026940559) (lf 14026940559)) (node (lf 11437512780695877238806) (lf 1130506871703568422) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1585320401054597152) (lf 118759067680816) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424565)) (node (node (lf 1269787) (lf 9298194941127789690934) (lf 1269787) (lf 1269787)) (node (lf 4094107681) (lf 114358605185036) (lf 4094107681) (lf 4094107681)) (lf 132506789388457) (lf 3211625)) (node (node (lf 10773348921001831055364) (lf 1080983764853276748) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14698504387) (lf 103364025614356) (lf 14698504387) (lf 14698504387)) (lf 1085498367919587504) (lf 1135007169977434117))) (node (node (node (lf 1646727) (lf 1080989263820882020) (lf 1646727) (lf 1646727)) (node (lf 1466419) (lf 9372026979807314968678) (lf 1466419) (lf 1466419)) (node (lf 12691792317210438467608) (lf 855787294031314976) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 140204511707358)) (node (node (lf 10403111059) (lf 9298185932829023305780) (lf 10403111059) (lf 10403111059)) (node (lf 3825655833) (lf 124807321976892) (lf 3825655833) (lf 3825655833)) (node (lf 1013430876934635680) (lf 990899682778054716) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3506497)) (node (node (lf 12684845205) (lf 1026922976333381690) (lf 12684845205) (lf 12684845205)) (node (lf 5167947843) (lf 990876589946519566) (lf 5167947843) (lf 5167947843)) (lf 109412288176133264657432618) (lf 3252619)) (node (node (lf 15503515811) (lf 981902372551442510) (lf 15503515811) (lf 15503515811)) (node (lf 53331750412365) (lf 855771900197208086) (lf 53331750412365) (lf 53331750412365)) (lf 2007267) (lf 1135009369605242938))) (node (node (node (lf 9597722763) (lf 1144046255673950320) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 15234924564) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439179) (lf 990910676015448096) (lf 121510733439179) (lf 121510733439179)) (lf 3293449)) (node (node (lf 5838675991) (lf 981884780365316150) (lf 5838675991) (lf 5838675991)) (node (lf 11585104750433446281242) (lf 15235416144) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 134705543946405) (lf 1818814) (lf 134705543946405) (lf 134705543946405)) (lf 3473749)) (node (node (lf 990879889287708812) (lf 9298140900131284402234) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 127008023060679) (lf 12751847438) (lf 127008023060679) (lf 127008023060679)) (lf 8389501005) (lf 3506559)) (node (node (lf 12416524455) (lf 1144039658134208590) (lf 12416524455) (lf 12416524455)) (node (lf 1080987069898621072) (lf 122058542596118) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2072821) (lf 138547391594572)))) (node (node (node (node (lf 1335435) (lf 1135024762163740677) (lf 1335435) (lf 1335435)) (node (lf 103365905514636) (lf 8486511200076538052698) (lf 103365905514636) (lf 103365905514636)) (node (lf 1531287650886516756) (lf 990879889286758426) (lf 1531287650886516756) (lf 1531287650886516756)) (lf 15571026104)) (node (node (lf 2214731791) (lf 8412553066105004310580) (lf 2214731791) (lf 2214731791)) (node (lf 6936804533563976614036) (lf 124809335013408) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123160269373654) (lf 114360350015526) (lf 123160269373654) (lf 123160269373654)) (lf 3490079)) (node (node (lf 5973155865) (lf 8855419040162426601526) (lf 5973155865) (lf 5973155865)) (node (lf 1548475) (lf 6493974566855176880140) (lf 1548475) (lf 1548475)) (node (lf 62129454243881) (lf 118761215164496) (lf 62129454243881) (lf 62129454243881)) (lf 3473761)) (node (node (lf 123156108083344) (lf 125351037091916) (lf 123156108083344) (lf 123156108083344)) (node (lf 15638012103) (lf 990879888884105236) (lf 15638012103) (lf 15638012103)) (lf 1974385) (lf 100064484229174))) (node (node (node (lf 188423) (lf 1144034160575987719) (lf 188423) (lf 188423)) (node (lf 130854635831438) (lf 8855473106447699329120) (lf 130854635831438) (lf 130854635831438)) (node (lf 122609976533143) (lf 14899429402) (lf 122609976533143) (lf 122609976533143)) (lf 1139548161054703836)) (node (node (lf 11879587985) (lf 1144013269854961716) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091751) (lf 15235072038) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025179345) (lf 7674692312553558081592) (lf 123710025179345) (lf 123710025179345)) (lf 3522871)) (node (node (lf 10404369013426299748362) (lf 102259816497210) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 175925887434784) (lf 127552744914956) (lf 175925887434784) (lf 175925887434784)) (lf 16175145129) (lf 3285391)) (node (node (lf 15369281699) (lf 1080987063388209228) (lf 15369281699) (lf 15369281699)) (node (lf 12249124497688531386436) (lf 122060555845652) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1085497268139327664) (lf 1144014369836744758))) (node (node (node (lf 1646725) (lf 1144039658134208519) (lf 1646725) (lf 1646725)) (node (lf 12282405043) (lf 15234859020) (lf 12282405043) (lf 12282405043)) (node (lf 15101272265) (lf 120959031050272) (lf 15101272265) (lf 15101272265)) (lf 3162371)) (node (node (lf 14161240211) (lf 9298239976024551850036) (lf 14161240211) (lf 14161240211)) (node (lf 101717107974313) (lf 1130531062436134972) (lf 101717107974313) (lf 101717107974313)) (node (lf 1892579) (lf 990910677894496316) (lf 1892579) (lf 1892579)) (lf 3375437)) (node (node (lf 14832607387) (lf 1144016568389845050) (lf 14832607387) (lf 14832607387)) (node (lf 6778593349) (lf 855771899660337166) (lf 6778593349) (lf 6778593349)) (lf 1941707) (lf 3375485)) (node (node (lf 2751782949) (lf 1008926169741606990) (lf 2751782949) (lf 2751782949)) (node (lf 53331750412305) (lf 6493992586751244533782) (lf 53331750412305) (lf 53331750412305)) (lf 2056403) (lf 1144016568389681159))) (node (node (node (lf 13624270987) (lf 1144052852273938439) (lf 13624270987) (lf 13624270987)) (node (lf 33538661720085) (lf 124807321665558) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610245001371) (lf 14899478560) (lf 122610245001371) (lf 122610245001371)) (lf 3260685)) (node (node (lf 118209782161559) (lf 1135007169977614390) (lf 118209782161559) (lf 118209782161559)) (node (lf 105016045559987) (lf 16846094424) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003074083391570215076) (lf 8560181070686570725444) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473751)) (node (node (lf 990895282853150860) (lf 8855446063959214129210) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1035945575462789254) (lf 108861181181966) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16980484325) (lf 837768495797583924)) (node (node (lf 15637749925) (lf 1144046255204073550) (lf 15637749925) (lf 15637749925)) (node (lf 745555) (lf 990900779739562006) (lf 745555) (lf 745555)) (lf 16980549813) (lf 139646903238732))))) (node (node (node (node (node (lf 548899) (lf 123154362794062) (lf 548899) (lf 548899)) (node (lf 3959775243) (lf 9371927891819419615318) (lf 3959775243) (lf 3959775243)) (node (lf 14430134419) (lf 999913476552523798) (lf 14430134419) (lf 14430134419)) (lf 7986798679)) (node (node (lf 9887797105876965343236) (lf 8043600170231632674868) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101716973740197) (lf 1022405086678351898) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956382669815962) (lf 7231952429390097743908) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227925)) (node (node (lf 963870386017198214) (lf 1035927976699084854) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1126003273486450842) (lf 2056414) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 108203214782563297027211302) (lf 122060556238916) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342681)) (node (node (lf 157232310468630) (lf 9298185936127558189114) (lf 157232310468630) (lf 157232310468630)) (node (lf 5973286983) (lf 122060555796494) (lf 5973286983) (lf 5973286983)) (lf 8523751535) (lf 1026919680013271092))) (node (node (node (lf 7158066364012550996100) (lf 1008926172224684122) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819243175) (lf 9371972930014716657754) (lf 12819243175) (lf 12819243175)) (node (lf 12618104419557713788950) (lf 96767358402586) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1007675)) (node (node (lf 5435957261) (lf 963869282075770932) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424645268) (lf 1022420480512458788) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1843297) (lf 101166881374256) (lf 1843297) (lf 1843297)) (lf 3260709)) (node (node (lf 14563877015) (lf 9298167919530025418806) (lf 14563877015) (lf 14563877015)) (node (lf 2072765) (lf 7231952416195958210572) (lf 2072765) (lf 2072765)) (node (lf 15638257893) (lf 122060556402776) (lf 15638257893) (lf 15638257893)) (lf 3424613)) (node (node (lf 11208532131) (lf 1008923970718318668) (lf 11208532131) (lf 11208532131)) (node (lf 15638077641) (lf 96766955749396) (lf 15638077641) (lf 15638077641)) (lf 13577312605488510795824) (lf 1008906381015384118))) (node (node (node (lf 1368199) (lf 1135030260326170720) (lf 1368199) (lf 1368199)) (node (lf 1369155862660448272) (lf 9372081019704308629600) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 999917328870719638) (lf 7674638256163890004000) (lf 999917328870719638) (lf 999917328870719638)) (lf 2089087)) (node (node (lf 1543675923) (lf 8265123228703135580212) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 15235153968) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709890896033) (lf 999913478834225208) (lf 123709890896033) (lf 123709890896033)) (lf 3473723)) (node (node (lf 14698373275) (lf 1035930175722324026) (lf 14698373275) (lf 14698373275)) (node (lf 13624713411) (lf 7305586271203111387150) (lf 13624713411) (lf 13624713411)) (lf 892971) (lf 3506545)) (node (node (lf 8412526037914533249156) (lf 1144039658134208588) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124497688531337228) (lf 855768601662275606) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 974931) (lf 981886982274367546))) (node (node (node (lf 1646745) (lf 1144040758115811430) (lf 1646745) (lf 1646745)) (node (lf 12282388643) (lf 936826794463068174) (lf 12282388643) (lf 12282388643)) (node (lf 1558312547387064346) (lf 990900780410650656) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3514795)) (node (node (lf 10182836929063844724740) (lf 8043618185729653817398) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622761) (lf 2056382) (lf 12416622761) (lf 12416622761)) (node (lf 57731139018789) (lf 122058945577028) (lf 57731139018789) (lf 57731139018789)) (lf 3408207)) (node (node (lf 14832377997) (lf 8855401027962940342330) (lf 14832377997) (lf 14832377997)) (node (lf 125357547602052) (lf 90169483231246) (lf 125357547602052) (lf 125357547602052)) (lf 1126030764565872842) (lf 3506557)) (node (node (lf 3825541157) (lf 1144034160575987790) (lf 3825541157) (lf 3825541157)) (node (lf 101553310987325458780586000) (lf 96767089967126) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2007157) (lf 119855827861580)))) (node (node (node (node (lf 1335429) (lf 131950455947342) (lf 1335429) (lf 1335429)) (node (lf 12685025421) (lf 9371954913417183887446) (lf 12685025421) (lf 12685025421)) (node (lf 5570600981) (lf 14899396630) (lf 5570600981) (lf 5570600981)) (lf 16443580601)) (node (node (lf 1171471) (lf 8855256909476329340980) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 15234973722) (lf 99517816152213) (lf 99517816152213)) (node (lf 16980386013) (lf 6789194543922755797030) (lf 16980386013) (lf 16980386013)) (lf 3162391)) (node (node (lf 3825410071) (lf 8265105215404137693238) (lf 3825410071) (lf 3825410071)) (node (lf 8389107771) (lf 7674485122781442850828) (lf 8389107771) (lf 8389107771)) (node (lf 1044962122311188646) (lf 999913479773749318) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3473755)) (node (node (lf 1318945) (lf 9371981919621785370682) (lf 1318945) (lf 1318945)) (node (lf 7047028805) (lf 5682272796012252938260) (lf 7047028805) (lf 7047028805)) (lf 8523735119) (lf 1135006071070359604))) (node (node (node (lf 303109) (lf 1080983766262743130) (lf 303109) (lf 303109)) (node (lf 16040583345) (lf 9298239996915272777818) (lf 16040583345) (lf 16040583345)) (node (lf 119311441748119) (lf 12751945754) (lf 119311441748119) (lf 119311441748119)) (lf 2056379)) (node (node (lf 9731956877) (lf 1080962874132234292) (lf 9731956877) (lf 9731956877)) (node (lf 11437512781245968695334) (lf 15235055652) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 193520556769312) (lf 107763951239216) (lf 193520556769312) (lf 193520556769312)) (lf 3244337)) (node (node (lf 12416458905) (lf 9298185933928534933558) (lf 12416458905) (lf 12416458905)) (node (lf 17114325175) (lf 12751831052) (lf 17114325175) (lf 17114325175)) (node (lf 15638257833) (lf 15571058792) (lf 15638257833) (lf 15638257833)) (lf 3424615)) (node (node (lf 1351717) (lf 1135024762163740748) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 990893083023835156) (lf 5302231115) (lf 5302231115)) (lf 132507057660081) (lf 1080963975053443126))) (node (node (node (lf 1187975) (lf 1144037459110920199) (lf 1187975) (lf 1187975)) (node (lf 16174686353) (lf 9372026978707803340900) (lf 16174686353) (lf 16174686353)) (node (lf 5973401625) (lf 7969822190140798730272) (lf 5973401625) (lf 5973401625)) (lf 210015244730478)) (node (node (lf 10403094675) (lf 8855446060660679245876) (lf 10403094675) (lf 10403094675)) (node (lf 828762948696850582) (lf 124809335210040) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1013431976714764448) (lf 14899675192) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3350935)) (node (node (lf 12684894363) (lf 963872580610670650) (lf 12684894363) (lf 12684894363)) (node (lf 14161633475) (lf 6493947546356924235790) (lf 14161633475) (lf 14161633475)) (lf 811083) (lf 3473779)) (node (node (lf 12282306727) (lf 1135039055815114828) (lf 12282306727) (lf 12282306727)) (node (lf 12322920481182758518798) (lf 84672461881366) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 679987) (lf 1035930177937129530))) (node (node (node (lf 1006739467) (lf 1135039055815114759) (lf 1006739467) (lf 1006739467)) (node (lf 6863008549520194945170) (lf 1022407285298987028) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610379350227) (lf 990906277968871456) (lf 122610379350227) (lf 122610379350227)) (lf 3211529)) (node (node (lf 810731505810817156) (lf 9297996782744185028662) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33539064422427) (lf 15235334214) (lf 33539064422427) (lf 33539064422427)) (node (lf 130307766132901) (lf 14497071192) (lf 130307766132901) (lf 130307766132901)) (lf 3211601)) (node (node (lf 14832607381) (lf 8412697184591615311930) (lf 14832607381) (lf 14832607381)) (node (lf 47834057990211) (lf 101164599672846) (lf 47834057990211) (lf 47834057990211)) (lf 7584194637) (lf 3408255)) (node (node (lf 7046897705) (lf 1135030259721961550) (lf 7046897705) (lf 7046897705)) (node (lf 123159329702032) (lf 103364159832086) (lf 123159329702032) (lf 123159329702032)) (lf 958565) (lf 126452897726540)))) (node (node (node (node (lf 1335431) (lf 981902375571374166) (lf 1335431) (lf 1335431)) (node (lf 15906349221) (lf 9298239994716249522262) (lf 15906349221) (lf 15906349221)) (node (lf 1531272257321074708) (lf 855771900465643546) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 16376463544)) (node (node (lf 79174434898054) (lf 7896044232040197341236) (lf 79174434898054) (lf 79174434898054)) (node (lf 134702591025317) (lf 1022420480244023328) (lf 134702591025317) (lf 134702591025317)) (node (lf 140202833862871) (lf 101166210285606) (lf 140202833862871) (lf 140202833862871)) (lf 3162395)) (node (node (lf 5972893717) (lf 8265123229802647207990) (lf 5972893717) (lf 5972893717)) (node (lf 12685107381) (lf 7674521151578461880332) (lf 12685107381) (lf 12685107381)) (node (lf 57731273498697) (lf 14765572166) (lf 57731273498697) (lf 57731273498697)) (lf 3375457)) (node (node (lf 6509830169) (lf 117653516173388) (lf 6509830169) (lf 6509830169)) (node (lf 13490512069) (lf 5903651739295679725588) (lf 13490512069) (lf 13490512069)) (lf 17114718439) (lf 1144013269854748679))) (node (node (node (lf 1351813) (lf 1135026961187028999) (lf 1351813) (lf 1351813)) (node (lf 104465417158798) (lf 8855464099248444571744) (lf 104465417158798) (lf 104465417158798)) (node (lf 122609976631495) (lf 114359544709146) (lf 122609976631495) (lf 122609976631495)) (lf 1711436586065756220)) (node (node (lf 10805715085) (lf 1008905279020580916) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091763) (lf 124807321796646) (lf 105015777091763) (lf 105015777091763)) (node (lf 123710025212121) (lf 14765391920) (lf 123710025212121) (lf 123710025212121)) (lf 3408183)) (node (node (lf 3959644179) (lf 9298239977124063477814) (lf 3959644179) (lf 3959644179)) (node (lf 4094042145) (lf 118756651761676) (lf 4094042145) (lf 4094042145)) (lf 15638241481) (lf 3391851)) (node (node (lf 10773348927598900822020) (lf 1135026961187029068) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14698504331) (lf 120959030951956) (lf 14698504331) (lf 14698504331)) (lf 8892402629997261095088) (lf 1135007170581987382))) (node (node (node (lf 1187973) (lf 1135032459349426276) (lf 1187973) (lf 1187973)) (node (lf 3691421747) (lf 9372081023002843512934) (lf 3691421747) (lf 3691421747)) (node (lf 15101272279) (lf 7674692299359418548256) (lf 15101272279) (lf 15101272279)) (lf 140204511707326)) (node (node (lf 12013723795) (lf 9371972909123995729972) (lf 12013723795) (lf 12013723795)) (node (lf 3825639465) (lf 1130512370738184252) (lf 3825639465) (lf 3825639465)) (node (lf 827491) (lf 107764756545596) (lf 827491) (lf 827491)) (lf 3522881)) (node (node (lf 14832328853) (lf 1035930175722340410) (lf 14832328853) (lf 14832328853)) (node (lf 55530505150531) (lf 84671925010446) (lf 55530505150531) (lf 55530505150531)) (lf 1958125) (lf 3449251)) (node (node (lf 15503646887) (lf 1008923970718318670) (lf 15503646887) (lf 15503646887)) (node (lf 62127843434573) (lf 990879889018322966) (lf 62127843434573) (lf 62127843434573)) (lf 2007251) (lf 1135009369739460666))) (node (node (node (lf 10403029131) (lf 1144046255204073479) (lf 10403029131) (lf 10403029131)) (node (lf 33538930286629) (lf 16845537300) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510733439131) (lf 118757993938976) (lf 121510733439131) (lf 121510733439131)) (lf 3178765)) (node (node (lf 3691175955) (lf 1008906378532192310) (lf 3691175955) (lf 3691175955)) (node (lf 11585104750433446215706) (lf 16846028880) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 9003074085041039229124) (lf 15570813032) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359063)) (node (node (lf 990895282853200020) (lf 9371927876426256826426) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 963880284776317062) (lf 990899679691046926) (lf 963880284776317062) (lf 963880284776317062)) (lf 16175177957) (lf 3539327)) (node (node (lf 15637749927) (lf 1080990361923141710) (lf 15637749927) (lf 15637749927)) (node (lf 1080987069898621072) (lf 12751912982) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2007269) (lf 138546787221511)))) (node (node (node (node (lf 1597579) (lf 1135024762768031830) (lf 1597579) (lf 1597579)) (node (lf 129754989985956) (lf 8855446081551400173658) (lf 129754989985956) (lf 129754989985956)) (node (lf 1761367) (lf 999887088541499418) (lf 1761367) (lf 1761367)) (lf 2056315)) (node (node (lf 3288473615) (lf 8855274923874838855732) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424759972) (lf 15235022880) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1144037465621479638) (lf 6936804530807277813808) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3522847)) (node (node (lf 84628054252200188107210772) (lf 9298140897932261146678) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091067) (lf 7674566187574735667212) (lf 16980091067) (lf 16980091067)) (node (lf 62129454227529) (lf 122060556337232) (lf 62129454227529) (lf 62129454227529)) (lf 3490145)) (node (node (lf 1335331) (lf 131948912164940) (lf 1335331) (lf 1335331)) (node (lf 14027399365) (lf 87970862596116) (lf 14027399365) (lf 14027399365)) (lf 62129856913489) (lf 100064618446902))) (node (node (node (lf 319495) (lf 1144034161180262490) (lf 319495) (lf 319495)) (node (lf 130854635749518) (lf 9298194964217533874272) (lf 130854635749518) (lf 130854635749518)) (node (lf 999917878962176198) (lf 127553684439066) (lf 999917878962176198) (lf 999917878962176198)) (lf 1139548161054703804)) (node (node (lf 14027071633) (lf 8043744285419708792884) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091735) (lf 16845684774) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025179297) (lf 103366441533496) (lf 123710025179297) (lf 123710025179297)) (lf 3277113)) (node (node (lf 12550627475) (lf 963872580610654266) (lf 12550627475) (lf 12550627475)) (node (lf 175925887369248) (lf 81373390077966) (lf 175925887369248) (lf 175925887369248)) (lf 8855486620552901755048) (lf 3375473)) (node (node (lf 125906229436579) (lf 1135030259721961548) (lf 125906229436579) (lf 125906229436579)) (node (lf 12248998395249496195084) (lf 14765162516) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 974965) (lf 102263507484730))) (node (node (node (lf 1253521) (lf 1144039658738401380) (lf 1253521) (lf 1253521)) (node (lf 12550840499) (lf 16845471756) (lf 12550840499) (lf 12550840499)) (node (lf 15101272217) (lf 122058542678048) (lf 15101272217) (lf 15101272217)) (lf 3195139)) (node (node (lf 7748434236364146507923) (lf 9372026952319524274228) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974297) (lf 15235252284) (lf 101717107974297) (lf 101717107974297)) (node (lf 1859779) (lf 118759872987196) (lf 1859779) (lf 1859779)) (lf 3440973)) (node (node (lf 10805747853) (lf 8043744288718243676218) (lf 10805747853) (lf 10805747853)) (node (lf 6778626117) (lf 7674566188674247294990) (lf 6778626117) (lf 6778626117)) (lf 1958115) (lf 3391869)) (node (node (lf 3288670247) (lf 1026940568519524430) (lf 3288670247) (lf 3288670247)) (node (lf 62127843418185) (lf 6494001593950499291158) (lf 62127843418185) (lf 62127843418185)) (lf 1859795) (lf 9060335692))) (node (node (node (lf 13624369291) (lf 1144052852877934716) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025198314593337380) (lf 1022425977131155478) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224371956933029675210) (lf 127554087092256) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162383)) (node (node (lf 118209782145171) (lf 1144014369366573110) (lf 118209782145171) (lf 118209782145171)) (node (lf 105016045559963) (lf 127558584336488) (lf 105016045559963) (lf 105016045559963)) (node (lf 1892455) (lf 108864805060676) (lf 1892455) (lf 1892455)) (lf 3490135)) (node (node (lf 2214813719) (lf 9298167921729048674362) (lf 2214813719) (lf 2214813719)) (node (lf 1035945575395639430) (lf 7969930266636251168782) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1941733) (lf 98965106819124)) (node (node (lf 12416589993) (lf 1144052852273938510) (lf 12416589993) (lf 12416589993)) (node (lf 680003) (lf 999907978994302998) (lf 680003) (lf 680003)) (lf 16443547829) (lf 139646433067015))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 125353386082382) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12685025445) (lf 8486511197877514797142) (lf 12685025445) (lf 12685025445)) (node (lf 14698569923) (lf 114359276273686) (lf 14698569923) (lf 14698569923)) (lf 7986798647)) (node (node (lf 1207006482650996740) (lf 8264961099116549947444) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 101716973740181) (lf 1022424877887946778) (lf 101716973740181) (lf 101716973740181)) (node (lf 139103322218715) (lf 103365099356196) (lf 139103322218715) (lf 139103322218715)) (lf 3277077)) (node (node (lf 963870385950048390) (lf 1080963973643878454) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126004372998078618) (lf 15571116136) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 128108608413863) (lf 14765555780) (lf 128108608413863) (lf 128108608413863)) (lf 3359067)) (node (node (lf 157232310468622) (lf 9371972912422530613306) (lf 157232310468622) (lf 157232310468622)) (node (lf 7047028807) (lf 14765113358) (lf 7047028807) (lf 7047028807)) (lf 7584211023) (lf 1026919677798285319))) (node (node (node (lf 1089541) (lf 1008926172358901850) (lf 1089541) (lf 1089541)) (node (lf 11879637135) (lf 8855473103149164445786) (lf 11879637135) (lf 11879637135)) (node (lf 12618104419557713690646) (lf 101165404979226) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 2072827)) (node (node (lf 3288604689) (lf 981883680853688372) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 1022424878559035428) (lf 1499191) (lf 1499191)) (node (lf 53332287299617) (lf 7674692308155511570480) (lf 53332287299617) (lf 53332287299617)) (lf 3309861)) (node (node (lf 10805780629) (lf 9371954895824997842998) (lf 10805780629) (lf 10805780629)) (node (lf 12819325111) (lf 101164465455116) (lf 12819325111) (lf 12819325111)) (node (lf 16175145191) (lf 14765719640) (lf 16175145191) (lf 16175145191)) (lf 3457381)) (node (node (lf 12013838499) (lf 1026938369496236108) (lf 12013838499) (lf 12013838499)) (node (lf 15638143177) (lf 6936804515414115024916) (lf 15638143177) (lf 15638143177)) (lf 132507192074449) (lf 1008906381149601846))) (node (node (node (lf 1630343) (lf 1135030259721961479) (lf 1630343) (lf 1630343)) (node (lf 1450153) (lf 9298194966416557129828) (lf 1450153) (lf 1450153)) (node (lf 1777753) (lf 990888685782564896) (lf 1777753) (lf 1777753)) (lf 1720444884832141422)) (node (node (lf 1812111379) (lf 9298140896832749518900) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 16845766704) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622460577) (lf 114361557975096) (lf 123709622460577) (lf 123709622460577)) (lf 3506491)) (node (node (lf 981886983751221386) (lf 1080966172667117626) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161584323) (lf 990874390923231246) (lf 14161584323) (lf 14161584323)) (lf 909411) (lf 3359091)) (node (node (lf 1368103) (lf 1080990361923141708) (lf 1368103) (lf 1368103)) (node (lf 44535523106831) (lf 7231817313704694988822) (lf 44535523106831) (lf 44535523106831)) (lf 974899) (lf 1008908580038639674))) (node (node (node (lf 1646761) (lf 1144040758250029158) (lf 1646761) (lf 1646761)) (node (lf 12282388627) (lf 1022431474152505358) (lf 12282388627) (lf 12282388627)) (node (lf 1558312547386998810) (lf 999907979665391648) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3547567)) (node (node (lf 10268876947) (lf 8264979114614571089974) (lf 10268876947) (lf 10268876947)) (node (lf 12416622745) (lf 124809335308356) (lf 12416622745) (lf 12416622745)) (node (lf 107598678076773038304280644) (lf 13154893892) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440975)) (node (node (lf 14832607393) (lf 9298122885732774887482) (lf 14832607393) (lf 14832607393)) (node (lf 125357748953220) (lf 7305658328797149446158) (lf 125357748953220) (lf 125357748953220)) (lf 1941613) (lf 3539325)) (node (node (lf 7046766629) (lf 1026943867054456910) (lf 7046766629) (lf 7046766629)) (node (lf 132506252353737) (lf 7674674279463350894614) (lf 132506252353737) (lf 132506252353737)) (lf 8389566565) (lf 123154362794060)))) (node (node (node (node (lf 1597573) (lf 138547525812302) (lf 1597573) (lf 1597573)) (node (lf 15906349233) (lf 9298185951520720978006) (lf 15906349233) (lf 15906349233)) (node (lf 5973254165) (lf 127553416003606) (lf 5973254165) (lf 5973254165)) (lf 16443449529)) (node (node (lf 5301739535) (lf 9297978767246163886132) (lf 5301739535) (lf 5301739535)) (node (lf 103916265447589) (lf 16845586458) (lf 103916265447589) (lf 103916265447589)) (node (lf 138553499295962) (lf 8560081975002093977638) (lf 138553499295962) (lf 138553499295962)) (lf 3211543)) (node (node (lf 5972893719) (lf 8412679167994082541622) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860085) (lf 78074720927756) (lf 68723570860085) (lf 68723570860085)) (node (lf 1071983720075411622) (lf 114362497499206) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490139)) (node (node (lf 270361) (lf 9298239979323086733370) (lf 270361) (lf 270361)) (node (lf 5973352521) (lf 5903633724897170210836) (lf 5973352521) (lf 5973352521)) (lf 16175194343) (lf 1135006071204577332))) (node (node (node (lf 565253) (lf 1080983766396960858) (lf 565253) (lf 565253)) (node (lf 16040468623) (lf 9372026973210245202010) (lf 16040468623) (lf 16040468623)) (node (lf 122610110881991) (lf 108861986488346) (lf 122610110881991) (lf 122610110881991)) (lf 2072701)) (node (node (lf 10805715087) (lf 1135006070465986612) (lf 10805715087) (lf 10805715087)) (node (lf 11437512781245968695318) (lf 16845668388) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 193520556703776) (lf 108863462883376) (lf 193520556703776) (lf 193520556703776)) (lf 3309873)) (node (node (lf 14563942553) (lf 9371972910223507357750) (lf 14563942553) (lf 14563942553)) (node (lf 139650796044470) (lf 107761535320076) (lf 139650796044470) (lf 139650796044470)) (node (lf 16175145189) (lf 15571075176) (lf 16175145189) (lf 16175145189)) (lf 3457383)) (node (node (lf 55528894308389) (lf 1144031961552699468) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107537483) (lf 8560117993903508357140) (lf 6107537483) (lf 6107537483)) (lf 132506789224625) (lf 1080963973643681799))) (node (node (node (lf 1253511) (lf 1144037459715145824) (lf 1253511) (lf 1253511)) (node (lf 16174686377) (lf 9372081021903331885156) (lf 16174686377) (lf 16174686377)) (node (lf 6510288969) (lf 990893083829141536) (lf 6510288969) (lf 6510288969)) (lf 1720444884832141422)) (node (node (lf 12013707411) (lf 9298167918430513791028) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 15235219512) (lf 1515577) (lf 1515577)) (node (lf 1013431976714698912) (lf 120959031279676) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375425)) (node (node (lf 14832378011) (lf 981886979388588090) (lf 14832378011) (lf 14832378011)) (node (lf 8338874188302428700867) (lf 6789095451536813932558) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 811051) (lf 3506547)) (node (node (lf 15503532199) (lf 1144046255204073548) (lf 15503532199) (lf 15503532199)) (node (lf 12322920480632667160590) (lf 6493974572352735019030) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 111830139851395718072385586) (lf 1080966174076698682))) (node (node (node (lf 1812045835) (lf 1135039056553410672) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 1022418280415428628) (lf 1482805) (lf 1482805)) (node (lf 122610379350219) (lf 999913477223612448) (lf 122610379350219) (lf 122610379350219)) (lf 3227913)) (node (node (lf 1237015) (lf 100060793241654) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 16845946950) (lf 32439015923739) (lf 32439015923739)) (node (lf 134705812644005) (lf 14899970238) (lf 134705812644005) (lf 134705812644005)) (lf 3375445)) (node (node (lf 14832607373) (lf 8486484160886587736122) (lf 14832607373) (lf 14832607373)) (node (lf 56630687948871) (lf 103363622961166) (lf 56630687948871) (lf 56630687948871)) (lf 8389501029) (lf 3441023)) (node (node (lf 11342766245) (lf 1144037459110920270) (lf 11342766245) (lf 11342766245)) (node (lf 131955422724240) (lf 936853186164686870) (lf 131955422724240) (lf 131955422724240)) (lf 7852564533) (lf 131950321729612)))) (node (node (node (node (lf 1597575) (lf 1008923973201428566) (lf 1597575) (lf 1597575)) (node (lf 15906152589) (lf 9372026971011221946454) (lf 15906152589) (lf 15906152589)) (node (lf 1531287650886631444) (lf 7231844337501482516506) (lf 1531287650886631444) (lf 1531287650886631444)) (lf 16376332472)) (node (node (lf 1187857) (lf 8043618184630142189620) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 1022424878290599968) (lf 134702591025301) (lf 134702591025301)) (node (lf 140202699612375) (lf 103365233573926) (lf 140202699612375) (lf 140202699612375)) (lf 3359007)) (node (node (lf 3825475609) (lf 8412697182392592056374) (lf 3825475609) (lf 3825475609)) (node (lf 12685107381) (lf 8559964867118130970636) (lf 12685107381) (lf 12685107381)) (node (lf 57731273498665) (lf 14899789894) (lf 57731273498665) (lf 57731273498665)) (lf 3408225)) (node (node (lf 15100813465) (lf 119852807864396) (lf 15100813465) (lf 15100813465)) (node (lf 14027399367) (lf 6789122476433113088020) (lf 14027399367) (lf 14027399367)) (lf 1958119) (lf 1144013270459334708))) (node (node (node (lf 1613957) (lf 1135026961925505114) (lf 1613957) (lf 1613957)) (node (lf 130854635831462) (lf 9298185957018279116896) (lf 130854635831462) (lf 130854635831462)) (node (lf 122609976631447) (lf 118757591285786) (lf 122609976631447) (lf 122609976631447)) (lf 14020088513050675347516)) (node (node (lf 11879456909) (lf 1080962874132250676) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957927) (lf 1022425978204897318) (lf 101717107957927) (lf 101717107957927)) (node (lf 123710025212113) (lf 14899609648) (lf 123710025212113) (lf 123710025212113)) (lf 3424567)) (node (node (lf 3959644171) (lf 9372026953419035902006) (lf 3959644171) (lf 3959644171)) (node (lf 3825606689) (lf 14765096972) (lf 3825606689) (lf 3825606689)) (lf 15638241449) (lf 3441003)) (node (node (lf 10773348927599102173188) (lf 1144034160575987788) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 119860392116362) (lf 12751896596) (lf 119860392116362) (lf 119860392116362)) (lf 1085498367919390896) (lf 1135007169977434119))) (node (node (node (lf 1253509) (lf 1135032459483644004) (lf 1253509) (lf 1253509)) (node (lf 3959857203) (lf 9372081028500401651824) (lf 3959857203) (lf 3959857203)) (node (lf 14564384969) (lf 990895282852429856) (lf 14564384969) (lf 14564384969)) (lf 140204511576254)) (node (node (lf 14161207443) (lf 8855473082258443518004) (lf 14161207443) (lf 14161207443)) (node (lf 3825639449) (lf 124809335242812) (lf 3825639449) (lf 3825639449)) (node (lf 843875) (lf 108864268189756) (lf 843875) (lf 843875)) (lf 3547567)) (node (node (lf 12684845197) (lf 1080966172667134010) (lf 12684845197) (lf 12684845197)) (node (lf 6778560579) (lf 6493974567954688507918) (lf 6778560579) (lf 6778560579)) (lf 1941731) (lf 3187075)) (node (node (lf 8486322021408760414342) (lf 1080981565829988430) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523155985) (lf 999887088273063958) (lf 44535523155985) (lf 44535523155985)) (lf 2007219) (lf 1144016568389681157))) (node (node (node (lf 13624254603) (lf 1144046255808168048) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286613) (lf 1022405086409916438) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610245066955) (lf 122060555943968) (lf 122610245066955) (lf 122610245066955)) (lf 3195149)) (node (node (lf 5838921751) (lf 1026920777310109750) (lf 5838921751) (lf 5838921751)) (node (lf 94905178115550791936065562) (lf 120960775381080) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9003074085041039229092) (lf 990900782826569796) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408215)) (node (node (lf 990895282853200012) (lf 8412724206189379584058) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1035937878814244998) (lf 107761669537806) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16980517101) (lf 98965106622469)) (node (node (lf 11879653541) (lf 1135033558256894030) (lf 11879653541) (lf 11879653541)) (node (lf 1728595) (lf 990899680227917846) (lf 1728595) (lf 1728595)) (lf 2007221) (lf 138547525812300)))) (node (node (node (node (lf 1335443) (lf 1135024762163740679) (lf 1335443) (lf 1335443)) (node (lf 129754184581260) (lf 9298167939321234718810) (lf 129754184581260) (lf 129754184581260)) (node (lf 48934106587207) (lf 87971265249306) (lf 48934106587207) (lf 48934106587207)) (lf 1024123)) (node (node (lf 5435957263) (lf 9297996781644673400884) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759956) (lf 16845635616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139653010940122) (lf 7674674293757002055728) (lf 139653010940122) (lf 139653010940122)) (lf 3178789)) (node (node (lf 10268893333) (lf 9371927874227233570870) (lf 10268893333) (lf 10268893333)) (node (lf 1548469) (lf 87970325725196) (lf 1548469) (lf 1548469)) (node (lf 62129454227497) (lf 14765654096) (lf 62129454227497) (lf 62129454227497)) (lf 3514795)) (node (node (lf 2617548835) (lf 138546787237964) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 6789140490831622602772) (lf 14564270277) (lf 14564270277)) (lf 62129454063665) (lf 100064484245558))) (node (node (node (lf 581639) (lf 1026943869403299936) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 9371981940512506298464) (lf 1450033) (lf 1450033)) (node (lf 999917878962176150) (lf 90170691190816) (lf 999917878962176150) (lf 999917878962176150)) (lf 1139548161054572732)) (node (node (lf 14027202705) (lf 8265105214304626065460) (lf 14027202705) (lf 14027202705)) (node (lf 101717107859607) (lf 1022418282294476848) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025113761) (lf 12752191544) (lf 123710025113761) (lf 123710025113761)) (lf 3359035)) (node (node (lf 14698111123) (lf 981886979388571706) (lf 14698111123) (lf 14698111123)) (node (lf 175925618933792) (lf 6493929531958414721038) (lf 175925618933792) (lf 175925618933792)) (lf 909421) (lf 3408241)) (node (node (lf 12148088997) (lf 1144037459110920268) (lf 12148088997) (lf 12148088997)) (node (lf 100344827885064449117683724) (lf 14899380244) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 958547) (lf 102263641702458))) (node (node (node (lf 1384593) (lf 1080990363332509798) (lf 1384593) (lf 1384593)) (node (lf 12148170915) (lf 1022399588314824718) (lf 12148170915) (lf 12148170915)) (node (lf 1008925627905540248) (lf 12751994912) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3227907)) (node (node (lf 1220629) (lf 9372080995515052818484) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 16845865020) (lf 12416639157) (lf 12416639157)) (node (lf 1859747) (lf 14765490236) (lf 1859747) (lf 1859747)) (lf 3457357)) (node (node (lf 12684894357) (lf 8265105217603160948794) (lf 12684894357) (lf 12684894357)) (node (lf 125907571876035) (lf 990879888481452046) (lf 125907571876035) (lf 125907571876035)) (lf 2056431) (lf 3416479)) (node (node (lf 3825541159) (lf 1035947767908483150) (lf 3825541159) (lf 3825541159)) (node (lf 62128917192781) (lf 6789149499130388987926) (lf 62128917192781) (lf 62128917192781)) (lf 1859763) (lf 117653516156933))) (node (node (node (lf 909811796654784651) (lf 819754093328646196) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 93091568025198314593337364) (lf 124809334931478) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029675162) (lf 6789194542823244169252) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211535)) (node (node (lf 819738705199775878) (lf 981884780365332534) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015911276699) (lf 1859804) (lf 105015911276699) (lf 105015911276699)) (node (lf 57731273252903) (lf 990906280384790596) (lf 57731273252903) (lf 57731273252903)) (lf 3539287)) (node (node (lf 2214813711) (lf 9371954898024021098554) (lf 2214813711) (lf 2214813711)) (node (lf 1646665) (lf 990906276760911886) (lf 1646665) (lf 1646665)) (lf 2072813) (lf 98965106835508)) (node (node (lf 15637815465) (lf 8412697199984778100822) (lf 15637815465) (lf 15637815465)) (node (lf 6107619411) (lf 108861718052886) (lf 6107619411) (lf 6107619411)) (lf 8523800679) (lf 139647037456460))))))
set_option maxRecDepth 524288 in
private def p27536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x157c2e8852f0b66081c27b4e47816601a2722cd430671390e09880689c83092c71fc593047538f669e85e90a8618c2235c2f50d9211aa71dc40106960dd271cc0bd033601941f94e3786360c0a71ac14d02b6316a6f8c6290b3237c2364c6c90dae1c426b2c4af0e0f359438342b38c120aca719c0bb033538c607b870b08521be63aa86f89c5f1c7c3754e2d826207f4715c0bf00d138a636b86c88e5f1d0c39746498c4219242e382f09c4f1c5c2564e259ace1d6a711c5a3047e08da6e6c6251b9935e631281391a8a0bcc2a88d789c43189409c84669c3f0dbc57646698e0e064c3348715095d38763af87168dc71dac3714dd189ae374270dc0b1012938662b185dd09050ace07b82b29c2f0dbc2804de78e3a379a70ac3a100d134d628885b0860b18b41828d3504d209ac6f546958eae1a52338c6710095381e2c28e068e731ce42a94e138b22194a708c0f71819383e1b78d169c1b187c300864a9bd318b42f0826904d637a424246638cc61d72705c3d50b49376631183af0ae63762703c6230e3a381c6f34dfb9bf61be2704c6cf0679381e38386470cd216f43ad86309c0b1dac3834de78c46119c23285491bcd1936310864c9c07064c2574e018b1a19323b4c75d0ebe1b4238ec61f0ed21db433486630eb61c2470046658cca1c72700c46708ca150c2df86309bff034c0834dfd889210926fdc7550edd37e631086311bef370c6fac6210bfe1624324450589ae14126f9c5730c7317a431c4df1865619526f7c32d0ca91c3e332870e9bdb1d7c3844deb876a37a61d9802487e30fc43844dd39ba61dba6f3c5c50c8d379626e84df0049378e30086469bc31d8c36fc7430dbd377e2d18ddd8eba1d7c39f4ddb9a821cf26ecc76d0cc61c243b486690eb618c42df84629baf16143234dd589b215f46cf4dc39b861da26e9c7550e591cd639a85529ba30dbc2824dcf8e5e1d0c37d4dcd84b20bc26e5c12501fd37261fc84228c8f18843234dc78e0e1dac36d4dc58e0e370e3b5875a9b83165c0eb4dbf819603b2338c73b0ce136f613385e301ae0b2a6ddc03503de06940e242a5857a0ba214dc29b0bae0a926dcc40108fd36de06880cf0bc536d612e83009b67096c1654db1872e0fba6d7c4bf0b6d36ae066834b1b5536b621585e29b5711e42054da9806604a40344d998a0e0e6c6cc4da78bee0a7a6d0c0471b41369625d83ec9b47367c2b2862b028d36861a483749b3f18b42b24d99808a36626cec04503e601a26cdc599065d36660eb802306f1365e21a85e29b2b165c11c4d93808e0e6c0344d9198fa167c6384d8f8c5a0cba6c6c4db0c52178a6c5c5f7054536260a4814d0545361e14782e89b0b05740b182a29b071d643504d7f83de35fa6c0c12d033535fe02281a503ad1b663ab86d89afb187c35f846705e61c1c2e086691af71d6c31b46bf8c3e1afc36386690cca1d6c387846508ce16fc2a186369af317342344d77844605641824d758c4e15ec2fc863c9ae71884301864e9ae30e940344d6f9ade18dc3ad86690d7e1d1c178854f0b9d35be2a085450b9e0bc46b6c74b0eaa1b0a6b5c05d08bd35a6200862b090a0ecc1bb4d678ed61afa6b2c76b0e290fc6331876c87d70fac03083f09ac70f4c2574d6185a20cea6a9c25d054534fe38383fb06ba19a437784129a77189c2bf83250be618f2513c4490951235e26c84f48c7f354c52988d714a218fc38786650d8e34ea31fca531aa618fc51388d714a2189c31089c7075e119c0998139131234fc182463f91ae29442f986270c7d1b563ba833d0ccf199c36a4d3b8be6189c69d863f891618fa69dc77314a634ec5134d4d873e184a69dc6270c42192c32685c70a96357c4c48d3b1a9a0c026afc13905f135766a087149a9b18846a64d4981ee06124fac6270afe190a46bc62111ae26244fa86690eb617a4186863493eb18843b489f491af18846a488d70eb619a43b48d4d8c96180c193893091af188446b86211ab604cc6a685bd0b7e192c3b681450cc6289c38484649ab718b41824d4d8c4204cc318853f0a8619343b681450cc6289c384846691af097446b85eb062218d26a4c62d0c420c04131825d1a7624c446b87690eda180c2f586690cc61d6c3848d490c6a35345134d538612294c6a986270c5618b45288a27131204e43604d5394a618846ad89891aa619a43ad831d14a20c2431a85eb062a235a6a9c7690e0e294c6ad89890c42192c3268d3b0b8a180c2a48931064e0c1c099846b1aa5356e1848621064a29446ad875b0cd21afc3b4864b0c9a171c2a582f09ab70c2431086350bd60c7c46b4d558c42356a360c6211aaa19a43ad8d4f0d82198c3b68d5b8c9619342de853f0c65353e17985c11a9d35663b68d578ebe1b026aac6210d7e1da417985c70c95354e0a28a269aa30f4c2544d4f85ea15143194d4d8c5a0c240a283029a97188438387090cd2198c3ad876d0c6214fc3234d498c5a18846a487690cd21d6c318854308ce04cc1814d498c5a18843238d3b0a92119c09983068e6b1d7c39a4d3d8c4634f26a3c343072a17d41b14d458c4604e417a4d438d9e35063b587689a7f188c52983af1a761db433187091a7b0fec2314d3b84c624c469cc6030c9534de33287729a6b120c2f0830493eb19342c689f49a67136c2cb81d50a1d34c61d6836f0791) (ReplayFast.packedGroup 6 0x121223ec62b08f9120e31584828357137c0d5434f89ba0d3a287c4db0a1d040602181008207010c08141078086041a082c04302090256020809481db00cc07640ff808603fa27bc4d909ed13e626c84f88a1b136c286450b89b6142a284c4db0a11071601a81c486c300dc1b04365806e0d921b1c03706c50c063168300860718b418144fb89b213ea321c6270c85190631386408c7b189c31e463b8c4e18ea752c0411d493a7e30f8e9e9d33187c74c4c1b806a306a290c5750a413afe2bc8e549c3318ac70c4d47806e351a75ec1390d7e3512541c4d70bea185c22383f915053aee2b785e71bf13ae62b988f88cb7196c0034eb78c3618a43298eb5897a117a759c17f16d53ac65c5817f18793abe1bc84dd0696178a756c5e301ba3a9a755c403080a0092754cc5919b2129c66e4ea78ac601fc6f24d3798b232f419b8ca88dd7008400c83b68a071624281464f8c4216341e5864f1a6e1baa752c0b300f53a8e05980b9047235fc10f434986920dda750c5d30c2501ee03d80948e5b136c0ea872c9d3f188c31289729d3b17d426c84f70c2a07e47404e9b8bea14bc3094e998c4618845184e899d123a5e02384429d2b137c0e2821e9d27135426b8a469d23333419b8c7a9d1f17fc3008a129cfb0b8c73e44f58bea353427a4e7f81f639fa746c43f1d17175430b4e89888610fc1a583769d0f134c56dc45b15b53a1609281230c2d3a0e2eb8e818c26185409882e89cff11642214e7d85c201a270ec53b05c2185260dc051002a07125eacc1b17aa060c5af475d9c3a1d7273dc5d5085a185a6bdc5e70ade187c6bd4e798bce15bc319c61f0c6539de26d872c9ceb12dc0b94e73990e2ecc13c8cbc9ce3064c54e4e6f876234f2736c033006a29c45528279159139ae0188035044539a618a8033006a354e2fb8d529a87350c19d46358c3e18d2733c3b70ac91cb6293872c9ccb149c2c785b29cc70ca452e4e6187fe1192374c7430dd1397e0c9833a9cbb00cc018800b001205ec0b88e5b88e2051a72cc7670cce0ce26fbc61f1bee18ca72bc26d0bc52bd62fb8af49cab00c401a8e538496087a728c25505a20ab26b6cd6d0b9d2bd6019803504b60b7c1504ab983b62ae242bc85700952bae0258857010d29762c886548fd7164c12585b28e5b163c285463788aa184a290c4d90a41187639687550dcd14862fa852f09e912660c98c7a871b148424c803500620e345758031006e29743f9438d893200c401b85210a4e14441c686290c3a18b42b785e715ea18dc52e8df90fd518de2f3856f09aa1f643fd830d06ba18dc72484e695eb126401880350a422bae2d7821e8e4f1d0c3934a5d95ea2bac1dc8a5c9c9f1624280466f8ea619bc025473380961ccc0d84e4d8bce15bc26a82a1053e06b418484e90c66392639287550ec12c26171806895df1f343e486168d1b1d5c3464adb88ba01a23e4c12d0f911d263af87490b9d1a0e3ac868295ab012c04188578cee19b224cc5210a76215c2af85d1049616dc24c8617157a2b54315848f16012b5622e8ad187d201a255ec041008a08e2559c25704b2223a547c2af0ede1ade3aa86b689331484308855f049616dc293853b071a138442b8a8f156602e41108499043d2ace2af80691b3a010411c4aaf8bde1d2e3aa874b0b9d126631586290bb60a3c0e28023002a01a41f48ae506ee0a9422084988d631d7c3584a8f85c618a4316832f15c91c063a987008cfb1d5c33e4a838c0a108c6e785008ddb1bb433bc7590ced1f3609787c9817601a2290c38d10ae17642af85d10b6616c430a8a8303fa02fc3e487cd00d23674023850b0a42218a3e4c7c90f9b00d401b8b09155e139457547c9817e174430a81fd047e2a0c0348d9d0abe176428580470bce15bc2e88615059e187431685210f9a0c3419c87690c6514865848abd09fe2bba1c6c8570bb2157c2e8838d151e148429785b30b6213d430a84f703fa02fc01b80691b3a1f243168adf06220c340e1877a8f93157c2ec850b008e18b443187d50f920c2c0e1878e8f932b6c55984ff15a9148642b855f0a421f2454fc1fd0a7616ca42bc55f0ba214e42d887cb8746184a3e4ca8f071a157c56885b70f92215442b8069017208823e4c62d15be2b1c18683350f961f2454f80bd00d12b46547838d0c5a2b4456f830d0f961f243504ad1951e215442b86a08a432a3c1c685d10c2a14ec29c8adf15a20ccc1988a9f158e16bc2904afb81160882547c38d0c5a17445418adf151e185c568812f06662a7a547c52f05ce2a3c4c2830b11a52a3e173852f11370c44186889a950717443098a75826218521c6c38d153e059c58045218abe16dc57a8521017601a46c9804115de29ac1e38806871b17441c686150a72185c53a8a8f08aa2a0a547c45f160212d45824a8396022c1422f815b08622a3c0be8a8294eb17441c6861708ba116431586290933126458247e9809606cc399cd830cd90e361c686110a72392457d8b0102da29d42078aeb06cf00dc1b346a184a201a2290caf5006e00c45758a5d07721fa21c6c55f0ba2166c2d985b10c2607f405f83a302622c24106820714ba2abc01481e7071a148439987590d4206dc0d9826f033e0ba455e82bb15c90e361c3838d15de2bac023803700d1363e3148d8e8d471d4c3514e4b90b221740344e498bb2)) (q (ReplayFast.packedGroup 6 0x22346748cd706360cba783c46109453c16249891b0346241a77dc9311ddf12542488eee9507080429e48eb950624dc4988df50ee61994491890703263bea446c30906220c3444688eb1e070514780c25d1ab53bfe2f98efd8afe18f2541cefd1222248c498890706f60dbc0c98c691c722a0c6874e278eb2389a77ec923120e064c6af8e050e2a3bee2578a8387a623e23d7c5c50b7a118c38787650e851eae0fe82e88347162c26b860506de1cc43aa851107fe068c49a85f30c26111c2118a830ded068e3d587af03451cc61d883ff0e561cc46f68e2f0dfa11a41e781830851068e1b7858b07620ffc311860509ae17a469e870d0e161ba439786f90e960f3c1e487550a0a108c047839103c2068c226804b0d56072277cc4230df21c2a748ce91196d361e2b88d869d1b3a34731ce631a9d3bde0e1829c9deb1db4779cded1a9d3bc65fa842119d93bbe49b891b1bea1db4541cded1dc127d66e2863284e32a0c138845d00c627d2776c5f50c2d3bae1ae8d068eb337b4331875895072a0c488892304e224c4483837b06de064c2248c69025e344275cc35d08920fe42f684129d1b0d441ae892b0af6235a541ca8304e138f607c8da58d1a1982541c06308b227d630d8da50c2d09c64fa82711c1d1d0e75c863084e327d454182710e8527d6541893113ea12442498911126e241c6fa836f07f23baa4faca831262246c74689371c7a24446fa876d1bda17fc26b8eed126a17cc777813911d60c7424689f49ddf0ffc23483af11f13bb63b686631bda3bbc3b74e8d950624c424a8eec9cc301e470d475380f202523a1c91b08aa3a3470b80ff01a61d4a138c623150624c426b8e6108aa24dc30d8e170c2e17fc1fd851106d217942fb85f30bea1d0c446893512561cac2b786f50cc609c43a44eef87fe187c2f4874b04a634f439d8543026604e431988eb0612356a775c6050ee21dbc39786f91dd61d0a776c911120e0dbc2c586051236128c1ff83b11be223ac09c84690e1a1c2c39786f90a023bae2118eb78a22111c30d4e3d950624c426b8e610922115449b891b0c36185c31085ff07f614442f285f70be617d44468935125638f42b7870d0e161c3c393874b0eca09c627482710c652a0e54189231262241c75b8ee98b32194a707c907126224441bd8e0e9dcf17e42bd8ede9dcb064c63c4ee389b215f42b24ee19a9e23e276fc48b0c752a0e4918931120e2a0c75bc9371bea1db43b986630cca3ada76ec5730c613ade75b89350be6185c2238d5111f13ade2f486310ade24ac2fa8617088e3b1a541ced91262241c488836f06f616642c58923032631a475b819b0a22017c5414ed99246125c6f8891b11d6064c09c8ed89db7371431a4ed99abe1c443878e051c521d9438a84ad088e185c2fb85f3111a24d418787568e9f0f4c3a74ed78ae63b3c76acdc50c613b4e0bf84ae9da319942544ecf87fe3b361d784629d9730ec0be8c0c9abf125c6af4ec99cde381438a8ec7832612b2762c5f30c293a8e0ff853c9d2b0ec42314e6388261bc43854e61892a115470b8e8d06ee393e01080fe9c9b034c07f4e3d8922357a70bc443087a101407f4def8bd237e26d5c491080211f26d2c5f50a79361e1ae84e69aef060463d4a83950614f26b4c65b0cc1357e47c891b1a9f0ebc69e4aeb80522baa69cc61f1c9911ae312846a9a6318b46bb47c98c3e35ba3b5c2491d451d7e26c8e948eb3187c71e47578c3e353a27ac4d909e91d563028e168ea7011c6b447518c4a357a3a7c58b1a61140e26b85028e9b18a473147478c5237ba3a1c4d71c9d1d060fe87c88e77188473042a582460a9239cc6211a711cde2158daa8e470e8c6d2471f83f2361a273c4d509cd039601580e48a03135c28041b5805a06d20d9c02d036506c601681b0810700a4041408580520212043c029010d03e601d80f8812700e404941cb807a072a0e4c03d039106de01681b686e300fc1b8464b8c42192a37ac75f0e4519b63b5866c8daf1dac37a46978ed61a5a003c73b000d1a9639d86a48cf71cec33d465f8ea6197a342c7530d091aee36b86ba8d3b1b5c34e46fd8e3e1bf2370c71f0dc11a6e38f869a8e4b1d0c39c47138e861d02359c7550d651bc63aa86f08e0b1d5439246cd8d9a1c12357c7130d5d1aae38986aa8d4f1c4c353465d8eb2197232dc7570cb51aa63ab86a88b9f1d442e746938e9e173a339c74d0b9d19b63a385ce8aa71cdc2a9411d8d260472025c673009519ae336804a8cc319ac02540078cc2001a32fc65f000d197632e80069d870d742b885ed0786020411181ad09d50bd609c82f30b9a188417a85510b8e152c32387098eda1d7c38484689c03188470042f18c4a0bc217cc62505f10bce31282f285ef189417b46318c3e18c2233c62308cd118e311846288cb188c23244698c4611a2274c4d509d113ae26a84ea8693011c1a4407b808201ea6e5c0431b9529763148a5c9c37010470d438d8c4e0e3271dc0471c7538de3168e369c2718a47094dc1808a37026dfc0331b7d37fe0218dfe9d8316346f14db98c5636e26dac62d1b6936660fa8d9883af01140eb4379808e0de21bec04706f90dde023837686eb011c1ba437b808e0dea32bc6290cad195631486548ca718a432946598c521962240c62b090111fe315847e860f18b418344858c56) (ReplayFast.packedGroup 6 0x19147c586929f7f034c0804fbd9f761192194c26306523eca36bc4ad0dae1c527ddc1331e913ee62e2854908c53ede1688255055d3de609c8f789f6b0b7c7cf4fb386360c027d8c7730eca1934325853f0b7a18c27d7c0f7055d1afe18686be9f5b255c1e989468eaf0c343ab4f79861a3de27d5c461091d23e622388f89f2b17dc7ca4fa38e221c3c71487731f453ea609c8f7c9f4f39bc4fc4fa582723e8e3268fa18c96152c2e382f89f3f096c6d34f9d9c02255a7cdc5e90c693e662fd863c8e8f16643a34f978be6185a7cac2df0c2d3e4e2a286329f23096c16f829c9f1f04e417b4f8d9efa04e473789569f170ca41318f749ea73d4c23346938d263e264e78f418bd23d027c3c35d09d53d8e0e182a29e030c5c78046938346123c24a83fb1ec6118c38787650d2627047c1c5e90c611a4e3b2861f04aa0c442f586330a8215cc7c18692938315cc456831704ba159c2b9856f1382070c6984f85862e36d245bc8ad07a622da7c1c609135535861888d609f030b3c30b4f7f859e17dc30b4f7d87f611927b5c2591ed53d4e7a981849def17f477b4f7b8c62370c3254f7984b21afa7bbc54d08c53dd6183815b06013dce2c68d729eb309647ac4f718ae627d27b7c0f706de10a27b6c11f01fd3dae388870f1c521dcc3a8854b1ae53da60e184f69ecf135c303874a9ecb1c743254f6387620ebc4ce4f6182720be42a88e209ebf19b43ad4f5d84b20aca37ec6fd08493d6e07b86091bfb0fe46fe4f5984aa22727abc25905e51afe35f82f29eab04940824f538d3a1c427a8c5990ca93d3e2a884689e9b01741fa4f4b84ba0a7a7a4c31b1ab5085610a85649e8f048407f4f4583863d0e2be84fa9e8315cc318875b1c0a353a79fc14506093cf61fc84129e77192c79ccd5d09593cde12e85e29e6b17a42248f338c6a3bee3ae84ac92371db4331863084e315bc2f3863083473bec13881a312363cc62448d2a9a9706e410e493787f6352a0d1c1a304e2241c7948d5f126d3bee1388efa9e5f0d1c1b04f298b2a194a786c70f0ee6192a6c6c5f10e95352e2f487591a96118c3b68d8c9bf737ec2124d8d8a92191a488c5490c9923e62888612911b14441b485088dbb149478f44238e1e1192138c9071b1a24dc13884230be624d2211c58d0bca17d4495856f1e5509c613886dd08463c3449a4423920e363449b82710dba12444888ec10eda198c0d184230a4a24ac2b785e7111a18ca211c9071b1a24dc13886dd09222444760876f0df218040d18613088e0fe479484228dbb068c4838d8d126e163449184a10dc624ac36e88f89e5b370c3194f2b8c621c163ad8d410c991b8e2928613085e3c7a36ec57107a60eb42f6835d07761b7436d87050dc6139c1e485111e530da478fc5970a1136361388497092624444918f1f1b193c9e12b8f25861e3c8278fc5e50be617d449a8f1f12553c8e1a183749da33b443b24d8d84e2124c24b8d8c9e4318cc78cce2505e536360d18d8d1256241c4888f1912453c7e2b784490c621d9478ec6651d8d3c6647c8ed587a60eb4746c571089217b41fc835d08260eec36f86f2886b14ac21a4d8d8a4a363421ac4350c2509c6483891b04e217941d885f30bea24d476a892a8dfb1bf434944358b2a0e641d3850884e3068c78c84a3123624441ff8435120e3a346c6827112553b860cc84d284e30ec42f68271126a3b562b78ed51a793a3622d852b0c2509c62f68ee10e1a1c9c13886130a22361c47c42718bda111c25a863b04e223e42888e8c9b1b165429286150a12142c0f9837506960d0c6c684f9050a3a0a78cc435120e125449b858d12363b8478bc70f1e0f1dcc3264d5f8b1a19343b68ded1cdd24c60be8bf485f70bec19747af891a18ea3a1cc7118d20f1c5b14435920e127c24d81a31246246c1d88743086a24d42f986130c2e144429282cf1256064c6af870d0e221c9c333827106760c2431e4435834624c421a87af0bca17d44958d5f0ade3b52777c7650c611ebe314862309b6184c2f185250f5e094c49584d50ade179c318876107f61d2a76cc12905d124c60d185950a121494495856f0bce18c43ad8e051abd1d0e0d18595085e14243088ed884e317b478341a3920e068c777874304e224c478b891106de345c1cc8f189e37103c5df4f19872e122426441a3920e246c4988f170346244278bceef04e2116c3a1806700ca385c1cd861b1e2b184c784c5f705d13c162f48edc9ddf3bec3a1c9311e123bbc4888743126a3c142f98f0d09453c4e2bd85f90c753c2677789110e8624d41388931120e0dbc48389230be623e41f583d31a1e0e641cd86129ddf24c47778743126a09c448389230be6115c30983a50a6a0e8449588f907a60d746804f078ace139c1ae88f88e873c24783893112223c1449b8df50eda198c2f487429e0f24c44918f0912221814138890706de3c1c22485e907f2108c31886630ded3c2613889310bd23c1c318875b1c0a35046af8df5126d3c1e2b3856f125613d629a84f49cc7188412b86470e921db2707c70f0d2523ae1ae8e6284e323ac7078f0711d609c422a8f089e23034c787c12301fd3c26744812301fe385c01083769e0f23ac77dc8f91246241c1f583d31a4123ae47589311df624447828f071236241c1bd836f1e1224d42f98f0d890e3c2e2bf863a9e13))) (q (q (ReplayFast.packedGroup 6 0x422a53ec03f007629f2853c5dd09b613741bb8440a14b136426f81fb0389428e574840f15f142861ff8464a13f09442db509d89b213741b1475f80aa017c05c80bf0ebd426e26c84db15063a8c8435099817216da84bcaf915e6129c54e50958a262c1a849c76d1aae0bca566c4d909b6014c028853c95872a6c5668337158542466dd8236a11f02e41f6508d8a7216c23e5c5d3074a1f2a845c1f9038942262f784e504f9421e54e8acf066e2b12842c20105d1420e26c84db20fb0194031853ca04b017c05d80b50ebd3da63888e2905e5190e1d285af202917e62fc86429b33050c09f802494d717f47b442c580760b145a544398aaa08ea219c57d11ad0b1616285f7007a2da421c82bf16da0b1401f8b7b1b7e2cf45358b831a8e17d43058b771b7610cc5c54a6b9b7e2cf42078b77058a00fc6a38b7a94d30d0c1b14439807e2dec21c843b171110e621c8b83020e0b140658b3d007e2dec6a3840f16ed10e601f8b7b007a2da46cc8b8b058a049408180cb0bee351c30785f5167a2ddc5b68dbb08672d9413c84e50f0d0b1601e8b69007e2dec5358a69087204942198399204a010c16282bf0c2a141c7574439a0fa2d8c0908a6b14d210e46ded02301fd10e683e8b63024200f45b4803f16f629ac53482c7058a0afc6de8439020141f601e8b6920fa0b1c5b9507d807e2dec534907d14d6408c08384398872178a83ec03d16d2420c01f8b7b058a06a483e81d6a10707c40f9908196d60cdc5b6507f83e6075a83ec5070c253fce7f980fe9b7f047c6df426984d20c026f4c5e11bd141ee1ff8468a0f30d743945077803e071283ac58f0a4e16c218cc57706323e62839c4690e1e1dcc7604f719ee23b3a838cf2d0c8d16ee1ff906e8b7316ec2aa85b88eab135c3aa506f8c62371474a4ed387b20ec42c3856b0c621d8c3ad87650dd2381433283cb1da6119a0d9c1e7036541b607b8c06a0d7048c08250698ec61c4c2d04de9890a0ed46f45067880210f2182c4790609419628885a09e37342478d8d28a0c704e45e65061892236e282fc6470a960bc282ec2630601416e291858f0b614166393870c8e53139c1dd86e18dc21ca26a6c3670742353282bc4930ca541561d08366a0a70dbc76087710dd20f22828c3510775413e09c80f71799413609c8fa6a0971be438c84a8884b17042de85bf0bca1adc37c82af084a0b3c2238616a093096c2f150478b0a15b41ef85a0a08b144411f85a28e7f070c2be821c8deb1bd439f5043825e410605e819aa07f0984074829ea07b144c273503b81de0b2a81cc2df1b6540de2f59035861e18ca819c12b08bd3da62be8f68a063376c2d0502fa05604940808dcb085a0b0c814502d8a763954034502b81aa035c814c60b0bc5409e13c81b0a04b040c811c0d701aa178a810c50f0a79407e27f81caa03b00a405286608b4f16a42d38564a0370a4c07650198bfa13ea80bc04b0d5f1abc122469f894e34a20d9c03d005a067c3f481cb0d521a7c330851d03653c561d283a300ce019478a5015817e0fd2809c06700c6117a808c12f03354036252900ca01f0e6c1bd500d80ca066a805c1671a3d4026367833aa00f058c10f4d2f8b3e34ba3f4c02d0a32144c3f4500582da05ac1114ddf8ad6377a3b4cd610ed2400e2b585eb062218ca164c25b059140062cb81d50a153ffe2ad821c8bf715fc2fd86428ce71cbc3394ffd81b2178a7fdc1a703893fe6260845e8003039400080829fef17d427b4ff58572178a7f9c2c50bc51a9e27883628d131a9c3444ff180da024a056c073015a02527f7c5df0599192631285c30e4a1b143b886488b87170c2e58fed8c8e35641784feb83ee07126efcddf0c613fa612a82d104f93f9e05d8d809c2b00dc70a4fe589e20d9a7f1c401087d3f8672484e69fbf171c1784fdd8d4e012a7edc2bd02093c3606e802493f7067c0d849c183260cfa159cdf10566122c24489c11482290c4dd85e90ae63dec3018f0c93830acc24589fb138227344fc858d1fb30f4c7ebc1931fab19347e2cd5d095d27062f48d450346180c39c8f7b0eda270433183110c6927ee159848b1be2295c4e781931f8a199425783d313f53f4e288861a9f1b098c7c64f819f020aba7e8c12102090ace1598df11fa228b4246849e9fa30acc6f88a2f136726cc2f485730c621d6c6a089e09f9f0394341868e93c338044f04b5b83062d6a7e6c6b304fd3f2e1958e369f9309547b346d783261b5a6fec3d313551b5e22486d71bf93f1e0f386709f8b1d947d88f05139d3eae22484ac85670acc7d58efe9f8715c47c34fbb8cf61a1a7d5c32505653e9e12b830b05e53e3619383069f170ebc1e14f7f81ee18247db4f598be6184a7a9c31d1dfd1a4e2f9863c85673eac15986931f1a263c385871102721adc7148f531f46295a7a9c495142a27e41d88f590272096407b860905e63d4c7bac333055d1a4e1598df114ae1a4c786c1a31a8b098c1938f748d270acc7d386031e190ace3498f8d0e221c3c714876505663ec44c88d450b821afe09c86be9a8b0c347c98d4485673eac3498f8d0e161be435b84b5092a0acc7acc74703450ace7bc896512ae0ffc07b860908520da41b789890b2a143c0e382b305623dfc7ac46939f161a4c1318f891f621c3c7dd8de68d2711840d186931f83180c49b4f8b88c2) (ReplayFast.packedGroup 6 0x473e6bc875a920b161c482435386a635a28e6c511200135e66b38e05061a35e28e5c045008e143a8e4d1af0eb51bb60a28f0087cb1bb41f251c7863644fa8e2c1a50599470e18b913ea38312240a29060a37f031c07251bd8d8e1c3c8ddc139230d469626b91a49f1f359c7c741ab84ca06aa8dcc13923061b263648fa6a36f0f441dd51b587aa444a2cec35d0bda13541d7856d0e4e1b7c3928d870b3a0eea8d9c3b50766447401281b905393e462fb8f9098e7103c63951b18802178a833c49120cd46be7028d671af146b60be833a84cf099c012435b86b60d5c6b451a98b0e46a28d5c1d5059946a61ea85a0a34f0bdc8c151a58c0a1d2a8a7c25f229d468e2ca850aa3430334076519f81c609fa8cec6250e161c443a58e290a9e0be28cdc39f06c1466600e916e8e630dbc3988754a32f0d1c8c9517f89b215f42ac917f232546560568176a2d745ac0a35191806a00c410d50198b320cb432c44f7a032464427b51938ab229ac8c8c3a106c1463e2b685691385463601081469ec717f47b14ca1866a32828c5c151044546260a8829304351b2e06990fe868b0d141db43138d960c4a8c3c3fb076211a2705c5871c150c0e1958302a30b37a46ad44eb8bda0d74275918387f6460a761c7270dbe3b0a8c1c3af08d113ae82c84eaa30343fc07f80eb053d45fe1a28564a2fb0d141b2517b873e0d8a8bcc5250a1545de0de8024a2eb0c9c82e5173868a0d828b8c48920c1332609580ec9983144c52a4bad99922eb42078cc0a2df08dc70d823ca2db007404a516b803a102a8b4c62307f61d228b3c72f0a0945962bc85b6a2c7096c0dc81aaa2c31254774515f8b26092c2bc85b3043a14440d69158a2bb180c6a08d670c8e152c6e641ab83a206aa6d0d0011a660e6c71d8da10905456e2a58646a2b315bc2f384e89bd717841308deb0909455e2448480a2ab05f41554481a2a2366423f84810812454e1da8024a2a3101c1d9847ca29f06e40d5514ba29618ca8a6c5790439452e7128dcc9c47165c80081d50a22388a8a4c30d0c661d6c6b386031b9a152c83851398eb6152c89c51478af21592235c1390c9a192c2a585490b8a11aa8a2cd3320020e6c1ba51438c6645066e18738a27f122479f50d98c36131c2dc4ad187ce2b423f4c51b0fd140b629c902c923715ac48d4f2d8ad63cb2143c129050d3abe0238eae9e7b17a479e50538c5a43622e1c58d20a50c1623683048a8f151c2e148eb8bda23aa89ec5851ae544ce0879132a2430e7489050bd822642f2857c1db215d2a7e2bc8a9ea03f078480f502783ca409a895c1fb2255437608f90dca19712ec86550b3898e410a4fdc1db13f540962ab90248ebf155c3af505b8aae42ca80dc12920350b2616f82c88eab162c3aa4ff18aea416a7edc0991fe129a60918fda8a0717fc28142c580720b121cac39514d13d161cf909c8ab317f47a2438d8ab20e3248dc91b1ae54476130911c9e5b3cb46b9513b84960882320c3250c8144e66b382f09f330c847cc42f78d920bda89bc3f10c8d3fb629f85451fd944d62978a6a9c8707f472151338842032407c51318076043c337512f81661d4a896c45508853f961d08fe4a25713c40e25129823619ba893c5790b69449600b8360a247155410e5121806e02e4034801706c52b060ff8ac0a23f01f42b2511d84be009288dc0b307d944662b983af07753cde3168f36a22f3d246cf9115828204f46f25113875a0eea888cddd0b4939ee2218e7b0879443e1cb8376a21b149480045f98af617e2885c76d1aae3d5a883c121220e0404204847ca07b15a481e5109815e1d4a883c121216a3efc24151058802125c23e51038ad640da880c43b020143fe09182bd01fd3ff606d8ffc810b01b4042406380c6017c0cd40858132021287ec39900d143ee25f819aa1f319c43818452a1ef00841ce8360a1eb166c1f550f38166025275ac399025e10bc75a50c980de029442b90c89b83370428450f180420dd2877c3a106c543b621981c489df17dc277434386860e541b050eb873e117a864c0a5219143a61008068a1cf04bc057819aa1cb14bc2ba85b2a1c7408c08050e18586178a86fc39906e943760658100856b0ad42f150db83f6364a86cc5f704ba36b286bc00b002601a286ac1a704d9434e004801100d10a5614a82850bc5434602e805f056a0a0c17450cfa04642e214bc34506c50a1e0768287052e178a866c431218d432e1d181250862117a353c3a10d4d43261dc8084a13f15e484f50c7824a3efa722c60305a2391432350c5864217ea861c34706c94306247815b1ae942fe1178564a17b031c13c80e4a177017403283ec89df13bc6dd50b9824a10c40804733833e00f439950b78046071285ac43701ae0402791c0d31b9535ae0308d6a9ae30e547914ac1817e35c255fcabf15820cdc5644abf86660cd455f4aa385be422a537c043008a3fba536ca6d15462b2413d8a6ea167088c5388220a1630c942bf85d30c792ae61dc80a5010d2aae13b811301c92a865508ab9155542be13d89fa9fd70284552c06f010529c626c84df1fd529b65528a7104ea29b2552c27704f22a92550c1e703c22a827eecfdd036d2a9e017802d154d42b60cf87328d971a1436540018cde19ac33c8683000142ae149908aa15316bc541502580aa4092845c4d909be)) (q (ReplayFast.packedGroup 6 0x361c967ce490c654a462899290a59b0fec837503b826640ea89bc56b1f053cce0c9830d1e6540ee8c18dc51e093cee01f803d0a093c5e2c8905686d71754249836b20ad3bee18686471dcf370c7cd4ec9861a3a360c98d639df63e6a39dd1370e75263681d8184931735bc0d1498987fe04e42344981930a23ac4a4496f8bea25ba4bcc52f0b7125be2c88e2c928b251496b897892c73c5c6a7495583263cea4a2c193128a258c4c692cf0ee619946b1895492c73b244b792d712f226244b192cd131625144aa83ad07a63a347738980a5b30fac6384ec99312258c96b897908923b244aa52d7a59a262c96ac48d24c14b4e6a790591f8526264c4874725492626966898b12f24b4c4b784971c2625141f5898907be122c68e52d392aa39bc70287151eca2512968c52f0b614b369668944a59f38044aa52cd9e0a1d6c70292cd12de39bc4aa437987320de2966cf050eca19943ad8d4112aa38044c68f6512f24b2e2498f309ecb064c6b14dd99bb23ec4325870f0b8a3b32769c5eb1da538b62ba852f21ca3a6c27a85b11c5a1852777c5e70c621d742574afb8af22bea6f3c71d1bce3d94326870f0b7a14fc77752c980320402963c079028d4b161e38c06a1d30e948744edf8aee17cc76f52c387a6289a960c6011bad4afe12a85f10e914af632687590ed94aee2c2864ca57314446c352b7874a2a0a946c455251942b60ed90aca56b183c21685e2a56732cc5d2840f19590c1e6318c75081e2e72135c26b060d383e3118ecf07fe383a958c3ff1d29215e42b8fea9f270c347c952af875e1c927c9cd570cc63e4c6e64a9f849e2a7a90bc62d242d3e1e2f68f86a55b490c8a24fc38bda3f0a282c5ff0a093f8e2488fe29b0f17b46c3518f8ad6463a399c02d0e654aae2b8929aa553158482b4f678aaa415a2a9cf670aa547ce12591f286d712242b0847c81230eb41ea858707960f24047809106d54a9e1d183eca4c315fc3204f7787f63ddc31985410a864982952c4952547194c6cd8656a52f019494b45fb864617ea950c48d1e2517ee24685faa53f0fec1fc8a04a20b481c2b08489220945c60999170a53b481c2b0848b22094a6e1ae929987a6444a94bc05d07dd4a562b58f20a527161c1ec85a0a523160c2d0528f892a384a705c56d1c154a362688443072e3a2278cc30d1e3218d2893c24b224d4a2e185827c9e9f355c6f68f4e8fd715e43f552898b0a1682943c3d91399411653590450e7d266e1ec83df13354a161ef88a29deb3bd4323521da43a494a941c0f7140535a62bf8f9888d70bd46ac846a86d70dac6b452818b26092c11b527f9c521dd4363870f07fe191c2a48468a4fb164c11c44a987b212a2912c259244949ee1058564a4f314a42c783730a1117f61b483c88207047c08144f78bfa13da93bcfed20e149d62c785230a1149be009926ea4c709643119262a4e715e42d94e2585e238943194f2d8b0a3cb2938c56b0c6149be02780ec9ebf13547af8270a4db16142c689ea9f9b3f343b0526b91ae0d0c78f4a9f83f2448c54f488d875a168444683c89eef1d843ad874b1c0a3dda8b3d023020d1bee8b386faa4d30e941f6491b8b0a246a7a7cf4f05f1499e2b989b0a4cb096431283fb24c704e48ce84691adb15442a68d6d0ea1467612c813923390fc61f88de2a4c31d2c92fc70b08c54976046823ca4b715e410f52598bc2099c1d98484a4af1d843788416a2a745448a9847ca0bf35046b3905ea4ab050c1da8484a4a7163432352518af20882282c5890a09493e6e28f7ca49b05d40bd924b80ea051a924c0af0129491e4de89ed07aa290245ac8b5115149160a28f48a487125c80c426784ca099a920c579065a092c72080ad044148fe882923d8ac2481a91dd05506ce0e742da523987660ed47358024a46f122c86248b5919a0f5445a520ba416366c90346ff8aee18ea35dc2af0d761bfa27bd17709ed0a2614485e2a46b11f40ad8484a467100424b8484a46316341d6864893ab0f544ea522f87f648b609c8fa308c948ae3878d4ea433486444c831112f948a65de8d27081e341a913cded1eed173e31085cea44b3fb48a4522386d234ca910cdf5140d487e0a28f8ca43b0fc474a45cf8a8e173c3a58e290ede417a2a3c54f0a8d486e18b9174a4330c3418588cea42f164c2b2521599ba33542078bb2a13b0e8484e51478b26451a909c39b0885484663c920f99960cdc65a520d8c5216642b2520b892e195a904c6c305e5481e24b86528b97355c312830b04ae172c3a4520587f235ba8fec25d062e47f2901c39d06cd480670291f4a3ff064c19e511f9ffa447c0a351fd86560c0216ec25b01d60b7414f51fb9d8e1c5c6f68fa8a3f30e7c1b351f78e261c6a8fac139230545de01b803509f513de8bb84f691d70fec47551f3847645bc05681a5043d47c636f83ba81fb03f420280dc9adf0c3430f82590c1235ba6f5cdeb0ac6178a8e9c2590bd2474a8f7c39321f1479e1ac91e69bd7097c6f551ed86ba1444209844723c147ae18f8ef6a3d344742f151e787ba0eea8f2c5e90c3e478e1fc91a48b97153c2e582f0a3a70fe48e94fe388aa3f8a8f0c5f705be18628efc35d22253ebe3048faea3bb0f544f251db871643e28ecc1ad1fd13ece13183271f65475e18691d58bd2473c31a51d38c121f228e8c2d104fd) (ReplayFast.packedGroup 6 0x3f41508aa310ad2a4e171902c859702f42db42a195262a5415082cb02de2b0a165c2cb152a2a9e2ab821e952f17742ef855709be137410f81690112055c7864a95849603f2549c0fd04962a4c2ab82cb04392a4e1658557200d29be097861685972a4c07e85d30c2a00d4537855d0aae174c29c853b213e16dc0348e8505952a4e43890b301fa174c30a85af210d1f2e2e985110f961852350c03503ee1a82548ce331ce11f2e288855701fa15743e585b293e7136442e88590aba158c2ef8557061a445c4c347cb847e0b3c4f980fd0aae0b7c5488e550f952a4626c879710ba0c44540ce591cf11f2e07e85110f95284688a8d5a8f9715742ab85b10f9602fc73e49f38a22216e07e855d0aae174c43e88790b6216cc70e86150f9602fc58442cb8bbe0b2c1128fee90af155c72947af9982293a3afc1fb21b614661d39020882f137c26e885681fb136426d8a9101fa2a0c3088aa307422be45748557081e2bfc8028a728737155c2e987ae81fb2a4407e85d30736184c5498b068737177c2ec84d909b6174c5248ea108b611547578a1115da0dbc4f9427d84ae0c3c13e40fd9522136426d841721062a0c3088a87074a03f40cd909681fb2a4426d84d9082e2a8c54183a1154e0e6c1bf82df0c22144407e85571472213451f88d10ad2160c57c8aad15da06bc8588a450622400c56e87630e26168c11f8243043e14640b18a9c8a33046487c8ae308420af4540441781fa136426d84171472425451f441795222c1c75080fd09b613645498a490a320b7c46a885d10b22a8c55681e7088e42c452790030bd61d84378875f1cfa115c50883f923ca09cc20b475f89b2216c04b90250ebe2a74579819507be2bac0458a5a95272a8c55684e51e8a2ba2548c5d30a2e420c43a8a870c2e0e9c548819b21352a462e98617210e12f45814a8789b2136c29ec06100be14f243ac4db09b2145c2e9934290af366470c46c38b3e2b12150cabf152a2a4c1988a9081fb21cc07e899110ee15742b185df0aae445a07ec4d9149a136c52985630bbe174c31280fd054217bc12b851721064cfc30b82cd074e14f484d805f03364d0422a84c31f4e285c883929f234a1b0a150c0fd0542145e2e986148543237428b80fd0bbe174c42b82a110ea0e9c0af909a90eb03f4438c5d30c2d215e26c8511149a177c2e98299216234e452b451781fa4d1426c8a4d0bbe174c14e81ad0a2e14448588a570ade179c96791588a2f174c30a80fd81fa0b7c46e40fda68a03f4137851720b607f443b88730bba177c26f84dd0112009456b815902d603741528ad28a2f03f416f8aa32162136452684db14a64d2428a851711ba095c10682cf268a21c443a8a5710ae2a1c55484e515cd2a1e26c84dd06c9215e2b785110bde059c0ad863326621d84359908910ae29667a28ea090af2a5c52c8a870142044442b534991ba136452685ef268a42c452b856f25ae273a07ed34705be2a8c26c8a4d11ba17bc9a2887710e6158c2ee85df0aae137c26e90b1043e295c0b78157011205a424189cf004a28bc07e8f71142d4d1e16f9346a68b0c349a253478aae422c10e5345a162295a9a1c617074e3a8a9a0c133027228bc2448e18a67f136426d85d303ea185c99ec3a70a790fce1d183f2a677125432b4e478746391a282cdf51ba6141299ccdc51f354cde63c8d27094e347a6d6c60f1b594cd62f68d870c661fca999c57d0a4a3fda998cfcd0c654cbe1868638a65b099c2f14d1d8e9e18743aa4d138a7214ec0344b859a3a2e141e38d12a6572e1c605818118f14ca66908d17078e2e2298dc40126354c9e029804f08bd170e1d685c2a64b170c4a253238a4a1432990c513128931f67588c7ca63f06046328c6d878e31b298ec3c7168d14262938508a1b700d486d4e518c06394298dc043008e1112405c80d1016009292ec421181943f619a8cd09edb032c7b64e37808e43f266dc1451c6d334e0e3925c9763334c5d8840f19b54c661578e2906660bca93fc60124fd4c5e2499156a62b05fc5b8515b87fe49fc7a782f90eda456a97ad2f50ee1389612b85eb1c4937463028dd0a3d317dc3158563076a47a26f5c5f70c56100424b8deb246536361fc86010b9d13de20384090ab613da1e2c3fb1b190ef61e2854307794c4e045821a9c933c147248fc2a62315ac319530f97da06045b74dd18b1637428d8c62b236149de0d68fc2a2733fb493b91390c654c362fb803500660a8227bc3b509ed2fae5b68beb03023142891c1ad22454c2e01e90aca5d704e4975530983263bbe2b783d31ddd448e11f9122a60f04cc6d046e18ae21b846c3513b8af244ea982d1fb13254c0e2b792cca5f34be46c353018b6216cc05f83eca5fb4bf425752ff891236aa97ec75d04e14bee1869070a5f3392478252f783aa4a0297ac7271b0d4bce0998f00a5e31d6c94dcd671a823f7a370c6e125354bbe24284b9090534f669e92ed8e1e3ec27efc64d0c96152c7ef52eb88ca173435f52e993ea39ba932c60924c94b9e1fd835d08313f3e06281091f9d1bee07781c70df610a26f0c56906ba378478252e58b0a4af2971cf831f571d747d552e18a261d52513c3d91f061d7451346fd8c4a096407b86090df91cc63028730a5bf04cc23452dd817e0fba6f0cde123694b6e2cf85510775493e9278f82a5af)))) (q (q (q (ReplayFast.packedGroup 6 0x1f3a006c00b001237c40a380570e8e03fc3148033001e00dc8b0840b001a1ed43e9881d106604e493280f7178e10445c6439b9be21d1c314800b001e0e6c41287a30f8a45842058813001a0fe441987c18bd235ba1cdcdf10f820e6c2bf88448737002c0048df1028e015c3a380ff0c52003c8b0840b001a1ed43e9904f10390036005800d0be60e6c2fd8e568f8317a42b59271259a1d6c7028f7d02721f02334c6691cdd21962f4856b259921662b58a268ff7109438547d998c231cc5cd47938afe1e4a3ddc48b1e151e4e42c879310f2015c02a8035006e016402d87bb1c9617d47a147bb9d7e1f6443287ba8fb30c4475f887320061d6c6b387630dbe15ac018803505a22a0411f821b06361f643fd8dcd25f20d7496d486590ca4be43fd48658a224004432485990b235a443c485995ae216473487d9061a00dc18f8cd506ba1fea57cc11717552bb60c9830695d330642078b9495c70dbc6e44ad78bea2b5a432c8730a262192570c2570be215cc7924ad98bee096c8d84ad78afa45da569c56b1bf115fe192857f1cd50f9602280410ac208f2042c085078e0f92344d0270d1242f2568c1931e692b362b890789597180c12c915a95070e945414ac9870619c2561c3870ce129f655b885b14f929860218a60957f3c041974ab7807e00f455b4abd80e601e40bc4ab5840236a2558cae91e8a2ba484e8ea0954719ec0424a978242066a541c4d909b62a0a548c38522512a0e2d78ea290b70afc42d4a7b8ade179c6fb46c3960e1b0c5794a79936a04e44a44a778746117a530c0cb1bc9297e06590b88f2f01043cb4a598cee2a92394c5710e5129360518aa4949301b40414005a03e13fc0028370942312ec22f49f3812e02523e5c0a50cd5000e0018082853f177c2e98207053e29c236ac6d51be91dae2e9933f0c290dde3e5817d02fe297a150c041008a08f207ec0fd06ee174c26c892f0542185c7a28ae906ba23f21bbc37704960a8443a4517825e38ca1bbc0fd0a2e1dac1bb832e8a2f144428b47cb94ee060c53045178542145a3cbc03309be137403c80cd00491dae2ae82370ed62b821bbc31b06ed1dae26d84df03ea075a1bbc76b15a60a8456483770f2e27cc73687ca93e703f415089f315920ddc3c987ca93e7177c56484db0ba627ca3cbc0fd065d0dde021804506ed1dae15084d914221dac009804f18361e5c0768a6c8ed72844858876b10f2237c18587cb13251dae188876a942303f426d85d30542177c14e8d7f0aba13645088053008208e41258ea30a2d284650882a10bbe4c342e9903f1bca03f426d829d1afe0a7c2ab80891d4e08841158f6d15962ad41548a7a94230a842ef930d0ba60a7c0668de501fa136c14e8d7f00f203f42ae9115065e08f24f9c29d053e35fc7b6837794f20aa455842a1854229641bb486780ca019c174485b89b6137c83f47af884243e21bbc2a10ba60ddc309476b8f260c3456b437782621dac1bb82a101fa15742ab84db09be13742d885b31e2a07f405f81d721ae434c72a80251c6e219c55d84ff15d91dae1508b0686ef0a8458383772162422c147803509b61dac3d78add061a27cc28988670f9625123d7c4d909b61eba3b5c4d915d229341ae89ce8e3f2c1c57484e515590dde1bb871f054213645838ae9155a13947508a3902622a4238fc37709b603f426f81fd03ae0a842ef85d909b2174c750845b08aa3abc5838ae9155a2aec57684ff09ca29221bbc2a101fa157426c855709b613745838ae9155a2b142728859149a29242cf8ea115e604c478a876b1b3a2aec27f837715d90a8607e84d909b60804308871f0542420c54183a505d2216c50882931526177c2e9816b1b0a134a549c5570445284610082a121062b345438e15157d216e10080fd0542420c1748acd150e385430882911529215e2f68aa28f97177c50842a18c220a842ee84db0086011c43384411022387c41142a185421f2c42b85390402157484f8da88f971c7c2ae82010aae16dc55e87cb10973afc56847cb8ba6015c1738e85214a157455e855715251c7e26d80fd09be08040eb85570ba61f2c425884f0e3e216c68982e71d0a42941258a93952e087242dc55d0aae093411c80b30b6d1c7e10080fd21060ba413787cb09b628fc521858309b22a0c1d2837f150e28e442688490c22137c0eb85112162291457c8abb15e6216c0558d81153a046419a90ad15ba1c7c556485b8bce377a42bc4d909b6215a3e5c61109b603f426f820103ae157426c87cb046e08f40588d81212e215e1d290a88f97157426d80fd09be08040eb87cb10ae16bc11c80b30a72184442d90a709422c0a42dc12321ae43fa42bc7cb0c22425c7f38ae28f97184426d80fd09b22a0c5438f151b02425a150c61109ba13648778a9481fb42c43e5887d10ae0a8407e855d0aae216c54980b72131216e3e5885a95530c2c4c947cb90ae1f2c5618aa915b12b9e188830d11412b660b58afc95530a8407e8857158614e416f82e1025203b40b490d7016e2aa2561cac310ae0a8407e84d909ba0b84171912115c608348778ad895c715742ab85b69587215c07e855d0aae2b0c56c820d0b652b6642b803105421f2c56c8311061a0b7c56bc55d0ac6177c2ab88a10f2e445a561c2a1157f184454a4aa9a68e0a82551c56f25ad2a568518a7290af) (ReplayFast.packedGroup 6 0x2f1e300915a975700b49854ba98ae2477a5cfc5ed26051cee300873a973712549464b958bd24b32583c5e7160d1f4e1ea87d284fb17ac13e4b8d8bda4b9a398c58b0e6113ae2b884ea970b17dc6c44ad782122b5a5bfc0c715550b762fb82dc96eb17dc7a54b5f8bee3cda5adc5f7207d0a762fb829c968f125c98d45d18ba2174c2ea8286964b164c8f94b098bee4602399c1e30e652c1e30f8f5e95fb095c9454af58ab648e2576c31f23111676311859c95d315b48da47cd80120e9c0ff87cc95af03140724ac9a16a3fca540c2bf1e1d213e0548ac8907f198c6ab8257206e15141784827865a166411d48218c0244e22a7c5510a9e188c1fd83c524bd201e6058183170d17e60bf8b46895305f460543d787ae1ffc4088807109d0f5e25485f907ae011c0208043263a2fea1ebc3d70952013c0268041104e066c0c98b5e8bf317e4254480787a617e60208043107d12a6254801700a61f741b1804f009a201c0cd85f8900f0d7440345f98082010c6308b7503022fda254c4a9104217e43bf85eb15021db43318edd0fb92a060238739144f37d44048d330f4120fe6018b7f104f013c026804703364c7a410c017232517e61eb804f009a066c0238041032631946368b5e89530f5c41f8827150217e4513886f07b2208456b8dd70ee619942544ad7808e01142ff932310c520860238043088e27d42508821180a108468649f5808e010c4fa4a27809e01340238045008639dc431819b1bea064c3b98a270cca12842008441155f111c2564a8187ae20fc027804d0082010c7898a8110de0f646038b81033606046384a818a5e1ed410385b893eb1004220483f9e26203a1ebc83f1009023e1d683d7011e0f2a41fc01700a61f9c1b089f506ba20fc290884107aa347a4fac047008233fc5ba83c719ed209e0208043093e27d45408827100a2a145138e010eda37b45578b4902fa461a557c047008606045fe83c718092a16027804d03352a06027804d0336064c63b4a27808e01046378b61078e319a4fac49f1022011c0208b84911b01040218879971235dc60648739a9e41646c3486b9afe1a2629387ea833f067c344486188623d5242fc0af1b01215609190b51fea36f23a2ce2f0e89214e00490e8908b15a42b5892c906707e41499077203520b61c4802f0152045c335461d805202643304347873e0d841a382868a03140430e83c8904b064c7e292ba903b0e241c88cfa8fe7161c38986e907aa22323f7c32d25ed1f4e1d6858707911f3e62f8337197d1f1e0918f091b790a9615e82a50bee36f2151c02d1f8d09862fb82610545106e1ef83d512a1105620d85bf08291f1600480691c8607fc30a47bd801202fc5608e430c291ed62ba852f1fed119e2f489f508cd14a629485b08f5b155411147a982b632d23cfd2ab1b8e39ba3cdc2b50bc60a0c74147998aee1a4a3c2c40d24e115fe3b685678cc63c12284cf05081b1d6c1cdcd4125750cfe2f4891a80b3163c28440378bd24ba201ac2550f2500ce2f4857313ea353a018cdd71b8649c2013c7710e264a22004c0090066009c01a8037006209bc57a8ebf0ab239a42bf80590f6a21ac42a87d30c0644f42c2856904b21dc43b787750e4e1c4c35b8667063e464414d87f3047e0b3c7c38d870b4a0cfc15682af0a3a0f8c085930a80b300c47348ebf15ea17dc00485e9073601643e791490f590166018800915ea39a401b855900b21d6c6a0913d0f321ea4186831f006600d48c8829b047e0b3c54040598bd24c44782830d0f79015e301830d244900c63cd85671d7e00c43e2857f00124aec40e87710eda1c9c3318569104a4cd2018c79b0ace015c02c82e90f8e1fbc3b8876f0eda1c9c38986b30d6e1e7c3c280090c0615a42c285ed09aa18840188035006e09541688e51257e20b420680e3190a139c59281b304f6028c722482d8ad200cc01a8037173e2ea413f84e506121e3411f91908fdf002489e879f8afe1ed23cdc5670bda00242b782710eb6350475f87ef105a44f43cd8de10f3d20b600487ad0c063dea3f7c75b1a8200246fa882d10be400428892f90fdd20b695d80088f1b16142d147858afe1e32320c5770c81159e2b38ad70f09159e56b8567105a15fc42a482d801216143829002904b1444289900110c1207657a878d061245d418587d2902f149c309427384e61062409c03b1c791f1e75f87c58afe21aa3d2c3df20d11e8e2c690708f27135455745679d7e214a1cdc5670ade15ac8bb885280b715ac31c405583062f5a006cc1516b62f4a004c0090f25002e9758dc5265d00262cc805700aa00cc01b805b0012415c0cd800b1be2481c3e3845f15d9002e175805700aa166400490570336016c3a38ee9240e397422f800b001a21143d28817001f17a4902400d806600dc576400b80ae01642f9832305d2185a004cdf100ae015400684a503363ba472e8309006600dc00485e90c6a1d9433281931d8e111c18340099be23ba402b8055001a12940cd8e5d0612002c00481470e8e0e6c007857f1065003e314800e873715fc3e9400f87f6129402b8033006e016c0c98139182e2a142088ae904a6096422f842b1b5a1ed48148ec4801b3ba46f8874700ae01541cd800f001a066c41287a50f8e39741fd813904b20c24208cf6908c9003e0078ebf1059003e6f891d71d7e)) (q (ReplayFast.packedGroup 6 0x27e5868b5d014a027c5854b5d963a02645ae4b0d814202a404d8b0c800b0e1c0024bd9983e2d8c0c18bd89f3b2e040c08c069727045c0858b929f0f065c0cc80689eef39e42f38fe09ed308fc7b44f6f986a31c40be8c069ed334dc6f5c335066231420e4ccc7066e31c20cec19d0391324e0228c928a3b14740004d8f8e8e3d525a2c0391689328e06280f8992b303c0c08b8a9927330401281a51b152b0e01f8ac298ab0cc462a482d8d0620b25e5cb17149a2f2a647c57d11af17d446b4c8d825e43aa60ec38921912d265a480fe982b363c1524bc5978a30540f581dd192530565e28c8d03c2328a5e2c1df03da07a46474b61992a07746524b518c0237aa211c3fb08452d0e5e28c1503022d42006c00d02fe05f45a14b49885a438202acb6100aa05f45a44b61983a01545b04a6f9b0229bc0cd4bdf83ba07a45ef4b379a3e2cdc1dc8d069ebf2dac612818317c93d2e1a78cc09e1717cc7a58f0a9e9b07940f48c829e9717cc0b38efc9df317b48b44dc787fe3be49584d898bea3622565c1391595214e09680bd10a50a262fb8288845f0c447cd41b58082371a024c4a1045e08ac32a400395ae1a1c33d86a5036e06d402480028237045408c811b172d0006015800089e302bc8b68374874b011479f82490a5601a2002c6a90db2001205cc0b9073a0fb214bc0bf0b5e0e941f7422984520e84278829724f53d16097845e9c43388409c86c89043095c18585eb104130462cb917880ab05fc02a4b4d969a30440c08bc09e870fe43048f6e9b93135c302844907f20dbc3a486f71b913cae00d8f2a9e7f06a40eb4b5381de2f540be818116a518ee2ab863a9107220c443488b894e30d2441c881111634744414f2584ae3c9279bc0b100d13cae00c826c9e4b09544734f0d86d21b72784c04503ea01a2783ccd52406336269fc5ed1a7e460a34fc69f1a413b862f684e89d8b106c7d6897a8837106c4a083d9127530f66128c350b3e30f275fd2130c250a862aa82a09d5f180c1564ead8042008c1364eab912e09544724ea79d4a15926f3c1391bcd3a861e2870a9d0f301c7e88c709d0717dc16f86149cfb095c18582f09b530ecc6d4475d895e1d7431c4e71829e3122736d10b227939ae02e82e89cd3095431183ff1cbb03dc3a486b51f6d3966301830d04b245747f6875b265d36362f882571b1908f62cb832703aa3e348b780790479395e0328f4c8f27095c3c94d598c8e35647d34e55890603440764aab818a2aaa729c0991549392e01480a30ce1369601d9133070a36926a1cd430e7120fe187883e9c8701140d284809c7b13642fa85e28847108c18e4cefa4560c724c6c31d0c9619343878fb891f321cc47c88ea920f15f47fb475184b60a72369c02b0222029c330454d83ee0a722a4c603063a1c3c31083fb08c615242a68647257e1db218ec7730c961dcc18e864c8b8f14942fa8614863b16342a586030b8e1dcc95d8fb10da61294322831d0d8e1184483849f0ea233bc19389568da71b4c71e87731c951b4e7218e3d0ee637d436989450c96193439c85c50a9224cc8ba8f8d064e098c1848133032611a419d8711059e1a744c64e4b9c021ce47234e45859e179430a4e438ee61b1c7d24e3d863a190229fc5f30a4e399483a91cb1d8a184c1d181310f790c763b98df50eca38f429f8e451c021ce418e8e471c8604e472a4e478e5a242218ece45063a1e62722c773063a38f43b2853f1c8a4aec70087391c8e04e47254e45a57638044fc453fa57a14fc7c1431d8eca0c247cd877325761b1c722831d1fbe3e72722c76506123e6c3b98df50d8e3f7c7008739063a395c4a24e3d9c7a394c18d8e58863b380439c831d1c8939663b98df5128a4aec700873912ae395e39688e29cab37d44a292bb0e723952729ce3d0ee6394a72ac98f0e5a23b2729d2bb1c02193439c853f249e391c4ac8e4b8f32255a723ce4522ea1e640d14e459a8a2422721cd45126538f63b986c71f423c1a17bc3b108ce461c2a282f6862b0c54780825d1ec615f40e1918a9c6f188c95743bd805200bc1de4b3588aa3a6a598cb19166a10845984e2f873a0fba265d297099538b60fc82e89c570fa47704e25891a190270ac3e904a216e26fdc5f50c250efe1d6856d07aa0efa6f5c0f71bf635ca6f4cdb719913796167861a877b0f7c1de4aefa11a07fc5774ddf86220c344484dd383f20a9609182a494c342bc13d86a50d0e2b5a004c00914c1371e0048e46882f002420b4d138012344a6e2c0091bd536b600493169b5300248f44d9d801238da6ccc0092659364e0048f3e92df00244b74d89801238b26c2c009238535de004918484cf00241334d5d8012454a69cc00924b1343600491c699ff00248ab4cfb801246ca240c009090133de004913e9983002488e4c858012390a63bc0091b312b060048ac098e700246f4430580120c12636c0091d55319e0048eac98cb00247434c61801239f256dc00915b52bbe0048aee8e8300243a04c198012379260bc0091b250096004802480d300240344c05829a052c89d473387061cca03ec07d076d300e6e88dd31d81176e2ee85db0baa459a5fec5450a963caa382c70526212fee2c686010c8e35749614bf780120e8c7154b258af22c925ebc61f1eed213e01f884e878b188c1e24a91807e2a425e9c30f1c49) (ReplayFast.packedGroup 6 0x30725e2c5d30bbe17746334b219a6e3da45904b4d981e2f942cf8c069677167c67a446d9ebe167c607818317150376314861103fe21d42cc8b3a8093037425e8049096a05d486e846d02ed2cee05b845d08b62b6c86980170422399a06ec0491dfe35ac5a687471eaa16648089327009218a406e812b08be0e9c0248d6b20222d342cd85990e8e3d5432a8225045637c41f98a752346323c59d4b918c2a36dc1434b3b9532266c20d8bd918fa2cec0c9830d17d103760ba8171091e0224108846f01b92d360248eff0b3635ac1f99011169a04ac86e845f074e299a5a6c049169a166c6b583f32022404c81280ad1722182c5ed807e972335ac8088049169a4094056859b07e62f1430790371ed22e425e2cd6b2022166c1f9901317b6299a53ac39f06ce117c2fa8a74969b166c6b583f32022123c5a64ba1891e13b25cec615056a3a025aec33319952d36276861119be37ac65a4b3b96de2fb40c18c28962b06a411c4a99970230d40c18c06900f201c61c4a899ed22d723e2c0b70f89299e81b8c3d02fa3dbc5e4859f181d24c60688c5e8dd72c8c59d859f166503464988c2c80930c7c02440cf935a252447d9265136901260248629025605b406780d121ba12f424980ed00321bac70d8a670ca2083c1bb856494cf04ac07680191c360032068c04902da033c095845f074e299c0af8dbf0b32195411585f8819f012409580cf07462842067c04921ba2a2425e8f6f08b618a40b48a99166e0c7c58590dd025618a407680210032034406790df00fe025402f87470b32310c1748655205208c461e881d206e2e4c5e2817d17c22bac58a8bc8953304ac8cd83671e5e008471e828b01d92a26024812b08be0e9c2764a678bee0a4430a44ed89da347a399c5f3064637a2276ccb50b3e34b2024c049096a12f41068049096a12ec25e862902e602b439990b9169a13b48158a67153205fc5444b4d88b612ec25e86290b362d345d0859f173a3ac25d0cb4d0b362e445ced09b20552e467598c3c969b40dc54e902a8e6705cc236c0ad00ff2f645a68b5503022f32024d32709362f3c237846d009205bc314820f0e8e166403f8f5501bb03742b2446d979e059c2cd83eb08da1d1c7aa8f6e89db40dc61f8c3c88db2f3c0b3859b07d605bc585849b2026310c237846d1ad618a46c78c51012a37c43a38599003a006c32a90df233615941188b9317220e9c308902920422c5c79584ed04de2e745e48ba1185e308c3998c2097432c4c0be8bdf163230745fc4b9196262c2c6219037187a20740be8fc70bee17d430781c51742406c5c886790b3e2f2a7e3c5e30c2a0a0c7404c51967e167c5ec8c95169a184419b8c269887166c26d84d9267a1b0a5edd0b9024a2f6c86b83a70d852f3e68c820d0936346470c8bcf0c22182c5ed8173015a2fae59f8bd9066e2faa5e7cd190b360fac81b8c3d179e05ca61fc17f17012f3e0568d8f16992d5e01e8b13164632b46528c2503be30725a6c17f02fa2d2a59fcb4d16ae05fc0be8b3e96af2d5c0c18bce97ab02c43e244a9895231e25cecc51183e310c61f819f173907260e48cb097933f1c6124b5398c2099c30a8f09059912a62548c388bf32f245a985f917a90dde1bb8a8ca07f14b403450379b2231227a5c41708f63d2a816c471091d409e0a2849a98ff3c2411880c081bb177c2ee80dc8207032c0814c57a03e3b8a5d1cba304f609dc63f4c4f9b4e0a6c2ef8216988f311c62b8331189d3d2e0a184791e96178a812d02508e240440b85025a02205ea5a2c03b1689407e1cf9172a0372f145c9866e97932d4c5e45007873e3cba802d151058134666b59010994f083c2b24bdb824a329a144c5550aba0a2410f4ba79a320cdc19a8ba697832f6c5e04fef84923fba7d0c2110ac926e66bf8ffe9337266c4f3899b07aa26e265dc5570441329e31490e2993f156c1104b8f8aaa088258bcb17171d32761cc837a9903435c869814698ab166411c4ba39902327413c8ba2989722bc1ef88ce988b24941ec8908842f085c2b24c418ab6087a5d0c111174130668fb85a497d3144c51e4ba1822e2e82106c173041a05d25d7c56b20d217ac9884b67807e00f401c8b66803f006c00f4b13805600bc0148b12972f43b47fd8bae963b07cc15b8f3e96172c2c58e4b45807e2d125c7cfa1171e04345cb4be78b3622d41ec928497c7125c0a34be197c2042c08b8be30b3e2fa2585c0a716152c7658580ab01462c72588c02b005a00a458842c1803a4632136c2ff0bc506a60d482c104d920761c1881c803f007c0a34be18216045c5f34bdd83d2077462040dd81ba30625edcca719760cd464f4bc1988a31546254b9380762f825c8cbc117c62e445ed819f17b92c5e0888b92962b2c542cf8b16975f137c2f14ba19742167c5d74ca786660cdc653461d8c3a19f47ed4ff78c5215925f0c03f007a2f827f7c04503e201a27f3c0af152d3f866248b6b03022f927e3cc4902fa2f927e2c3df07b21f727dccb7318be06045fa4fad87420e548104fa5814a02645c04af982362be27d0c113022204245e84f37966629245c04d239572020c0368b769a332e841998ba29687010479b400d801a2d0a5aecc4919522c861998ca496370aa416c4b0d961a348c1c38d0e961b0e441c18d1896172c2c05080a916412c2e58d80a51889))) (q (q (ReplayFast.packedGroup 6 0x145c3af84310f2e398423d8fb9045a329a3cbc07f045624c23afc6270802021492a8e1b010a145c43c812500860214361c457048d189e04286270862127c24785170b321954115932a8c4f123c69545198b062412107c519041e0f644d04537880248d20cfc56b1c0d03062cd808507464052042c085018243d436140c18182056c2cd80c1010a420c1d38a871e1213642ae875f0c2205b45678abb155a2a340cf8a72810b03040b380848a330f7c10741f596e62fd40c18c2c810b03040ad879b0c1602140608431085a184422c81f5091e189c3cb87bc83eb010c31591b1103a36f2042c0850b360fcc059879b0c222faa042c3250f3618440608433085e2f243e7807f010a05bc22c83a70b36123c315846f18fe08cc7718518810b1e6c060816d02de07ec588853720aa07d43088b17039210cc217808483b304e40ec479b8182059c2cd83eb0182056c3cd481da4aa34e23dec7cf196d1e6e533843105fd1e5e8118b488e0b1614382476b80362c9239bc11115f11cce2b78f768c770af460a453f8aee14fa2aac1091945140622a906689db04847194481968e371223ec3a30f7911b62c5850085f717ac99842898bee33ea107c9ef07aa26fa0d3cb8718f205fc61c4143928a144c4c240c18182184487a86c30c1e1164144862b080248fc8d881a707ae0bec0a180ad041d0bee200862b0336053402f84831f8e0ed41d98d988287184430786c30c562e440b98143041e0254868828b99562cec6754289a1ea030430892611741069e3078459256a0ae46de40c18b3603040a9815f034e18ac2008db91c3210c414583eb14cd069e060815f210e030487a815f02a60a2421981a708561dac5d042898e6e03020d3c6270c761cca060c0c102c64842060d0f50f2e1004060931b08fa158c31584811882069c81484ec81831e5c200862b21ea116422b8497085e10c41eb80c121ce053420b84830ac20ed41d982890c1640a46cc82fb04750a2661e846d1a3d03060b981450b3607242768173026618ac18480c1011a1d4c543902904a6106c17986c70d36483c0c340c189da182c0b9847b07ae18ac060813f0286105c0348f09205215546a6834f16a60a2411c4797a1ea49843cd8b011742182c22c859b0f2e05cc216819b21ce2a1c811902f1fe608d23cdc14d24211e5e0b990e7100d1dae580828a8c77174c31d428b8c160a2a39bc31f1b7d0a2e814828b1bd11bae31c85e924ad15562fa85370c29111679783430889143e6068c3b03062e2227dcdd71bb61e3211bc555046d091e124824700d110ce7658c7a88230e9c22f434792b20c2c45c42ff9a4234bc65b42fd837613ea146cc57086507ce0ad8a8883b30fec20841a98ad64444988409f875e119a024c0491dd102165c98b2680ab015461d40758c5219440f94049809201d40a8804900ea02143cb80cd0c520a346f88493258d021603a804902a6166c0428a93197642ac43a40858092076403a80cd025603b40a4862902aa43342cd828d094a12ec0d48611050e0d1c5768737044a2f3c40e8b45013e2cdc17e818f010a2c3c5b48aeb03c23252042c181163202145ff42fd813e2c7c5b1808518d106a6314828d08b6124c32880cd025603b42fb81530c2a37c488f8b9d058215f42f190df0352086c7f7850f1d450a360668bcb204e2e7414341d980ea01240a481d884234c3c62c41f38bc60bfc88f41a9851a07ec7fd40dd9982362a03ac0490422124c25e84bb035237c4314845b08ba01d40a380dd00261844307879a81bb18a403a814701b2036c056845d08b6166c0f9902901ba15743b5823883e7055c0f980b7048e3202107d037192a3f842cf8bce83e72c8481b41a9842201242498df10352183c30884bb0c5207cc7308bd683e7084422e84bd096a06a4308860f02f63d443288747063e3a043d581f3047107668668fb88353166410884bd096a05ec02482110926195417e82c1096a12ec0d485f522f601f458990df0c16174c25e90cd162e18a46538b3716161bac0438679161a406c0228231168a030457581d915b506a610884b5097a05ec10884bd0b3606a443a9086835318a430a80490422195417e8ffd173a40a424992c7223e0c7c10781a918a929d6098845e842f026c0508b0e8423166c1088d6b07e5084653a8049042e18a42cd83a708be420c7a286111ea219440ab849b08f605146278ba304223fda5d1cbc108362f9c1858d36973b11e48b54a758092126c2388217074e3d140bd8049042e18a42cd83a708be420c24d8479205243343058d6b1e8a29d45ce907d0ca218a47fe831f05fe06a428783750e8e3ab25cec049042e0e9c24d90cd1ad63d1453a865108f618a47714a758ea63ee2144c555043e0a2486a479b9ffa1f14361421780921e6c03a8d190c52055c99390131ad629d40ac8f510ca2126c23d8417027e085c5ce85f70c1e2e8c1088da2974740dc69b8ba7178237ac5d18be6973b105c23c8615173a04c46ce8f4a8f3735ac3cd902509351e6e7a88651009218a424d847908e211ec3cd85d3194e012424d847109d91e6e80993270c52105c3cd861497af4b1c3618ffc979f3e746384bcd80be0ba2006d0dd00192f2e0958cc908be17dc1d3861496af17a45eb4b2797962d5c1208337164e330c60e8c2696af2d5c6484bcb98c62c7c6248c1f17ba) (ReplayFast.packedGroup 6 0x36ca253cceb094e33b2585cb0b16c10f5e1eb8b4116b2060c5e84b4182fe05f45a0469f8d3e30da5fcc1e115852fce22a8f968d2717cc34980750c2d2fae745844087170e141c58cfc97d310fc2f08d5a843308642b24b998baa10fa39bc0c51025046e39b811b189a044c08b8b9897c32f642854bdf83d647ba5eec45908ae01a25edc52511ad2a3e3018a8f1ae52f66295903e979b181c5e648b7871e114a45ac8b5094a2f9c45b405f80be39aa5ebc4a507d6275c6384ae38c0a2b8a5eacc19095d275e5ea899507be275a5eac3d91bf914fe2c7853e979b3a847374bcb8a2628925e3c3d3250d2f0e2888614978315d496843f187fe0fc25dfc6f1171900d630480348b17162c1b786e90e5e0f3c6698dd0974f165c11d4ba387723422243c4870c812e862fb889e8a5b17dc5d041cf839e14b42854ba18f36185a5cecadb0c2517f61e885fc8e530d742c9857904961fac2db851107a21ca2592c525164a1b725c9c3510a22323a164c1d505911e4e1fc87928df7181416486fb20712dc61b787d296a7219c30d4b4f8ede1db491383c4959b17b456647f38ada1fca5a4c3f90b9511b61b7846c968f095c5e34b4581de10a259dc1c7011a08d2339c3f90ce52c9e11f823a964b35c464745cb8be2172a3a5c60904b21d2a590c5930496459258cd0930c992c5e8ae82d12011187601c861c9623156c2b085b0961b175430a4b0b83be07a46484b01842e02645b14a598052222e52c866a81b7036c5ce43f590ce395c5e683f48d3f222c60f46959dc64242299c69f18f504ee34a813a8a6314cc298806895f32be461d45ad9d4a16b485f4af9996e2ce45df8ce1199a2dfc7dd8a4c95db02f46c04aeb8c1a178a557c44911810b0e06a82c3020d299e87e8caa93d32dc45f9818118b9279e76288b5061e491a40ec81d1d55276e30d86170bea415217ec57d05f9019e1b3836500ce42da4cdcd271816108468a498187fe0ec48394027804e4aea482c5f7209121064e48fc3148d0fc62c283f108d11e4e31287928f7b1284695479b85ce266a384c5d50c251b0e68986128c7f0ec438492528b6b1c3c234449d893a34aa2b1c95907a6252220bc59122c90f5e5e18b4f0302304a127c3a7074616d207ec83f0da2358203ac0fd216201d207ec0fd08ae01d42b18459049e030429b84310c7e105c02683ed07ad18fe2ae85570ba6059c0ad93010a760ddc192c627036a16da127c48f15fe01d207ec31b01f908b6238931a81fb01d455884d9010a03f451a835d137503f603a8563045a021422380fd092e14da07ec0fd09b618fc6fa8f1d0ee508b60428309045a29044bd91d51439030624b8e1280eb01d412580c1010a210403a84590d85030618d80c1064a297403a84591c2638cc21885910456481c22b824f04a2320403f4325864a03043de822c8183030412580748b67093c128806881830c94184808500ea08fc2d984470182021422389048b67295c4c7821583264a6c70440c19f364bc43cd4075863608540608e13086210ac52e8591240e11642bc85b30b6e182c29d904300ea06d403f40c181820854042897b130227ac4ed929d1439276e184813923761c443a38e291eae068a4c0c0c1010a25ec1848a4123aa260450e40c186360c940608981842a1ef624b923d0a6d030610a86290612111c11685911c2610ac2bc85b701820f443de40c1818243942d985112052094c0ec89e314461b844da40c1a1ca111c060422d810a0c2418f84471d1a263c51688db04ae076210fc57307a61d7210ac981045a3b7c18d8981042a18ac116830913b6087c2f489e71c021db43318f05128220fc18f88a893cf25444cc80570ae624046fb872d13d1087e22b89bd13ce28f46fa87710e4e15e48a3901f122214848478a3724ee087a4f3c9bd00b21cb42178343065e1484672835d146d276e4c082150c5608b41848a4513de26fc2f485730c661d8c36f9147137e407c488852107a22ea451c4215845a111c10a819313b62abc38a8d410e7238046fa8e4713ed276e0c98af8842b2604315822d0612111c0c98d63042924462ad85610b6d085622389d113fa0f4c255871b0dbe2ea452787b50a42164c80f82148eb31d6469e876d1221260618d8981045a0c9457589e713b625ac50f85e90b1a299a4f3c309088e279c1d88d3d12fa46f417a4aeb888e2bac576819313c62be625686651f612bb60c98f391c012bae223819323f6389c677894893030c94184844713022bac522897f23aa2882575c9e5088e3a34223930493030c244c08a4512fe288401b85451d7926064c091fb1d9228c255dc60324392a1e2978e9c93cf0c241fd89ed0bd23e6c3b086f108260d44290899906ba279a533c057122a3bec2ff872d1435266e1728068930325d44c993391cdd255e1688d42845b0c6c11646499b863802116c085088e0c944828309045a25ec52089bb13d649b42f48573075a2ff4324422d861208b40c9929b0e2a12b2482c90514ad08b6116898e920b17a45218f3313211e6e4bd81930f35207612c825711091f3e2b780368f7b3b447cd479b9ac625ea116c3091f361d9433289471aa2255a060c98112e50216042822d040e03045798ab106a2136426d859b08ae3a8c38f899a845b0c9411640b1816201ec85f475fa62a30aa313c04117a908b6313862b010a)) (q (ReplayFast.packedGroup 6 0x23fa068c489023a119c517848912ea26dc782875b1ace1d8c38986e90dbe15cc0688f95119239f4570854b0aa21c7c51585d909a20f442d083bb0a22144c1a88c8f1449176625b85d90c7a279238fd10d2002137e51284d98a224be2068c48912ea0c341978c5f19a2056c0b680d109be0c7c67989db096e048c84287ab0515119e6a28489023a26dc78287610d6e28bc23384d109b24a5c5588aea89b3122448f8a051efe23247808dff1589119e24489b71e0a1d8c38986e90dbe20ec41c84a5096e128c20e85d913ca31c468d858715d2382c047818f159d0dc642b8a24823b123408e837109b2119c1fd81bd245a263a26ccdd907f648b4972894688cf48bc4a44371823a12341b8846713a2264c8dc8f9511bd119e7a089cf129615ac0054465827217a412b830f0c66119c3ad85511f1d0dc608e848d06e2274447e8f7912950dc608e848d1e82295c49c89932372237c2fb813923ea1c4471484d90a963d5c184870d0e2615b482288f9149d04766a2811c837b16144b1411d823a12340de837111f6273439c83fb0e3e1db47808ded026611921b8c9370c064b940d141bd823a12341fd8d4f0e1e1dcc7a092bb06e2068a08ecd45037903ce07182d7031e03cc226811c837b12340de89d1139e17a4938875b1c0a39bc4d04aeb86362b763168be91ab6175c2eece8514e506f61fd8489091a3a646a7870d0e161b7c3748f4114ae24e40de88df0be23f2452a89fd07aa2ea43e98f0d149d06f62468f411a9e1c2c37c83171e0204cc0aa81411aa606b49698a4f037a24e456c8a190c1217741b486dd14aa3d0c4fe4ad998da22da38fc3fb0b0a4b9447d871f115d176e1858d8c89d706b427542c38bb641ac08282c30c3638f483e4acf8482476a564c60508d92b168978878846708cc5494ab790d608e2558d12f1c9a21e2556c1391af900260048b408b4f00242d3421980120862553c00915d516b600485ac954300247d049058012241254ec00921c52a6e0048ca6952b00245c8463b801218ea549c0091d4d08a60048228854b00241524a8d8012374a545c00915911f1e00487c690ab002442a4a8380123fd253fc00915b129f60048d9894eb00248d84a73801236f2538c009223d29b6004921694c700249064a5b8012451a45bc00916bd21d6004905290e30024867485b80123ff214ac00905290ad600482b4850f0024143482d8012408a3e2c009205d1e0e0048d968f0300246cf4565801215922f1c0090bc51dfe6fa89f68efb3d0c6e7875486e344f455d89f886830d041b8475f8b0a1624528471f8c0609545a78d728e03041c08280190d43017404a40238b26449a00dc02300360eda136c0090c5209b2349c25b059918f6638817f0795177e3a388fe8bbb286449c83ff1c6242822ecd1dd136d137e67684df19cd02c600480b08ba737748d4455d935a0f544ec45578ebe317226fc40f176d13762eb8616856f0024306885483e30adc0f844db97e61a4a040c0811601136612c82f8868b0c34360429f821a0a7a14ec457053901de03b8344839f165c0e743a5844a31fa1bcc02b18390dde3048e6883e307c41d24325821e369214fc1df16350a765cc8ebe83ff048482041fb8196440201cc0bf07463212004caff007200240ff812f098638cc0fd428f915e08b61ae88d283ff2bfc0048161152907ee2ab800902ca088201ccaff02ce0022017c30b0f1d002657f802f045a177c0048da700720104021815506ed002601c8009002633241478a71045a00e40178a6d0efe07ec3c1877d051e174c116861515060f4c57941fb807200243bf84db0f12011c22a8e1f0f0100e614785d3045a185400483a710ea00bc0fd803915fd07ee2ef8da7053a04ac3504039851e29c414f85d3045a1854541802f0aae18f400484db09be13740fd84590256123c1bc8c77007107ee147829f0ba608b430a81ff00120e9c43a802f0aae18f42ae83250f8a07ec0aa8dbf06ed0a7e14785d3045a185400483a710ea11742d9422d95fe08b401785dc845b00bc14785df053e362c104817b0bb200bc2ab85d3001218f414785df053e362c10484d9045a29d226cc02f00a607ea14fc0090c220a3c538802f02621eac8ba85570ba618f4558835109b22b745398aad0e3e226c13d88d2845b123c01781fb045a05c2147c02f158a2a720fdc4df09ba123c63b8170805f2bfc0b6802e80eb115403a402f8ba600bc0fd828f150618520fdc1fb0ba600bc30a41fb805e00240fd815b0e0107ee2ae84d90aae136c14f81fb0b6e4cf2380c02f00120a3c26d84dd0bb201d41bc803980722ac454e8af3155a29cc5468acf03ca20b485e428fa10e00be0ad8009005e13041d1807514e900be0048611051e136c26e85d900ea0de453e816f154e216c5508ab1005e2a745798a73151a296c0888c1c8bb3002425a8b0285231c0445b4009801221c201cc039044e2ada004ca95215600240a98a928013298c0048177152a0a4453185d88013298c54a8a9b151602240048a7e94c72a540b685dd82d6298a2eccdbf16c10a3e55883510bba176426c85d303f20a3c5cb4ac5958a0cd456e4bc5841205c2549c1511525298e8558a92807300fc01c8a6290b71764022822710b62f1254acab106a22a525e8c1fb26792d8654d8a8b14ff05f453f4b598aee18f25a0c905086e) (ReplayFast.packedGroup 6 0x17a497d435b86b62292360c7e1127a0c343f0893d0f7603f42c9846b134618ac24486c1026626546d08e0113521db453d883f134e45fc45247e18fc2269c3f18e790eb6350470089948fc70c248ba87ba8fc31eec31682630fbf148471e90071d351eee47887bb1cb224f23ddc8f10e3a2294301835a8e3b17ac18891410c690d6e07e87e31b0a24dc4d14323820e03544ce4321861e4a6c41f875b0eda355207ec9a501fa0c844d7835b135a48dc4d183fb084648b4191435b935e0d6c4d186ed127a139e18683cda5361d6c7cd435b935e379c4c6871d06474bcc49e432181fa17dc19089ad06463bf2190c321127a03f42cc830d0c520c7c273917f065a269c478835b1cf10c868fe80fd934a1eec4d68321135e03f44528311065223c4192c2d11cbe1b443318f9a81fb22944d683110fbe24f40c980fd107e23c434c86d10dca1c5c196833b067a0b5411f8995104e297404689ab13ae061c0c48587048612c419283cc864322943dd89ad0bd60c444d287e1127a095c1909139107e17fc3b689a90e5a4aec4d547e1914a1eec4d68311134a0c6c0c9895722ea23c23ddc8a50fc217cc185825703b21eea273c4e7114a3344188830b135a1f867a9893c89cf33447c2893d061a35a44d6435b8eb6359c2cc8f5706b6269482b813913450d6e1ad91c913450d6e3ad8d671eae373410282030a8a04d43b386671cbe0b4445285f705a60b3c8ff81e90b321d8c39386290fc21f8c3ef85e9063e45fc5ad89a70512296c4d5804904861864288835b09cd0c864788e59135a17cc19088a50a921eea190ce59135a17cc19087bb8f76268a190ce59135a0c843cc89ab227a1db46f68e6f13292ac60dc8ad88ce7135c30286730ea9277e0998b1892170c3476d84628867095c2f5830f1f9a440a1d2c76f0e71067e25a80ce82d7067c6a2818b019e12d4260845508b611740cf8489160a05ac1d28c7b1a42183c54e8c0d02fa30ec0ad81590582338459c919b1746377a1d2c2471d2105ae741816b1f6a05bc582843282d70b7c12d816b21ba0e9481c443385be096c2fb89dd153a0e920cfc4890316033c22a89df009212d47aa819f067e384450289af207610ca0cfc19f11fa3d0448f419f8bd249c4219875b026635040cf890a93bf062c067848908aa12d47aa81a31dd238445008fc1142d242e960890a93bb17dc54e9038874b0e94166418b8316117422d85b3031613042dc8611096a3a424e3c36f1b8d26e62bc84671bbe226c69a887288cf00cc23385450ade3af44a1418b8562062c26883e907ce31840c584d10c3616bc74849b390aa3ee2233c5e90066119c319499d9eda41ac6d347818af21e024b1c3090af2092c52d8a93137208e2453c3111efe003c35a893f0cc637ca158c0cf056222760c58e128c7b09541888b568c3b13542f783768abb0c4445342c38aa62c82158c2c3019e0e3415884d1065e154e52d8ea51c810b0e06782b109a2164c1c685790636092c5498ab722990ac6067818b896e2c8208ec4d70aa503462fa85250afa49aa067c0d1019e062c3a3848d091224744da8a2d0c52047494189e30b323ba41d683d50caa12dc15882c30c36468c835822516990b0e2888525159a288a158ca2d07aa247494182c3180d062e0688747019e03440c581a309120474500800f1be225c20c5c0d1019e047431484891be216647748655096e062c158893f1346003c47942b187aa1574472830d05623364077815b1edd15761ea85e90aba257412c8f1918e205f4158455d81ee0ac61ea8f05180e1d8c3f982c2831723fc4e9800f129d033e068818b0e8e123406789cd03460ac408e8a14856303dc6a7870b0df227e47a18a511e5210941599265131d033e08e8489091a0ac447d89ad133e03dc737870b084a37c406742b18c52353c38686df1be2166415888ed121246e41ea888f175245fc49642b19a9e1c3436f82b112ce15744ec91b9175223048bf8a0e8563353c38586f90e1a1b7c1fd860901ee10a4212836924c625641ea8f431752251436e89848317034415884951e52134494b861d03150ac615887470c791c7e1868311113918f60d185e91e8226744d58e6f24ca1c2c4a386f905663d0c79489c68c3b12542688f2926762e6c15e86170c3639ec2fa853d1b61119e3ad8e051cde35e449d42b18ad637c42f48f41172a49c48e7893a8317385c1cb910f1c9e3a2208ec4951e5213445cd929701fe385c010910e81a31234244811d01a228c451689b50ada161423387710ede1db437487130d6e062c30e82b109a20f4494485110c6e17dc2fa8b99240636fc78d461d92e628c450186011692231c7ca831f123a0cbc12c928318be3dd4668418b891a122408e80d1145a28c423387710e261ba44da856d0b0a062c15884d107a24a24288831b0c3618dc5cc8d451e222b72158c41d0ada20d441884a5096e278c1ea8e0b2352023c6388d1b031e2f7a0c5ca2d1a8a28c4501860107f21dcc34d876f0df21adc3b887130ada161448e92831efe2d4421488c7089a112c1b483171e0204cc0ac8dff030a062c5988bed06660cd415884fb1c16078430e44679c02278a068c11d091203444d980d1023a12242f492710eb635042338e010c7a44348008511132e4be44ee463d8bd249c43ad8d411c022b4c4ef45d98cc644da233d13d1c02))))) (q (q (q (q (ReplayFast.packedGroup 6 0x76e0ed8b65081e3f945bb442d83be0aa440942a5881e06763088b82810f09ec56b4073854a01cc0018c49033a021c7af83a9815e049c0cd419d800631240ce8ba500e6000c6248087054a3d7c5f2885f194a32a455586810d1a0ea42aa841d000631240438be5054a30947af80af00e6439c0cd8cb300ca44cc2788cae875301cc0018c49010e0a947af8be51956217c65282a90ba10a9665a80031ce107ce05a901083c343747b68dbf033f10b448240d780ea117a06ac4f30751021e06a8087184903560398fe7152e2dac05a8b2301aa19e472940d581ae2e945638cab00e6018c1528ca502261a1406a8ca9033b059c65a411784362e3c64f869481af058465a40d5958e46fc5bf827b194a2a34641407380e632d425c8cb6810f053c65a40739892000e0c680731792000c0aa8cb4800707cc591818d00e62f247f0819d17ca32dc8978cb101aa01e44f980410076045c5d280030cde19c433c868715ae09bc04385b9196a11c40ad8ca904f6320c55c8cad00ce067c8604087974a01cc5f28117196e06347f08bc900f227cc0ce912f1962035401d80030ce21a1c56b80d70f52119a001c07317ca07cc06b818d1fc22f248978cb100f227cc6558117196a056c0f08cb9174a0314591868901ca1a1c04383b90d4232b464183a106ce138400140878cf6021a350c3b91fca32b2344c467197207860f085d184623242233cca9174a09ec64186111fca4aca0f9c073031a02b47f040d780e6063406b8bc8833b00ac0148ba502a22c8a06ac38f07060e246598caf195a10bc6b84073996e064c2338cb300e6107421b843b195e06745d2802b03e60e1401f811701aa43e20f9c0a101362c8c0568b6a81ab119c06a8ca5161607b47a68cb909de185a06ac073086e03545638f0f15020ae464881e1154e32e20cecac702473db4080c9051b7d01ce06a818d21ba040403280731962048c89780ad1cea446a091c0d50202048c0ce407381aa04040918073003a1a840ce40739956119c659838f01520354080812321ba2e940158107054e010c08b82c719222c2c01e804b0cde1aac33c8073033b2dac0bf8c25031a035e0f98cb480e7035c039807916462a9461240d7833a009206ac0d3184a05fc5b580cb01ae035400c802108ce2b1c04a8061256638f41b14467996e10c44308747094212d465a4117958e046408b810b022232cc6528be5174a3db406590dd0572174421685e284e7080460b40359f4a3cdc7d28d22806703ec01a82730d120bdc23388b1118623541d78ecf00661c342bc83091d85119e17b83fb0b221d342338ddf1d9a1c3436f89b907a244641ae889a8d1309cc01a88150e521a243e7482b87d2427a3e7c03311461f3c45546898b220e34590868912c520567a088b08fbf014c89242f78aea14bc29085f51d362a1c8cd8e1d002e385456d4273806a09cc7a082f68c7b353c38586f125a609ec5c642f78e5217a407d82f70622119c3a687df006e23bc304863c8fbf15042b7837711ed1ca670985911d3612ec5e04273806a09cc07d872912961f7c29787ea8fbf0c4417b83fb0bd2271426a8e7906ee1d6c47e8e0504c63ef2394c035062200ca139c2570d7d00d62f480fb006a09cc3ef80fd102a274c1d6896f0e5227fa3efc7df112e003c3a388848fbf0fe42f4861f06221d1c40e87df001e20ac6f988f290571d848d2868912311f7e45388e4872b182472e42738656297201ac5e90c3e03ec1c68a05253e26dc4648573062218cc3b187610e4e1bc44158975006a28ac8d282530fbe28941ae82731f8500d62f489b70ae618cc3b086f1107a232430f858f00b239dc6c483951b7628941ae80351e7a106448f844701be15e418d82631a622ec2415c257001e479448f872d145520a651888df2372264a3f6c3fb105503ee07d87ea831700dc4d040fb8a721fb429d8f870fda115407d818b09a503ee07d87ed0a72149c59a8455071a0fa425b882910a22fac1a485a690a30d9c55a922890531fb429d884b023e03ec25b8b350a720d9c22a922881f71fb429c853b08aa20a45cc8f8709a224f407d884a905314e43f6853b08aa0e3430b882908063e1c3f6853b0a4e1154268893d1096443c73f482988aa178c21f8123057229ca3f6cb350a2211544fa928f10ba010c023844107ee149c41487dd0fda1f94415c5ff243920a622a928f166a14444fa885d0086011c22083f70a4e20a4766870d0e1e1c9c3b98df51b0e2142414c82910564bd46fa485d8ffe20f4439885c9353010c03f49a79afe06946e049a580ea3bfa4d1cb6905522d2a4cec56108de194a416c82d1b95265622a8048927b0ac4266493789260b0424a83748037092c3148a5b0b2216dc5498c550036075a165c93714de02ec16549379b5e12fc57785b091e33a1454e48a580863a5a222cf951d062f447c844438686111422b8442904f20b408347e39d063ed47ca853920651b8e2fa86e28fc3179c988405b861a016a3ddd1cd147d1c162b691a880130b7c00446c184ae0c2c2c282d122ba39b454786cf235916f6099842281fb03f417b92d513590bde2de893d061a03f41ad89af132a16f449e85990e8e415c47889a304b204e417b45bd86b637c44d7435b8d8226ac3dd893d0fc61c142de85eb06b51eee36089ab061a1eec2de87048f771b044d585850ad6) (ReplayFast.packedGroup 6 0x22d402483eb155e346a0e0c1c1018206ea0e0c07b068e064c06a830b094a0c244608aaf0382128445783d309561c6437c8f5b2482223a0e0c07b01aa0c2c1a381c11c26237a127c30b1895076e18588da83830c2c27088ae837701ec0d283470b1a3f6406a830b08cd06962da88de81ab01ec44f895901aa48640c98563034a16d42c68fd4834b01ec06a92190ac6064c0d281bb01820faa0ddc497113e31bc031924311da0b4466281ab825a0ba20d2c1ab00f6259c4a4889f01aa48642b18959034a263c0248d1b0892259a0d5c07b12ce252444f80d5243225641f581a5a5861c6c38c86e90d6e1d3c7bf89450fde23b206ac07b01aa3c5c4ac8949075a263c1ea8493091248fc7b38f290092259c4a284cd099218140cc846d07de13d40a140d580f6227c06a80e680f70c34188889103822b9c186831100f648647d886651eca224a03dc1c115ce0c34188807b112a15fc706407b838201ec197830d06221224573877b061212446d5889319fe158470081a503561dc41a081ad03761c9c3f9889b264245620e0c30d0622224c6ef81c103b6441490c41db9eca159c38b41c186220c346ef8599112a224c0e08573061a0f4c0c984af25fa1c6c44d86df0dd215f494c874f06a22f6c4a241c1a0ae48620bbc587075a0f541e541178c923b7203dc0e715ce0c341888489061201ec4498e411c020d043b8871303b6045c11f8895046a10e410e84911c85045e18683111126377c0ed83d50b8608fc5d3894481cf039c18584f311721224184807b1c820d0495d87710e26045c46088af07aa382c2e1823f174e236208bd2ff115e15845938e0a81cf264c3ea889f022e33fc4ac876b087e263c0bb894881ab16d41858311068e0c244a4832f09121f543158177131e15e452d824b2276164c0d284f1043a0ed41d9847b08ee2bd404580ad047236bc2488dbb0382099c8a2837d02ea039c86b85e30a62212c12780d482ef4aec3b886e90fa60da4699894506de14044b3411786160c444ac84930b6a12444b38ec10ee21c4c21f85bf131e25642488967129216342b683d5075a388c992407b8c5602b408b82491c36398403d8abd02ee049c72a45bf8612092c89d80ad1c7d16d65738aa889e72b9c46f44f18faa33fc0d2d13b0b2602b40d2443f91da180c7b9876f0d6e3edc7bf80ef1fc6259a1ebc4f10116022421f8309012a0f5c0d28cfe87af1914278808b01120254315857914b6092c71f823908f636bc19782bb058e0f5c1988b3e801b00340ba41a58af2092c11c81a5043913c6184913a89c32fec46044679bbe22ba21fc78f061a1dea216cc5b02962caa1f8c2b50c2d0d8e7b6817886831c7c46d42b9993a403c30942a58aea2a1a14fc6c50ee23f7a142c3b1061a04e48d7875b0eae4c4436385bf0b6909d64a48f8d11f5085e6ad832e83b7224c7058890833b0f7c4124169816a066a086c2b9087d034e24b804881930cb416440a7875e0fc204fc573013d02060698f46806b020401a8b6f008601fc0ad8b86810300d45b78167170d00d60538b63006a05945c34035814e2d8c01a8161170d00d6184804716f601145b480431696005459e8a6116ca00d40408c1b225635d45c584ff0a1a1e2418888628103005c0298363167a010c5a5804516d229845b2808116da0a141848f62806b029c5b180c904de00d2064c043169601145b48a6116ca043460d403596ee010c5a58b0f15ae1a0434386d90cf600d4064840f17050326263804716f60e040408b6d008a2da415293271716107427f8340814f029c0648b65183649bc59e87df021b2ddc0408b6d054a323a064c0c9167a029c93740c9808a2da40218a611695029e0228b6900862d2c0648b3d021a085c0538073041229845b2410d84de010c5a580c9167a2b5c34386830056042c0238b7b008a2da41628bf9171604345b281690cd601145b4808116da076c0ce4169808e2dec00b838109c1043613780431696032459e8ad70d0e1a9402289fb16d1032613780431696042c0408b6d008e2dec0228b69002e014c1498b65019204345d540c9831a010c10b815100fd020602280431696268c14f82750102119c59e408182d22c3c014804716f6005c02984f116c60204064810d87020d845bb40c9853e01140218b691696043421680c906662d540a98b6e89e32c3c14f80450086268c5b481df1696043402782c502be05245b78b5501922e2407c868d066201cc71984bf097a2e045c1838f203905a60ae816909e22d8a13ac27516ca13cc109820916de1746198807289e709bc00a827516ca0a7c022804313462da40ef8b4b021a011c5bd82c5161e00a42798b3d0aaa09dc3488b6f040e01cc0518e4b15860e045c5912b16ed13ce137926e89e30ccc5b74275808609e413a8b3d16de057c0a9807e853f0a7c13780431696011c5bd8b8908422e0c20e82cf009e014c22f926f097a2cf45b1827904ee42045b2820716dd13863538b76853f13842788043169601145b484e109e61af414f44f3808e2dec5c08383008a010c4d1877916962e242108b8316d2077c08682c5109e19c45b184bd0f4e0f6c3d044f19702011c5bd8043008a0b3c5a58b8908422e0c5b481df021a0a7c16686bd04b61ddc4278b63097a2a12270c04716f6010c5a584211706014c027841d14222e22233cfcf0aa9)) (q (ReplayFast.packedGroup 6 0x239a2e1c41d09fa0ae4314882706de2ffc1b7860501ee239439885110c26111c6e343d391c6254482b894f07a6224c1bb85eb0bde2564950895287a717ec7a0895886f718143a3862906f6170c1e986570dad0f4e2fb84a5083a0f4c32486590c2a184c85d8f1508bd170e1bd84a50cde170c32487ea8b8710742cc8653094a170c24d437b894a19bc20e85990ca6126c3a386291d8a0fac32c85f706f6170e4ac85730b850dee20e84fd1a3a0dbc2888d0f06f632745a94659883a13f441382b90cb119be20e85990ca6126c27e87470c5217cc41382b91dbe3b141f58659980e343c1b786568b6f15dc1158a930b6d195e07b88e28c9314442938d1d1289170e0c984a50c5e224c03d86390eba1d8476286b714ba3dfc19688e28b833eac89b45838aa239f22a7c14109fd047612a85f107f60ebc2b686230b06181c2a7811c8b7f0f7c701870723e916ce85d90408b4b17dc54e42db85b606fc3a8457fa52e134a2b3c16b09a5158e7858c708a53163c1f385288a63016429385f7102e185421790131ad60b9c6ce41479c2a051c939452d863a2634387876d1aae48b42e68f6081cf064c19d883f0da1006e2bc87eb0a76149c00d40118022039a165c01105951426008893c8a03004456c40cf8022033a158c011056113fe0088ab082d700440b54039802200e227bc0110a5913c6008885289c300445f044c980222f62263c01117b912de0088b9c89570044361447d80221e6a21fc0110b65091e008824681bb004406e442180223e1a1f2c0111b110f5e0088bf6879700443e643c7802211f21b5c0111a250d6e0088da8868b004427b4341802229f2193c0111b250c160088d8485fb00444b742e9802235da150c0111ab90a3e0088d0c8513004467f426780220a22127c01119ed0606008884a828f00446424069802231da029c011158101460088c72809f0044182404d80223192023c01118c1010e0088ada808300443a040258022009201ac01100d1005e1ec875c802b15a49484011806a004400a80410086005c02384c5100d011e020804300a9005e01a8011049e0052008c017002a013c02690fb00220104021801708e24caa008c01700a200443228015096e127a00bc88d029e34aa009c15124a1004601a80470022013400a805307dd004678b81810026004400b83b7028e16443c0424f897e093a0c0c0150082010c70984bf00fd011e00a8035030212dc023805083032234023c035002a131c25f88a51046011c021818124ba345a0c0c035002a12fc2638d2880a30104021932a808b08740b78c40806b0054026805307d90056027804d00a200d400a828f102100565908051002a011401a87e71f8a2092022c0351642014400a81810ada16140238045100a0f7c64d8d0f04ce08fc2d2873d1a8244f451342678b0a01140208d95101237d427f903083030dac01acb2100a2099c00a80350ffe0a84023804110224ca417e83d50922343c0c08822806b0144590801504ce010401a804705d24b943f287dd26520bf4248835b030603dc17c83450f3a0c9c3df42e99642014400a850904cd0a863ff8f411079099e00a8267091a122443e87f7106e0ba411f82a085d301140208d9510c61fb44074267802a010401a8047008a099c93087f70ada0a8411f8d9510c6203c6fa83d50ee2343c38982e923510a862c28047101e382c39e8d411ae637d43dc8d3310c5099e930887c8303060421084bd1a350056133886f25aa004c0088015002e0a82133c0130022005400b826705430dac405428f83360602133c80d10ee011c020932904ce12446af882e84cf21dc02380412652206414787b104ce1e2c41087d104c64914251428f81ee0bf2028cb2100a20d04150804f009a004c00880410086066c406887900fe0a3c5f18049266e20121b5ca8503010d061a082a100a21d1c1b588010f86004c00880430f42366c07b9057028e418c401436b808e010c24a912c80a30a840288ee886830a8400980110082010c32b8493028e07d2150c32b07ca0a8453142fd808200d40238043258a2ffa17ccceb078e33a2133c0450086099a028c041006a013c02680470086014402981810336124c6408a99078e2ffc0c18c2e830301040238743006a010c5e78181078e2ffa174c3c709fe326a147c0130022396a109c21302e5099e16f869284a70b7c166424f808226a2116c3b10b82173448541db9f2e269402441c184a609545d085e2834b465c2ac40e78bee33042f140d58be2478a017c07b01aa0c2c0e088c101ce06940ed8049115e06ec90c8489092645440178dad068e0dac26684c91e52066471788d906fa0bf41b7822d19f107060dd9219220a039a0d2c1bb24323c5c073c07b01aa06ec90c81a501ce076c2c9830b07ad039e03d81a501aa06ec90c80e7065e0d1c1858e01115e1dc41ea86e90fa60da469988d90b86140446041bb8376035403d830b0382076c252826700f603540e081db094a093c0e0807b01aa076c174813f02660c2c457856d032618ac257871b0e321c5c38a86df0df2355c34b90190b32061c559888f0cb2023417c8f5b0a9615444608bd50776100411f828f162a38f2174c0d500f6070417481db061622bc2b684a5049e18941a383eb0b0e0eb47b28c3315e21c5c176873485d3035403d830b0382076c2528267892e) (ReplayFast.packedGroup 6 0x7b41d4811283db12e466f41df829630a208fc4b519bd044e0338bed18b2337c0aa817d185104063078a831059019e0338ce081870904445406780ce040465e80c31852047c25e843114be42e45d981131d6a335c01f90cb19b2077c0f281f31651077e65e81df03d207b40658c971952338c1138cd483cb0de46468cd4823f019c08f81e51652029466c84bf03fd047e08f8b2903cb019c0b28cde823f079466b843b023d07960618c290052040465e8cdd03ca2a4433c8aa483cb040465e848d01964852080c06715be21542eb8cd10c7629a415e86cb00c6125410b40c380ce053c66f40678186335c0338101023f35c486e92148203030c66b839900ce43c485c40c398b2030c8668c29020232f40bf8b6f19a208ac08cc33700e5040603381008187019c86e8cdd070a316401f80670136030c080ca6919a1030e90a80c3019732f40f280ca818733745d99215197a00ac62c81190ce21af434380c31ce63f9430d40c381ca0b6406182a7020d032e1148c8680cf019c065843113b64852033c10115be2154065843119ba10ec66b8385007e316408c841d013648542fb84530e0618342fa8ce300ce0a8c6434101819610c47548cd121fe43dc90a409b8142026c59480ad16dd032e08f80cb086e2b7c08080fe891b047c0658adf03be07b40f28c9719c6321c2778a8a85530aa4236c231192d08a665e8adf03be07a40f68c97195208a46714465a2362dba21ac4bd1e8910660a78c28844f106406580cd044e08940fa441987960d4490a4115822a00ac1c787ca8813166c72b440587463fe21f7c109005600ec1c287ae87a716b41f543c38b0a161c4fe4377916e241419743678ada174c78243578a2611b217dc2d7032a0cea0d0c4090049062e125925a80e316d4279406f83420fec0c583af1a7601bc18d80711cde0d7438682fb0dbe3b0c574857914ad01c669d89fd031606841fd82fb1a9d01be0c581a11a7601c44c983670fae1f6c03742fb86ba17bc386870b0e1e1c9c37887651f86106413d8df280e30d9c0d085ef06ae138c17d875b00e234ec81a89d080e30bec3ad86ef0db60d9c1ab84e5034206bc271802d04ae17bc1d7837707f63e2c5c681b108260eec052827b07260dec3358677154a020c03891a686f734ec43d435785f606843908fc306ad0dde1878df286af0ae41878d7a85f706849008d3b13a215bc232409f86ae196a037c35d0ae20ebc2f783110c66027c3b187610e4e1b7c3788fc3078644640d881af00de0e440528ad481c70b5c07182fa86cf21cc0c542b99a7627420c5cd3b034227442b78311031506860d088b083630fec1ae8b8d022a104a0d0c57106ba0ebc3c8879509aa353c43988eb25a61c34385870f0a22079c1c986df0de21d941dd8f8b171a0f4405281150cd6360c0d08e370b3a160446e81b104e2237a0d8c5770b6106860d081b0856f23441ef88b083833d6443381c084e70d741d78d4f10e61c342cf91f0843f000c4a441cf8802495400841c180be42141f7812d09a5049e25c82b8806f13dc03284aa80071d1c2cc8629000625140e78037240e049c2fa85c70a4a1b7421a8e811ae238ec14a84f8824f166401b9057240e000c4a286550ca61d1c0e08fd1043e3b141f582731b02066c80889db024e346c680840f177109ce03080af016a0d9c54c8471166d087e73b8527044a16cc2dc41c18b3200dc82b9207000625140e786550ca61d1c0e08e770a4e016411285b921760e5c01a853108be017c30d41c19d8a0fac0e0821f020e04146ff801900ba30d404a8c3e843f073c5e78f6f015a08c42388b371f5a142a01bc7470b32194c32a8003128a073c10f91610c5200dc2fa8c110a4a1b7421a88270462184c49b84bd00fd00de3298273043e0adc2f285f7006e0ddc26a85c90a8226144a9906f12d90ade21a84211a9a18a441384350caa194c15c837b166e12ec40b861707de4b7402f80b3056e01fa1bdc0ad00fe216c92542b9896a0ac215bc0db0bc60a54868821a84e7194c96a821f8c52126c3718273043e17cc785853f03823b141f585dd1f3a3dbc42d92c6843f25644b9897d0f3e2612001c21f000609cc001821f057245847a0895c84e717a41bd40038006087c15c896712b225cc8b0897d1eca3bcc38b41c19d8a4b62001c59909fa0ae40e0821f07a63c2c32a86530c52000c37f8b590aee16dc0ad84db10aa01fa001d1611e1613f42cc86530c523b141f580030af6136c53888551edd000e2cc86531e161954638862904e601d44388cd9066a000c1158bce84e718a430b8613056e14f483e8273088210145e792c71edd0f4e78586530936123437f8f1312ca01240ed8613256e134a10fc2b90b32481c82b894d12be064c10f89671e163b7c5eb421f8b32481c82b895f032618a4317821f1dde00bc8bf896083830ae42cc85f30bea07049039057129a259c4b0930912bd07062fa85f30bee17942ea82b909ae1d1c314803722c20dec47689590382227c5e6897286f715cc31887650cca3d044b58f65129d00de4a6889512ce25844ae863d0ae600da15cc4d70b321d1c302837b057217942fb85f30bea0f4c82b83779d3e0ddc76b88e5103a225c1fc839486ef23b444f837712e50f4e44c897d12ee3c941fc8b068573107426b84fd0c52209c15c83d306de2ffc2e1905701ee))) (q (q (ReplayFast.packedGroup 6 0xfc4197412b825615fa1c1c5130ce50e060c782d706750a8625c82a086f30c7c00e43638be2398a1b0c139168d0d3653f82d8854312d406740d98bc2099406c82a0863309641ff81391e9e1a646a442f985f20d8a16ccfe301f61224248906101023c8c2658e4c849b454405c421984b20ffc6b6898907fe4672006d195001901de03b821883cb0e3c89841db829e4012002c0050cc1070653f85a481cf1dc46eb40cd8abe08ea026c1c1009a076c48b80e7121e0334060892a83b73d0447b404d809a24ba073c0e70326039c0ed892d0892389c79a8917061a0c4447486ed1111076e066892b0a7e24a430284d70c8215dc7cc848b1ea6222448b88f711d217c412b8e0e81cf248407381c19a7624b2073c0cd125609344978f1711ee245c0738df111d1039e18680e6819b0b64066892f0b36070448b84931242240c0c983d90632033449782d90382245c2498921092e243c0c985c11259070648180cd125e0b642cd81e51242073c4ca834d03b643140e0434d925a21145ca41e5819a24bc2cd84a503260f6418c81e512590c661f5856283cb079476988e923fa222216cc0cd1dd224ba136c14500a23d22066cd3b0199093607d890f11ee093448b83ff1d9a1c3c3b9826d125a14fc6fa892884db03ec48788f7049a245c1ff92ed1d99093624380cd925a013647b85e9022e240a01bc013006e164c8b2403784ba356c06682d9006e05140aa825d069e004c126804d0939033616c8037028a03342fb859114ba09b4205834d0f0100de075803708ae10fa16cc25d1b162f1416c8db4806f093401b42d984ba369c365822b1b160b6443c81cf06310b6612e8d8b05b20c66104817a85b3097418c85f70c5a0b642f142bd813a29220fccea514d906d644e848e830305245c281f91b4d004e009804f85ce03ac5ba4013809e0b94009853b0c35013e009825d0bee18b40278d5b14ea178c201862d0282184c1db85a6809f013c70981810f32097415e8d5a809f060412e85f70c5a126c02785e2802709740098da71b1604c401c81f9036a3ed4435927c802704ac2fb83c704ba004c7a4434f83fa153213dcbb704f632221a1c2290c3504362f0810c846b02b411a42ff825a38b215ec2bd0f790be60408f6d02f50b865c7865285b311d424742bd828a123a15ac12923410aa6995822b19e109d622a84c302d6265425a845b08ba111c13a89d1055223ac52785f50c4e2c14478887884eb115413a81bd01f909d62c284c302d6111c1fc8b510e76378c09981390eda37b476682748553130c25a84c105fe184474842a3819e134a114c229025a0aa415182e103022c82151c229025a06641b582a30f5638b42dc87b5098a12fc9018d051776103c69242a98452066401b422d85521dc46fa822d14250aa6393872f0a06291c6c389c8845307cc1f483e7008e142407d82290036128a114c38d1e2e08a2151c0fb02520aa40f983e907ce11f402382b1020603b48d08019054617e2154c15d02520584715815f06d63a6c4198a9f0f5a060489342a39c560252111c579044508b6760877e8453154c147832e844f0be45b9421188ba116c21f84170976384a0efce25098605ac25a8e130982111c07d848903be28c44e88a1907f63b34475870b149e1be47f889fd15c629520efc489098605ac07d81df1406357c4ec41df898605ac260845b08ba111c1fc822703be26d44f18a230b1a17b41ae84130dde35046f141df81f6111c22e845b098613040b582270c0208a42dc85110a4e08440ef89c713e108a622d845d087d089e21f8978842f2c3424242119452291c47589c883e7134c0e784d083df34ec50141ed8a6a10820f2c22d0d7d073e0938747039d077e43980fd13921cc44cf41cf897212d4067848901f6128a0d8c35d06b23f720bcc5f7056a3e7a08fc4791209044e1c58d0307023442084c407069d039e2b983af155900de2fb803681970c2c07340bd8c4a1d2a05cc62b039d01162ad8044814b17b40d8407b8c5e01ea04dc1ef134d00960a08024813305c4816817a80df293c0378a3080cf13742eb83cb0c29007600e806701363162033c01d00ce2fb40528b6f0132060c0ef8b28814b442467080ad003a044c56f8b2902f2029405184b919b20f4c654401d823e032c05c8cdf1d5200745b7806717da060c20c40b98196129467083d1023e33740898bb3242a103c1ce80b919be0fb478380bd1aea40b40b8401d8196047c0848ea9023e044c924801d242a0d84057900d0195042608f84a50226446c1ce92148197047c66e81e519ae044c5d9806717da032c1088cd1045601cc08483ee8197337c20c81e519ae047c66e81131766337c90a806717da338425c83ef0306032c42f8b6e83cb044c08f83432429047e054811f19c104260ee846c815307b466c806717da044c5d981090056079462c821101523384668822b00e6085c6b5841d085e335c1c181f3109e1cdc34382a715ae09bc02f8a8883e707ac0f481f319c5085e0338bed18b208440be8753185107ce3088cbc83cb337c09781ed19b2019c5f6811317660424015803b029e05946148b29030602946708b6f19a23ad4719885f19ae01cc65e838303d219c40f28691083a0aa42aa41ed874607b4614806717da060c23241eda166019c89782108227338408981491852019c5f6818316de) (ReplayFast.packedGroup 6 0x252c30184c501c2251408889431bea1db433180311f36251c89a8dde822313142b780e1128a03046f7894a81c324ec08884c501c222442f5827d128e13142f580c11296163430187a30c8e150c2b7877112861ba429192750bfa008a13ec0c112963cb426240e1822203044a5893b0b1a180c262827d01c2251a13ec1110182252c49d858d098a35cc3b686631cf244d44a141118182252c49d858d098a0c24088894704fa35cc3b88727226a457c4a1427d9bbe1312088c0c112960cfc26240318bd200c2070c56b0bd241c2060c0c101c22502060c0c101fa131449d8111128e3c5c17e893f0b76250a070c0c101fa13140c980e10b82251a070c193018203f426282fd128615bc97140c1898a030449f8111128e0bf449d8b9f1285030626280c1128e15ac07092ff12823e0c3b286651d8a380a088c93b098a0444432893e822304449658940822324ec774849710b203f2070d2a90b360fac76285610ca611bc68f409f813e232429f80cb12ea0c341bc40cb936e027c46483170196004c29f913509be008a065c09f119228bc18a89b7144a14fc6f089e4813f027c29f8311018f0c6c00e409f8a7e0dc451790030ec21acc3b1872712ea095c18885eb013e031c7f4891f003a01d450280cb0a224564512910d23ca28aa065c6ab2002478c51540c7818e027c223853f06e228bc80187610d661bc43b1871312ea1cc410182050a96151412b83110bd620e441d80cb175e168c0558241136e0f7c1ee8a2108aa281479e841301c20d4a065c0c704f206b429f8371145e400c3ad8d670ec21adc4ba8257062214444838a250a2628ac2cb90010a16247c0e38f5722aa1da2063c09f0a7e0dc451790030ec21acc4ba87310a96151412b83110bd61ca4140891f035a031c2889001120e2f2c51540c7888e14fc5d789b707be288422a929f0dd5027e29f8371145e400c3b086b30ec61c4c39389750e62080c102854b0a8a095c18885eb107220ec79080cb1456031c48f9001221a14445128135175e168c39984e9015609041c4809f04fe0b5c330865b06aa26da04fc2410622400c3b3866704f2027c19d40c7819628ac29f897504ae1cc42a285eb06220dc47908a2f20061d9c33387610d6e1acc10182050a9620e441d82d11fd21ca43b48339035a031c088824304824ccc512809f0366455204fcbaf0e660e2404f86d2819714fc4ba82570e6217ac1888371145e400c3b386670ec21acc101854b10761cd41678339067609f413f8243031a04443f48baf07a20a8c0658a208e6b14fc18886170c3617d42888a2510ae26da1b8c7310a7e0c442f585450c661d8c36f85510e6a06b44db85790a7e39241b88a250046235c1e890508e6b092c2c98579031608743da816f144a48ec77589b68e6325d473e853f062217ac71487670c691ca612a91d086e314fc288852f06e110be21785a48e2b1c540cc8d6a8e2b4044261c4c3097a34aa383c5f709ee3c5430b45bb8bce15bc2dd41a18a9a09642bb40118c560684008435b88ee0d6a233cd3b08cd09d669d8274845b34ec11641b59a7606d21e1cd3b078501be69d806e813334ec04c421f9a76087a038cd3b00e100be69d802e837734ec0dd47039a7620a237fcd3b0ebd1bd669d8bc68ddf34ec42046e39a76491a36ecd3b2431050e69d8142868f34ec1a346db9a7640b236ccd3b18891b5e69d8a788d9734ec94146c59a76463a361cd3b1d251afe69d8e8e8d7b34ec74f46ab9a763a62353cd3b146d1a8669d88348d2f34ec41846959a7621a2349cd3b149d1a3669d87b68d1334ec3d946859a761fd2341cd3b126519ee69d88ec8ce734ec48e46719a76244a337cd3b103d19ae69d881a8cd334ec4ac46599a76276232bcd3b1171192669d8a408c8334ec50f463d9a76211a31dcd3b108518c669d89668c5f34ec44f46279a7625ca306cd3b1451182e69d88da8bf734ec49245f99a76233a2f9cd3b1479177669d8a448ba734ec48445c99a7624e22e3cd3b12f9170e69d8a0a8b6f34ec4de45b59a7627b22d8cd3b13ed16b669d8a128b4b34ec50c459d9a76264a2bfcd3b14a915ee69d8a148aef34ec49a45639a76292a2afcd3b13f1155669d89fc8aa734ec52b454d9a76263a2a0cd3b13c514fe69d8a308a7b34ec51645319a762942284cd3b10d9140e69d888e89fb34ec46f44f99a762302279cd3b118d138e69d88d8891f34ec24744db9a76267a268cd3b1399133e69d89b4899b34ec47d44cb9a7622ba262cd3b1291130669d89c8896b34ec3f844959a76288a248cd3b13e1123669d89c2891734ec46944879a76283a239cd3b130911b602f886707d911960518ad4887734ec4f343d784b63e7c86e91aa86cb29a486e8f9e85330b7c14c831f1f3d0a661b282990fc50d9616f831f0ea1099613291c485b313341eb84ce824744bc88484d281b318ac20082d9092212246dc80d922a2115471e8fe306ca048c914443782c20524241443182823d22217cd3b01ee24e220cc3d90cd1104e16b919e8817180c7db440387f60e721f7c1f71ff50a0e14184dc87cf11cc1ad43d387f217b405e424d892e09321e5c193063101461939245028a11bc02843c78c1621c2013c3d9004d0e760c9839c876f095c17940158a26361c37a801487530c2c19d439d9aca3b321c5c623043107d605781f4870b)) (q (ReplayFast.packedGroup 6 0x33cc7ed8227025e04540f28bb703f62fd2097cae503c607ac0ee8c8919ea32642778507201e2c743c140cd8612299c62f816519e102a62e88cbe81370f7c1ec84da80bf130c8218d190c2204bc71985b9013605a40cd90e7012e017c2fb8073058a033416f882d19d633d45968bf5072207ac014828b034603c480b405f825e066c0b48e330136017c03a905d01522e3c32a40a9815200bc24f8cf2827b00442db40bb81ee182435d84268137026c05480751a31026e097809b033502d600885b0813704f416f8061017602d4308809b02824a8c3148309028e0a5410d4147885634620a0c30905c221d421a409b817602d42fb830910be0cbc31688b71e0209740a4885b02822e140a3823901360d2c649414786122e3a09ec13d202202ec039413d847e217c80880b500be0aec1848b8f047104ee233830b04f9045e0088ad0821f0fe43e4410b999601cc19b8c79032e06641b590d881ff004400e40d384f60072065c373088103162928dfa80f736fc7ca8f6c80b300441924043a46600de09985e91e41004603d80111e02010c01b8059018a123c24e40c580220c2402c8043018a013c09e80ff0196153c6a940cb891e052463c833501a50316027862d05be3ed47c88f951d0607841d3826508be3c040a0850080f700dc062403984a22bea01bc04300220c2403d8039019605240a5814f006e1d34111925105fe145c070c9db2451032e01c8309002201ec70980370196010c36d8ee48073004403d804300b2038418480370e9a123c01c8175153e3b62070c309002201ec2c88e131ab6175c2bc82ca806f00dc6028f008197010c02c8311118a3d04454407b80f6010c02c848e80f70c44021807b07d622d468f407ba3fa0042021c0111be20c2400880c5009e097425283111e0210c403d8199029e05240a58b850302010c01a9175177a0be427f8d2706fe302c0878ad70d16103c3668d0708a635c44cd407b8022031412e84311f0a0c2402c804f02d631e4065833500e60b64112914f00f5032e18482e5069e032a069c2a900e5032e62383331941031602c80110622031440a80ca818b016418887590aba3c143ad8d411c0222ca03dc501094501ae29a835f11ad01660088309028a0c4402c807b00d60c0c458406b8ae600440a28f490bae01ec02c806b06120c9c174846f049e0c442f48f050ec61c9c06288d10c2614446c388d51baa14bc2c082d7056503160088309028a0c0a03dc01106123c0a02cc01106123c0c0088309064e0514174846f0c5a0c447a4826314b6016439c876d0cc63c1489b88ac80d7111c0088309064e0514174846f049e0c44780806b00f6031415985930f01031622380d3056e23447688f0480f705147808cdb08de22c424b865100921e04159406b802205147a482631e020c24127831100b2180c39c876d0cc63c144aa88a880b33c0443f85e9022e2202029c1330c7d00461b8807b061a004402983d3013d014e2f48759007625c489a896d0ade3aec7bd89450c0639dc0ea88e48077103489b403996ba31e2008c37100f60c340088039226a261c01d897f069a03844b4403b861a01ec1b88011007244d44c3895b261200c201cc5e9002201ec2fb830d007200c42b98df9128a163c2bc8527068614a40a38614807317a4008857900f617dc18680310ae637e44a2858f00b2149c3098399260100b631582dd038100461b8807b002218ac13382e505be1f1a008c37100f6099c16f832f00f60dc4133862b06222fd4008802d007203a414340398c560a545db82df05ce17dc1848d8b1912097c5308613193241fc0f89313099100b62fb861114d62a5467a8295176e322456b81e70d0e1a940db84e51a9a339a008c03b00f60dc4186826706220c24200840700220a4c0298c890e2a466c3088031034a00b462f8ce719ea299c08581e709ca00e44c18ceb07c606c2008c4070bc211846c58bb703722b5c062806900221a04616806b0275014e03d85f70c260b7c173830d06e20c2401881a5218617a40ae8c5f14ce014c25382a312fe25ec48d88e682bb13c40b0815d166d099e2fb830916b6099c2628cbf06660cc462f807300ce29d46d384370e2a3a2a262c32f04b629fc7c88f951d060f5c8f58bd087a73d040184389800600c21b8c30d00620c34001407b80f60c34188871f112615ac1b8407b861a0c44448838900e20c341888dd900f50e26186831111260e242b782fd11350e26186831106e32e5403d4363828a123a1aac56d23cd0256964809486a70fe43008362867f13541e9405d80ca017422c84f685ef17d41c685210f6a14bc74d839f0c2a0bdc797829485af1e9476e427f82661202138c32b04d7297467982a119e1087e788826b1e1d044618b803680f701ec44b40e181c2044401880030bce3b5c4ba862b0b26296c1258b2105860ecc1da8ea504720cbc0e880108223087c2ce8601043e192c2ce40e18ee21c9c01880e11b0e144474140e181c219ec3b88727083a00c407b81110b8e09c40ef8f55181509c695c834282231dbc3788eb9006103863b686631e0a00c626280c1129600c447080e1128e044413e8a7f01fa38343b68663226a09c44a1427d8182252c13e8e01127509f62628ddf04fa1db4331863484fb17a42624111927e131406087591295038626285e901821e144a540318182) (ReplayFast.packedGroup 6 0x17a48e9810f15c2068c30281331b42294a040c0470002020400880a3014a0d3446e89cf1be61d6c6b391c1132245c47d340a58102028c517808101463e2400040a38002004402387591dce03644f04087800200447cd4081a2c2011e040800100223e6c3ad80870b32011c9038a08808f011c4bd8081000200447cd87630b32474c491832d13d626ec1d6858b1476443480084d91469021e0008011008e25ec8d78a1c8103011c4bd800109ce290a023c047000226ec782875b1c0a1d8435b80811a9e2872040c32912461bb4466826d092e3dfc5044047800226ec782875b1a82290c0238a1d028a1ce47c68922808f290c0008dd91375007e00880c6801318043c940018002028c29e80a90a9a04e400480470c92021c2118f7d0aa61c44314869d1c52064c82681850c1603bc2ac84430ca245fa000c0a30a7a02a42a68139008e1924284856309a20ebc8fa85710e1a1c2c36f86f11c420fec69f887325a60d745c680a5089e0e740f38f8b07c20002004c00901521534051853d027230b2004c133008e19240c98e35003e15dc054854d008e1924051853d010e108c7be85530e2218a4714904d20320024305401f854e011c3248193015202046298f51003d0206054854d04b20a9c0238649032604cc051853d029e052404083fb199e2fc42168bb51e9e0c2c07a80f101ca1a6438b855f0d0e061c7b28aa2815302ec19580a881773d44054c0a90266011c32480a30a7a108c2a940a99f96011c3248193014614f434a85090aa60c747c686650aee3c0439c86030c161dbc3ba825505a21adc3338eaf055e27040ee80f109a23b1c257838f07c2405a029c8b71e020fdc96f4047810e45842a980470a6217fc37f80a30a7a3bd42684047814614f402980870abe0ec48b085530b1a115405485c5008e0a8c1e880bb06d20f243728ded08d204e411e854c817734cc029404788aa065c0cc84c90e12186c023837301960afc28640a980a6021c2af80a30a7a45842a992530ee21ba41d8858d08aa02a415183d124460f22054c053032e0664264900080a7021c2bb91610aa6180c05480530c16157c929876f0d6e39440e38197033202ec298859709c102ee12a8603014614f426b83c480a7157c04384550bee185c31b8201015245842a985770c06028c29e92530eda014c210852b0a6a158c3618ef88153021c8b085530aee180c22a80a30a7a0a8c2af83d10b1a0ec4929864f0ee21dbc37486b707920da40548fb70c1617dc7c080538aee180c051853d0b9a06840298f00815303bc0c1844107ee18fa00fc32f003d028e04380a30aa6157c2c680d90c921bd47eb40a3810e125c7744087814604cc2bd855f0152154c04389810a79021e04381450145021e2a6855f0af6028c09980870aee02ec29e82c107fe0ec48a289890a621c34302863f0aa61664196858a817715342af80870aee02ec32487470c5615ec0518133010e15dc2a986010b1a35643059163023e0a2205dc55f0176028c0438577094a064c05484a118f6345c0ed914506f9028e05185530153021c3a385768147157c04385770af6028c0e381d5180614c2051c0a90a9a16342bd86010c8e1db4051857b0b1a1804323876d1bda02a42a6876f0df2355c05d80cd131214f431580870aee096c48282df07ee2d1416640cd810e15dc2bd85511cfa182c12d83f9085203bc12940bb810e15dc2bd836906de34cc29840a9810e3e342bb40a39692182a043c2a70152154c6f880a3010d02a615380bb0a9a02a41d240bb8af602ec3768f010a7a04cc1fc86090c7e157a05dc57b0c163dfc35b83a48153068c2bd855f0d6e3d740e386f901ee18241fc8f43067e10a4298856306d24c8a051c55f0af6068c05192cb0a79028e1d88df10c4603dc304854d043202863fd8988810f15340d08625010e157c2bd8649034618242a686290b2a3d6c37b8b490c1645fc2b18ed509a1021e324855f034615ec298836f08921df46e480bb0a223912041c275056100161c3800480f33bc46744041803e0072016d0391f2a067c478401f80520c2400f80a918be0ccc65f804102b20544043802d249a0824130402d827e00b40568fb8808302a4184808302f601042388cf2805b00b47874041808201e41848083010e007c0148ae50582037410580b0808302a462f8333197e007c2fb8ae50081020e0548c5f165a02841998cbf003e17dc137802901d20a4c64480a300c21d4c5b9806d010619e435189fb19322a047dc40a3825207f45728b43008326cc679401f81460524043801f0081028e62f8333197e028c15a804081470c24134801f805e007a020cbb700520c2405180d304ee07dc10581c5197e033427a8040819b0c2401480870146034c104817b005e123c18480290146034c10480cd02f5028e051815919e1028e043802f0612028c0bd848f019b073c67940a3819a32fc014812d014638ca066c333015f317c054c14f19e1028e008862f005e13cc099826b09fa0d1c7d191ba810f00a41848087197e0ccc62f80670601021e18480291f0a05141758bb700220c0482e821f17ea028c64480d30626021a051c7ab026204b410483ef02f60a9406790c0805300a467981cf19e100a603980cd165a028c01480a90612299c62f805f19da04b46c08aed015e33ac1628b73057a19e433a86770cfa)))) (q (q (q (ReplayFast.packedGroup 6 0x458400880330032063419d85d90da10066128856702260064091932a8033094403f80ad21e605cc00c812b01d9044e1118104819304649658df10712046403a813f029605c4353924302ea17e4064811282eb490c2e1832d0b3217b42da862504ae0e0c2f992ad03aa4662064c32d0c5203240db89dc82e316d42c385f5248601242e1861307f2144429285f306de18143aa872b0b9617e419686fa829701d408c813f0296490c0248ee91ea217d4314865107e211dc771414b80ea046409f92430326052c0a983d90892121c07e86e1002a144480085ac82a7112432c414b809243d40a5849109b6196475c83df0de21c64258414b87b2346a09fc5d30db217ec266856d1eca166438d86df0e261fcc88992931726087a08cc0751be204648b089950e8e19ec33985d30ce246ec0a9870d0bee1cbc30985110eaa1a0c592804d11f2133208cc0750e8e046208dc48f21ea347a08cc5fb0ce610642e9407580f601dc0cd8747009a01d42fd86730ba61e7c26640758022066c3a3804d00f601dc09f849b0ade39e43b38667003a01d408a819306760b3c0da89db02be31e208ac901172a2452089ca7f0092478207ac08f0cc101de1388077033204fc25e823480fb04e400186d680ef04fc0e7807d022a05d40b980ad04d6060403d80f50c52083411381cd00ee1c8c03f8a690225045609f818121ba01f40e784a880fb084403e823882271f6408c8bac80fb04fc314807b039e084426982c100fa082a03dc187027e01ec23d862902d101ee03d8261046e1374922407b8296098411b80f50c52186c132807b0f2e073408a807e80f704fc24b826504c208dc30d812d201e03844ed80f50c5201ec0b881cd21760454934908f020a025c58982c716ce046c08980731616405a0b8c0f50c5205c4106899d153505c6314817502e22674550426584c208dc30b85f7005e276c00e816702bf057c91442618e8e04fc314826106b605a2130c46d043108de07a92071ad64a9c10c4235832e068c11c41f981d207e410c4233894227a20cfc5f7033e20b2110c02f0039087e0268683002a133208ac115046505ae074805102d5074e315821e824f16f46ad40258c5a17dc42d825d0bc6165c78f850b0696074c012410b846e08d41104103899a0b442654033a2c200cc6f892a30926049c081810b059e012430b85e50c3614446f882610bbe0d9c479426185a222f4902889682070b3c02486170bea17946f8810304c218c4239862f0c3a19ea130c15305a2499427c41538272174c28186c92375040e6f882cf0092185c2fa85e50c361444008927101fe1d8c3ad872704c20b44026915904f22ef4081815f02a612a2130ce0507f6118c74a85511d7a224a019c645030e00cc130819b059e099416885d3009a133473792d30e1609e45df42658916132c4758eb710e509860c386450066042e27982d10ce503062cd80c08003042c00041118222000201cc0390001097e17b800084ab0a64000402380460002129c59b087504ae2cd812a84a3166c150421184220002009c0130001092e93e8000845308a4000423d8b360a8a11cc343000107e60fc800083bf077c00041b5836a000200dc01b0001062e0c5800084631e0400040fb81f60002019c0330001089e4158000844b166c22242238b364a5a10fc2c30001086659080008417169c00041fb8b362f5a0fbc59b13ad07c6588800083d7205c00041e98b360fd20f3c59b1c710796488800083c712ac00041e18b361b8a0eed2730001074621f8000839b459400041c5882e00020e0c59b07e506e61f28000836f166c83e41b190d600020d4cc050001069693c800083470dac00041a18fd600020cdc2fd0001061e78b8000830b44d40004181a51e00020bdd281000105ae536800082d3296c000415d8e5a00020a5ca5d0001051e732800082830e34000413f9c260002097c52f000104b62938000825316bc000411f8b56000208ac5a9000104262c9800081eb164400040e98af20002072c5750001038e29d800081c314e400040d384960002067c3e9000103362dc8000819717c420940c786162c5a05dc56d04e502ae00881a881470d94191407d88f601f2027c317009d014618d8050810f00443f0408187660422034c2550729012e18880e2808f499c320403f83d2012c0f486ae8003011c0c98001002217a431a87670cce0cec16787650cca12bc19e80ab03d212b41e8844f08a2111c034808102ce056c0b7816d0c2e1a7c1838b1f1a8e31a401f8a58810303fc00040698002004400e8001008e064c63c80110bd218d43b3866706760b3c3b28665095a057c22380e0808f01a402380a3000238343b68663010d01a6023808100d2028c0008759140101a603480470146020405d89650c020004325876d0cc63c144a340c18c560c7c48280a5034a111205dc0bb0022000205dc04701460f340004047808e02ec6f880c1259625c2060c0c1008e09ac1fc80010bd20cb44c540c18102011c05d92cb140102ee00091d70bd202046f8896500223dc406040a38102285c00080a3145e17a40088f71139d028e0518069851e011a016c25b0bee18ac0168e83120a0b7c7ca87c5080e0b341d381cd03a208c4210806900fd028e0518001015300441bc40a585be0f5a051c99111ba011c24489cf04ae00041878081142e) (ReplayFast.packedGroup 6 0x1d943b386650cce0cec16789a1002e12b42b7844700b1005e0c980111f361d9c333833d06761d943328017095a00fc3ae40599dda2712022c037000e045c4df4037803200dc03d82a7003500de6f8803100320a9c01b92a5001e03f201bcdf10062006412c856b002200dc06380430182161c6f8803100320a9c00880e90bd2016c0558761047e1acc02c80fd092e48cc2408db911524764022405987f20162075c6b51f5d03a6060801101d9031e6f8803101820a144d883d9023503060608df10062006412c82a700224b2c95280fd01ee18244cb81390716109490440c1803226640c987690152228a04ec0f717dd01ae0e2926903b900a60d48f0080270b3c7d7400981a60c6c31681691ffe45d40fc81b10495001e004831b01fe001a004c03109ce001e003831f0011001e0148009000e004c10c40078052002400384cd0c0619140188185091a192c3b78063067e03f2031c0e901a608740df8d4b0072131c03181d7065e05ea031c5f7034a04b423e86188013001c26684cb001216dc03180310326031a031c0290996001c26680090b6e05ac2a484ce805300242db8007099a064c014830912ae0c7c2654029800e0024322801d00d608fc1988029065e0274060806303ce06ac04d8cc68183001c0358645001216dc00e823f00520cbc04e8193151207a404d8c70813b00242db86ed04ba0302035c009000e007426685b7227a1dd4333807313820b3c0818b5b00d600c412e8db50dda356c5ba8b09091e05241544053a1ea026c67540078232001c00485b725761dd4333876d1aae064c2c2805309960c2c2a38e7d075200742a282cf06a603f404284db0c36144401340078012014c26582a70b6e1a1425a819301d600c409d854725360854367815d05f60cec26082d51bea16242ff876d0ee635646ab869b026a04dc73e820306a6172c1fe865f000e1ab4348824501f202740c440eb84c600242db816b0636030609384ce80a7002412d85b7063e014c26781270a5a00c2029c31f14fe1bb412a801d00d600c2004c053099a03ac08f80090252132c08980c1099d04a607580fd0c02047c0188009024716143238b490ed9002602984cd00120574260400980a6133412f848d023e00c407580fd1bea1dbc3b68ded024600242654123805a133c36b8f7c823f014c7d984cc81d703ac26580d9099e047c02984cd0c9a1db46ab904d02333ecc01840eb80a6133490d80d90226133a029c11f01d603f406c84cf054e014c6b940eb854e047c6b9876f0d6e3dfc26584db0232133c18280b1006201ac12c89df01d5046656583b1023200c208fc58d09b504663b7876d0d6e37b47bf907b25e6132a029c05301fa1db46f692b109b503ae3b887130ede1334301831f1e0200c412c806b067e3fb4822848c80a71db46f6876f0d6e1dc437484cd0c06115402984cb1f6e136c1d880eb06d20f3c0c1918681d71334301876f0d6e3edc077844107ee2aea029c76d09b60fec6f68461099a180c1d8863f00a61b5a035c30905d6004409d811f0232048c2be81c3232601ac39f824701d60b9c14d4123899a44f43b887270c060bac32286c5091a13ec770823f035a086c10e832f015a10e208cc011023e133489e87750cce1dcc332876d0ede180c12c82eb027617dc2888a6b091a13542f6833f22d203f4267861301b2111c08c411f85d604ec2fb801106123e4416f81ad03861b142468bc31dc20e6c39041198a2217dc09e81930c2a12c4167859f1381044e01881391f4646ec26d409b8136078206dc1f1042d03260cf90c680b316dc3e088f4808701ec02183df07b2136c00c801100f6010c1ef83d909b615ac31c85e90ec21be46f8841b04b23d6c02c8f1903ee09fc5f3404380f607842b58df1083603242f4804317ce094c31987610eb61d9c3598d670cce00647d3800f05a23fa40998113067206b4919823f0089010e064807b03c215ac6f8841b07ce004400c8259001e010c08940c980f637c420d80db0802093424b8be708fe17c409980c907be0f6426d856b1e4d036e03d8df10836036c0f085e902260fe46b780188227275407e40db80f637c420d804907be0f640fb84db08920fe489b85e915ee1d8405e801881932f9c12b81e104a617c494a40b18342032403f84891e6218ac06d811f01620f1c99540db819218442448000819301fc24484d3025212241148000810f1d14382407f80fe051479884b900fe052423c84930c56053400e802f19e205e4197407f9e6212f425c808700fe0322043cf31097212f404380c98192057c127822081933cc425c84bd09263e5455f8cf0810f3cc425c84bd00ea0e846fd407f9e5e45cc9774075a2fa430c241403f88a2113c1ed803e803301d46f880c9003201fc3a3808680ff1d1c03a807f003203240918113009237c400880db027e013408c8002827f036c2fa86130a22149428c8baf1105048e6f8920a82333c143ad8d670ec61b7c2b58de1022a160c440411586ba0eea089c01111ea23bc076c193002d036e1ea83df1201021e008856b022a064c00b88e3001623fa00bc56b002d01fe05480c8803301d40648df10c5245844ca80ff0e8e4a8c00c85f70506184c30b88f10bc60b3c10080870ace1c1c05980db00fd021e008818d06761b44331808703da013200cc0751be203243a392a3132a)) (q (ReplayFast.packedGroup 6 0x7c00c801500620964014856b0022002c2f59003107e0b443b48f2722961d8435a86d10866063c0c8817d0a96080c359833900560aac7db8afd048200f430381b303962ebc354800707ba1982005c019054e002c95292cb006609642f491d71f2603ac45e400b802215ac00c8259000e18e4005875b1ace3734179854b0aa200dc462800f0b32481c45f4037802215ac31c87670cce1d9433287630e261b7c0c983df077a397c8ff84b30b420f041dd82d3048614441c983510186323c08a87868063007c00a8388803f00a400a80311142007c4ad90030ec61c4c37486df0cc61f5c3ed856b172a027c06c896901e6001c2b583d5075a05dc70583c106aa01b41208464806300a42b5801f002a01c401887950f2217a498891d70ec6027c36f86e90e26122445d800707aa0eb40bb8e0b00fe31e41e0835500da09040c78464806300a42b5801500e217ac12b8f21026604e404f801500e2007c014848900fe00c401b80ad034d00de00f807f091205cc6df812b0f2e310472a4031a0061d8435985eb035a0a0406f821301fd00a600a8012803f0054009801500e2007400f832f19e2056c0b3816f185a317c6798931165a064c0c78feb21ea21844bf89270cf233ac676800f052100868eb897e803f001c00a80710ad6007c0c983df0eb9007e2b586390ec61c4c36f872711a225fc424884d0bd2095c5708bd3009604dc2a88355003e28e48868a3f13de083c1b38e0b0782146c232401f90ae0d7481e87ba802b007c18d9175000e15b46f88015051e17740c983df095e1c6c38980290afa3a741e19064802b13f42e48007013e01bc08e80d10afd004e0018013002a008400383df094a00c40c98d1b03ce31d2018c4490b490086003801307be12940018021032643d46388ceb065e29fc038900b003900860018013000e16742df853e802b00540098003031a111c00383df0ada1554259871b0dbe1c4c014929917261c1200ac003002a004c252845708b20214223800706f60074038826f0042184423e8a6b012e022c34991f900520d743798c63165e342c20a81950a3e1472010c085048e2a2200ac021002612940018015003a01c416e84111d0500560018013094a008400383df063e13f4018861105c640042bf80d7002a0e7c6478692806300c40e4840914ed00c610382490382347c6638c8b02da09e45dc40298dbe1a4c95585548043000c2e4800700260f7c2d2844920963d6a009c0030bba001c009802101b211547ca87028043000c2ee801301b217242aa800707aa000c2ce82590a7e47d40ec870d0dbe2ea4574869306a2156403840138006004c1978003002616942e4859d04b200a429f813907fe3d3c35a80208053000c00980310d7200a2018c42f0b923cc4003855507aa00c424485a50dd21f4c0bb836906de02342bf8597006e43746ff820d047500de003855507aa3cc404e84bb00f100c625f8fd117dd00a600180218b921694304842f1f6e13f418f832317e9004e00185a50b3a001c010857f0c0a15541d683d500261f4c1ab8ac90dca1a4c2888a6b169213f2010c003000e34cc1b490010a22155404387d280270da41b78d330afd000e3a380290062171c2fd80130006010c87a802120da170a010c5fb0b8603dc87a8049006e001c7e88c71020e0084082806506ea1c046ff85fb0b8616d461a862902fe05dc5328b79104e1b9c20f85e5017900de87a8c011bfe3f443808c3118d605fc5be4031805243d401480030086004c00c8049000e15b47748d1b02a6161c018866b0cde114422781931a3e07ec5ea86db02ca090c61a80c3166500c607b81931d0d000e01480130006190433981ef0d9600c420481050892012460440318c82001c1ef80491a3611240f740038026000c3188029000e16fc2e140038032001c00182590c120ffc00383af01ee04e44c483191e9e1c4435a93188053004c02480070032000c96586bd005207bc2a0858707f200c424a8dfb018a14443be860c8063182412c84d50bda0cfc33680690dfa1d243738721089a112c35a808f1f862eac7ae4029a596004c03e8007075e000c00c85990c5200a47d487111c523e9c27c85f722fe23e424340298c1203dc050838a802745840094017875a0ebc2a040139dd2125c04d811a800f001c00b82b900320a9c0228059002600fc0814013802e004c2db80450062001c15c8019006e0a9c01480fd1cbe1b446ab8f5724161b5a02cc045006200dc00b80070572006403d84cf0dae3d5c363870f1ef9011600380171be20ae201bc017000e0ae401b8df1006100de18482eb027600dc01fc017002616dc00382b9032600a407e809b21ea046c24b80b90902076c6374037800e005c15c85990026034c01c806a8053001c00b82b9002600a46f880310b6e00641e584cf00860a9c07b8193083a43d47434029802e004c2db8007057201ec2678019079600c40cd848d0c3a132c01481108027005c00382b900ee37c496580310dae133c00c82a704b24a9407e804907fe18241c58f4f0bca1ad40098616802f005c00f8030805b0c7c0314017806e0044003801723aa26da00bc01701fa00dc30f8007007e02c4244856b0bd20fe489b8d6f0ec223f401688b104ae03547939307139500fe00b804501f9005e01b80070ff21ff400891d7136e03644df81931f36) (ReplayFast.packedGroup 6 0x6c4688a0d0bd63dfc35a86b11fd206b400c80d303160cbc056823a803700a400f871d0036396444c401b8006006c004401f802a009c00180090dda007c2ee85c30bf6171c0128738803f005400180090dda009c2f4802b003e25fc9028a0c803f004400180090dda015c8a1856f003d00ae00a8011004e249c4868ee71c19009e01380150052000c0048109003200b44bf88e70e3a2262014c0030012009c0b585c6804f0054001800905d60cbc0e940258ede0cfc0c286a6804317a401280211bf100965038821119500862b98006803f06144bb401b800605aa00cc0510461005e53f82548027061412a804c8013005c0048015002617740108a20802700642f480130eb225ac02b82551229006632085c30b8e006c5658361027217cc2fd85f924fe029418482f4802f005c00c86410012171c00d85f30b6a46ec7b5815d0bf5006e2e3813907f617fc31f85b480330064004801380261d64190896a803317a4004875912d6015c48a8047063e37e416e82db0072286c0d28034802f00542ee8a2123ae00244bf40138dba231423588988017017c09880030016184400980cd0c1e050454e8796802704c4009400b8262002c009c3a3080a117c25d8d2a80170064001805f0026005c0aa815902b6077c04c800b000d00660018131073e117c12f91f8802f000c30880cd03fa183c0988007166e02dc044820902ae054425b8d9d0012007424e808101ba00ba00ac00300271d1c03d801a801f2cdc003400d833208d2005cd0916720ee4690400980060022002c0e108b608e2001c0030076001c002800b002600bc00780030c8a0cbc95d87750cce1db46ab876f0d6e1dc438986e90ada003400a85030d121a3433885d30cf60e0470587d324620edc120836d040604d40484015802a13e432b862f1c1605dc7ae823f167500567bf86c10c6100360028013001e000c322832f0019004e0028003001e4aec3b786b70ee21ba4005828f028a001c0ce85f90bf6180c7db80ef013643d42da8a99011a05da002c003001e4aec3b786b70ee21c4c374800b0b0a004c20e80170ce613cc35086970a82180c7288fb701e2001c0478e0b0e0a1f4c12080048027000c005800f25761dbc35b80130ce61b2c20584f2802706f4003400f9f66005c0098627001613cc1858003001e4aec3ba86670ee21ba43b68d57076e150400a801f08aa1c4c00c401f82fe05dc003401986760b3c30d85110e0a001a00ac01700263ecc3138003001613cc185800f25761dd4333876d1aae190400a801d032614440428de50675004e001800f25761dd4333876d1aae1dbc35987710e261ba47d9800b005e036400e80850026064c19d82cf000e3f4c823401381b210742c280130b8e17e431d863d0b6a0edc17780cb000e026c87a8705011e382c5ef8d1a802f001c0de8002801f3ecc007401588d639f432085410a8a009a007c0030016003c28885850c9a1dc438980070e0a195c33486590c02048a009c5f91cfa171a007c0030016003c01780130c5e13e42798139014e001a009c00b001e000c017830b002a18c2007c00320021afc07380030016003c35f8dd70eda004c35f8945169216b2009c0030016003c35f8dd70eea199c1c087730d361db46ab872f0dd21b7c15385851e76004c318866b1ab239f41018205026a172c1fe865b0cba001c33a867f0d1e03e400b86d50312090c1208a4d012619841ac83be802f05fc0bb86588027000c35f800b0026003a00ac0070bb606f431340138dd2001c0918b710cd1003e2c2862f09f2378c14f876f0e5e1be480084e3001e122c9708656801f138c27c85f50c26195c2238ae28017003c00582c900160b7c18f825b1dee0892007c00b04b60c7c2fb80030b0a003c53f864d0ee21c4c16f8ef70c2a144400386c50e0a1e3424880bb0a81003e00185850c9a1dc4393831f0146002c12d82df1f22029477b82cd035a071c11686ef0a261414243836f0921003606c80528017003400780030c8a004c1978007001615a426a92bb0ee20c7c2c28621002e1c9400e804105da30b2006c0030c8a004c197831f00a6122403f80d900820032009c0070026002c289851100061bb400f400f8026002c289851100064aec3b68ded063e191400a801d00a60cbc55f86ed003204cc0074015800e004c00585130a2229ac00192bb0ee20c7c00a828f003f00640de860c8033009478040158e261c9c0a186691f86382c89187f28017001c00180130a2229ac026860325761dbc35b87710e260c7c2fb8645037a1254376832f08e6096400a823f0216071c00582ac802b382c248401380064aec3b88713063e004c11f80150e7e001c3828490802b001c00192f52575004e001878d0ada001a007c0b5230e1832005c2cf0c29000e0078df100160044001400b86f2002a007c00f0152002a007c00b001e0f4400c8015047a007c009862d060a3c0404f80c904ea0aa200fc31f003a01cc54483350c22364200cc0150016001c009807f04ba027c780831502662e142758692802b177400783d90aa9003e00785dd0016001c00986ed0806027a007c00f01b2027c0058007002615b41d78f010266460c38686df07760d7418a8692801f001c2d2800b0bee004c3168317060a027c6a787110d3a45d40278f010b9229cc21781331a92302c0c680828017))) (q (q (ReplayFast.packedGroup 4 0x665cc81eb1d11005e2d980171a56123c00c85d524aa43cc43c4019802a34ac24790bb002e004c001814100320154119836308ea0e1200cc0b303c5005e009800303fe005c030806501c202547df861b14d2155a00bd0bb03fe446c0098fbf0aae29a430d86431d21004e8598008802318ac2ea84011539002624c800780060424004862b0022001c35385f5025e0a343094007800600640048017002a00442fc80030032002490f85c704ae17bc36e85dd02ba17cc2ff85890c7618f46fa8d590b9e417c3b8876d026e04d439086cf0dd2355c1c082f1000e16d41018fc307fa361c0d7865b0a2a03d2008c0130ade000c00480110c5605a400383ab1be6215c1ae87630a221b7c8db80228027005400c80030012004c200815d0c5605a400383b5076615cc1a085e90bea28e46fc8a3280270054009801b11a2000c00c8009243e25fc12b85eb141a057451f86050022043a00dc0150026004400c8003001218ac084890507ee17a40038df30ec21bc400d8a3923da215a00dc62b01ca0d142b2401380220064153800300361db43318e790026000c004801b0eda198c117801902ba487c01088988037000c00c815d1c1a488200cc01500060024013801f00520064493890d110e20840b588e6803300540148011003e009c00180090212) (ReplayFast.packedGroup 3 0xc07181ab04c62a9a00dc003000e00240c9862b02d211bc63c40198006068200bc003021206e200ac01506ed004e00a84a08023005424f40099a5600240a780110a1e0024695816702c2053c0b28cf30456217c57c4011802634ac0018017029e13b409081e5091e004424240179a56123c0098d2b19e6001c29980030282049400881010f8a036c0ad90c700323382009c013002d006600a848f06c610041bb802e802f005c001801b053a006200dd0bb002e34ac0018141003e175421e839707da02fc00d401f8c2e29cc0868a75091d006e00185d50bee10f400d855b028e0d2200dcd2b091e14dc24283630441)) (q (ReplayFast.packedGroup 2 0x3a42004c007000607cc1148239052e0002003c00700220022003c003000e18ac00480130326100400c800f0bee29fc02e801514e6068c05781f518bd003e00c8017003600740a6816702c601d42d9800e803b000c071812d0012004c200862b000e00740dd801f248a000c03382631e7e1374873824a803f) (q (ReplayFast.packedGroup 1 0xc0048005001a002c0ef81d10001003600180070472003406781a2801b001c001800d03e50026003845d0006001c0cb81f3045208e40048297039e) (ReplayFast.packedGroup 0 0xc00380fb000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27536 : (runProg 6 (evenMask 217) (s27536,get4 s27536 0) p27536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h46 h47 h64 h78 h86 h87 h96 h102 h103 h106 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u85 := (R u117 (R u87 (R u86 Z1053 86) 87) 117)
  have good : Claims4 f s27536 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4520 u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1016 68),Z5792,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2121 121),Z7278,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3011 57)⟩,⟨⟨Z228,(R Z5316 u103 103),Z228,Z228⟩,⟨Z1313,(R (R Z6230 u64 64) u128 128),Z1313,Z1313⟩,⟨Z2345,Z7502,Z2345,Z2345⟩,Z3412⟩,⟨⟨(R Z541 u79 79),(R Z5457 u103 103),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1495 u85 85),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2634,(R (R Z7807 u64 64) u128 128),Z2634,Z2634⟩,Z3727⟩,⟨⟨(R u15 Z710 15),Z5572,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1822 4),(R (R Z7026 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2806,Z4280⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 (R Z1126 u85 85) 86),Z5822,(R u86 (R Z1126 u85 85) 86),(R u86 (R Z1126 u85 85) 86)⟩,⟨Z2198,(R (R Z7319 u64 64) u128 128),Z2198,Z2198⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z345 4),Z5339,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1338,Z6350,Z1338,Z1338⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z7639 u46 46),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3489⟩,⟨⟨(R u68 Z577 68),Z5488,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u86 Z1544 86),Z6823,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R Z2692 u60 60),(R (R (R Z7841 u47 47) u64 64) u128 128),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3775⟩,⟨⟨(R u1 Z817 1),(R (R Z5662 u102 102) u103 103),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1860 68),Z7107,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2880 u64 64),(R Z4328 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4660,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1200 32),Z5848,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2239 u123 123),Z7412,(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R Z3208 u128 128)⟩,⟨⟨Z384,Z5388,Z384,Z384⟩,⟨Z1378,Z6454,Z1378,Z1378⟩,⟨Z2491,(R Z7708 u46 46),Z2491,Z2491⟩,Z3591⟩,⟨⟨(R u78 Z633 78),(R Z5525 u102 102),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u1 Z1663 1),Z6906,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2722 53),Z3829⟩,⟨⟨(R u86 Z903 86),(R Z5694 u102 102),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1948 u46 46),Z7176,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z2918 57),(R Z4378 u103 103)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4702,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1271 121),Z6042,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,(R Z7464 u46 46),Z2295,Z2295⟩,Z3323⟩,⟨⟨(R u42 Z450 42),(R Z5419 u102 102),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u124 Z1429 124),(R Z6594 u31 31),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2560,(R (R (R Z7767 u47 47) u64 64) u128 128),Z2560,Z2560⟩,Z3677⟩,⟨⟨(R u78 Z691 78),Z5553,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6943 u47 47),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u117 Z2744 117),Z3876⟩,⟨⟨(R u4 Z980 4),(R Z5728 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2045,Z7220,Z2045,Z2045⟩,(R u121 Z2944 121),(R Z4479 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4536 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1114 86),Z5798,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u121 Z2128 121),(R (R Z7286 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z5321,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1319,Z6270,Z1319,Z1319⟩,⟨(R u78 Z2378 78),(R (R (R Z7538 u31 31) u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3418⟩,⟨⟨(R u4 Z548 4),(R Z5462 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1500,(R (R Z6712 u64 64) u128 128),Z1500,Z1500⟩,⟨(R Z2660 u123 123),(R (R (R Z7816 u47 47) u64 64) u128 128),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3735⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z5577,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u4 Z1831 4),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2817 53),Z4296⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4628,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z1162 87),Z5830,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R Z2215 u47 47),(R (R Z7361 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z352 4),(R Z5356 u102 102),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1349,(R Z6386 u46 46),Z1349,Z1349⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z7651 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3498⟩,⟨⟨(R u68 Z586 68),Z5494,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1592,(R (R Z6847 u64 64) u128 128),Z1592,Z1592⟩,⟨Z2698,(R (R (R Z7847 u47 47) u64 64) u128 128),Z2698,Z2698⟩,Z3782⟩,⟨⟨(R u65 Z851 65),(R Z5675 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1865,Z7120,Z1865,Z1865⟩,Z2897,Z4346⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4669,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 (R u86 Z1211 86) 87),Z5856,(R u87 (R u86 Z1211 86) 87),(R u87 (R u86 Z1211 86) 87)⟩,⟨(R u42 Z2243 42),(R (R Z7433 u64 64) u128 128),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u1 Z398 1),Z5396,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1389 u123 123),Z6494,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2501 u128 128),(R Z7723 u46 46),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3596⟩,⟨⟨(R u78 Z679 78),(R Z5530 u102 102),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1698 65),(R Z6914 u47 47),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2728 53),Z3835⟩,⟨⟨(R Z938 u23 23),(R Z5700 u102 102),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1998 u47 47),(R Z7184 u46 46),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u57 Z2926 57),Z4398⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4713,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1279 121),(R (R Z6098 u64 64) u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2320 u46 46),(R (R Z7473 u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3341⟩,⟨⟨(R u78 Z472 78),Z5425,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1441 u96 96),(R (R Z6626 u64 64) u128 128),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2582,(R (R (R Z7781 u31 31) u64 64) u128 128),Z2582,Z2582⟩,Z3684⟩,⟨⟨(R u78 Z695 78),Z5558,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1765,(R (R Z6970 u64 64) u128 128),Z1765,Z1765⟩,(R u53 Z2754 53),Z3880⟩,⟨⟨(R u4 Z987 4),(R Z5733 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2076,Z7246,Z2076,Z2076⟩,(R u57 (R u42 Z2952 42) 57),(R Z4490 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4552 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1118 86),Z5806,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u42 Z2156 42),Z7295,(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u15 Z296 15),(R Z5328 u102 102),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1326,Z6302,Z1326,Z1326⟩,⟨Z2428,(R (R Z7577 u64 64) u128 128),Z2428,Z2428⟩,Z3427⟩,⟨⟨(R u4 Z557 4),Z5477,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1513 32),Z6734,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2666,(R (R Z7826 u64 64) u128 128),Z2666,Z2666⟩,Z3741⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5583,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u4 Z1837 4),Z7041,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2834 117),Z4309⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4641,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z1172 87),Z5837,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2222,Z7383,Z2222,Z2222⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u68 Z366 68),(R Z5362 u102 102),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1366 u31 31),Z6410,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z7677 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3564⟩,⟨⟨(R u68 Z592 68),Z5499,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1617 32),(R (R Z6868 u64 64) u128 128),(R u32 Z1617 32),(R u32 Z1617 32)⟩,Z2704,Z3791⟩,⟨⟨(R Z885 u22 22),(R Z5680 u102 102),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u53 Z1885 53),(R Z7133 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R Z2906 u128 128),Z4356⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4676,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1224 86),Z5864,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u42 Z2255 42),(R (R Z7443 u64 64) u128 128),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3257⟩,⟨⟨(R u65 Z422 65),Z5402,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1395 32),(R (R Z6532 u64 64) u128 128),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2505 u128 128),(R (R (R Z7740 u31 31) u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3615⟩,⟨⟨(R u78 Z683 78),(R Z5535 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1712,(R Z6923 u31 31),Z1712,Z1712⟩,(R u53 Z2735 53),Z3841⟩,⟨⟨(R u87 Z954 87),(R Z5707 u102 102),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z2030,Z7191,Z2030,Z2030⟩,(R u121 Z2931 121),Z4408⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4717,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1293,Z6130,Z1293,Z1293⟩,⟨Z2325,(R (R Z7478 u64 64) u128 128),Z2325,Z2325⟩,Z3355⟩,⟨⟨(R u15 Z499 15),(R Z5445 u102 102),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1469 u31 31),(R Z6661 u47 47),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2602,(R (R (R (R Z7793 u31 31) u46 46) u64 64) u128 128),Z2602,Z2602⟩,Z3710⟩,⟨⟨(R u78 Z699 78),Z5562,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1789,(R (R Z7006 u31 31) u47 47),Z1789,Z1789⟩,(R u53 Z2759 53),Z3884⟩,⟨⟨(R u68 Z1002 68),(R Z5741 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z2080 u102 102) u103 103),(R (R Z7261 u31 31) u46 46),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,(R u57 (R u42 Z2956 42) 57),(R Z4505 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4608,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1122 86),Z5816,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R (R u42 Z2161 42) u46 46),Z7302,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,(R u124 (R Z3102 u123 123) 124)⟩,⟨⟨(R u4 Z335 4),Z5333,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1331,Z6326,Z1331,Z1331⟩,⟨(R Z2448 u103 103),(R (R (R Z7604 u31 31) u64 64) u128 128),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3462⟩,⟨⟨(R u4 Z564 4),Z5483,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1533,(R (R Z6763 u64 64) u128 128),Z1533,Z1533⟩,⟨Z2672,(R (R Z7832 u64 64) u128 128),Z2672,Z2672⟩,Z3760⟩,⟨⟨(R u78 Z799 78),(R (R Z5656 u102 102) u103 103),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u68 Z1853 68),Z7077,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 (R u87 Z2847 87) 117),Z4314⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4645,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 (R Z1178 u85 85) 87),Z5842,(R u87 (R Z1178 u85 85) 87),(R u87 (R Z1178 u85 85) 87)⟩,⟨Z2230,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2230,Z2230⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u68 Z373 68),(R Z5371 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1370,Z6442,Z1370,Z1370⟩,⟨Z2484,(R (R Z7687 u64 64) u128 128),Z2484,Z2484⟩,Z3577⟩,⟨⟨(R u15 Z615 15),Z5508,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R (R Z6882 u47 47) u64 64) u128 128),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,(R u124 Z2709 124),Z3806⟩,⟨⟨(R u86 Z895 86),(R Z5687 u102 102),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1937,(R (R Z7162 u64 64) u128 128),Z1937,Z1937⟩,(R Z2910 u128 128),Z4364⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4690,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1248 57),Z5998,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u124 Z2278 124),(R (R Z7452 u64 64) u128 128),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u65 Z430 65),Z5410,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1418 u60 60),Z6562,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7758 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3642⟩,⟨⟨(R u78 Z687 78),(R Z5540 u103 103),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u42 Z1723 42),Z6935,(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R u117 Z2739 117),Z3868⟩,⟨⟨Z970,(R Z5723 u103 103),Z970,Z970⟩,⟨Z2038,(R (R Z7201 u64 64) u128 128),Z2038,Z2038⟩,(R u121 Z2939 121),Z4418⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4730,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1302,Z6194,Z1302,Z1302⟩,⟨Z2334,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2334,Z2334⟩,Z3375⟩,⟨⟨Z517,(R Z5450 u102 102),Z517,Z517⟩,⟨(R Z1473 u31 31),(R (R Z6686 u64 64) u128 128),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2610,(R Z7800 u47 47),Z2610,Z2610⟩,Z3719⟩,⟨⟨(R u78 Z703 78),Z5567,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1815,Z7016,Z1815,Z1815⟩,(R u117 (R u86 Z2783 86) 117),Z3914⟩,⟨⟨(R u68 Z1010 68),(R Z5748 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z7271 u64 64) u128 128),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u121 Z2977 121),(R Z4509 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4524 u103 103),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1041 53),Z5794,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 Z2123 121),(R Z7279 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3012 57)⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z5318,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1315,(R (R Z6232 u64 64) u128 128),Z1315,Z1315⟩,⟨Z2346,(R (R Z7511 u64 64) u128 128),Z2346,Z2346⟩,Z3413⟩,⟨⟨Z543,(R Z5458 u103 103),Z543,Z543⟩,⟨(R Z1497 u85 85),(R (R (R Z6706 u47 47) u64 64) u128 128),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2635,(R (R Z7811 u64 64) u128 128),Z2635,Z2635⟩,Z3729⟩,⟨⟨(R u15 Z716 15),Z5573,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1825 4),(R (R Z7030 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2807 53),Z4288⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4620,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 (R Z1127 u85 85) 86),Z5826,(R u86 (R Z1127 u85 85) 86),(R u86 (R Z1127 u85 85) 86)⟩,⟨(R Z2210 u47 47),(R (R Z7331 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z346 4),(R (R Z5352 u102 102) u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1339,Z6358,Z1339,Z1339⟩,⟨(R (R Z2453 u79 79) u103 103),Z7641,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3491⟩,⟨⟨(R u68 Z580 68),Z5490,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u78 Z1545 78),(R (R Z6828 u64 64) u128 128),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2693,(R (R Z7842 u64 64) u128 128),Z2693,Z2693⟩,Z3776⟩,⟨⟨(R u1 Z825 1),(R Z5672 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u68 Z1862 68),Z7108,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R Z2881 u64 64),Z4338⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4665,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 Z1202 32),Z5849,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2240 u123 123),(R (R Z7422 u64 64) u128 128),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3209⟩,⟨⟨Z387,Z5389,Z387,Z387⟩,⟨Z1379,(R Z6478 u46 46),Z1379,Z1379⟩,⟨Z2493,(R (R Z7711 u64 64) u128 128),Z2493,Z2493⟩,Z3593⟩,⟨⟨(R u78 Z634 78),(R Z5526 u102 102),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1689 65),(R Z6908 u31 31),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2724 53),Z3830⟩,⟨⟨(R u86 Z908 86),(R Z5696 u102 102),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1949 u46 46),Z7177,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z2920 57),(R Z4380 u103 103)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4704,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1274 121),Z6074,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z7467 u64 64) u128 128),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3331⟩,⟨⟨(R u42 Z456 42),(R Z5420 u103 103),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u124 Z1430 124),(R (R (R Z6598 u31 31) u64 64) u128 128),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2573,(R (R Z7768 u64 64) u128 128),Z2573,Z2573⟩,Z3680⟩,⟨⟨(R u78 Z692 78),Z5554,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1762 u106 106),(R (R Z6945 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2747 117),Z3877⟩,⟨⟨(R u4 Z982 4),(R Z5730 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2046,Z7227,Z2046,Z2046⟩,(R (R u121 Z2945 121) u123 123),(R Z4480 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4538 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1115 86),Z5800,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z2131 u106 106),(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z5322,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1320,(R Z6278 u46 46),Z1320,Z1320⟩,⟨(R u78 Z2384 78),(R (R Z7556 u64 64) u128 128),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3420⟩,⟨⟨(R u4 Z551 4),Z5473,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1501 32),Z6716,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2661 u123 123),(R (R Z7817 u64 64) u128 128),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3737⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z5579,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R u4 Z1833 4),(R (R Z7036 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2818 53),Z4300⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4632,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z1163 87),Z5831,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2216,(R (R Z7367 u31 31) u47 47),Z2216,Z2216⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z353 4),(R Z5357 u102 102),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1362 u31 31),Z6394,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R (R Z2476 u46 46) u47 47),(R (R (R Z7659 u31 31) u64 64) u128 128),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,Z3505⟩,⟨⟨(R u68 Z587 68),Z5495,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u87 Z1594 87),(R (R Z6852 u31 31) u46 46),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u124 Z2700 124),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3786⟩,⟨⟨(R Z859 u85 85),(R Z5676 u102 102),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1871,Z7123,Z1871,Z1871⟩,Z2898,Z4353⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4670,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 (R u86 Z1212 86) 87),Z5858,(R u87 (R u86 Z1212 86) 87),(R u87 (R u86 Z1212 86) 87)⟩,⟨(R u42 Z2244 42),Z7438,(R u42 Z2244 42),(R u42 Z2244 42)⟩,(R (R (R Z3234 u31 31) u47 47) u64 64)⟩,⟨⟨(R u65 Z415 65),Z5398,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1390 u123 123),(R Z6498 u31 31),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2502,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2502,Z2502⟩,Z3601⟩,⟨⟨(R u78 Z680 78),(R Z5531 u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1700 65),(R (R Z6916 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2729 53),Z3837⟩,⟨⟨(R Z940 u23 23),(R Z5701 u102 102),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z2001 u47 47),Z7186,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u57 Z2927 57),Z4400⟩⟩,⟨⟨⟨Z175,Z4714,Z175,Z175⟩,⟨(R u121 Z1280 121),(R (R Z6100 u64 64) u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2321 u47 47),Z7474,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3351⟩,⟨⟨(R u78 Z478 78),Z5427,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1447,(R (R Z6628 u64 64) u128 128),Z1447,Z1447⟩,⟨Z2585,(R (R (R Z7786 u31 31) u64 64) u128 128),Z2585,Z2585⟩,Z3686⟩,⟨⟨(R u78 Z696 78),Z5559,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1770,(R (R Z6981 u64 64) u128 128),Z1770,Z1770⟩,(R u53 Z2755 53),Z3881⟩,⟨⟨(R u4 Z989 4),(R Z5734 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z2077 u102 102) u103 103),(R (R Z7247 u64 64) u128 128),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,(R u57 Z2953 57),(R Z4494 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4590,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1119 86),Z5809,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R (R u42 Z2157 42) u46 46),Z7296,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩,⟨⟨(R Z304 u23 23),(R Z5329 u103 103),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1328,Z6306,Z1328,Z1328⟩,⟨Z2430,Z7586,Z2430,Z2430⟩,Z3433⟩,⟨⟨(R u4 Z560 4),Z5479,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1525 u14 14) u22 22),Z6740,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2667,(R (R Z7827 u46 46) u47 47),Z2667,Z2667⟩,Z3756⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5586,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u4 Z1838 4),Z7042,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 (R u87 Z2836 87) 117),Z4310⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4642,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z1175 87),Z5838,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2224,(R Z7385 u47 47),Z2224,Z2224⟩,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z367 68),(R Z5365 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1367 u31 31),Z6412,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7681 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3566⟩,⟨⟨Z599,Z5501,Z599,Z599⟩,⟨(R u32 Z1618 32),(R (R Z6873 u64 64) u128 128),(R u32 Z1618 32),(R u32 Z1618 32)⟩,Z2705,Z3794⟩,⟨⟨(R Z887 u22 22),(R Z5683 u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u117 Z1914 117),(R (R Z7136 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z2907 u128 128),Z4361⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4678,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1235,Z5865,Z1235,Z1235⟩,⟨(R Z2267 u60 60),(R Z7444 u31 31),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u65 Z424 65),Z5406,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1400 32),(R Z6534 u31 31),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2506 u128 128),(R Z7744 u46 46),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3618⟩,⟨⟨(R u78 Z684 78),(R Z5536 u103 103),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u42 Z1717 42),(R Z6928 u46 46),(R u42 Z1717 42),(R u42 Z1717 42)⟩,(R u53 Z2736 53),Z3854⟩,⟨⟨(R u87 Z956 87),(R Z5717 u103 103),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z2032,(R Z7193 u31 31),Z2032,Z2032⟩,(R u121 Z2932 121),Z4414⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4718,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1296,(R (R Z6166 u64 64) u128 128),Z1296,Z1296⟩,⟨Z2326,(R Z7479 u46 46),Z2326,Z2326⟩,Z3357⟩,⟨⟨(R u15 Z500 15),(R Z5446 u102 102),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1470 u31 31),(R (R Z6670 u64 64) u128 128),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2606,(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),Z2606,Z2606⟩,Z3712⟩,⟨⟨(R u78 Z700 78),Z5564,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1799,(R (R (R Z7008 u31 31) u64 64) u128 128),Z1799,Z1799⟩,(R u53 Z2761 53),Z3885⟩,⟨⟨(R u68 Z1004 68),(R Z5742 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2081 u103 103),(R (R Z7262 u31 31) u47 47),(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u124 (R u121 Z2973 121) 124),(R Z4506 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4613,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 (R Z1123 u85 85) 86),Z5818,(R u86 (R Z1123 u85 85) 86),(R u86 (R Z1123 u85 85) 86)⟩,⟨(R (R u42 Z2162 42) u46 46),(R Z7303 u46 46),(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨(R u4 Z339 4),Z5334,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1335,(R Z6334 u46 46),Z1335,Z1335⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z7622 u64 64) u128 128),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3465⟩,⟨⟨(R u4 Z566 4),Z5484,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6781,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2673,(R (R Z7836 u64 64) u128 128),Z2673,Z2673⟩,Z3761⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5657 u102 102) u103 103),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u68 Z1854 68),(R Z7078 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2859,(R Z4322 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4647,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 (R Z1179 u85 85) 87),Z5843,(R u87 (R Z1179 u85 85) 87),(R u87 (R Z1179 u85 85) 87)⟩,⟨Z2233,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2233,Z2233⟩,(R Z3205 u128 128)⟩,⟨⟨(R u68 Z377 68),(R Z5372 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1372,(R (R Z6446 u64 64) u128 128),Z1372,Z1372⟩,⟨Z2485,Z7691,Z2485,Z2485⟩,Z3579⟩,⟨⟨(R Z624 u14 14),(R (R Z5521 u102 102) u103 103),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z6883 u64 64) u128 128),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,(R u124 Z2710 124),Z3823⟩,⟨⟨(R u86 Z897 86),(R Z5689 u102 102),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1945 u46 46),(R (R Z7167 u46 46) u47 47),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R Z2911 u128 128),Z4366⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4691,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1265 121),(R (R Z6026 u64 64) u128 128),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u124 Z2285 124),(R (R Z7457 u31 31) u46 46),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3317⟩,⟨⟨(R u65 Z431 65),Z5413,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1422,Z6564,Z1422,Z1422⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7759 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3671⟩,⟨⟨(R u78 Z688 78),(R Z5541 u103 103),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u42 Z1726 42),(R Z6937 u31 31),(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R u117 Z2740 117),Z3873⟩,⟨⟨(R u4 Z973 4),(R Z5725 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2039,Z7203,Z2039,Z2039⟩,(R u121 Z2940 121),Z4419⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4731,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1305,(R Z6198 u31 31),Z1305,Z1305⟩,⟨Z2336,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2336,Z2336⟩,Z3376⟩,⟨⟨Z529,(R Z5452 u102 102),Z529,Z529⟩,⟨Z1474,(R (R Z6688 u64 64) u128 128),Z1474,Z1474⟩,⟨Z2611,Z7801,Z2611,Z2611⟩,Z3721⟩,⟨⟨(R u78 Z704 78),Z5568,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1816 u103 103),(R (R Z7021 u64 64) u128 128),(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u117 Z2784 117),Z4260⟩,⟨⟨(R u68 Z1012 68),(R Z5749 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z7274 u46 46),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u121 Z2979 121),(R Z4510 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4528 u103 103),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1043 53),Z5795,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u121 Z2125 121),(R Z7280 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z250 u14 14),Z5319,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1316,Z6234,Z1316,Z1316⟩,⟨Z2347,Z7514,Z2347,Z2347⟩,Z3415⟩,⟨⟨(R Z544 u79 79),(R Z5459 u103 103),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1498 u85 85),(R (R (R Z6708 u47 47) u64 64) u128 128),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2639,(R (R Z7812 u46 46) u47 47),Z2639,Z2639⟩,Z3732⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z5575,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R u4 Z1827 4),(R (R Z7031 u46 46) u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2808 53),Z4290⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4622,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1160 87),Z5827,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R Z2212 u47 47),(R (R Z7342 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z347 4),(R Z5354 u102 102),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1340,Z6362,Z1340,Z1340⟩,⟨Z2454,(R (R Z7642 u64 64) u128 128),Z2454,Z2454⟩,Z3493⟩,⟨⟨(R u68 Z581 68),Z5492,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6831,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u124 Z2694 124),(R (R Z7843 u46 46) u47 47),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3778⟩,⟨⟨(R u65 Z840 65),(R Z5673 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1863 68),(R (R Z7117 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R Z2883 u64 64),Z4342⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4666,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1205 u22 22) u23 23),Z5852,(R (R Z1205 u22 22) u23 23),(R (R Z1205 u22 22) u23 23)⟩,⟨(R Z2241 u123 123),Z7428,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3211⟩,⟨⟨(R u1 Z389 1),Z5390,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,(R (R Z6490 u64 64) u128 128),Z1381,Z1381⟩,⟨Z2495,(R Z7720 u47 47),Z2495,Z2495⟩,Z3594⟩,⟨⟨(R u78 Z635 78),(R Z5527 u102 102),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1692 65),Z6910,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2725 53),Z3831⟩,⟨⟨Z914,(R Z5697 u102 102),Z914,Z914⟩,⟨(R Z1950 u46 46),(R Z7179 u31 31),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u57 Z2921 57),Z4390⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4706,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1276 121),Z6077,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7470 u46 46),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3337⟩,⟨⟨(R Z461 u14 14),Z5423,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u124 Z1435 124),(R (R (R Z6600 u31 31) u64 64) u128 128),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2576,(R (R Z7773 u31 31) u47 47),Z2576,Z2576⟩,Z3682⟩,⟨⟨(R u78 Z693 78),Z5555,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z6958 u64 64) u128 128),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u117 (R Z2752 u85 85) 117),Z3878⟩,⟨⟨(R u4 Z984 4),(R Z5731 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2052,(R (R Z7237 u64 64) u128 128),Z2052,Z2052⟩,Z2946,(R Z4484 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4540 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1116 86),Z5801,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u42 Z2145 42),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u124 Z3093 124)⟩,⟨⟨Z281,Z5323,Z281,Z281⟩,⟨Z1322,(R (R Z6290 u64 64) u128 128),Z1322,Z1322⟩,⟨(R u78 Z2390 78),Z7567,(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3422⟩,⟨⟨(R u4 Z554 4),Z5474,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1504 32),Z6725,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2663 u123 123),(R Z7820 u47 47),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3738⟩,⟨⟨Z758,Z5580,Z758,Z758⟩,⟨(R u4 Z1834 4),Z7037,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2820 53),Z4306⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4634,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z1164 87),Z5833,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2219,(R (R (R Z7369 u31 31) u64 64) u128 128),Z2219,Z2219⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z361 68),(R Z5359 u102 102),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1363 u31 31),(R (R Z6398 u64 64) u128 128),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z7666 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3547⟩,⟨⟨(R u68 Z589 68),Z5497,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u87 Z1597 87),(R (R (R Z6855 u31 31) u64 64) u128 128),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u124 Z2701 124),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3787⟩,⟨⟨Z864,(R Z5678 u102 102),Z864,Z864⟩,⟨(R u53 Z1874 53),(R Z7124 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2901,Z4354⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4671,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1218 87),Z5859,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u42 Z2246 42),Z7439,(R u42 Z2246 42),(R u42 Z2246 42)⟩,(R (R (R Z3235 u31 31) u47 47) u64 64)⟩,⟨⟨(R u65 Z418 65),Z5399,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1391 u123 123),(R Z6518 u46 46),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2503 u128 128),(R (R (R Z7731 u47 47) u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3613⟩,⟨⟨(R u78 Z681 78),(R Z5533 u103 103),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u65 Z1703 65),Z6920,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2731 53),Z3839⟩,⟨⟨(R u87 Z948 87),(R Z5703 u102 102),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R Z2002 u47 47),(R (R Z7187 u64 64) u128 128),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u57 Z2928 57),Z4404⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4715,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1282,Z6114,Z1282,Z1282⟩,⟨Z2322,(R Z7475 u46 46),Z2322,Z2322⟩,Z3352⟩,⟨⟨(R Z490 u106 106),Z5429,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1455,(R (R Z6650 u64 64) u128 128),Z1455,Z1455⟩,⟨Z2599,(R (R (R Z7790 u31 31) u64 64) u128 128),Z2599,Z2599⟩,Z3690⟩,⟨⟨(R u78 Z697 78),Z5560,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1776,(R (R Z6991 u64 64) u128 128),Z1776,Z1776⟩,(R u53 Z2756 53),Z3882⟩,⟨⟨(R u4 Z990 4),(R Z5736 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z2078 u102 102) u103 103),(R (R Z7256 u64 64) u128 128),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,(R u57 (R u42 Z2954 42) 57),(R Z4496 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4592,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1120 86),Z5812,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R (R u42 Z2158 42) u46 46),(R Z7298 u31 31),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z5331,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1329,Z6310,Z1329,Z1329⟩,⟨Z2433,(R (R Z7587 u64 64) u128 128),Z2433,Z2433⟩,Z3441⟩,⟨⟨(R u4 Z561 4),Z5481,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u86 Z1531 86),Z6758,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2669,(R (R (R Z7829 u46 46) u64 64) u128 128),Z2669,Z2669⟩,Z3758⟩,⟨⟨(R u32 Z777 32),(R (R Z5654 u102 102) u103 103),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u68 Z1848 68),Z7053,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2843 117),Z4311⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4643,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 (R Z1176 u85 85) 87),Z5839,(R u87 (R Z1176 u85 85) 87),(R u87 (R Z1176 u85 85) 87)⟩,⟨Z2226,(R (R Z7387 u64 64) u128 128),Z2226,Z2226⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u68 Z371 68),(R Z5366 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1368,(R Z6414 u31 31),Z1368,Z1368⟩,⟨Z2481,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2481,Z2481⟩,Z3574⟩,⟨⟨(R u15 Z611 15),Z5504,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u32 Z1620 32),(R (R Z6877 u64 64) u128 128),(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u124 Z2706 124),Z3803⟩,⟨⟨(R Z889 u22 22),(R Z5685 u102 102),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u117 Z1917 117),(R (R Z7141 u31 31) u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2908,Z4362⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4686,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1239 57),Z5868,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u124 Z2274 124),Z7447,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u65 Z427 65),Z5407,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1405 32),Z6544,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7747 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3619⟩,⟨⟨(R u78 Z685 78),(R Z5537 u103 103),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1718,(R (R Z6931 u64 64) u128 128),Z1718,Z1718⟩,(R u117 Z2737 117),Z3861⟩,⟨⟨(R u87 Z961 87),(R Z5718 u103 103),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2033,(R Z7198 u46 46),Z2033,Z2033⟩,(R u121 Z2933 121),Z4416⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4719,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1299,(R (R Z6168 u64 64) u128 128),Z1299,Z1299⟩,⟨Z2328,(R (R Z7482 u64 64) u128 128),Z2328,Z2328⟩,Z3372⟩,⟨⟨(R u15 Z505 15),(R Z5447 u102 102),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R Z1471 u31 31),(R (R Z6672 u64 64) u128 128),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2607,(R (R (R Z7796 u31 31) u64 64) u128 128),Z2607,Z2607⟩,Z3716⟩,⟨⟨(R u78 Z701 78),Z5565,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1813 u103 103),(R Z7012 u46 46),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u117 Z2780 117),Z3886⟩,⟨⟨(R u68 Z1006 68),(R Z5743 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2082 u102 102),(R (R (R Z7264 u31 31) u64 64) u128 128),(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R u124 (R u121 Z2974 121) 124),(R Z4507 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4614,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 (R Z1124 u85 85) 86),Z5819,(R u86 (R Z1124 u85 85) 86),(R u86 (R Z1124 u85 85) 86)⟩,⟨Z2189,(R Z7304 u47 47),Z2189,Z2189⟩,Z3105⟩,⟨⟨(R u4 Z340 4),Z5336,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1336,(R (R Z6346 u64 64) u128 128),Z1336,Z1336⟩,⟨(R Z2450 u79 79),Z7633,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3467⟩,⟨⟨Z569,Z5486,Z569,Z569⟩,⟨(R u78 Z1536 78),Z6787,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2678,(R (R Z7837 u46 46) u47 47),Z2678,Z2678⟩,Z3762⟩,⟨⟨Z811,(R (R Z5659 u102 102) u103 103),Z811,Z811⟩,⟨(R u68 Z1857 68),(R (R Z7081 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2865,(R Z4324 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4648,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 (R Z1181 u85 85) 87),Z5845,(R u87 (R Z1181 u85 85) 87),(R u87 (R Z1181 u85 85) 87)⟩,⟨(R Z2236 u123 123),(R (R Z7397 u64 64) u128 128),(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u68 Z378 68),Z5382,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1373,(R (R Z6448 u64 64) u128 128),Z1373,Z1373⟩,⟨Z2487,(R (R Z7696 u64 64) u128 128),Z2487,Z2487⟩,Z3585⟩,⟨⟨(R u78 Z631 78),(R Z5523 u102 102),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z6900 u64 64) u128 128),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,Z2715,Z3826⟩,⟨⟨Z899,(R Z5691 u102 102),Z899,Z899⟩,⟨(R Z1946 u46 46),(R (R (R Z7169 u46 46) u64 64) u128 128),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u57 Z2914 57),(R Z4374 u102 102)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4692,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1268 121),(R (R Z6028 u64 64) u128 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u124 Z2287 124),(R (R Z7458 u31 31) u47 47),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3319⟩,⟨⟨Z436,Z5414,Z436,Z436⟩,⟨Z1423,(R (R Z6566 u64 64) u128 128),Z1423,Z1423⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7762 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3674⟩,⟨⟨(R u78 Z689 78),Z5551,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u42 Z1729 42),Z6940,(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u117 Z2742 117),Z3874⟩,⟨⟨(R u4 Z976 4),(R Z5726 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2042,Z7215,Z2042,Z2042⟩,(R u121 Z2942 121),(R (R Z4472 u102 102) u103 103)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4732,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1310,Z6206,Z1310,Z1310⟩,⟨Z2342,(R (R Z7488 u64 64) u128 128),Z2342,Z2342⟩,Z3382⟩,⟨⟨Z535,(R Z5453 u102 102),Z535,Z535⟩,⟨Z1476,(R Z6694 u46 46),Z1476,Z1476⟩,⟨Z2613,(R (R Z7802 u64 64) u128 128),Z2613,Z2613⟩,Z3722⟩,⟨⟨(R u15 Z706 15),Z5570,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1817 u103 103),Z7022,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u117 (R u86 Z2786 86) 117),(R Z4268 u102 102)⟩,⟨⟨(R u68 Z1013 68),(R Z5752 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z7275 u47 47),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,(R u121 Z2981 121),(R Z4511 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4532 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1113 86),Z5797,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u121 Z2126 121),(R (R Z7282 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3014 57)⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z5320,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1317,Z6262,Z1317,Z1317⟩,⟨Z2377,(R (R Z7530 u64 64) u128 128),Z2377,Z2377⟩,Z3417⟩,⟨⟨(R Z545 u79 79),(R Z5460 u103 103),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1499 u85 85),(R (R Z6710 u64 64) u128 128),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2649,(R (R (R Z7814 u46 46) u64 64) u128 128),Z2649,Z2649⟩,Z3733⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z5576,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u4 Z1828 4),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2809 53),Z4291⟩⟩,⟨⟨⟨Z35,Z4624,Z35,Z35⟩,⟨(R u87 Z1161 87),Z5828,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z2214 u47 47),(R (R Z7352 u64 64) u128 128),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z351 4),(R Z5355 u102 102),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1341,Z6370,Z1341,Z1341⟩,⟨Z2472,Z7646,Z2472,Z2472⟩,Z3495⟩,⟨⟨(R u68 Z583 68),Z5493,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u87 Z1590 87),(R (R Z6838 u64 64) u128 128),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u124 Z2697 124),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3780⟩,⟨⟨(R u65 Z845 65),(R Z5674 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1864 68),Z7118,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2891,Z4344⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4667,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 (R u86 Z1209 86) 87),Z5855,(R u87 (R u86 Z1209 86) 87),(R u87 (R u86 Z1209 86) 87)⟩,⟨Z2242,(R Z7430 u46 46),Z2242,Z2242⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u1 Z392 1),Z5395,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,(R (R Z6492 u64 64) u128 128),Z1384,Z1384⟩,⟨Z2498,(R (R Z7722 u64 64) u128 128),Z2498,Z2498⟩,Z3595⟩,⟨⟨(R Z651 u79 79),(R Z5528 u102 102),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1694 65),(R Z6913 u46 46),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2726 53),Z3833⟩,⟨⟨Z917,(R Z5698 u102 102),Z917,Z917⟩,⟨Z1984,Z7180,Z1984,Z1984⟩,(R u57 Z2922 57),Z4394⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4708,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1277 121),Z6078,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z7471 u47 47),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3339⟩,⟨⟨(R u78 Z467 78),Z5424,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u124 Z1436 124),(R Z6614 u46 46),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2581,(R (R (R Z7775 u31 31) u64 64) u128 128),Z2581,Z2581⟩,Z3683⟩,⟨⟨(R u78 Z694 78),Z5557,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R (R Z1764 u102 102) u106 106),Z6964,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,Z2753,Z3879⟩,⟨⟨(R u4 Z986 4),(R Z5732 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2073,Z7242,Z2073,Z2073⟩,(R u57 Z2951 57),(R Z4488 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4548 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1117 86),Z5805,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u42 Z2151 42),(R (R Z7292 u64 64) u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u15 Z290 15),Z5325,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1325,(R (R Z6292 u64 64) u128 128),Z1325,Z1325⟩,⟨(R (R Z2395 u102 102) u106 106),Z7576,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3424⟩,⟨⟨(R u4 Z555 4),Z5475,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1507,(R (R Z6730 u64 64) u128 128),Z1507,Z1507⟩,⟨(R Z2665 u123 123),(R (R Z7822 u64 64) u128 128),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3739⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5582,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u4 Z1836 4),Z7038,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2833 117),Z4308⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4636,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z1165 87),Z5834,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2220,(R (R Z7382 u64 64) u128 128),Z2220,Z2220⟩,Z3158⟩,⟨⟨(R u68 Z365 68),(R Z5361 u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1364 u31 31),(R (R Z6400 u64 64) u128 128),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z7672 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3550⟩,⟨⟨(R u68 Z590 68),Z5498,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z6862 u64 64) u128 128),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u124 Z2703 124),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3789⟩,⟨⟨Z879,(R Z5679 u102 102),Z879,Z879⟩,⟨(R u53 Z1879 53),Z7126,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2904,Z4355⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4672,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1221 86),Z5862,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u42 Z2253 42),(R Z7440 u46 46),(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R (R Z3237 u31 31) u47 47)⟩,⟨⟨(R u65 Z421 65),Z5401,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,(R (R Z6530 u64 64) u128 128),Z1394,Z1394⟩,⟨(R Z2504 u128 128),(R (R Z7737 u31 31) u46 46),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3614⟩,⟨⟨(R u78 Z682 78),(R Z5534 u103 103),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1706,Z6921,Z1706,Z1706⟩,(R u53 Z2732 53),Z3840⟩,⟨⟨(R u87 Z950 87),(R Z5704 u102 102),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R Z2003 u47 47),Z7190,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u57 Z2929 57),Z4406⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4716,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1288,Z6126,Z1288,Z1288⟩,⟨Z2323,(R Z7476 u47 47),Z2323,Z2323⟩,Z3353⟩,⟨⟨Z493,(R (R Z5443 u102 102) u103 103),Z493,Z493⟩,⟨Z1464,(R (R Z6652 u64 64) u128 128),Z1464,Z1464⟩,⟨Z2601,(R (R (R Z7791 u31 31) u46 46) u47 47),Z2601,Z2601⟩,Z3707⟩,⟨⟨(R u78 Z698 78),Z5561,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1782,(R (R Z7000 u64 64) u128 128),Z1782,Z1782⟩,(R u53 Z2758 53),Z3883⟩,⟨⟨(R u68 Z999 68),(R Z5737 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z7259 u31 31),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,(R u57 Z2955 57),(R Z4498 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4594,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1121 86),Z5813,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R (R u42 Z2159 42) u46 46),Z7299,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩,⟨⟨Z334,Z5332,Z334,Z334⟩,⟨Z1330,Z6318,Z1330,Z1330⟩,⟨Z2439,(R (R Z7596 u64 64) u128 128),Z2439,Z2439⟩,Z3460⟩,⟨⟨(R u4 Z563 4),Z5482,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u78 Z1532 78),Z6762,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2670,(R (R (R Z7831 u47 47) u64 64) u128 128),Z2670,Z2670⟩,Z3759⟩,⟨⟨(R u78 Z797 78),(R (R Z5655 u102 102) u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u68 Z1851 68),Z7071,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 (R u87 Z2845 87) 117),Z4312⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4644,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 (R Z1177 u85 85) 87),Z5841,(R u87 (R Z1177 u85 85) 87),(R u87 (R Z1177 u85 85) 87)⟩,⟨Z2228,(R (R Z7391 u64 64) u128 128),Z2228,Z2228⟩,(R Z3183 u46 46)⟩,⟨⟨(R u68 Z372 68),(R Z5369 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1369,Z6422,Z1369,Z1369⟩,⟨Z2482,(R (R (R Z7686 u47 47) u64 64) u128 128),Z2482,Z2482⟩,Z3575⟩,⟨⟨(R u15 Z613 15),Z5505,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u32 Z1623 32),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u124 Z2707 124),Z3805⟩,⟨⟨(R Z890 u22 22),(R Z5686 u102 102),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R (R Z7144 u31 31) u64 64) u128 128),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,(R Z2909 u128 128),Z4363⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4688,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1242 57),Z5871,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u124 Z2276 124),(R Z7449 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u65 Z428 65),Z5408,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1406 32),(R Z6554 u46 46),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7753 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3620⟩,⟨⟨(R u78 Z686 78),(R Z5538 u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u42 Z1720 42),Z6934,(R u42 Z1720 42),(R u42 Z1720 42)⟩,(R u117 Z2738 117),Z3866⟩,⟨⟨Z967,(R Z5721 u103 103),Z967,Z967⟩,⟨Z2034,(R Z7199 u47 47),Z2034,Z2034⟩,(R u121 Z2934 121),Z4417⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4720,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1300,Z6174,Z1300,Z1300⟩,⟨Z2332,(R (R Z7483 u46 46) u47 47),Z2332,Z2332⟩,Z3373⟩,⟨⟨(R u15 Z512 15),(R Z5448 u102 102),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1472,(R Z6673 u46 46),Z1472,Z1472⟩,⟨Z2608,(R Z7799 u46 46),Z2608,Z2608⟩,Z3718⟩,⟨⟨(R u78 Z702 78),Z5566,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1814 u103 103),(R (R Z7015 u64 64) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u117 Z2781 117),Z3910⟩,⟨⟨(R u68 Z1008 68),(R Z5745 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2083,(R Z7268 u46 46),Z2083,Z2083⟩,(R u124 (R u121 Z2976 121) 124),(R Z4508 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 (R Z1125 u85 85) 86),Z5821,(R u86 (R Z1125 u85 85) 86),(R u86 (R Z1125 u85 85) 86)⟩,⟨Z2191,(R (R Z7306 u64 64) u128 128),Z2191,Z2191⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z341 4),Z5338,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1337,(R (R Z6348 u64 64) u128 128),Z1337,Z1337⟩,⟨(R (R Z2451 u79 79) u103 103),Z7637,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3488⟩,⟨⟨(R u68 Z574 68),Z5487,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R (R Z6792 u64 64) u128 128),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2679,(R (R (R Z7839 u46 46) u64 64) u128 128),Z2679,Z2679⟩,Z3763⟩,⟨⟨(R u1 Z814 1),(R (R Z5661 u102 102) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1859 68),Z7084,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2878,(R Z4326 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4652,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1182,Z5846,Z1182,Z1182⟩,⟨(R Z2238 u123 123),(R (R Z7410 u64 64) u128 128),(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u68 Z379 68),Z5383,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1375,Z6450,Z1375,Z1375⟩,⟨Z2489,(R (R (R Z7704 u31 31) u64 64) u128 128),Z2489,Z2489⟩,Z3589⟩,⟨⟨(R u78 Z632 78),(R Z5524 u102 102),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z6905,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,(R u53 Z2721 53),Z3827⟩,⟨⟨(R u86 Z901 86),(R Z5692 u102 102),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1947,(R (R (R Z7171 u47 47) u64 64) u128 128),Z1947,Z1947⟩,(R u57 Z2917 57),(R Z4376 u102 102)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4694,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1270 121),Z6034,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2290 u106 106),(R (R (R Z7460 u31 31) u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3321⟩,⟨⟨Z440,Z5417,Z440,Z440⟩,⟨(R u124 Z1424 124),(R (R Z6568 u64 64) u128 128),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3675⟩,⟨⟨(R u78 Z690 78),Z5552,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1741,(R Z6942 u46 46),Z1741,Z1741⟩,(R u117 Z2743 117),Z3875⟩,⟨⟨(R u4 Z978 4),(R Z5727 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2044,Z7216,Z2044,Z2044⟩,(R u121 Z2943 121),(R Z4477 u102 102)⟩⟩,⟨⟨⟨(R Z225 u85 85),(R Z5315 u102 102),(R Z225 u85 85),(R Z225 u85 85)⟩,⟨Z1311,(R Z6218 u46 46),Z1311,Z1311⟩,⟨Z2344,Z7501,Z2344,Z2344⟩,Z3384⟩,⟨⟨(R Z540 u79 79),(R Z5456 u103 103),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1485,(R (R (R Z6698 u46 46) u64 64) u128 128),Z1485,Z1485⟩,⟨Z2623,(R Z7804 u46 46),Z2623,Z2623⟩,Z3724⟩,⟨⟨(R u15 Z707 15),Z5571,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1818,(R Z7023 u46 46),Z1818,Z1818⟩,(R u117 (R u86 Z2788 86) 117),(R Z4272 u103 103)⟩,⟨⟨(R u68 Z1015 68),Z5790,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2095 57),(R (R Z7277 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3010 57),(R Z4512 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27536 ok27536)
