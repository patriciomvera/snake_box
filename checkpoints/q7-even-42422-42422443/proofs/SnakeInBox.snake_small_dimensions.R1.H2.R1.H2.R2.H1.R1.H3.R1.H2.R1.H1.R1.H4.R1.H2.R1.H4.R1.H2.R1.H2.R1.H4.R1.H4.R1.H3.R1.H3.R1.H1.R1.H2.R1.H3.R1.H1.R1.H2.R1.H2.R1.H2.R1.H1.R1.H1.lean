import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s33311 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 774706000279355399) (lf 127558114213936) (lf 90117)) (node (lf 127005338427555) (lf 119858310889516) (lf 127005338427555) (lf 127005338427555)) (node (lf 121510062301387) (lf 119853479100506) (lf 121510062301387) (lf 121510062301387)) (node (lf 811091) (lf 122055320649742) (lf 811091) (lf 811091))) (node (node (lf 1006739467) (lf 1135009369739460666) (lf 1044953874765119568) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 7896161322331974303790) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510599237843) (lf 124809335046180) (lf 121510599237843) (lf 121510599237843)) (node (lf 16980549821) (lf 882786895388983316) (lf 16980549821) (lf 16980549821))) (node (node (lf 14161191059) (lf 95664222879772) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 138550948364346) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 7231790286609372577804) (lf 1794139) (lf 1794139)) (node (lf 3457325) (lf 999913476552523798) (lf 3457325) (lf 3457325))) (node (node (lf 119859250970762) (lf 139646433263644) (lf 119859250970762) (lf 119859250970762)) (node (lf 14161600707) (lf 9371909862027747311674) (lf 14161600707) (lf 14161600707)) (node (lf 892971) (lf 999917873928011788) (lf 892971) (lf 892971)) (node (lf 3490145) (lf 6936768495413189017636) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335431) (lf 1134993976576671774) (lf 999917876880801848) (lf 1335431)) (node (lf 15637749927) (lf 9298077842039919706156) (lf 15637749927) (lf 15637749927)) (node (lf 8117504253868195217548) (lf 1022425976460066828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859763) (lf 7674521155976508391444) (lf 1859763) (lf 1859763))) (node (node (lf 81000834017453136398098436) (lf 963886877550231636) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403384938639) (lf 117659824472116) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002018649834406084) (lf 124809335144496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3449251) (lf 122060555845652) (lf 3449251) (lf 3449251))) (node (node (lf 810731505810817156) (lf 14227767324) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685107379) (lf 17046683726) (lf 12685107379) (lf 12685107379)) (node (lf 121510666338508) (lf 720652910354235404) (lf 121510666338508) (lf 121510666338508)) (node (lf 3506491) (lf 7969741125347505913888) (lf 3506491) (lf 3506491))) (node (node (lf 10805829775) (lf 116558836432926) (lf 10805829775) (lf 10805829775)) (node (lf 1630279) (lf 112156897558604) (lf 1630279) (lf 1630279)) (node (lf 1958059) (lf 6124994650483552600078) (lf 1958059) (lf 1958059)) (node (lf 3375473) (lf 122056797044772) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1613957) (lf 11678031918) (lf 990910677894496316) (lf 1613957)) (node (lf 11611234443) (lf 1135001672419639340) (lf 11611234443) (lf 11611234443)) (node (lf 6510223437) (lf 1022418280415428628) (lf 6510223437) (lf 6510223437)) (node (lf 16443416757) (lf 6493992585651732906004) (lf 16443416757) (lf 16443416757))) (node (node (lf 6420178585566483398790) (lf 138546787385351) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 797232803100295312) (lf 954862082686828596) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804250415303) (lf 124809469542470) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244303) (lf 6936714444521079078934) (lf 3244303) (lf 3244303))) (node (node (lf 1253401) (lf 1144016568389681180) (lf 1253401) (lf 1253401)) (node (lf 11658900734476825231388) (lf 138553095848026) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 193520556703776) (lf 7674638245168773726220) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211591) (lf 990893083829141536) (lf 3211591) (lf 3211591))) (node (node (lf 87046200935750735069642768) (lf 86867861684254) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5436416071) (lf 1135023662652096590) (lf 5436416071) (lf 5436416071)) (node (lf 8389500973) (lf 7969714093854136991758) (lf 8389500973) (lf 8389500973)) (node (lf 3473785) (lf 7674692302657953431590) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1187975) (lf 1089614) (lf 1044943978355015748) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 11677761582) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430150867) (lf 1022413883174158368) (lf 14430150867) (lf 14430150867)) (node (lf 206715971371064) (lf 7674638249566820237332) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 9731956877) (lf 94563234840604) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 8486484157588052852788) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 5903597691702104670220) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490077) (lf 999900282412793878) (lf 3490077) (lf 3490077))) (node (node (lf 12416393365) (lf 116554944118812) (lf 12416393365) (lf 12416393365)) (node (lf 1432213954964701230) (lf 918836585276473402) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 135805324288199) (lf 882782497342472204) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473749) (lf 1044942876427452448) (lf 3473749) (lf 3473749))) (node (node (lf 55528894308389) (lf 95669054717996) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107537483) (lf 1144040757645852750) (lf 6107537483) (lf 6107537483)) (node (lf 7449731119) (lf 7674638246268285353998) (lf 7449731119) (lf 7449731119)) (node (lf 3506559) (lf 7231970450385677025328) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 155655) (lf 918821194462494750) (lf 7969840217733447778360) (lf 155655)) (node (lf 1035923583082487942) (lf 138550008840236) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121509793849485) (lf 139646433263712) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023669) (lf 1044943974731137038) (lf 2023669) (lf 2023669))) (node (node (lf 13624254603) (lf 116553870327815) (lf 122060556402776) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 9298122879135705120814) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510330785941) (lf 124805710331942) (lf 121510330785941) (lf 121510330785941)) (node (lf 9335178535360133824700) (lf 122055723302932) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1466515) (lf 837768490630152220) (lf 1466515) (lf 1466515)) (node (lf 3825639465) (lf 117661435084876) (lf 3825639465) (lf 3825639465)) (node (lf 1558312547387064394) (lf 999880490532110348) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3309873) (lf 122060555862038) (lf 3309873) (lf 3309873))) (node (node (lf 33537319477269) (lf 774706003769131038) (lf 33537319477269) (lf 33537319477269)) (node (lf 55531042086981) (lf 102261293056058) (lf 55531042086981) (lf 55531042086981)) (node (lf 811083) (lf 127558248136716) (lf 811083) (lf 811083)) (node (lf 3424613) (lf 1044931881579446308) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597579) (lf 11543830572) (lf 882808885621538876) (lf 1597579)) (node (lf 12416589993) (lf 1135001672419491884) (lf 12416589993) (lf 12416589993)) (node (lf 8707854109071898083468) (lf 124809469067276) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1024117) (lf 1044917586854330388) (lf 1024117) (lf 1024117))) (node (node (lf 918813498284261508) (lf 981902375571374166) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071953480082866318) (lf 126455917625396) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 9003002017000365523092) (lf 1022420481854636088) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211529) (lf 6125039690877872898070) (lf 3211529) (lf 3211529))) (node (node (lf 10256524826167014998022) (lf 819228) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1548349) (lf 14227898452) (lf 1548349) (lf 1548349)) (node (lf 140202699612375) (lf 1044923083875680268) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309885) (lf 6936768493214165762080) (lf 3309885) (lf 3309885))) (node (node (lf 122606352326799) (lf 10604019742) (lf 122606352326799) (lf 122606352326799)) (node (lf 98531217821732469624815622) (lf 954875277631717452) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056363) (lf 7305586271203111387150) (lf 2056363) (lf 2056363)) (node (lf 3482023) (lf 1044949473765752868) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 95663954444293) (lf 127558114312252) (lf 581639)) (node (lf 12550758563) (lf 6862999539014284247086) (lf 12550758563) (lf 12550758563)) (node (lf 101553310987325458780586000) (lf 1022431474555158548) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974951) (lf 7674584206371291693076) (lf 974951) (lf 974951))) (node (node (lf 783713206178758790) (lf 918821190502694940) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12148170915) (lf 98962758025268) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631447) (lf 120960238706768) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195157) (lf 7305658333195195957270) (lf 3195157) (lf 3195157))) (node (node (lf 5972893719) (lf 1135019264605519900) (lf 5972893719) (lf 5972893719)) (node (lf 139100906021045) (lf 16912449632) (lf 139100906021045) (lf 139100906021045)) (node (lf 843875) (lf 1044931879968833548) (lf 843875) (lf 843875)) (node (lf 3391821) (lf 7674692299359418548256) (lf 3391821) (lf 3391821))) (node (node (lf 10805829777) (lf 7896161313535881281566) (lf 10805829777) (lf 10805829777)) (node (lf 5973352521) (lf 1035945568885194830) (lf 5973352521) (lf 5973352521)) (node (lf 15906480301) (lf 7674584203072756809742) (lf 15906480301) (lf 15906480301)) (node (lf 3375485) (lf 122056931262502) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1187973) (lf 14630838362) (lf 122060556238916) (lf 1187973)) (node (lf 95119232770189) (lf 837765194645454894) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698602707) (lf 1022431475360464928) (lf 14698602707) (lf 14698602707)) (node (lf 1007675) (lf 6936804515414115024916) (lf 1007675) (lf 1007675))) (node (node (lf 10805715085) (lf 94564442800156) (lf 10805715085) (lf 10805715085)) (node (lf 103915996995749) (lf 1135006070466150452) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973385241) (lf 7674485122781442850828) (lf 5973385241) (lf 5973385241)) (node (lf 3244321) (lf 7969840199041750106134) (lf 3244321) (lf 3244321))) (node (node (lf 14564139161) (lf 117654455762972) (lf 14564139161) (lf 14564139161)) (node (lf 1548465) (lf 981886979388588090) (lf 1548465) (lf 1548465)) (node (lf 135805189808295) (lf 122055186432012) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277145) (lf 1044943975939096608) (lf 3277145) (lf 3277145))) (node (node (lf 99517413531813) (lf 6862999537914772619308) (lf 99517413531813) (lf 99517413531813)) (node (lf 14698520779) (lf 9371909876321398472788) (lf 14698520779) (lf 14698520779)) (node (lf 139654017630382) (lf 1044931880103051278) (lf 139654017630382) (lf 139654017630382)) (node (lf 98959536390151) (lf 990895283926171696) (lf 98959536390151) (lf 98959536390151))))) (node (node (node (node (lf 548875) (lf 963857190736281630) (lf 122058139222072) (lf 548875)) (node (lf 3288670247) (lf 8043618180232095678508) (lf 3288670247) (lf 3288670247)) (node (lf 130306960662733) (lf 1022398488668962828) (lf 130306960662733) (lf 130306960662733)) (node (lf 2007219) (lf 999917874062229518) (lf 2007219) (lf 2007219))) (node (node (lf 1400971) (lf 6443089927) (lf 1400971) (lf 1400971)) (node (lf 26941189316623) (lf 1035923578652721198) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510599237781) (lf 127558583894054) (lf 121510599237781) (lf 121510599237781)) (node (lf 1720444884832075838) (lf 7674737328758622568468) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 46731190542357) (lf 98962489376796) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 139651667968076) (lf 12416622745) (lf 12416622745)) (node (lf 14832853195) (lf 7674521151578461880332) (lf 14832853195) (lf 14832853195)) (node (lf 3211577) (lf 6789140497428692369440) (lf 3211577) (lf 3211577))) (node (node (lf 1279055281669775372) (lf 7822203200455068467230) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 117111478853827) (lf 1035930175722520634) (lf 117111478853827) (lf 117111478853827)) (node (lf 1958125) (lf 6936642382528994508814) (lf 1958125) (lf 1958125)) (node (lf 3408231) (lf 1044936279626022948) (lf 3408231) (lf 3408231)))) (node (node (node (lf 7158066364012550996100) (lf 954857684640038919) (lf 122058407657532) (lf 7158066364012550996100)) (node (lf 1400875) (lf 9371900847131911159852) (lf 1400875) (lf 1400875)) (node (lf 12322920481182758551566) (lf 1022413881966198798) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389566565) (lf 6789122476433113088020) (lf 8389566565) (lf 8389566565))) (node (node (lf 25840603766799) (lf 1135024762768031830) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719405) (lf 7822257255745224917044) (lf 3288719405) (lf 3288719405)) (node (lf 48934106488855) (lf 1022435875017654328) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326217) (lf 720658407912374294) (lf 3326217) (lf 3326217))) (node (node (lf 118207768879251) (lf 918836583665713180) (lf 118207768879251) (lf 118207768879251)) (node (lf 33539064438813) (lf 14362083414) (lf 33539064438813) (lf 33539064438813)) (node (lf 139652943790294) (lf 7305649320498383061004) (lf 139652943790294) (lf 139652943790294)) (node (lf 3350935) (lf 7969786161343779700768) (lf 3350935) (lf 3350935))) (node (node (lf 999887088878010510) (lf 837756397344473118) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 127008023044291) (lf 1135019264605683788) (lf 127008023044291) (lf 127008023044291)) (node (lf 893029) (lf 999881590177972238) (lf 893029) (lf 893029)) (node (lf 3391859) (lf 127558248333348) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1630343) (lf 12080685108) (lf 120960238354494) (lf 1630343)) (node (lf 26941055131685) (lf 810743596881182766) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027423888) (lf 1022413882503069718) (lf 14027423888) (lf 14027423888)) (node (lf 7986798679) (lf 6494001592850987663380) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473615) (lf 86868129726492) (lf 3288473615) (lf 3288473615)) (node (lf 837768498751226002) (lf 954862083492184116) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804116066455) (lf 124809335472216) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326229) (lf 6936768487716607623190) (lf 3326229) (lf 3326229))) (node (node (lf 3825475609) (lf 119852807864348) (lf 3825475609) (lf 3825475609)) (node (lf 16980091053) (lf 17046683748) (lf 16980091053) (lf 16980091053)) (node (lf 64328208785445) (lf 999900281741705228) (lf 64328208785445) (lf 64328208785445)) (node (lf 3359055) (lf 882793492458749984) (lf 3359055) (lf 3359055))) (node (node (lf 11208532131) (lf 9298122870339612098590) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 1135026961187029070) (lf 15638012103) (lf 15638012103)) (node (lf 1040495) (lf 7305658328797149446158) (lf 1040495) (lf 1040495)) (node (lf 3473789) (lf 1044949473899970598) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1253521) (lf 16912449541) (lf 1044949476047454278) (lf 1253521)) (node (lf 130304007577765) (lf 8043699246124900122670) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 127558583844896) (lf 14698569875) (lf 14698569875)) (node (lf 2056379) (lf 999900282278576148) (lf 2056379) (lf 2056379))) (node (node (lf 14027071633) (lf 810743593928343580) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447573) (lf 1144013269855141940) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441764553) (lf 1044913188270882828) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260709) (lf 120956345892886) (lf 3260709) (lf 3260709))) (node (node (lf 12550660235) (lf 1135026961187029020) (lf 12550660235) (lf 12550660235)) (node (lf 1450145) (lf 1135009369000886330) (lf 1450145) (lf 1450145)) (node (lf 9076870067985174806694) (lf 990900779068473356) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440987) (lf 990910676015448096) (lf 3440987) (lf 3440987))) (node (node (lf 810742502000967812) (lf 810742497369554988) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 981896882577490058) (lf 1135023662652194900) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 202317387923504) (lf 846754799432466446) (lf 202317387923504) (lf 202317387923504)) (node (lf 116557158711324) (lf 122057602351152) (lf 116557158711324) (lf 116557158711324))))) (node (node (node (node (lf 1138821) (lf 86870479110174) (lf 990906279579484216) (lf 1138821)) (node (lf 3825606697) (lf 9371783753541599313964) (lf 3825606697) (lf 3825606697)) (node (lf 121509793800333) (lf 1022413881831981068) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056419) (lf 5903633724897170210836) (lf 2056419) (lf 2056419))) (node (node (lf 42334217805837) (lf 126452897726542) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524510351) (lf 102266661453876) (lf 97318524510351) (lf 97318524510351)) (node (lf 134705007206597) (lf 1022425978875985968) (lf 134705007206597) (lf 134705007206597)) (node (lf 1148555360443678942) (lf 999913476418306068) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 83418980840614172431630340) (lf 1144013269854748700) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104751533025091634) (lf 786510) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 121510733455565) (lf 6051252709085342334988) (lf 121510733455565) (lf 121510733455565)) (node (lf 3359035) (lf 990882088712699936) (lf 3359035) (lf 3359035))) (node (node (lf 34636831121431) (lf 9371756724247253647390) (lf 34636831121431) (lf 34636831121431)) (node (lf 918844288368394372) (lf 954875276826361932) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941675) (lf 990873291411587086) (lf 1941675) (lf 1941675)) (node (lf 3391851) (lf 990895283120865316) (lf 3391851) (lf 3391851)))) (node (node (node (lf 565253) (lf 94566926286892) (lf 7969930291925018607676) (lf 565253)) (node (lf 3959775267) (lf 9371909854331165917228) (lf 3959775267) (lf 3959775267)) (node (lf 5436465225) (lf 124809334865934) (lf 5436465225) (lf 5436465225)) (node (lf 7852564533) (lf 7969714097152671875092) (lf 7852564533) (lf 7852564533))) (node (node (lf 81605370651179753903570950) (lf 8926298208) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11879702697) (lf 9371783757939645825076) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748119) (lf 127558584074300) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260685) (lf 990879889018322966) (lf 3260685) (lf 3260685))) (node (node (lf 7895918115861830975622) (lf 102261024309276) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570810925) (lf 139652339056726) (lf 68723570810925) (lf 68723570810925)) (node (lf 139652943757470) (lf 1044925282898968588) (lf 139652943757470) (lf 139652943757470)) (node (lf 3227973) (lf 6936804522011184791584) (lf 3227973) (lf 3227973))) (node (node (lf 53328528793617) (lf 918821191845249054) (lf 53328528793617) (lf 53328528793617)) (node (lf 1035945575462789254) (lf 963886874261880910) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8389501029) (lf 6789122473134578204686) (lf 8389501029) (lf 8389501029)) (node (lf 3375481) (lf 1044931881713664038) (lf 3375481) (lf 3375481)))) (node (node (node (lf 335897) (lf 98962489376775) (lf 122060286918718) (lf 335897)) (node (lf 33538124849165) (lf 11677581358) (lf 33538124849165) (lf 33538124849165)) (node (lf 5839167571) (lf 124809469149206) (lf 5839167571) (lf 5839167571)) (node (lf 7986683961) (lf 1044926382947483668) (lf 7986683961) (lf 7986683961))) (node (node (lf 5435957261) (lf 810742494416699420) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286613) (lf 9298122882434240004148) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076770979996205891734) (lf 127558584303704) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277079) (lf 6936804516513626652694) (lf 3277079) (lf 3277079))) (node (node (lf 10805780631) (lf 138546787237916) (lf 10805780631) (lf 10805780631)) (node (lf 69823216705583) (lf 918836583800078394) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892455) (lf 7969840193544191967244) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 120957016981536) (lf 3342673) (lf 3342673))) (node (node (lf 12013854883) (lf 1035914782559731742) (lf 12013854883) (lf 12013854883)) (node (lf 14564335817) (lf 139646433230926) (lf 14564335817) (lf 14564335817)) (node (lf 7449927759) (lf 1044926382544830478) (lf 7449927759) (lf 7449927759)) (node (lf 3383707) (lf 828759092620623920) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646745) (lf 17046683655) (lf 127558114394182) (lf 1646745)) (node (lf 130304812884133) (lf 95663954706478) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933972254741) (lf 1022425978070679588) (lf 48933972254741) (lf 48933972254741)) (node (lf 1711436586065756220) (lf 7969840197942238478356) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1543675923) (lf 954858784151683100) (lf 1543675923) (lf 1543675923)) (node (lf 134702322458773) (lf 116560715481146) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311374647448) (lf 6493920523659648335884) (lf 119311374647448) (lf 119311374647448)) (node (lf 3260711) (lf 7969885235038023893014) (lf 3260711) (lf 3260711))) (node (node (lf 14698373259) (lf 138546787385372) (lf 14698373259) (lf 14698373259)) (node (lf 13356277955) (lf 9371900854828492554298) (lf 13356277955) (lf 13356277955)) (node (lf 128108541313192) (lf 990906276626694156) (lf 128108541313192) (lf 128108541313192)) (node (lf 3318163) (lf 127558114082848) (lf 3318163) (lf 3318163))) (node (node (lf 10847144904496058220550) (lf 112161729380396) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388872717) (lf 9298140915524447191126) (lf 44535388872717) (lf 44535388872717)) (node (lf 958515) (lf 999902480899211278) (lf 958515) (lf 958515)) (node (lf 9060515868) (lf 1044949474571059248) (lf 9060515868) (lf 9060515868)))))) (node (node (node (node (node (lf 155653) (lf 810734797835190279) (lf 127558248431664) (lf 155653)) (node (lf 783718705347707014) (lf 11543511084) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724082829) (lf 1144034160576036954) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 127552878788622) (lf 811059) (lf 811059))) (node (node (lf 9597722763) (lf 112159246368844) (lf 122060556337232) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 954858784957300782) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311307530437) (lf 124809469263908) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980484317) (lf 936830091722735636) (lf 16980484317) (lf 16980484317))) (node (node (lf 1237139) (lf 1035923578652311580) (lf 1237139) (lf 1237139)) (node (lf 9002857884217955877012) (lf 139650460008506) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558312547387064394) (lf 7674512144379207122956) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3522861) (lf 1044949472826228758) (lf 3522861) (lf 3522861))) (node (node (lf 119859250872458) (lf 1135033558256893980) (lf 119859250872458) (lf 119859250872458)) (node (lf 8338874188302428700867) (lf 981886979791339578) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909411) (lf 1044953870201716748) (lf 909411) (lf 909411)) (node (lf 3514795) (lf 7674638258362913259556) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 1144001175831429150) (lf 122060556140600) (lf 1597575)) (node (lf 11879653541) (lf 963864884029276204) (lf 11879653541) (lf 11879653541)) (node (lf 8707800064226900869260) (lf 1022431474018287628) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1728691) (lf 7969669061156398088212) (lf 1728691) (lf 1728691))) (node (node (lf 112711552835723) (lf 116554675683333) (lf 112711552835723) (lf 112711552835723)) (node (lf 792729753094504590) (lf 119858847760436) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8117540287063797563540) (lf 138003474677808) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3514795) (lf 127558113984532) (lf 3514795) (lf 3514795))) (node (node (lf 954846693886673028) (lf 14362001436) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685107371) (lf 117661971955796) (lf 12685107371) (lf 12685107371)) (node (lf 138553297944788) (lf 7674566187574735667212) (lf 138553297944788) (lf 138553297944788)) (node (lf 3522875) (lf 990883188224344096) (lf 3522875) (lf 3522875))) (node (node (lf 14966595743) (lf 117658348077086) (lf 14966595743) (lf 14966595743)) (node (lf 56630151028807) (lf 1035940071326990412) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859787) (lf 6493929531958414721038) (lf 1859787) (lf 1859787)) (node (lf 3408241) (lf 127554355183652) (lf 3408241) (lf 3408241)))) (node (node (node (lf 122887) (lf 11677319175) (lf 999917877149237308) (lf 122887)) (node (lf 11745452195) (lf 1144008871808598060) (lf 11745452195) (lf 11745452195)) (node (lf 5436448785) (lf 1022420479438716948) (lf 5436448785) (lf 5436448785)) (node (lf 138554908508340) (lf 6789140490831622602772) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 711647915559436422) (lf 139647037456480) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1466419) (lf 963869282075787316) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 127558584156230) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260687) (lf 990882088041611286) (lf 3260687) (lf 3260687))) (node (node (lf 1677910037) (lf 112155421147164) (lf 1677910037) (lf 1677910037)) (node (lf 12685107381) (lf 139652607492186) (lf 12685107381) (lf 12685107381)) (node (lf 1585320401054597152) (lf 7969786150348663422988) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260743) (lf 999900283083882528) (lf 3260743) (lf 3260743))) (node (node (lf 10625756950164884619280) (lf 86868130119710) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5973286983) (lf 1144030862041055310) (lf 5973286983) (lf 5973286983)) (node (lf 7315497005) (lf 990879888481452046) (lf 7315497005) (lf 7315497005)) (node (lf 3506553) (lf 990895283255083046) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1253511) (lf 638983) (lf 990906280384790596) (lf 1253511)) (node (lf 97318390292645) (lf 126455514972206) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 1022418281220735008) (lf 14698586323) (lf 14698586323)) (node (lf 1024123) (lf 7969786154746709934100) (lf 1024123) (lf 1024123))) (node (node (lf 10805715087) (lf 954857684640038940) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025196665124454420) (lf 9298140896832749518900) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5973401685) (lf 6124958620587021942796) (lf 5973401685) (lf 5973401685)) (node (lf 3522845) (lf 1044936278686498838) (lf 3522845) (lf 3522845))) (node (node (lf 14563877013) (lf 1135023662652096540) (lf 14563877013) (lf 14563877013)) (node (lf 11732696719070832476190) (lf 8486421110491804434490) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 135805324288167) (lf 936825693676224524) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490133) (lf 7674737335355692335136) (lf 3490133) (lf 3490133))) (node (node (lf 55528894341157) (lf 7527055302971760164908) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107553867) (lf 8043744303011894837332) (lf 6107553867) (lf 6107553867)) (node (lf 17114718439) (lf 7969786151448175050766) (lf 17114718439) (lf 17114718439)) (node (lf 3539327) (lf 7305757426680649449520) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548871) (lf 86870344712222) (lf 990895284463042616) (lf 548871)) (node (lf 1035923583015338118) (lf 139649520484396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301381) (lf 1135033558256894048) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056437) (lf 990906276760911886) (lf 2056437) (lf 2056437))) (node (node (lf 1171595) (lf 117656670355534) (lf 127558114541656) (lf 1171595)) (node (lf 1433647) (lf 981880382721572910) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 1022425978204897318) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089087) (lf 127553281441812) (lf 2089087) (lf 2089087))) (node (node (lf 1728659) (lf 918833285130780700) (lf 1728659) (lf 1728659)) (node (lf 3825639449) (lf 119860458373196) (lf 3825639449) (lf 3825639449)) (node (lf 122610379350227) (lf 1044916486805815308) (lf 122610379350227) (lf 122610379350227)) (node (lf 3424565) (lf 127558114000918) (lf 3424565) (lf 3424565))) (node (node (lf 33537319477261) (lf 9371720695450234617886) (lf 33537319477261) (lf 33537319477261)) (node (lf 97926090784102505085681668) (lf 1035930175722487866) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811051) (lf 5534689832924518449166) (lf 811051) (lf 811051)) (node (lf 3457381) (lf 7674674287159932289060) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335443) (lf 837764097616855084) (lf 936852081955291196) (lf 1335443)) (node (lf 15637815465) (lf 1144008871808450604) (lf 15637815465) (lf 15637815465)) (node (lf 44535523139655) (lf 127558583681036) (lf 44535523139655) (lf 44535523139655)) (node (lf 958565) (lf 6051252713483388846100) (lf 958565) (lf 958565))) (node (node (lf 918828891447050372) (lf 117656670437462) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1071953480082833550) (lf 138550545711156) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 9003002018649834291348) (lf 1022424879901212728) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227913) (lf 6493974572352735019030) (lf 3227913) (lf 3227913))) (node (node (lf 84023517438318590189256710) (lf 15435874332) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33539064504365) (lf 138552693194836) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245099679) (lf 6789140486433576091660) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162431) (lf 792721499508572192) (lf 3162431) (lf 3162431))) (node (node (lf 10671546511) (lf 126454441230366) (lf 10671546511) (lf 10671546511)) (node (lf 98531217821735768226848774) (lf 981896875664425036) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1663147) (lf 7674521152677973508110) (lf 1663147) (lf 1663147)) (node (lf 3506545) (lf 1044953871812329508) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1171591) (lf 95666437881902) (lf 127558248529980) (lf 1171591)) (node (lf 12550758539) (lf 810743595673223214) (lf 12550758539) (lf 12550758539)) (node (lf 14027423944) (lf 124809334915092) (lf 14027423944) (lf 14027423944)) (node (lf 974935) (lf 7969732111551181389844) (lf 974935) (lf 974935))) (node (node (lf 1187857) (lf 86866653331484) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 1135006070466002996) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 138003474939984) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227925) (lf 7674593214670058078230) (lf 3227925) (lf 3227925))) (node (node (lf 2214797333) (lf 1144026463994478620) (lf 2214797333) (lf 2214797333)) (node (lf 139100906021037) (lf 17046683744) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892579) (lf 6936804511016068513804) (lf 1892579) (lf 1892579)) (node (lf 3440973) (lf 990895282852429856) (lf 3440973) (lf 3440973))) (node (node (lf 88521290481808) (lf 954849988864278558) (lf 88521290481808) (lf 88521290481808)) (node (lf 13490512069) (lf 1135024762163740750) (lf 13490512069) (lf 13490512069)) (node (lf 138554371571884) (lf 999889286759481358) (lf 138554371571884) (lf 138554371571884)) (node (lf 3391869) (lf 1044942876830105638) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1253509) (lf 1106016) (lf 127558114377796) (lf 1253509)) (node (lf 103915460059277) (lf 8486340039101441851438) (lf 103915460059277) (lf 103915460059277)) (node (lf 14430134467) (lf 1022435873407041568) (lf 14430134467) (lf 14430134467)) (node (lf 2072827) (lf 7674674278363839266836) (lf 2072827) (lf 2072827))) (node (node (lf 11879456909) (lf 1035922479140667420) (lf 11879456909) (lf 11879456909)) (node (lf 103915996995733) (lf 1144013269855109172) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510288969) (lf 7969633027961332547596) (lf 6510288969) (lf 6510288969)) (node (lf 3277089) (lf 999902481436082198) (lf 3277089) (lf 3277089))) (node (node (lf 7969822190145161576596) (lf 1135024762163740700) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1548449) (lf 102261024473146) (lf 1548449) (lf 1548449)) (node (lf 9076870068535266394310) (lf 127552744570892) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342681) (lf 990906277968871456) (lf 3342681) (lf 3342681))) (node (node (lf 6641602578041397330052) (lf 7527082324569524437036) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758980235) (lf 981901273442500692) (lf 13758980235) (lf 13758980235)) (node (lf 202317522370640) (lf 828740400922951694) (lf 202317522370640) (lf 202317522370640)) (node (lf 1089564) (lf 999902483180912688) (lf 1089564) (lf 1089564))))) (node (node (node (node (lf 286739) (lf 86870344859678) (lf 127555697360952) (lf 286739)) (node (lf 3825541159) (lf 837764095133827116) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301325) (lf 1022405085738827788) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023651) (lf 122060555796494) (lf 2023651) (lf 2023651))) (node (node (lf 1663115) (lf 9060483150) (lf 1663115) (lf 1663115)) (node (lf 34637904994319) (lf 1135002771931267118) (lf 34637904994319) (lf 34637904994319)) (node (lf 134704738771141) (lf 1022420481317765168) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783983) (lf 990900779605344276) (lf 17114783983) (lf 17114783983))) (node (node (lf 46732801187861) (lf 98962757812252) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716906541208) (lf 14227767374) (lf 101716906541208) (lf 101716906541208)) (node (lf 14967070931) (lf 990874390789013516) (lf 14967070931) (lf 14967070931)) (node (lf 3227961) (lf 6936714450018637217824) (lf 3227961) (lf 3227961))) (node (node (lf 1279055281468375052) (lf 783713203023888414) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 117111747289283) (lf 1144016568390025274) (lf 117111747289283) (lf 117111747289283)) (node (lf 1941731) (lf 666610814337318926) (lf 1941731) (lf 1941731)) (node (lf 3424615) (lf 846766894060372004) (lf 3424615) (lf 3424615)))) (node (node (node (lf 106501) (lf 94566926254124) (lf 127555965796412) (lf 106501)) (node (lf 3154485291) (lf 963864884700430380) (lf 3154485291) (lf 3154485291)) (node (lf 1712209) (lf 124804099719182) (lf 1712209) (lf 1712209)) (node (lf 8389566549) (lf 6936696429023057936404) (lf 8389566549) (lf 8389566549))) (node (node (lf 43432789811215) (lf 1135024762902249558) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288702993) (lf 8043618184630142189620) (lf 3288702993) (lf 3288702993)) (node (lf 12618104419557713788998) (lf 127558584041528) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3178765) (lf 7305631311597431685142) (lf 3178765) (lf 3178765))) (node (node (lf 118208171548823) (lf 102259816349724) (lf 118208171548823) (lf 118208171548823)) (node (lf 68723570860077) (lf 14362116182) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610177982622) (lf 7674584201973245181964) (lf 122610177982622) (lf 122610177982622)) (node (lf 3547567) (lf 990888685782564896) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 8486340030305348829214) (lf 1318945) (lf 1318945)) (node (lf 963880284776317062) (lf 1144026463994642508) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1024109) (lf 1044917586451677198) (lf 1024109) (lf 1024109)) (node (lf 3424627) (lf 6936768496512700645414) (lf 3424627) (lf 3424627)))) (node (node (node (lf 204817) (lf 837768495663366196) (lf 122059749982270) (lf 204817)) (node (lf 33538393350181) (lf 9297969756748374245422) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027391120) (lf 1022425977131155478) (lf 14027391120) (lf 14027391120)) (node (lf 17114783975) (lf 747678906165018644) (lf 17114783975) (lf 17114783975))) (node (node (lf 5435957263) (lf 1035914782559158300) (lf 5435957263) (lf 5435957263)) (node (lf 1482805) (lf 9298113875234985246772) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 122060287008856) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162391) (lf 792716001950433302) (lf 3162391) (lf 3162391))) (node (node (lf 5972959257) (lf 6443089948) (lf 5972959257) (lf 5972959257)) (node (lf 139100905971885) (lf 138553901154406) (lf 139100905971885) (lf 139100905971885)) (node (lf 13134604257418382426180) (lf 1044936278015410188) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3440975) (lf 891800691847708704) (lf 3440975) (lf 3440975))) (node (node (lf 11476967587) (lf 9298140884738121613342) (lf 11476967587) (lf 11476967587)) (node (lf 14027399365) (lf 1144034160575987790) (lf 14027399365) (lf 14027399365)) (node (lf 909391) (lf 7969741115451901263886) (lf 909391) (lf 909391)) (node (lf 3506557) (lf 990910676418101286) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1384593) (lf 16912523388) (lf 999917877820325958) (lf 1384593)) (node (lf 103915728511117) (lf 918829987938271278) (lf 103915728511117) (lf 103915728511117)) (node (lf 8043744303020015894674) (lf 1022418281489170468) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2072701) (lf 1044936278552281108) (lf 2072701) (lf 2072701))) (node (node (lf 14027202705) (lf 11677319196) (lf 14027202705) (lf 14027202705)) (node (lf 101716973625493) (lf 9298194940028278063156) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441764505) (lf 5903624713299868942348) (lf 119311441764505) (lf 119311441764505)) (node (lf 3309861) (lf 122055857520662) (lf 3309861) (lf 3309861))) (node (node (lf 14698143883) (lf 1144034160575987740) (lf 14698143883) (lf 14698143883)) (node (lf 103366442483872) (lf 1144016568389845050) (lf 103366442483872) (lf 103366442483872)) (node (lf 15638249672) (lf 999907978323214348) (lf 15638249672) (lf 15638249672)) (node (lf 3473755) (lf 999917875270189088) (lf 3473755) (lf 3473755))) (node (node (lf 810742502202318980) (lf 9297969755648862617644) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1679437) (lf 1144030862041153620) (lf 1679437) (lf 1679437)) (node (lf 974965) (lf 7674692289463813898254) (lf 974965) (lf 974965)) (node (lf 117656804573212) (lf 127555160490032) (lf 117656804573212) (lf 117656804573212))))) (node (node (node (node (lf 1204357) (lf 1035914784774340638) (lf 999913478834225208) (lf 1204357)) (node (lf 11342766245) (lf 7896125292435443646508) (lf 11342766245) (lf 11342766245)) (node (lf 130305886822541) (lf 1022418279878557708) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056403) (lf 6789077440436839301140) (lf 2056403) (lf 2056403))) (node (node (lf 80999653353768227677749252) (lf 138547391594574) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524477583) (lf 112162266251316) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510330671253) (lf 936845486160740400) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089213) (lf 1044949472692011028) (lf 2089213) (lf 2089213))) (node (node (lf 83418980840616371656237060) (lf 12482723868) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11585104751533025091626) (lf 819278) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 139103053766869) (lf 6125039685380314759180) (lf 139103053766869) (lf 139103053766869)) (node (lf 3391803) (lf 999889287967440928) (lf 3391803) (lf 3391803))) (node (node (lf 34636831121423) (lf 102265185058846) (lf 34636831121423) (lf 34636831121423)) (node (lf 954873085387358340) (lf 963882476215320652) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1958115) (lf 999880490666328078) (lf 1958115) (lf 1958115)) (node (lf 3457387) (lf 999902482375606308) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1155205) (lf 1035922479140667399) (lf 990906279847919676) (lf 1155205)) (node (lf 11745468587) (lf 981879283209945132) (lf 11745468587) (lf 11745468587)) (node (lf 6510223439) (lf 127558583697422) (lf 6510223439) (lf 6510223439)) (node (lf 7852433461) (lf 990879888884105236) (lf 7852433461) (lf 7852433461))) (node (node (lf 81605370723237347941498886) (lf 6711672839) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879702673) (lf 918833285265195060) (lf 11879702673) (lf 11879702673)) (node (lf 122610110881991) (lf 15235514430) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293453) (lf 999887088273063958) (lf 3293453) (lf 3293453))) (node (node (lf 963853893275631750) (lf 102261292744732) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570810909) (lf 14630518874) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332287299617) (lf 747674508118507532) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260741) (lf 828750296527601696) (lf 3260741) (lf 3260741))) (node (node (lf 53328528777241) (lf 918821192113684510) (lf 53328528777241) (lf 53328528777241)) (node (lf 1035945575395639430) (lf 981901273039798350) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693645) (lf 6936696425724523053070) (lf 7315693645) (lf 7315693645)) (node (lf 3408249) (lf 7674674288259443916838) (lf 3408249) (lf 3408249)))) (node (node (node (lf 598041) (lf 98965106982964) (lf 14899970110) (lf 598041)) (node (lf 90673421238059478307651620) (lf 117659421818926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107603027) (lf 127558583762966) (lf 6107603027) (lf 6107603027)) (node (lf 206716105818200) (lf 6789194534027151147028) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 3288604689) (lf 11543085084) (lf 3288604689) (lf 3288604689)) (node (lf 31339638464533) (lf 9371909858729212428340) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 15235530972) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293463) (lf 828744798969462806) (lf 3293463) (lf 3293463))) (node (node (lf 12416393367) (lf 139646433083420) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705567) (lf 7896125300132025040954) (lf 69823216705567) (lf 69823216705567)) (node (lf 13208400242012121219142) (lf 990895281510252556) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375445) (lf 122056528609312) (lf 3375445) (lf 3375445))) (node (node (lf 12013887651) (lf 1134993975838277662) (lf 12013887651) (lf 12013887651)) (node (lf 15638077641) (lf 138546787418190) (lf 15638077641) (lf 15638077641)) (node (lf 7449927727) (lf 6789194530728616263694) (lf 7449927727) (lf 7449927727)) (node (lf 3408255) (lf 7674674293757002055728) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1646761) (lf 918836587491065914) (lf 127558248611910) (lf 1646761)) (node (lf 130303739076749) (lf 1035923578652573742) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308436063486623812) (lf 936838889090973732) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1711436586065690684) (lf 990895282047123476) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10134659219) (lf 963865983540641820) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 119859250413626) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 977398781112287384) (lf 6789068428839538032652) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3309863) (lf 990900779739562006) (lf 3309863) (lf 3309863))) (node (node (lf 102265185779850) (lf 139646433230876) (lf 102265185779850) (lf 102265185779850)) (node (lf 13624713411) (lf 963872581281824826) (lf 13624713411) (lf 13624713411)) (node (lf 128108541313192) (lf 999913475881435148) (lf 128108541313192) (lf 128108541313192)) (node (lf 3375457) (lf 127558248300576) (lf 3375457) (lf 3375457))) (node (node (lf 10847144907794660253702) (lf 11543363628) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12249124497688531386380) (lf 117654455844950) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974947) (lf 1044938477172916238) (lf 974947) (lf 974947)) (node (lf 126452897726492) (lf 990910677089189936) (lf 126452897726492) (lf 126452897726492)))))) (node (node (node (node (node (lf 548869) (lf 10604306462) (lf 846777889176649784) (lf 548869)) (node (lf 8486285992611741450374) (lf 11543543852) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121509793849541) (lf 1135026961187111002) (lf 121509793849541) (lf 121509793849541)) (node (lf 679987) (lf 999906878945787918) (lf 679987) (lf 679987))) (node (node (lf 1155211) (lf 963882479503720524) (lf 127558114476112) (lf 1155211)) (node (lf 8707709976289488486540) (lf 9371900848231422787630) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311307530389) (lf 127558583877668) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980484285) (lf 972858889278570516) (lf 16980484285) (lf 16980484285))) (node (node (lf 12013723795) (lf 1135002771930857500) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 13690847308) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 190223699632210) (lf 7969660049559096819724) (lf 190223699632210) (lf 190223699632210)) (node (lf 3211569) (lf 990910675344359446) (lf 3211569) (lf 3211569))) (node (node (lf 981886983952547978) (lf 94568603549726) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 1613893) (lf 8486484160886587736122) (lf 1613893) (lf 1613893)) (node (lf 909387) (lf 122060555780108) (lf 909387) (lf 909387)) (node (lf 3375461) (lf 7969786163542802956324) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1204363) (lf 810742499852582956) (lf 127558114279480) (lf 1204363)) (node (lf 12416524453) (lf 981879282807193644) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898132620) (lf 1022435872064864268) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224480056518695862450) (lf 990874391325884436) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552868493) (lf 116557158809684) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071953480082866342) (lf 12080382004) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 9003002018649834406036) (lf 124809469362224) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3383707) (lf 127558248202260) (lf 3383707) (lf 3383707))) (node (node (lf 954862087049461892) (lf 14630469660) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12550824107) (lf 119860995244116) (lf 12550824107) (lf 12550824107)) (node (lf 138553297944780) (lf 990879888347234316) (lf 138553297944780) (lf 138553297944780)) (node (lf 3244349) (lf 1044926383752790048) (lf 3244349) (lf 3244349))) (node (node (lf 88521357582479) (lf 119857371365406) (lf 88521357582479) (lf 88521357582479)) (node (lf 56630687948871) (lf 1135019264605536332) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859755) (lf 6789077437138304417806) (lf 1859755) (lf 1859755)) (node (lf 3441009) (lf 990906278237306916) (lf 3441009) (lf 3441009)))) (node (node (node (lf 188423) (lf 11678048302) (lf 1044953873422942268) (lf 188423)) (node (lf 12550791339) (lf 1144008871808630828) (lf 12550791339) (lf 12550791339)) (node (lf 6510223433) (lf 1022424877485293588) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 6936714443421567451156) (lf 2023543) (lf 2023543))) (node (node (lf 783705509597364358) (lf 138547391594596) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959857203) (lf 981883680853704756) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415255) (lf 120960238510160) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293455) (lf 999889287296352278) (lf 3293455) (lf 3293455))) (node (node (lf 2214797335) (lf 981896874993221660) (lf 2214797335) (lf 2214797335)) (node (lf 12685107373) (lf 819296) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401054597152) (lf 990888684440387596) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3342663) (lf 1044936279357587488) (lf 3342663) (lf 3342663))) (node (node (lf 10625756950164750401552) (lf 1035914782559551518) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5436416069) (lf 981902372551442510) (lf 5436416069) (lf 5436416069)) (node (lf 16980484301) (lf 999887087736193038) (lf 16980484301) (lf 16980484301)) (node (lf 3187075) (lf 999902482509824038) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1384583) (lf 1105998) (lf 1044949475913236548) (lf 1384583)) (node (lf 97318390292621) (lf 138550143057966) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 1022420480244023328) (lf 14295916739) (lf 14295916739)) (node (lf 1040507) (lf 990888684977258516) (lf 1040507) (lf 1040507))) (node (node (lf 11879456911) (lf 963864884028997660) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740197) (lf 9371927873127721943092) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288983) (lf 6493893502061884063756) (lf 6510288983) (lf 6510288983)) (node (lf 3178785) (lf 846759197478977558) (lf 3178785) (lf 3178785))) (node (node (lf 12416458905) (lf 1144030862041055260) (lf 12416458905) (lf 12416458905)) (node (lf 1432213954964602910) (lf 9371864826031473524794) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 128108608413863) (lf 972854491232059404) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424599) (lf 990900780410650656) (lf 3424599) (lf 3424599))) (node (node (lf 88253503491431971867082756) (lf 9297942734051098345516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107521091) (lf 963886874932985940) (lf 6107521091) (lf 6107521091)) (node (lf 16040911023) (lf 990888684574605326) (lf 16040911023) (lf 16040911023)) (node (lf 94560953008133) (lf 7674692308155511570480) (lf 94560953008133) (lf 94560953008133))))) (node (node (node (node (lf 155659) (lf 86870478929950) (lf 999902483717783608) (lf 155659)) (node (lf 1384489) (lf 837764093925867564) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 1135033558256894052) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007267) (lf 999913476015652878) (lf 2007267) (lf 2007267))) (node (node (lf 11476787339) (lf 117656804573262) (lf 127558248759384) (lf 11476787339)) (node (lf 26941189349391) (lf 981880382990008366) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510599237829) (lf 1022431475763118118) (lf 121510599237829) (lf 121510599237829)) (node (lf 1720444884832141422) (lf 7674728321559367811092) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1220629) (lf 98961281417244) (lf 1220629) (lf 1220629)) (node (lf 1405154423310975000) (lf 13690994764) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14967087323) (lf 6051207673089068548108) (lf 14967087323) (lf 14967087323)) (node (lf 3473717) (lf 127558248218646) (lf 3473717) (lf 3473717))) (node (node (lf 33537050976269) (lf 95668115193886) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926681115941660810297348) (lf 1135009369001033786) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 614443) (lf 6124985643284297842702) (lf 614443) (lf 614443)) (node (lf 3506533) (lf 7969822192339821985828) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597587) (lf 837764097751072812) (lf 972880879511126076) (lf 1597587)) (node (lf 15637881001) (lf 7896161321232462676012) (lf 15637881001) (lf 15637881001)) (node (lf 44535523106831) (lf 1022405085873045518) (lf 44535523106831) (lf 44535523106831)) (node (lf 958549) (lf 6125039689778361270292) (lf 958549) (lf 958549))) (node (node (lf 918828891648401540) (lf 117656804655190) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1071952929991475342) (lf 139650057355316) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761367) (lf 1022425979412856888) (lf 1761367) (lf 1761367)) (node (lf 3260681) (lf 6789122477532624715798) (lf 3260681) (lf 3260681))) (node (node (lf 10256777027746147745798) (lf 16912449564) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33539064504349) (lf 139652204838996) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699612319) (lf 6936714439023520940044) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244351) (lf 7305703374689027883040) (lf 3244351) (lf 3244351))) (node (node (lf 14966579351) (lf 138549069316126) (lf 14966579351) (lf 14966579351)) (node (lf 118210990497987) (lf 9371927886321861476428) (lf 118210990497987) (lf 118210990497987)) (node (lf 9224444023323630321834) (lf 7969669057857863204878) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539313) (lf 122060555976740) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1237127) (lf 95663954444295) (lf 120959567183934) (lf 1237127)) (node (lf 6862972516324592599178) (lf 7822230230848925761582) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912656949392) (lf 127558583746580) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523800679) (lf 990882087907393556) (lf 8523800679) (lf 8523800679))) (node (node (lf 1140973581) (lf 963857187447488540) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 1144013269854961716) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068487) (lf 124809469624400) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277077) (lf 999890386807996438) (lf 3277077) (lf 3277077))) (node (node (lf 3825410069) (lf 116553870327836) (lf 3825410069) (lf 3825410069)) (node (lf 12685058221) (lf 15435874404) (lf 12685058221) (lf 12685058221)) (node (lf 1859779) (lf 7674674273965792755724) (lf 1859779) (lf 1859779)) (node (lf 3457357) (lf 999902482107170848) (lf 3457357) (lf 3457357))) (node (node (lf 1335331) (lf 9371900839435329765406) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 1144031961552699470) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 1044925283033186318) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 990906278371524646) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384581) (lf 819205) (lf 990906280519008326) (lf 1384581)) (node (lf 103915728511141) (lf 9297996778346138517550) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134419) (lf 124809335013408) (lf 14430134419) (lf 14430134419)) (node (lf 2089211) (lf 7969822183543728963604) (lf 2089211) (lf 2089211))) (node (node (lf 14026940557) (lf 1135001672419213340) (lf 14026940557) (lf 14026940557)) (node (lf 99517816152213) (lf 1035926877187637300) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288921) (lf 990869992742436876) (lf 6510288921) (lf 6510288921)) (node (lf 3178789) (lf 1044938477709787158) (lf 3178789) (lf 3178789))) (node (node (lf 12550660243) (lf 1144031961552699420) (lf 12550660243) (lf 12550660243)) (node (lf 1515697) (lf 102261292908602) (lf 1515697) (lf 1515697)) (node (lf 9076870068535266394278) (lf 999906878811570188) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359067) (lf 999913477223612448) (lf 3359067) (lf 3359067))) (node (node (lf 774711505958748292) (lf 810742496161595436) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14698504387) (lf 9371927890719907987540) (lf 14698504387) (lf 14698504387)) (node (lf 202317522370608) (lf 999900281875922958) (lf 202317522370608) (lf 202317522370608)) (node (lf 1105948) (lf 1044938479454617648) (lf 1105948) (lf 1105948))))) (node (node (node (node (lf 548883) (lf 86870344892446) (lf 1044942878038065208) (lf 548883)) (node (lf 3288670245) (lf 8486340038001930223660) (lf 3288670245) (lf 3288670245)) (node (lf 130306155323533) (lf 1022407284762116108) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023635) (lf 127558113935374) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 8926298190) (lf 1155085) (lf 1155085)) (node (lf 34637770743823) (lf 1135002771931299886) (lf 34637770743823) (lf 34637770743823)) (node (lf 119311307415701) (lf 1130506872374657072) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783967) (lf 1044943975133790228) (lf 17114783967) (lf 17114783967))) (node (node (lf 83417800140907063963435012) (lf 1035926877187244060) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 14362001486) (lf 1531963) (lf 1531963)) (node (lf 14967070923) (lf 999881590043754508) (lf 14967070923) (lf 14967070923)) (node (lf 3277113) (lf 738678303980027936) (lf 3277113) (lf 3277113))) (node (node (lf 1302559) (lf 8486285987109820284958) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 9298194943326812946490) (lf 117111747322053) (lf 117111747322053)) (node (lf 2056429) (lf 7674512145478718750734) (lf 2056429) (lf 2056429)) (node (lf 3457383) (lf 7674692301558441803812) (lf 3457383) (lf 3457383)))) (node (node (node (lf 172037) (lf 94564442800135) (lf 1044942878306500668) (lf 172037)) (node (lf 3959791659) (lf 963864884968865836) (lf 3959791659) (lf 3959791659)) (node (lf 53331750412365) (lf 1022425976594284558) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566517) (lf 720657308400746516) (lf 8389566517) (lf 8389566517))) (node (node (lf 43433863667727) (lf 1144031962157006934) (lf 43433863667727) (lf 43433863667727)) (node (lf 11215841098488869093392) (lf 837768493180338228) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110882003) (lf 1022431477239513148) (lf 122610110882003) (lf 122610110882003)) (node (lf 3195149) (lf 7674566193072293806102) (lf 3195149) (lf 3195149))) (node (node (lf 118208171532435) (lf 954865381221548060) (lf 118208171532435) (lf 118208171532435)) (node (lf 68723570860061) (lf 126458199326806) (lf 68723570860061) (lf 68723570860061)) (node (lf 1144036915530088606) (lf 7969732107153134878732) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3178821) (lf 999895885037305888) (lf 3178821) (lf 3178821))) (node (node (lf 53328528793629) (lf 9371783745845017919518) (lf 53328528793629) (lf 53328528793629)) (node (lf 1035937878814244998) (lf 1135019264605716556) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893005) (lf 6125039686479826386958) (lf 893005) (lf 893005)) (node (lf 3506547) (lf 990888686185218086) (lf 3506547) (lf 3506547)))) (node (node (node (lf 335889) (lf 98965106835508) (lf 127557308121150) (lf 335889)) (node (lf 26941055082509) (lf 102266258800686) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912656949392) (lf 1022431474689376278) (lf 114912656949392) (lf 114912656949392)) (node (lf 17114783959) (lf 7674593213570546450452) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214731789) (lf 1134993975837704220) (lf 2214731789) (lf 2214731789)) (node (lf 31339638579237) (lf 9371900851529957670964) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191327264458147414166) (lf 124809469689944) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211543) (lf 7674638250666331865110) (lf 3211543) (lf 3211543))) (node (node (lf 5973155865) (lf 6711525404) (lf 5973155865) (lf 5973155865)) (node (lf 1135011022429913260) (lf 139653412798566) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 13134604257418382426148) (lf 846753699920838668) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3457359) (lf 936836688792502304) (lf 3457359) (lf 3457359))) (node (node (lf 12013838499) (lf 86868130267166) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 6711672910) (lf 14564270277) (lf 14564270277)) (node (lf 909359) (lf 990883187016384526) (lf 909359) (lf 909359)) (node (lf 3539325) (lf 127558114132006) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1646737) (lf 16912449543) (lf 1044953874094030918) (lf 1646737)) (node (lf 130304007577741) (lf 963865983540903982) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 1022420480512458788) (lf 1744981) (lf 1744981)) (node (lf 1711436586065756268) (lf 846758097967349780) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7674638256168252850316) (lf 918829986595848220) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702591025317) (lf 112162668904506) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311374647496) (lf 6051198665889813790732) (lf 119311374647496) (lf 119311374647496)) (node (lf 3162407) (lf 127553415659542) (lf 3162407) (lf 3162407))) (node (node (lf 14698373279) (lf 6711672860) (lf 14698373279) (lf 14698373279)) (node (lf 1597507) (lf 954865382027067450) (lf 1597507) (lf 1597507)) (node (lf 15638249640) (lf 1044943974596919308) (lf 15638249640) (lf 15638249640)) (node (lf 3490139) (lf 1044953871543894048) (lf 3490139) (lf 3490139))) (node (node (lf 1368103) (lf 9371756731943835041836) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 1144030862041186388) (lf 44535388921925) (lf 44535388921925)) (node (lf 958563) (lf 7969840194643703595022) (lf 958563) (lf 958563)) (node (lf 6442680327) (lf 990906279042613296) (lf 6442680327) (lf 6442680327))))) (node (node (node (node (lf 1138823) (lf 1134993976442454046) (lf 1044949475107930168) (lf 1138823)) (node (lf 11879653543) (lf 8043699245025388494892) (lf 11879653543) (lf 11879653543)) (node (lf 130306960629901) (lf 1022420478901846028) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056371) (lf 6936651393026784149524) (lf 2056371) (lf 2056371))) (node (node (lf 81000833945388945089052676) (lf 138547525812302) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403519221903) (lf 12080234548) (lf 131403519221903) (lf 131403519221903)) (node (lf 134705007206549) (lf 1022431476434206768) (lf 134705007206549) (lf 134705007206549)) (node (lf 2081020) (lf 990910675210141716) (lf 2081020) (lf 2081020))) (node (node (lf 117110136283283) (lf 13690830876) (lf 117110136283283) (lf 117110136283283)) (node (lf 11585104750433446281258) (lf 15435874382) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 139103053766861) (lf 6493974566855176880140) (lf 139103053766861) (lf 139103053766861)) (node (lf 3440955) (lf 1044925284241145888) (lf 3440955) (lf 3440955))) (node (node (lf 34636696838159) (lf 112160789856286) (lf 34636696838159) (lf 34636696838159)) (node (lf 954875284410613892) (lf 981896874993238092) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056431) (lf 1044916486940033038) (lf 2056431) (lf 2056431)) (node (lf 3539307) (lf 1044938478649311268) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1220741) (lf 1135001673023848492) (lf 999913479102660668) (lf 1220741)) (node (lf 11611234467) (lf 9298140892434703007788) (lf 11611234467) (lf 11611234467)) (node (lf 5436465169) (lf 1022405086275698708) (lf 5436465169) (lf 5436465169)) (node (lf 16980549845) (lf 999887088138846228) (lf 16980549845) (lf 16980549845))) (node (node (lf 81605370723245044590043142) (lf 9060515936) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11879686313) (lf 918833286473154612) (lf 11879686313) (lf 11879686313)) (node (lf 135804653084887) (lf 15571116094) (lf 135804653084887) (lf 135804653084887)) (node (lf 3162383) (lf 1044923084546768918) (lf 3162383) (lf 3162383))) (node (node (lf 963857191877664902) (lf 1035930175722176540) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 68723570745373) (lf 14630551642) (lf 68723570745373) (lf 68723570745373)) (node (lf 193520556769360) (lf 990883186882166796) (lf 193520556769360) (lf 193520556769360)) (node (lf 3342661) (lf 7674674284960909033504) (lf 3342661) (lf 3342661))) (node (node (lf 53328528777233) (lf 963857187447881758) (lf 53328528777233) (lf 53328528777233)) (node (lf 1646665) (lf 116554675683406) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 7305631307199385174030) (lf 7315693613) (lf 7315693613)) (node (lf 3424633) (lf 1044936279760240678) (lf 3424633) (lf 3424633)))) (node (node (node (lf 598057) (lf 98964972798004) (lf 15571075134) (lf 598057)) (node (lf 90673421184014633310388236) (lf 119858445107246) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107619411) (lf 1022407286104293408) (lf 6107619411) (lf 6107619411)) (node (lf 206716105818168) (lf 6936768486617095995412) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 5436088337) (lf 837764092583575580) (lf 5436088337) (lf 5436088337)) (node (lf 64325255864341) (lf 981883681256456244) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 15571116252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326231) (lf 7969822184643240591382) (lf 3326231) (lf 3326231))) (node (node (lf 14563877015) (lf 963886874261880860) (lf 14563877015) (lf 14563877015)) (node (lf 69823216607263) (lf 8043699252721969889338) (lf 69823216607263) (lf 69823216607263)) (node (lf 13208400242012121219110) (lf 999902480764993548) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391829) (lf 127554086748192) (lf 3391829) (lf 3391829))) (node (node (lf 8338730055520019054755) (lf 1144001175227236382) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638143177) (lf 139646433263694) (lf 15638143177) (lf 15638143177)) (node (lf 8523735119) (lf 6936768483318561112078) (lf 8523735119) (lf 8523735119)) (node (lf 3441023) (lf 1044936280431329328) (lf 3441023) (lf 3441023)))) (node (node (node (lf 7379454317793767374980) (lf 102263507648570) (lf 990910679236673616) (lf 7379454317793767374980)) (node (lf 130304812884109) (lf 1135002771931119662) (lf 130304812884109) (lf 130304812884109)) (node (lf 12544308436063486623764) (lf 1022431475628900388) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 14020088513050675347516) (lf 999902481301864468) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1220755) (lf 981880382318559260) (lf 1220755) (lf 1220755)) (node (lf 9002857885867424759972) (lf 12483035194) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311374549144) (lf 6936642381429482881036) (lf 119311374549144) (lf 119311374549144)) (node (lf 3391789) (lf 999907978994302998) (lf 3391789) (lf 3391789))) (node (node (lf 119857371824266) (lf 126450683117596) (lf 119857371824266) (lf 119857371824266)) (node (lf 14161584323) (lf 963872581550260282) (lf 14161584323) (lf 14161584323)) (node (lf 15638003880) (lf 1044949472155140108) (lf 15638003880) (lf 15638003880)) (node (lf 3408225) (lf 1044926384021225508) (lf 3408225) (lf 3408225))) (node (node (lf 96218610196643) (lf 116559775957036) (lf 96218610196643) (lf 96218610196643)) (node (lf 12249124496039062568972) (lf 1135024762163822678) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974931) (lf 936826793187852302) (lf 974931) (lf 974931)) (node (lf 138547391594524) (lf 999917876343930928) (lf 138547391594524) (lf 138547391594524)))))) (node (node (node (node (node (lf 90119) (lf 918821194328277022) (lf 7674692312553558081592) (lf 90119)) (node (lf 1035920284480454790) (lf 126455380754476) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 112713566560397) (lf 1144034160576069722) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395718072385586) (lf 999907978457432078) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476770955) (lf 1135019265209892940) (lf 127558248693840) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 8043744282121173909550) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510330785989) (lf 1022413883576811558) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980353213) (lf 120956211675156) (lf 16980353213) (lf 16980353213))) (node (node (lf 14161207443) (lf 12080021532) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 116561923440716) (lf 1515577) (lf 1515577)) (node (lf 190223699632202) (lf 990873291277369356) (lf 190223699632202) (lf 190223699632202)) (node (lf 3244337) (lf 999917874599100438) (lf 3244337) (lf 3244337))) (node (node (lf 18143888187405) (lf 774706002561171486) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 9371927876426256826426) (lf 55531042054213) (lf 55531042054213)) (node (lf 909355) (lf 127558113918988) (lf 909355) (lf 909355)) (node (lf 3391845) (lf 999895885305741348) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335435) (lf 11543814188) (lf 127558248497208) (lf 1335435)) (node (lf 15637749925) (lf 94564443078700) (lf 15637749925) (lf 15637749925)) (node (lf 8707854107422429315212) (lf 124809334849548) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 999881590580625428) (lf 2007157) (lf 2007157))) (node (node (lf 774698310208405636) (lf 116554675683335) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781442908838841073806) (lf 12080414772) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9002984002601856041108) (lf 127558583975984) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178761) (lf 6051252714582900473878) (lf 3178761) (lf 3178761))) (node (node (lf 954862087250813060) (lf 786460) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1126003273486450858) (lf 14227865684) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 138553297895628) (lf 999887087601975308) (lf 138553297895628) (lf 138553297895628)) (node (lf 3277117) (lf 6789194540624220913696) (lf 3277117) (lf 3277117))) (node (node (lf 122606352326807) (lf 10603986974) (lf 122606352326807) (lf 122606352326807)) (node (lf 98530627489893313900199942) (lf 1144026463994495052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056395) (lf 6936651389728249266190) (lf 2056395) (lf 2056395)) (node (lf 3457393) (lf 999913477492047908) (lf 3457393) (lf 3457393)))) (node (node (node (lf 319495) (lf 95666437734446) (lf 122060556173372) (lf 319495)) (node (lf 11745452171) (lf 98967723868206) (lf 11745452171) (lf 11745452171)) (node (lf 6510223377) (lf 1022425976996937748) (lf 6510223377) (lf 6510223377)) (node (lf 1040503) (lf 7231862348601457147924) (lf 1040503) (lf 1040503))) (node (node (lf 783713206245908614) (lf 10603446300) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12550840499) (lf 98962489589812) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631495) (lf 124809335406672) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178773) (lf 1044925283570057238) (lf 3178773) (lf 3178773))) (node (node (lf 3825410071) (lf 112156629106716) (lf 3825410071) (lf 3825410071)) (node (lf 16980091067) (lf 15435874400) (lf 16980091067) (lf 16980091067)) (node (lf 827491) (lf 999895883695128588) (lf 827491) (lf 827491)) (node (lf 3375437) (lf 846764695037116448) (lf 3375437) (lf 3375437))) (node (node (lf 10805829785) (lf 1134993975838097438) (lf 10805829785) (lf 10805829785)) (node (lf 5973286981) (lf 117654455763022) (lf 5973286981) (lf 5973286981)) (node (lf 16980484269) (lf 1044923084009897998) (lf 16980484269) (lf 16980484269)) (node (lf 3219847) (lf 120957419634726) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1646727) (lf 14228168788) (lf 1044953873959813188) (lf 1646727)) (node (lf 103915460059301) (lf 139649654702126) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916691) (lf 1022425977802244128) (lf 14295916691) (lf 14295916691)) (node (lf 1007707) (lf 1044931880505704468) (lf 1007707) (lf 1007707))) (node (node (lf 14026940559) (lf 981879282806915100) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740181) (lf 1035926877187604532) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288981) (lf 639588117061419020) (lf 6510288981) (lf 6510288981)) (node (lf 3211553) (lf 7674692293861860409366) (lf 3211553) (lf 3211553))) (node (node (lf 14563942553) (lf 117654187327516) (lf 14563942553) (lf 14563942553)) (node (lf 1548473) (lf 963872580610670650) (lf 1548473) (lf 1548473)) (node (lf 131407143297191) (lf 120955674804236) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227993) (lf 999907979665391648) (lf 3227993) (lf 3227993))) (node (node (lf 99517413499043) (lf 98967589650476) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758980291) (lf 963886875201421396) (lf 13758980291) (lf 13758980291)) (node (lf 17114718383) (lf 999895883829346318) (lf 17114718383) (lf 17114718383)) (node (lf 94560953008135) (lf 7969840213335401267248) (lf 94560953008135) (lf 94560953008135))))) (node (node (node (node (lf 286731) (lf 954849991481524254) (lf 1044938479991488568) (lf 286731)) (node (lf 2751782949) (lf 7822257251347178405932) (lf 2751782949) (lf 2751782949)) (node (lf 114912724033677) (lf 1022395190134030348) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007251) (lf 990910674807488526) (lf 2007251) (lf 2007251))) (node (node (lf 13624270987) (lf 8926265422) (lf 15571075292) (lf 13624270987)) (node (lf 34637904994343) (lf 9298140893534214635566) (lf 34637904994343) (lf 34637904994343)) (node (lf 134705007239381) (lf 124809335062566) (lf 134705007239381) (lf 134705007239381)) (node (lf 14093884496544902529086) (lf 1044942875622146068) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 29139004497941) (lf 954862082686615580) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622761) (lf 13691027532) (lf 12416622761) (lf 12416622761)) (node (lf 14832853203) (lf 6936651388628737638412) (lf 14832853203) (lf 14832853203)) (node (lf 3178809) (lf 6493992592248802672672) (lf 3178809) (lf 3178809))) (node (node (lf 1279055281669775380) (lf 783713201815928862) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 112713432342723) (lf 1144016568389992506) (lf 112713432342723) (lf 112713432342723)) (node (lf 109412288176133264657432618) (lf 6493920524759159963662) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3359079) (lf 990893084097576996) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597603) (lf 918828891043889196) (lf 120958896029756) (lf 1597603)) (node (lf 8560118009301034123428) (lf 954857685445673004) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12322920481182758551622) (lf 1022408384407977998) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958517) (lf 6493974571253223391252) (lf 958517) (lf 958517))) (node (node (lf 1171471) (lf 117656670470230) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 837768491972378676) (lf 1450033) (lf 1450033)) (node (lf 48934106587207) (lf 1022431476971077688) (lf 48934106587207) (lf 48934106587207)) (node (lf 3293449) (lf 6936696430122569564182) (lf 3293449) (lf 3293449))) (node (node (lf 10256777031044749778950) (lf 17046683676) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 68723570860085) (lf 119861129461846) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699579551) (lf 7231862344203410636812) (lf 140202699579551) (lf 140202699579551)) (node (lf 3277119) (lf 7674638256163890004000) (lf 3277119) (lf 3277119))) (node (node (lf 14966579343) (lf 139648580960286) (lf 14966579343) (lf 14966579343)) (node (lf 127008023060679) (lf 112156897706060) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 990874390923231246) (lf 1941613) (lf 1941613)) (node (lf 3359091) (lf 127558114115620) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1368199) (lf 1135002772535476270) (lf 122059078811710) (lf 1368199)) (node (lf 1417261) (lf 8043591159733843034158) (lf 1417261) (lf 1417261)) (node (lf 114912656949392) (lf 1022405086409916438) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523800663) (lf 1044925283435839508) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731791) (lf 86867861291036) (lf 2214731791) (lf 2214731791)) (node (lf 12550824083) (lf 7896161325630509187124) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 127558584238160) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293461) (lf 6789194535126662774806) (lf 3293461) (lf 3293461))) (node (node (lf 5972893717) (lf 117653516173340) (lf 5972893717) (lf 5972893717)) (node (lf 16980091061) (lf 16912449636) (lf 16980091061) (lf 16980091061)) (node (lf 1859747) (lf 990893082486964236) (lf 1859747) (lf 1859747)) (node (lf 3490125) (lf 1044938478380875808) (lf 3490125) (lf 3490125))) (node (node (lf 2617548835) (lf 963857188387471390) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 119853479051342) (lf 14564270279) (lf 14564270279)) (node (lf 909415) (lf 6936723447322287325198) (lf 909415) (lf 909415)) (node (lf 3441021) (lf 999913477626265638) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1646725) (lf 1089636) (lf 999913479773749318) (lf 1646725)) (node (lf 97318390243469) (lf 918829986730311726) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 124809469231136) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 990893083023835156) (lf 2056411) (lf 2056411))) (node (node (lf 11879587985) (lf 1144008871808172060) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447589) (lf 1135006070466183220) (lf 103916265447589) (lf 103916265447589)) (node (lf 103971162662587912732344344) (lf 999877191997177868) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195173) (lf 936831191234363414) (lf 3195173) (lf 3195173))) (node (node (lf 14698143891) (lf 119853479051292) (lf 14698143891) (lf 14698143891)) (node (lf 1515681) (lf 1035930175722340410) (lf 1515681) (lf 1515681)) (node (lf 9076843046387410583718) (lf 1044942875085275148) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391835) (lf 1044949473497317408) (lf 3391835) (lf 3391835))) (node (node (lf 810740302977712260) (lf 8043591158634331406380) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14698504331) (lf 116554944217172) (lf 14698504331) (lf 14698504331)) (node (lf 1657385143260282928) (lf 1044936278149627918) (lf 1657385143260282928) (lf 1657385143260282928)) (node (lf 9060335644) (lf 120958090723376) (lf 9060335644) (lf 9060335644))))) (node (node (node (node (lf 548899) (lf 86868129726471) (lf 999907981276004408) (lf 548899)) (node (lf 3825541157) (lf 9297996777246626889772) (lf 3825541157) (lf 3825541157)) (node (lf 130306960629957) (lf 1022408384273760268) (lf 130306960629957) (lf 130306960629957)) (node (lf 2023603) (lf 127558248153102) (lf 2023603) (lf 2023603))) (node (node (lf 24740957921293) (lf 9060515918) (lf 24740957921293) (lf 24740957921293)) (node (lf 34637770711055) (lf 1144009971320258606) (lf 34637770711055) (lf 34637770711055)) (node (lf 134704738771093) (lf 124806381420592) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114718431) (lf 990906277163565076) (lf 17114718431) (lf 17114718431))) (node (node (lf 83418980732527781374738436) (lf 1135006070465789980) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665770) (lf 14630469710) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675210) (lf 1044917586317459468) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309881) (lf 7674584212968361459744) (lf 3309881) (lf 3309881))) (node (node (lf 18144022421519) (lf 98966650126366) (lf 18144022421519) (lf 18144022421519)) (node (lf 7822338331541218279556) (lf 9371981919621785370682) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1941707) (lf 7969660050658608447502) (lf 1941707) (lf 1941707)) (node (lf 3359083) (lf 7969840206738331500580) (lf 3359083) (lf 3359083)))) (node (node (node (lf 303109) (lf 94567060471852) (lf 1044943977818144828) (lf 303109)) (node (lf 3959808043) (lf 9298122878036193493036) (lf 3959808043) (lf 3959808043)) (node (lf 5436465229) (lf 1022431474152505358) (lf 5436465229) (lf 5436465229)) (node (lf 7852564565) (lf 7674566191972782178324) (lf 7852564565) (lf 7852564565))) (node (node (lf 81604190059559036492267526) (lf 119855693693018) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879702701) (lf 9297996781644673400884) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748167) (lf 1022435875286089788) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244301) (lf 7969714098252183502870) (lf 3244301) (lf 3244301))) (node (node (lf 711652314142883974) (lf 981886979388424220) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 33538661785629) (lf 138552827412566) (lf 33538661785629) (lf 33538661785629)) (node (lf 139652943790238) (lf 999889286625263628) (lf 139652943790238) (lf 139652943790238)) (node (lf 3195205) (lf 1044931881311010848) (lf 3195205) (lf 3195205))) (node (node (lf 53328528793625) (lf 918821190637289502) (lf 53328528793625) (lf 53328528793625)) (node (lf 8486466154191170060422) (lf 1144026463994675276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892973) (lf 6493974567954688507918) (lf 892973) (lf 892973)) (node (lf 3252619) (lf 999895885439959078) (lf 3252619) (lf 3252619)))) (node (node (node (lf 598033) (lf 954862085975212084) (lf 120960775290942) (lf 598033)) (node (lf 33538393350157) (lf 112161863598126) (lf 33538393350157) (lf 33538393350157)) (node (lf 1728595) (lf 124809334931478) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 990883187419037716) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288473613) (lf 1144001175226662940) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286629) (lf 963869282746941492) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571222) (lf 122060287205464) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227927) (lf 999895884366217238) (lf 3227927) (lf 3227927))) (node (node (lf 10268893333) (lf 126450682937372) (lf 10268893333) (lf 10268893333)) (node (lf 34638576082975) (lf 139654889193596) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076771388835266596) (lf 7674692288364302270476) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244369) (lf 972865486348337184) (lf 3244369) (lf 3244369))) (node (node (lf 11476983971) (lf 1134993975838244894) (lf 11476983971) (lf 11476983971)) (node (lf 15638012101) (lf 138546787385422) (lf 15638012101) (lf 15638012101)) (node (lf 8523735143) (lf 999890386271125518) (lf 8523735143) (lf 8523735143)) (node (lf 3359103) (lf 6936804530807277813808) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1384601) (lf 17046741118) (lf 122060556255302) (lf 1384601)) (node (lf 103915460010125) (lf 981880382318821422) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972369477) (lf 1022424878559035428) (lf 48933972369477) (lf 48933972369477)) (node (lf 14020088513050675347516) (lf 7674692292762348781588) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1204243) (lf 95662746484764) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 12482887738) (lf 134702591025301) (lf 134702591025301)) (node (lf 977398781112287384) (lf 6124985642184786214924) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3227943) (lf 7674737329858134196246) (lf 3227943) (lf 3227943))) (node (node (lf 14698373267) (lf 126450683084828) (lf 14698373267) (lf 14698373267)) (node (lf 4765294659) (lf 8486457139288823463994) (lf 4765294659) (lf 4765294659)) (node (lf 128108541313192) (lf 7969930265536739541004) (lf 128108541313192) (lf 128108541313192)) (node (lf 3539291) (lf 122060555943968) (lf 3539291) (lf 3539291))) (node (node (lf 10846892702916925472774) (lf 102266124582956) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 44535388921869) (lf 981902373222563926) (lf 44535388921869) (lf 44535388921869)) (node (lf 958547) (lf 990895281644470286) (lf 958547) (lf 958547)) (node (lf 8926298140) (lf 999913478297354288) (lf 8926298140) (lf 8926298140))))) (node (node (node (node (lf 1204359) (lf 1134993975837704199) (lf 990910677626060856) (lf 1204359)) (node (lf 12416524455) (lf 918828888426643500) (lf 12416524455) (lf 12416524455)) (node (lf 8707854109071898132676) (lf 1022424876948422668) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859795) (lf 675621312126959636) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017446539126980612) (lf 139647037456462) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 116560312827956) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470204565) (lf 936845487771353136) (lf 134704470204565) (lf 134704470204565)) (node (lf 3416479) (lf 999917874464882708) (lf 3416479) (lf 3416479))) (node (node (lf 117110136316053) (lf 639004) (lf 117110136316053) (lf 117110136316053)) (node (lf 11585104751532957909034) (lf 16912449614) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 139103053717709) (lf 6936696424625011425292) (lf 139103053717709) (lf 139103053717709)) (node (lf 3473723) (lf 6494001599448057430048) (lf 3473723) (lf 3473723))) (node (node (lf 10805829783) (lf 10603839518) (lf 10805829783) (lf 10805829783)) (node (lf 954875284611965060) (lf 112156629123148) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1958091) (lf 5903633721598635327502) (lf 1958091) (lf 1958091)) (node (lf 3285391) (lf 936838887815757860) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1351813) (lf 1135001673158066220) (lf 1044949475376365628) (lf 1351813)) (node (lf 12550774955) (lf 9371927868729675431980) (lf 12550774955) (lf 12550774955)) (node (lf 5436448841) (lf 1022407285298987028) (lf 5436448841) (lf 5436448841)) (node (lf 16980549813) (lf 1044923084412551188) (lf 16980549813) (lf 16980549813))) (node (node (lf 96216999387275) (lf 138547391594592) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879686289) (lf 9371864822732938641460) (lf 11879686289) (lf 11879686289)) (node (lf 122610110881943) (lf 127558584139844) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211535) (lf 6789140491931134230550) (lf 3211535) (lf 3211535))) (node (node (lf 963857191810515078) (lf 1135009369000722460) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11658900734477227950124) (lf 126458467762266) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 193520556769312) (lf 6936768482219049484300) (lf 193520556769312) (lf 193520556769312)) (node (lf 3162439) (lf 7969822190140798730272) (lf 3162439) (lf 3162439))) (node (node (lf 10625473221738958618640) (lf 981871586225799198) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 4899528773) (lf 116554944118862) (lf 4899528773) (lf 4899528773)) (node (lf 8389501005) (lf 7674566188674247294990) (lf 8389501005) (lf 8389501005)) (node (lf 3449251) (lf 846767993571999782) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760605869320014184452) (lf 13691297868) (lf 7674737355146901635140) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 11677728814) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107586627) (lf 1022408385615937568) (lf 6107586627) (lf 6107586627)) (node (lf 1693418338862694456) (lf 792714902438805524) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 5436219409) (lf 918828887084204060) (lf 5436219409) (lf 5436219409)) (node (lf 33538661720085) (lf 981883681524891700) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777753) (lf 15571116254) (lf 1777753) (lf 1777753)) (node (lf 3391773) (lf 990893083158052886) (lf 3391773) (lf 3391773))) (node (node (lf 10805780629) (lf 116554675683356) (lf 10805780629) (lf 10805780629)) (node (lf 1432179320012783646) (lf 918836585008037946) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 131407277777095) (lf 1044938477038698508) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424597) (lf 7674728328156437577760) (lf 3424597) (lf 3424597))) (node (node (lf 1351717) (lf 6641611587432091074604) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 1135033558256894030) (lf 5302231115) (lf 5302231115)) (node (lf 8523735087) (lf 792711603903922190) (lf 8523735087) (lf 8523735087)) (node (lf 3473791) (lf 846773491130138672) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1138699) (lf 102263507681338) (lf 999917878491414608) (lf 1138699)) (node (lf 6936768500368374268044) (lf 1144009971320078382) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544308436063486509076) (lf 936838890701586468) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16980549853) (lf 1044938477575569428) (lf 16980549853) (lf 16980549853))) (node (node (lf 12013707411) (lf 95663954444316) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 12483067962) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311240331416) (lf 666609714825691148) (lf 119311240331416) (lf 119311240331416)) (node (lf 3440941) (lf 990906277297782806) (lf 3440941) (lf 3440941))) (node (node (lf 119859250970770) (lf 138546787418140) (lf 119859250970770) (lf 119859250970770)) (node (lf 13624729795) (lf 8486466146488078221370) (lf 13624729795) (lf 13624729795)) (node (lf 893003) (lf 990910674673270796) (lf 893003) (lf 893003)) (node (lf 3473761) (lf 6789194542823244169252) (lf 3473761) (lf 3473761))) (node (node (lf 127005338443943) (lf 117659287601196) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912724082885) (lf 1135024762163855446) (lf 114912724082885) (lf 114912724082885)) (node (lf 974899) (lf 120955809021966) (lf 974899) (lf 974899)) (node (lf 138547525812252) (lf 122060556075056) (lf 138547525812252) (lf 138547525812252)))))))
set_option maxRecDepth 524288 in
private def p33311 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e602681388277013409d413f809a04fa09ec04d0279031e02580c68183012c06040c38096030a056c03b015904de0268136a35700f4093456f8a9615ba2b6c54b0ad915ae2a5856a83d700fc0f541f3807e07ca0f7c03f03dd07c601f81f0873301041cc439780820e5a1cec04107390e6e020839a873f01041cf43278ce20c9a854c66321511a263358688a28f013c8a350f5808243d2047c08f0b5946a6286817ea34f169412582490c4a4696235846d0061096e2de81e304b5468e02884d4a343153c2d281ef0505467e23084a6a33b359c74381871eb1466e1e783d50705466675081871b09465e78d8e3d05b63d0a8cac01d003e05f233ec6630cf91f2e84a87848ea31d443e551938c6216e433bc6630ced1c063d48700a14b0f8c84b46798cc619e27a8c23721493a0622e85048eab1ea43aa4d619d1635ac0c38f5c8e333a047a881871ac119f633e87188f170b44312470d8f161ea438646ff8f121efc37f46378c6e181a8c8c1e318e9463e1078c90a31b1684141476d8eda1f643bd853c8f271e4c3df8752a3171ea43c546ab8f6e1aac02f46ad80be1ab40f251898f121efc3e7518782b601f28c2c4bb098606c2369c7c50da51ec63e687b10c0d460e258888ca2f345e436b46c98f8e1b228c0c6e903891b1638487790d8945fe07c812aa2fb057409b517b8c721ece3df87b30c0d1b9637286bd8f8a1af23b3c76722f31edc37446b58f8e1ad28bbc16701de01f28bac75b08f922f645c88bd00f91ab637786a88957017c356876883031d9c3db875682ff0604012817e8947128c30784aaa2e706d42a05171859e0b341f551278a8242f685e876c8ecb1efc3b2509188c642423cbc58f0bd6449c3cb516f81e601f2350c6690d4145b63998722a2d70adc1525169856e0aa23cac7a90f29459e86187c8a2cb19a428347518f9a1df2326c7c90fb21d422ebc64d0bae1a328b1c3a50ab5458630882cd09420e4c018515f8b86026485d515d87ae01f28adc6eb22b31ab402f47138f6e1c4a38bc7790e2d44d62b285788faf1744346479b8f36163a34fc69f0f951d2e21b85ee8d4b199c3eb87db0d4a1a7c3e4876f0e95445612285ac8ceb199c33a91152269455e33882450bce0c9c30b8698a22b1db434686a50be644528aac7d90ed944d633385070a0a161489a46918cca1a428a9c07500f2072a3c0c7490d3e1df42a046758cc61f5c3ed86a50d3e1f243b786748d471a8c3c046758a0e14142bf85f70ce94546081817ca29f040c09f514d8d161a728a5c63d094913e618382af06e513d627a807909f1119e23284670061136e338869889ab136c30a84d4a29308ac2bc51478a96153c10251458d4a1e5c2c747758d461dd28a1c5bf228319942818675227f1f24352876d0fae42ba281c3e30bba19942f985f70d1a1144281513d8f9a1dba89dc09302ee0fb401843eb87d60f9c018445188a21dba89cc02d02f944de1a585c7050144d62fe868ca26715342a78030a263193c346474d8f521d32897c5b7086e0f7c04c83faa25b17b4895c7cb0f9a1e8a894d0950f41449e3ec87a0a24b172487451238ba21a3e332868ea2430764105511f848a0aa2888d1110fad44763df87928b3b16842ce8347064d1e663cc858ea237163c3b987a90f350a362c0858d0bde0a3421851198b66445e33186748d1b199434651158f9219d23a3c7d70fb21d1a889c76d22231f643e4510f84061794103510d809e080c2f290c88d5b1e7c356510b86f20ed2182c03f043607440f742fb85f6184418240a7807609cc05351098d921f1c373510781aa06fa07fc10101fe1892882c2c7064d440e30b862309a5440625a84bd0c4943fe79b82191e8943f62a585670b5943ee0e881eca1f30bec1138578a1ef0bfc320839a849b014412650f58a9a0e62879d0e90b5a19bc0c250f1843a086c14050ef9ec20f147b750ed9ed20efc7b0424d86fe0eca0ebc1d7049943ae1e583cd083d43a6338823f0b59439e792820f1e39439607e8120a1c7086418650e181fa058409050df847617241f485aca1bb01d40398061040e00bc1db50db899a131c31250d9879a114a86bc05107a201f286ac54b0cda194c31250d384ee432a868c0fd05e60482867d0cb0152172414050cd87b615ea865c03b014d1bbe3e386eea193086c02781d1040d431e027821d04111cfe3e2873e8cfb1a943e4867ca183198c38c87210d4a1a8c3e487750e97141428385f70afe19f2350c31d0c0a1422130c1e3066e098231bc7b30f7e1c721fec66506b643048564261871218dc04c85470aae1e2435086ff0e9609842c683fca18b05bc0b98030a1871f6438c50c1a14e1a3a85fd0ab0a7942f63ec877a88a31a7c3ed444b889601d422850bb886a0f7c1fd5029a05235541fc902aa17310d42a042618b86098285bc5c706a20a12851c5470c7216f485150b5858e0c0a859c4e10a7942c636b87b70d8142be33285dd07c61a342fe8502a15b19941ad8331046a0c6a855d0950ef542a631a85c1067219da853c7db0e371f3438d426181320982852c2c5062d428e0f18556a14310d429e509f87ae15ea84ec2370a0a181418f509b8cca177c119868f0b1e1f6c3ccc7cd0f3142661668206a12f199c22d8502a12b1f643eb50938c7a1a22848c51b0a2d15d61ef83a5085d15ce2b9807b0ae9) (ReplayFast.packedGroup 6 0x30a95fc68f214e0c5a95ec087257703b405452b9844607ba896d12d222d4ade11281eca56b15642bc515d8082457200ad15900be1b643a2812d002a0e9a959c46909ad4ac63bc865ca55f190423384a6a55b03440678f2ea55703740698db6a5531b5c09452a788f2243a952c035007200dc72352a38792333a950cf331ff73fec29d8ff4a53f469426b529d8c2e188c26b47bf87961efa94dc7790fb94a660e781e4a52f09bc0f65295989a0b7c64252938cfe18f41cd841ea52342ac2a0528f867a170433d528d82c646aa945c4e102264a2622c847ca50f03a4056528582b204f2941c0e3018d4a0608a927f8d921b5293ec08b02f949ee3148678a4f31ae436651238c8e448a93bc6410c4949d61ee857ca4e7078c31c8554a4e30d74938479f865e1e7a938c5df0d2149be1a2921ea4db19243d9526b86ae08dc3bb916d063d49a611d8284a4cf08ec1545265847616b2931c45b0a09469e16391a7220949861908624a4bf1144283525d8eba1f6a92dc6570c4949662c48508a4af020c01852558bce1a62929c5c1222d49463149116a49f055c09b524d8cae15b2925c245241d492619d92478c6a19e2922c7250d960452921d1550a0d456e8ad81bea48301ec03b84fea47f18a48de523d8b560a1291dc15d027948e610f8208a46f01cc03b81caa46b05940e58073062548ce23084a4a463190417f522f872612823e1c6a30f8548b60388454a4570b1c17f522984f216b2913c159026d489603884fea44708d418d5221a15614fa90fc23f064d48761638624a43708d418e52198b7218c488b5217847e483a90ac2490496119a909c087219548460f382808dc31b840c8520f86864412906d0950a121614346520b804e0b42904c7750a09481e23184a0a223444433b52058bca15aa901c1d503d548062e585aca3ff0de41d951b1a37a10d48d887d2a3fb19dc8b38318a3f7178c32983cf07ba15aa8fcc5e30ca615c42b582210af947de23084a0817f091c05f82a8a3eb0e6425051f38442080a8f8c63323791cc61c5873100bd47be3158552a3db1e9c32d91eb8e861ee28f4c7790cb5479e23183950a3212828f2c30705f9478e34f87baa3c3040c0ad8136a3bf18ac32e51dd845a15ea3b2c2a90556090c10344b389661d943b851db8e121aba8ecc1610241475e1228326a3a3474428351d585a2009c0bd40c9811603228e9c0ff024147468898676a39f170433b51c1836a47028e6c12d0da61a9a8e5c08b01854726081817aa38f0aec15c807ca38b14648e1c4630a2d470628291bfa17a14fa23dc47b0ec61e328dec5bf222d15d621a8574a37708dc19a867722ce0c6a84bc0e7018d10c61f18431212d46e63aa8772a36f139c29e51b581e2072a8d9c4bb09f946c6351853ca2ff11741f0850888631dcc3aa8430a2c7147c1cd5161844607ca87bc3e30a11434615f82bd00f9433e3af8770a13b040c09b4f518c5a139c32d4e8187c2141a3ecc4690a2d1f36272865a8f8f08dc18f47538ea61d9425947c581ca031a3dfc379076d1ef6271865a8f6f0b3c8b0428d8bc20a323dac04121ed1ebe1ab909c8d430f8435047a98076433a3d3c65122c515d62ec85748f3f19a47a8479d808a45fa3c7c6651d01049e01d81268f0f0584868431b8cd20c6a2a9c5470aa5045601a81148ab715242ad41e5806e07921c5c03907150e3601c838c813f00cc04f409b8066026a04ec0330139028601980a0825b0114096412b808a04aa097c045025d04a60228128823300d408c40b7808602da05dc043017502e602180b8817b010c05e41f9808e07e20fbc04703ed046e01a811a83f7011c0fd4117806a045a1d4c04907510e9e02483a6875701241d546fd8f9a1bf236fc7cd0dbd1d263e687488ebb1f343ae47838f9a1e1a358c7d90d611d0e3ec878e8e771e7c39d46f98f3e1be2378c79f0de11ae63cf86b88d871e7c36147398f3e1d0a399c7b70e711bde3db86f68daf1edc36b46cb8f6e1b2a381c7330e051b8e39986e28ec71e0c3b1474f8f061d3a370c7830dc11e6e3d4879a8f131ea43d347798f7e1ef2385c7bf0e151d7e3df875e8e7b1efc3c447318e621cf23b5c7310ed51d6639887588e8b1cc43a247298ef21ca2384c7790e111bee3bc86fa8de71de437947378f8e1cda395c7c50e551bd63e286f48c0f1ed430346b18f5e181a2c7c79d0b1d017e358805e8d5f1abc02f46a98d52017a353c6a700bd1c8e39187330fc61a3a2aec5490ab91dbe3ed87cd0ede142218bc669062d0c7e334831e863319a418c431d8cd20c7233dc6630cf5141e33385068a0b199c28245098cce14222aac5470aa9155e2a3855684c3170c130519b8a9a466a8bec04d22f944860279120a21b086c886510f809e443a053c0eb014d424e3359092a21701448855137847e44da8a7c04d229d46be2ee9130a20b19c488250fb843643ea870c03d21c1439601e90e4a19b08b486651ad810a434a101c04f040508160278204840f013c103420b809e082a1dbc051076d0eee02883ba876b01441da43b380a20eca1dcc05107711a6633686988413013c10441ed807e07b284cc04f2131145e3378516a12319bc84840ab807602aa054c03b015107762a781dc870715341c14125807a0492091c03d0245048601e8120818b012c06240c9809603222b8c54b0ae1)) (q (ReplayFast.packedGroup 6 0x2a2356c1cf0d59508e07e92d70a3e048a1dbc36f076d5076a0e86a8a843035406e8c22a5c31b24970541d8d92046a1dbc5c706a216941db836d0501504624d841907394a9e94a92a6876f171c30683510d120edca0894198826112a622c03500723112a08c5a506da0a121dbc36d076d259e27a941712be259c2718cd8983b504460e8187188550460c49418876f32bc17982d3044a0edc1a8854b0a9e093c103867318e21ca6a0a8ccf19223134023814b006a0374661941107821ca43575401803a018405443b78b8e18341a886890b4a0edca0e836d05024f8e1798cae876f01442d2854b0a9a0f341db930f050e0a1401f822501e64f8ca00807ca83b152c2a7854d076a01ec10385c70b4a0d441b682850c1a1a24042941ca83f011c0218c2ea83b152c2a683b500ea187c1e783bb00de014430980a92266147434d941d0206135aa0ed4150a9615341da83cf077a14dc0ca8c71199e505c62680dd282600d40a593c6a837020c062541983163042a0bcccf0a763362a0acca704223242a08d4111971504e0238c90a7ef0f3c9fb541183120d02a07c3cf09fd4cfe2d8933ea81b057c8d5540b81fa0492a04d0e500c64f629e4c157279132be2a793da995732bc65583f91835501e01280a8a80b0514095540380920114629540182b64ffe309861f0a9615341da84d899a3152c2a78206998f331c29d8cd0a7fb089c0f750cfa19e11f29fdc45d0a094fe62a6848d07354fde2a5854d09760eda9fac40b07a60e629ecc03d27b14fce29793f187b24b1a9f7c16123554fb61e980ed081e1152625c7db0e360c62613cc27030e312a9f5cc6d184e061c9d98c4aa7d3081c152530f81da4c3a9e3c6ab278d4f9e8ed82b4a7c705a403e822927c54f9618282a4a7c7089414153e181da11329efc6f50d4d4f760b9816f22654f6e11281ee99ab318c62e82db187931666608cd5096231629ecc0fd010a44ca9ebc54b00f201dc2bb53d589224a329e9c3e30a0d4f461ed93cf81e6114a3b4c3d10ed112ae25584eea79b1abc38b90e2a79716442cc82a8a5bf057496f53c981f6048289ac15d09860f3c27d4769844244d22b4c73b0ed113462b482068997132c2688624a78f1ba40e153c5843e081a9e1c0fb02ae04ea9e0c1d103d54efe07590caa77b0a5c7d953bb843a08ac2b74249859a092419353b98ae247cc2b553b7888210ec53753b58b920a1a9d9c16321c94ec66ae8f9b04aa3faa9d7c0eb01e6108a9d6c4e72687191c9a1853ea757371475d819d1eb54d1e9a387b8a7530fa428b53a7844a07ca9d2c02b03dd4e8e2a5865724ed4e862538419094949de2309276a73f1ee432f539da2221a329cdc45d236d1e9e2a487a6a36f445c88990f6a17b42f48db53998c9613949cbd117272b478c32d539387c616cc88b9243a4861f229c8c779271f156c32d83a109be134a9c6c5290d314e2e19092f4a713194c98a51ed8ba615248f6538782b604f29c2c7430f914e0e3e887890bd54e062f5912b222d4dfe23484d2a3031aac8c0537d8a3e424a9bdc51b21254de63d68554a6ef4ddc2f547058d6a1c129bbc7a126eb42549af53738f5a196a8f4d1e90fb947ae32d91eb0ab54dc63478587062d4dbe32e936d8ef21e929b5c10b08e51d3e3a7878ca6d31d5421753678ba216d422085eaa6cb08d418b5363855e17b29b0c7750fc24d7e2e8935d8c8e1a3299fc5d10c8e4cfc347535b85020a1c15f80a8a6b30fa41f68398a6af0e4c1c151e58fbe1f748c587790aaa19740ef91e4a6ab185c17e534ba6961f7a9a9c2c7216a0bf40b081228f071e0c3d152b1a5621f729a8c5b324a11eb63c187ba8e071c0c3d6534f85120a140f3824100614d3619a867aa6971e242f653498f9615529a3d0950d194d1631a832f0ced4d0e855868ca683110429e4991836a26428d3c671234d4cfe89485eaa67b18cc88b413180560094098929ea6770b6c0f253398276041e08381050c494cde10093358bca0a92999c17b24960302998c479265f03e408c44298b22167c21144218852165c210441d883a10242d6532d861a4cae38b86ce85430a84982532982b6087c18953278da61bd409481f7032a0a2c06053258066036435353238ac213041db532181aa00cc02280f90d521b2498e531f8b3216ac212531d830e045a1c6c3dd0af507860f0838ca6371d1436e531988f20ddc1c553178092011477e53158bc61a62989c57b262301dc27e530f88261152986c0ed08a54c2e094801303ed4c261e883b8a38b0fa48e253078b22167c2124a2d89ce139451653058b924992981c16709f94c0603d807308a54bfe081917ca25b16cc89652fd8b2e16ac14052fb8b8e105631f86888807100c20a85aca5f308b493a52f7829e03e4258812ca5eb120c2498624a5e7102c22652f1821202141908182a5df0b2c18952ed85920c4a975c1090c494ba601683b2a5cf03e408b52e583aa07ba971c2ed02410be6113802b01fe0be40f746bb8436080a02dc05b00ae01740f286f30d9e1aec970c115001a026a96cc05b00ae003c00992d8a5bf130c09d52dd8ac215e296dc0fd02454b6604d9279022d4b5e04280a8a5ab01dc2be52d3812205f2968c08101720274967c6b50d7d4b361bc839aa597020405d52c98922048a963c453258b01c427e52c389260e6a960c08301c2) (ReplayFast.packedGroup 6 0xf5c64a816909a252b297cd3a30af14bbe08081031da2083464a86d11fce05a4a5683dd09a31d042bc92ef274504060808e5d1fda52d416984d11fc6040c768802d28be3f8436892f91fcd04067f694b5059608340158c93192a040417b94810c4a3ecc2b1c563040d1b46258805d00b24cc423c86c70d9a1b4439f873b0ed652c427752e183424b020e2c1c525c21b9aa62c4191fd1530e0b083128ad315a427754b7832a5274a50474182d20c4a0f0c37700ba12c41d487410d921cdc0f054b5841a3fb4a4fc31300f215f2974c565040d1346a5b84d11cba4ba4a4f44d1841a00ac6498c9502c203fc189948109a23eca974d4b51fce4ba425694b702063b4402e805900aa08340168c93192a3fb4a2f8fe108f21d9c29d8fe51fd6436c86c807125dd1d9e3b381c2a5d3040c768805900aa083401694c103861b9c36492e900f20f2c1898fe105a64cc2a60c53b1fca52ee1e683b2a96f52d410694b7062601e4a5d92e8a97f080c7d954bb8c1e182408194bb09ad52f68e58ddca9773fa433f94b98a1a148a0e1c1c50386061ca458d3ea96f183c3048c93192a0b947c0820f1f661da47f654b582d20f3c27d94b389763faaa58c05d041a0ddc1d383a90716156421a857907b63f920f0c05d00b24cc423c81e0a95f517c7f054ad82d252ae1ee84fca953106405454a782d20f7427d54a581d202a2a51c0e9219552860618ddca93f0dbc794549d832e526e0818ed0a93311d423c83971fc1525e1b78fd6a92b0f041d350f187f23fa42468fe08db71c5c36d473982861ce48785493833e04f2a48c081019a02e2a47c3cf0765523637381c4a91706540cb92c11bb95226081813aa90f020c07080a8a90b03ec09d548387b213f2a40c213041e3f5c1798f80a8ff02143d4547d81fa49faa3dc01b003e01f2a3cc1d505a151de00c801d00f951d607f812285cb0bd41728624a8e706b4a3052e18d6a4b82995c14d05b2438c995811aa8e30f64226c0f1089951be1ec946d89760ecaa35c419091a0e5aa34c04906ee1cc2a33c3db08a9519617281eea8c7042c231818285e30bc48704089810e02242d65461897e48ea004c035038a1b9c37486c90d56002408b545f87ae0e6a9e0c21b2781517637481bea8b701dc09e43b7806a0edaa2cc035029e0f241db545781c2432aa2ac46109b9514e01d80e900f951461ec844ca5f70efc1bb83a707161cdc3a0429d86a64bea14cc299053a16b239ac3bd00ea1cd498c83f30151513e0d6813ca89b12c4095544b84260c32a24c3d70af91d9e3b384eea88f011ca22c6af0e2e0c32a21c07500e60e6c01781eea593085c186527f82c64b2239cd27f022d001639c9159000a0e9a9e3c0db278d47fe1e591fea88300e41e39158a87f18fc0f7542b8962316a639c5a5285530fe61f8c7319520b7c6204c37819e30daa1ec3bd261e210aa15c287285a0a12a11c49118e9491614782b4a31f050c878c0f90251259e3c48772908732fc1e28cce8e53463c642401380260792393c2df25310ede8ac86cd022d0d061a885a50b8e0d041db828704460a121dbc5c70b4a0d441a090f100ee01cc032854d0c1a1a24393942710860edca1a86130c3e152c1278673010a4b5c9ec91330a3e104c08184ff248a088c62683b509b21ca44b38189285632a2922c07700ca1694a1a90d105010d062e3860d06a21a241db85a50c420d0400e801f00c2491496b851d21e94916031801f003a171c30683510d121694310854f050e07bc17f81230a3643d619381828683171c1a883b721ea509c42185a5286a19cc1a0924519720624a1143418b8e0d441db860d284e210c2d294350c42153c127828703de0b4c17f80fd226601fc1a0943b997250e60c58c2aa86f32a40c58c1aa86b00fc01d82868e4f509c42183b70b8e18341a885a50c42153c127867300ce01bc03d90f5286a491414381ef05a60bfc07e913300fe0d0665c867306821c9c35c8c2b01aa026a922c24f04de02149ec913301ee32e4a118cb3029630fc9228340a86b32e40c581891856508e9ec8c4ca1eb1694310854f0c1a0a1414093d921e9210e2a5942310864524a178842a85b153c95c48438b8e18341a886891086508ca198621076e0bfc2d2854f050a0a040f7807300ee50b427f543382c6124427f54238b8e18341a8868910860edc2d286210a9e01d403c807b284650cc1428281015207bc01292c905fd50ce1ee942ea847210c1ee807b0b8e18341a883b70b4a18842a7942305fe07bc140942f86e231c2a11c54d0b8e18341a88689108650bc2d183d9084601e403a9422a863037c0688c36a85f0f548b1d163073143d617f81ee90870d442e3860d0d120edc42190f506e2310a87ac5a50c42153c2a6860d050a0a0420c941121ea0bfc03d81ee9087310c1b88842a85b4df496b48438c4216941a885c705020a142a58573076e1834344854f285a0bfc0f7830500f6083498788431966152c2b98c4d2857152c2b982d91971210e2a5857319b231142a58573196616942cd82a50a9615cc0aa8cbf194e32f46488ccf078e0a3c421942aa85b171c2d28351050a03a4306868902be508aa15c0df279931d60ab80fb0245310e2a5857318e130fe63a8c4305ae30fa63ac2d905b631d2a14c07703d246aa65bccb50a7632da1dbc3b7284f152c2b954258826))) (q (q (ReplayFast.packedGroup 6 0x51647f2410188ea11e47f08fe907ae10641cb40b39cba025c27d8d3f020202cc0888fe7029e0a242be42f587663f8a144c05d01ee0ef41ed82f9076d044627d805d01ee007c00d802d07ba4b0c7f081031da2050c088807d09fa032c1db83bf29663f8a088c14300ba059c2688f291fc60efc99040b39cba324c64a80b30286053c0a68ed11fce3f5c39a8106816734fc08080971cba03dc00f801b005a045c05980cb01aa03640668f291fca37741ed856500fa3f9c0ac82f51fc6044414442f59da21b1c36980f7004a51340ca80c28513009400f801b005a0ecc06181a9026102ce69f8101012e03dc72e84fb01623e0402e802d076e0ef405983f305ea0f1c14442f59cba02c47c080971a7e040405983f309f603dc02e83b7077a00b47f382f51fc20e5c2468fe885eb00b41df83c50da23f8a144c3991fc102ce27d80f700ba0edc1de81170d9e1c5c36686b9003e006c0168c93192a027400880811bba040c08581091da218940598fe726463f8c1e08fe501ce01f40b48fd703870b6c96440b381ee01741db83bd022e00d401680b31fc604462b083b482033974016847502023f9c23c94ae820311d404b80b11f0239747f483dd02023b440ae84c28203050c1ee803501ee079479480d50202045416d8fd702d213fa080c04507ba017401686cd22b213447f183bf07823f847f2840b072d025e0588e5d012e11d408881031da204040e18fe703cb059c27f41c3820211d4016847907363f820dec3dd0ecd04460888475006a017407b8025005a3ca40c38d3f1fd2040c1448ed1008a0404a4581bd1fce51ac7f081c31fca0f148ac86d90ac650120e1c0ed08264af43d441bd88f2526420c8fe0812f397401a805d01ee009417a81031da2050c04b8f29030e34fc7f4948b03ca3f9c0de8fe30512070c1e483c71fca3f8420592ba8387050c022803500ba03dc01691590dd61b64a0284ad2982070a144c0cb01ba4b5c2098fe4837b01141e184b1289a1b6436e91590ed606f427741e59e52522c0a18045006a017407b8025005a51ac7f084d11fc60efc0f280a900e2032c8ac86d909fa12b4a0241e5877e0fcc209946901ba3f9204bce5d05ea040c768814301623e0401a805d1926325408581090e7e34fc7f4809728f6032c0788fe503ca3f9c27f84fd091e43c424686251fc213041e294691fc507960788fe50196050c022803500ba03dc1e491590d9a046416d9496812f397405882f502063b4439f8d3f1fd2050c0228f81006a017407b802b02ce05947f38fd705f60b6c08c86cd0de2025c0f29299002e3ecc05992e91fc502ce1e180b2812f017404b809922b251041e48fe11fca102c2758abc84ff09fc2cc82888e7f050c7c0805d01ee009400f802b28a603a486581650f52093c7eb823b05b6046436686f1253252fa17ad49b02030f747f3814f07ae3f841e88fe306ee0f6c7f283bd00ea03dc01284b102021cfc3699495289a10b417a40b18162526a39ac4c5295913ee0158049008e3f8c9748fb2898713ec25f8fea874f11e427f8fe683c3130c1d940b1805a324c64a81e11fc60e9c7f080b1078e0f147f386d19fca51bc7f5456582ce03c4a3d40b183c23f8c05884d187a200b4a368fea816302c47f341fb80e20c4a058cc95192607847f183a71fc20f4472e8143008a00d402e80f7005607bc16982cb26621b1c36686d30dea456406584d121f215642b28fb3025207ec0ca80b12979134601581ef07a200b46498c950af21584172846d07650ea6012801f003600ac95743a787a2009400f801b005600b4a2f846703de0b2c32092dd0c490be606c8fe4816712c4022805d01ee009436386cd0e7e1b4c8ac83a7289a032c05982f5832a52820f0c1e107860efc7f382f91fc1078601581ef059639740f08fe705f23f841bb83dd028603dc6498c9509a20bd487c85590752158e25684f4875304b498d83a885eb0b2c1ee8025003e006c01594a705ea15e48d2925a89a30b2c1ee8c950c820bfc97c94ac85f30f74015802d28be07bc16584d10f6907860a180f7005600b497b86d50d9207847f0945f08ea07bc169811883c34bdc36a86c902860be499841018286011402e802507b60f5c7f28fe1264a1cd469f405d805608340818ed100ba3f5c10b8f811fda04041e883dd07ae3f8c7f38fe103c2397436882f985a607ba0f0c05d1fae3fb410b8f8104263ecc106802b192632540f0410180ba3f5c7f682171f02084c7d9820d0056324c64a810103c3158c17c410183c204023b3c16728a50786016805d1fae3fb40f0945f1fc239741098fb302063b4416982cb05fe43e4304860f0c7e15947f186d11fce13d426e94b91fd1078602e8101059648c2080c02b00ba3f5c10b8f81041a07ba02ecfed003e006c01580250202119c1068c93192a078472e805d1fc60f449748fb3041e3e040f792dd05c9078608e94c280bb00ac0818ed1041a4bbc16987411fce12c402e8fe103de0c4c7c08079256a078202ec20d020211d40818ed100ba016402a83d70e823f9c189807102ca3ca43b3853b1fca4bcc7f452ef821a040423a81031da2016410680f7004a324c64a81190d8e1b4c9778fe109a23f9ca2681951fd65204189807102ca030c794949d1bb952061eb801f003600ac01284670596190425286250a1a15e432b853289a3) (ReplayFast.packedGroup 6 0x18b43de54fb8a12163418d54f98ba6539aa7bc389266153d600b81871a7e53ce0428182a9e3009409147bd8c961ef2381c7030bdd53be17a8182a9db01e496a54eba9024312a74c5b10bd5539e21b85eaa9674cc43c1c7830bd552c611d94b32962443414041dd85920772a72c5e30ca615b2a71c6690ee21ddc3d9916d0b160c7a1cbc3d5072d077611e81dca9c3165c2d58286a9bf00fc01d827ea9bb4e242b943f787ee17ba5dac5b50b622ed2a6dc02d030953261c494c8a9b302642e1825ea9af0beca6ac22303d9534e73d8d5b030e3d2aa68c18d1e951d2e77581971bf105860b092da8837174c3a54407880e106c2d654cf8f1217ba685c1890316342aa66c0890151532e9ad8085050d53262d893310f0617b2a63c0eb015953162c8859f083d530e1ea839aa27300a489c437b86f60e5a3acc05f0eb21122a60c051076200c2a5fc21f040952f607686f0a96f1d0c3d0546fa8de145aa5ac093010a1092a59c285290e0a8aa58c285290e499aa57c04d009606c2a56c0f3260d529e881917d09b95286210842500820faa350c077043e048c180458f87c2163c3cd916d0ee61a823b7d13108ba1dbaa4ec2c7293a03f485a92b705fd5276163935303da01dc112812305fd4d563049354a42308f4908549ba3161e242aa82530bd95266122910481f703ec09c5497a70e04f40ab82fea92b16e43188554a9170fbc018548188de0fb428b41e787d244920eec1e703b951be30f85aca8db08fc140546ba562448aa34c22d0af94d2e2e885b12696448aa32c5c9276a4ae41425459804e00ac0be51d187c24742a2bc6650bbe08dc1ac879b0e3e1dcc18f86050a114dbe9b785eca89b026419b8d2ca68b0214055529ba536448a888c30525311a3e888868e8f3f4d148b3879e86330b1418c5365858a0cac9b2400982960022002c04500091ede31187b6a84b18449374569878e15a2a0dc3bf28d147b632891eca527171494947af8cd21eba964c14525911b4632386d0826301ac098524f81f6493a1c6c22d07194c4e1ee9312a343164c8d053158bc64c5295ac14d25690e9e28e83a6a80f068c0e54727841e1c9a98ec14b26394b4606692d0a677085c99d54058c92477a97bc65325ed4ba60ae92e8992b0d2464a53f982ce520a1d4c11d07514df61129464a66316c48f74c738b2631ca3d3c5d90f4d4b2e06692caa52f088c94b52ad81a64ab2955c0df25551e760a1879c824f057c0934787807a1e1a992c08328ad4c8e0af92daa59b0f2c966532181c2506a98dc3d527f14c662e2937ca21b0744886510b8796442a87dc03f21f54c5632993b8a43b0b2c90e4e69830e39a297cc5b117dd4bde2979314a5e70f7427f52ef844607aa975c22b0af94ba6262813a85ef05848d582f728e94b9e1e480df0d4d127e07680ac825b122c24f8624802b195c2b74005802a001400186d902594b76015813aa5b301140a486aaa58b039c961c1af23951cce0aa86aa801700e439986ab00160e2a95dc0eb0de1016e96c805aa56b0b6c08d52afa3f215ca94cc5910b420a0292dc0e7018948c604980910b59487616480308d77074435d50f98896147c34e45698ad20e2a878c67124393f8e1e683b49fc3128c250864121c93ece35e86d30172003409442ab80ea4b12151c2ab0b420a8a768c5490b9e45121d3c3e90b8a0e9c3078688992b441431f85990d11324e11d82b727960a123f1c7e30d211f662f3824506e20aa2268c4d1083d1ed619989388ed715341cd476782b2427239fc7d72156150a39dc0e323951ce623485290a2d1cd6304861705fd1c5e014802d02f50c6619683188deb03a4378c08521951b762d993448da318a49ce46cf9c2241fc216907289a317248658420874f068c28b42f98a561f620fcc0f90e7107860a192e680bb00b40f04017a936017400b807b095a01dc0fc84fd1fcd0bd608592ea83f30174256801700f600b425882f482230204088405d80ba4c0400b4111819a027202ecfe500ba050c088405d80ba044607e8e5c816309a42d6405d81623ca40fc80b11e52011400b807700e601743ce81950395017636a86d90d9201742b18fe1002e03dc0168fed044e08b47c08fd705b6517c23a81188163011400b807300ba009401681450216042407e8e5d006a02c47f280dd09a2456436c94b70f3902c607e8e5d028a03dc01280b10222501436a86c9022e11d41d382f91fc10e9e23a801700ee01ec1d342f9802e01ec01682f9072d15960e781f68807100c054456380720f148ac401781fa005a27dc3cf00f913461de83c11fda3f8c6498c95078a0f247f08fe725864c8c31241f983f23faa261c0492301069e0d381ca802f005c7f642f988163fa20fcc0d901a634fc6ee81a9258102c60ca80b08223061c69f8fe9016703b4a1240b1804a52746ee809781ce030a00bce5d003e02cc00b814b029e3ca40de8fe6802f02cc04b80b11f02397407b801f0036005c7f383dd037a3ca4088807d09fa03842568ddd293a07e43ce949a83f31b54364811708ea13fa088c0f702d23f5c16d811502031b3c38b92c8802f02cc04b8e5d00ba03dc0168101022e1b1c36686f50e7604441f994c51fc20f1c98c838b1fc6005c1e887690af23ecc2ac81f88223397404b84fb016600b40808111280d0a261ed857c8223017407b80cb01da)) (q (ReplayFast.packedGroup 6 0x57e62e28414abdb57b490c55f7816a37123d6d4f70f5a3d4290dc71b2435489603a9224882b0d3c20a55f58f1257c2af9c5b126db57349b695f18ba610ec2f555ef8b9e17aaaf6d1e31ea157ae33686550c4a1374881815d020e04daaf4c237062d106e2da841aa9d3174c21d94e8abcf42442cb909297c72fac2728be2abcb0de41cc55e3888216d42f755e18ba217aa510c5b514411c1638282b4abbf14f4272896aabbb10ec2a055db82d20dca08fc641094212941ca811eabb3021401855d785ea0b42aeac3990951574e2cf8426aba34cc4ae6838509be1282ae7c44122e55736315865a974310ec2208ba09577110455d53418fc21a8c9a0549b8c56526aadbc7e10d4656daae5c331122557262ee93acab8f0f54254411f823e01f2ae2c3850951570e31585bb0aa9570611d8280ab7f139429e55bd8cae442aaddd10b094d312e6259122ab73110499f54e3a9c61422adbc43b0a791b863708720ab6b0cb452942718e2e0ed20fdc07303f5098e13182710b5956ce32b84d6ab63062c6bf55938c5a564aad7d3750f9113e62e784f8ab2f01c4acb44778ef218b42a38476ab2b043417d467d846e19f2ac3c43712a5536619894d8ab0b1f6ca91c69f24315486082813e8cfb19f418b549d8c5a0e249b947bd868e0924a4e470d8e1a1ef45a483470d362d2c3238b450ba2548c34647bd8c5a5484aca89272b0e2a9492487d10f9e1e543bc9585168e19243de5587ab2a1c3431692170686441450185a124a6055c598864b2b0d56b62c895aca2d3179c8b4527d835e49f2ad6d307084e0f4c22955aba19209faad4c113066e39ea26dc5a50b4219c426d865505ea4b4aad3c30f03d95696158912cab4701c416055a1858e0c0c07e9352a93b18fc90b949c87ef16d415883f704b9535e1b694d6ab3f05940e551bb89fe1362386d1bb0e1a1a6c5a5559d8b8e52c2386c70d168945168a29122ab3710dc58c470d95fa46ec31685b1124e566c1948351069e280c3868aa4ab3746eca91935eab330fa428e95530c1e145aa91c5b10c8e18b4a91957905862a9431f91e4a9630adca5855978266071caa8556b805605eaa9dc43716d546ee31691bb15fa54ec5a49521967616cc88b87c92a422c62a9dc62d2a761a745a48b310c96561cab58926aa772d243169595271a055c2e685e314be2d1c2d99117225a1f44147953aab2b18b45a595938c8e16cc88b87c92b2342543eb558f820e04faa7dc723063d46ee57e94fb0c5a1a748dd8b49124e2cc4ab584e30c964e528ddd38d1692249c52f85b3237556362949388ab1708dc31b5589a1920a92ac3c7d10f9e1e543bc87bd168e56169c485292ace2cc23dec62d0b9e1ef42ad865b16620e8426f95118a525442a7dc62d16762d2449394fb15f94dce9b99330ab070fa428e82f8a2631e3c2289130ab0317448985259a462060a37fc6670d1a1f7492c87da84b716c415892730dfe096aa52c08529491c3608982c505c7078c939870d05c5554e2e29552aaff0cb419889f09c8b078c19b8e448d63192c35852bf86b2177c11b92beaafb48c40bd46b18c5a116427186b122e955ee15885ecaaf316c4323862d0fbe1f74a91918b0ef20b562aa82d50cb955de2288504aaeb1ecc3b88508aa47151c32386650c5a1f7c3ee918b0ef211de23b87b2a6cb055c2cf8738a28b1f6c38d93648c6f17841ef91448c0f0f8ca91458988b6044c31682c5065a181c284858d0b1218dc18e5573a2f204baab8c5a10509522ea40948b0a2d4dc63e4909521864dc2ab7c5dd0d1953f62a494fca9f70cd4a7d556d858a4f3611b831c8cb308649e64607858a18b43b887770eea1d7c385916d08fa0b8418e86590b16181aab5c3350cf155a61f48738aacf1de43de556583de09fa27cd50f09f217b2ab1d11324c51e7e1ab879eaac30874160555d976210dc5eb4abdaaba2af2aafc1d50c49557621b8ac6aab71954312550b8cde195439c85a307de542aaacc2e90c49555e01f803d06054e362f381578caa4e3207dc15701f53cae7958ed3032e377aaaac6170d3153ee33c94fb0f91554e28e8688a4b31ecc89e9258aaa306c4aa7c08b0189027e04080cd013d55361ea84feaa97183c26e554989ae135423583b4a1bf19b42f390deaa8f0c8c2d644db8caa14bc26d55459bfe3bc40cb8f58aa8710ec2e994cea50303e40a19280aa7354e44ff5541a46253baa9fd4c1277154f68df9262aa771e54a8a5539930a54cc4f050bd887642f485252d5a5e60f7496a55378bc615aa932c5c706824992a9ad0390d0e41f2a99c6550bce54baa98c7890efd11ee273862d29ee11ec8c585fd0f82196aa97c52f0d3154b632a84d288f718b41c4847b29ed3d5e15781df226d3a1603080309acb35947ab81871d0954ae1f48424a4db15249365529811202aaa93d21d0c4954960a6847caa4717843cd5521a2aa429223bc65b08ee4cc2a8fd389140d53ee861915508b653eaa8ec04f00a215c2a8dc5ab050554660fb86f90db1545e2e785ec840b0f841fd41d183a20812a8ac5cf0c921572a89d18b29ed544632a937e8dcb02e437281c0a5034a04094550f8c921972a86c5d30bd91e2e016802f0f15542e17a817a9da33b443d05509821a11f2a83c6490ab554161d29074aa0702646ad55018ec6181aa7fc4690c4953f62ec91448f7b) (q (ReplayFast.packedGroup 6 0x154e43686412ac606da1c3c86d0c8206dcab1887110da190438681b72bda11fc1c384e90aa60d5c4d2958d1355154e43686410e1a06dca238553070d21c64368641036e11fc1c384e90c4e1c34af692f72b4a56541a68a06836f1904b1a870d08fe13a4436863f05a6189c58f81b725ee1984af941b790e221d40db89ac90c714bc5c846618c922d4a23fc47f070e190443686272b2a0d34ad289fe88ff18fc59b43878c8213a4436863f05a6189c1c38a65166e21d44389533135a1c340db8b1e870f21b432085b1070e1c34abd9446870f21b42d8864105a6189c3869635288e1f443e787d323161d7c3bc86a3070e11fc330963910c62e525cbc0470d59154e11b8b96870f0e1c2a941b789ce06da320d5932a4a21b42dc92190fa21e24af88641162555ee89595f0aa4b19045935523863a181428254f7abe2548c3d151f18a8e150c3d094f890f3192c27295f28f9b44f49e944e98c8213a4b1b8b2c8f571754abd47578c961f322a1c6692b1506de2d895f108761e943d5873d0ef21a8c2a985550cc2150c1c38217036e06e4a2244e98c7e58dc5ab886d2432591c3e8878910da16e427495f10e1913a6b2485fd0f9e1de43af87d10f12462cb1b886d05a6189c27488790b7217b42f580df292a08542a98387006e47c435587570892139ca7b866089d313a4a928660a9ef16e42f685eb01be525410a94f70aa5592631387cf0ef258d432d54f78ac61c54a7b5647ac6e59162e98b20abdb1924af6538f8c924e3aacad6350e1a16e499e87d10f9e462c3af8779292a3d4433081df0bfa0c1caca847cac0f16e4b038552ac8716ac20f5641ac6a14fa39dc1a10e7558fe1b682faac7b10ec58255a58baa5692ab1d56324314a6e323929b2b9953deb1c830ca3e353dc8c491f0ac770d649a555858bba56143465639842e5252b1bd35f10da5614ac9886d2adf58d4b0f520da2aa4832228d0a508a255bab1ac4e70e1958ce1f0876eac63137cb0f562f86ba231ab16c3311411587e323961f26bd58ae82d819b1c25587e3ee961d8ef25732ac9c6410c7e2caaab3c7dd0ef2191c7a846918bbe1a42a23c5b926794a26270928886370d5c18d469186b21a429c2c0eb25ad4d062969254a56308dc303475d8eba1df2347c3350d1e17fc8fe511ba2364292859c43b267a1d4485951c9aac64cf285dc5b9236d1ebe8aa90c30f5d21b6320886d165129ae28383e3177d21b6535959310da1c32664c3d1044e15f2436ca6b10da1f242d9933c90db45542738a6b10da2d442f186272232498c3e787d32ace1a8c29e843b179e055c5e34b978f9e1f243bc90c3063e17fc7a8447f806a00e423f4b958a7e14f40a880dd28892e4690785a10d3121b65a6886d14d52e2e25f84f4970b19242d9939696ff16cca8a9385222d2dde1ec93ce96df037c53fc147288929ae31f8b4e942b191c958935e9367174c2ea8a7e90db16cc3139117270a19242e7855b2a2a16cc3139117225a1f443e7918b0f121de42f5865d0cb6037c1e084e90422011c1699447292a21b432c47c3aaf24d7a118cb8b142a2e5c1188b7714d626cc2e887c327592d8e9a0935e942b58745c58a6b13661f0c5c5823116ee16cc99e87d30d46139c2a2843b16dd24f604591c88f8706d449e423196de2e2c1188b95127a29ac4d981b508761504b0f877c8e7f022c0bd4231ac562e1428d863d14d626cc5c5893d036a285421982312a162dfc32584e51722150c3e195cc84632854219962b170a08c45b1851b0c7a29ac4d98b8b127a06d42318b971992129426f86470e7d33262e283e90a3603f40bd8085084e0e5422980712bf6439250aca6b04622d8c98c836b2c562e142e291c50a3618f423194b502f603f4252810914d626cc5c5893d036a58ac5c2866f16de10ec63482f522021a5429c4231ac562e1428d8a6b13662e2c49e81b507e611042da85410efe1d343c48b6f0896457c1ef85d32176106c6648cc5142a1e6c04a82af046242dab15ca6b0a0205fa535ca6b171558962259082ac4714b48e24a6b94d64254b12869b26be2e5a535d62514d62dfc3dc869b172e191c2729622ac4b2e542d98629222e29ac5bf864b17161394b125627887616cc29e8751222d5896b1287ceac330f8c2ee876e94d72e2cb0c8a6b172d433e852811308b6433a535cb6f14d6589c5c2925f8c8e0f8c92f562796de29ac323868d0fc21a8c3ef874d2c4e2e54ac18b63127a10d48af853d142a139c2e38b772c530d449bd5627ac322e5c53586470d1a587c3ed525fa4be1a32b12c7792c4757345c8562188da060ab0fc69f24322e42b0cd6190b66587634d8b94ac332e2c34d96191729586e2468428ac332dbc21d8a6b270318a49c04a6b8ba217545cb953314d54c2e013802b03051ab610786ac8def1b5c37b930aac2f020405b561584e64aeab09c62505ea143c0c15611869657fab07c15f21c958360da8d1eac1703ac21050f788ba43dab04d4952c0f462490c5109a212046ab02c4a308ca0e62b01c0f9076d53460c394d08263018c09852658cd649925dac5b3176949ce2de9272a6fb07549be51e58c564792a23c037288d570615b95c0ac0301cc2be55ff8b8e424aa9bd55101ca06c28ccc32d066227d23d9d1991eed1dde32995368b171dc43bb87b322da162c18e55fd846a0cc418e55fb8a3a) (ReplayFast.packedGroup 6 0x31c4b2d8c5f0522452463049538ece254c65f8c6d0a9a255463883d722c6581c4ac49538ece32fcb4a895319b6068c5e3969292a710644a1844112a55a5665f8767074210ccb4c931b2d36068cb4a91a8ad37184c30f84d3292631644a756998b46164c2a6842507320f5c66e4ccd866619da660c221054d2f1e020861f0a9a01e403b806300e2059c3b58bc707312f2e858879c978f047c30f860d072a12940af947b0241103e2a683d3081d1d9e3b3969919b632fc2a593f522162f1c666842d19812f1e65f931b0a96442c30f861309a6524c62c8cbf2636187c309854b2216134c5e3854d19be0f5c8b18bcb2c0f18c4b03549382b2524ab4cc76718dd576602681032bb15a0e9fa8c6c8ecf5a0c65f861f0c1a1d9c1e993f50ed612946369697834603c4b3dc16703951d9eb418cbf2cf61d9cb3bc3cb2ced5a562d2862106d60c9a3b3c1a322a61dac3b381a30c26187c2a6860d2d2e0e64b4a84d9094a143429956958b46164c98d8167084a5a4e07481caacf732fcb3d931b18d959eeb418cbf2cf631c4a02c61f0a9a18341eb940528bd59ee65f8c6b2d0630f4609818d18ca31b4286967b18d20f2461e814f01a631c461e80350a9645242bb91dd0442089c62f8c5d19aa59a45cb567bad1e0e54b3d568f8d0e1492b41ccbf01fa5a3c24d96932d2a31b407e968f0936168c2c9854d02be068c872969707321094a5a9683242e05eab4bc1a322a55a5607e968f0936336ab49c0fd2d1e126c66d8c6d2d23057c0d191b4ad1f1dac03c8122a59f067c0e5409ba59e026ab46c6130c3e013402884d8a4af012c92b568b8d0e149ab44c163290553c6a7890ca8df31be438a56858826127ab3fc04b2d0959f61ec9432acf71a1c29156738b3616942a5854f19a248dc0d0966b8552082aaecc54f0a9a00ecaec5663843a0a6c8a3565f82ba12fc27e549584b223628c9c7bb0cb5070e3748713029a070a8c8c727049e4aea136c6210c1a09b417f942c814f020c0534cbfa84e32fa895c2ad2d0e0aa25abccb3190a0b5c65c4b55819e036c61847918096013c15645db8bda44ac33c455dacfa1884306855d0bb60d04505966f06d25a0417e879116060cac55645db8aba5a041b4854b16aa464453385db16a22d5c2dc82af2cfa188430685ed0f4a1e8c39e869f292a464c0ef82fd2ce546462ae967d0c42183415b8a0b2cde0da4b4082fd2ce61e465a8967d0c42183417e91908abb598c5ab854b16aa1e44324855c8f23509c653967f0b361694152967b192115762a58b550b9e2d440fa90c90aba597c3c883292cd5598ea13967d0b3616942a583411416329c1588a67054a432464296892cc5597e5a8967d0b4a18842c9860d2cbd46468c88aacacbf0a0417e8a0b2cbe2ab2b44cb5106820d3c50581e315595a1e2a5854f043a081ab42c03d0a9e153404580fd006150de2cd85a5054932a66548c63031250dc9ec8c40ad074f6403086f0ad0316943108369064d59fe2a58573197959f62d2859b06da59e415294271922329c65e967b851e299a951d2a319b14fd62a693f4acf3152c2a793c4acef152c2a683b4983f307c6128479182159d60b68171226559ce5ab8aad065e2c0ab38c22b10e159be2a794d498ef31f460a83f918ed59b62d185930a9a458c2128398acd71a7c8c9509f8a9608b484f5405a7420e628f1d1e3280959a66098c6104aa3172742c54f0a9a01a47425667843a451ab31c5930b4a0a04b318ca6accb0e1425356638c1a188417e8cb3190a32e416b825313e9103e2078398acc31254b2a565f8672464265bccb718c959760c48c4d28fa33725f0c5cf0ba62f82b2dc221228d596603a80730aed595e2e78631225959561ea876a84db153c13694d4aca7003498e5651987632f414b8c90ac9f0b6416d8f98ac9b4894b25c3d908a5096e119825aaaaf0f6c43851a7836e555c8d3564981aa052c0c381be97e71c345f947cd8f9a1f6ab23cf191e66095469248a58e1a22929cfc6470c5a58d4906939eac7311848a556378b7e18a4b14d383237958760bf817b08c6009ca455077a106384c2169076a75311a49d455f58c522e12adbc65508d25632acad5b72b2717749ae551d8b72175e2eb95f50fbd4b7e2f186532a3901761e7805d25bd1eb632487acab1b013402884dca94f185ca53558b856e0a0aab1c3e50a111b960c380810dc913ee02884faa37704dc8dd552781c654960fd8372a9ff147434e5447868e554c3088326a6db35a40c68e88a2d7171c3444d67a05e359c0c68e868dc30cc404c86e122d5488e0898e9ea2d70cc491151678eea3a0287dc5c1067a19da853c1871aa933262e39628972b044c74e4a078ba21a34853831c90eb06dc33785a307de549a18dc237063521c62a5857890db462c939463f847618fa3e3c1b70d76080c10f82fc8e47089c0f646a183da0bf2320c3ed070518fe2f3916a8ae319bca7f456d8c0a17f41ac87230f8d138e27186768aa7022c0d842f7836e0bf417b830289d343ec2b88cc90ad9138e8b3831c88ff086c35043879b82067475b41b7836e192c32084e310da18fc3868387288e58743e743878b624db458f41b790da190438681b7288e1f443c485b9070e11fcaf88af688ff154c43686410e1a06dca2387d30d4658d423f84e910e214a429e843b162d21c627486091721))))) (q (q (q (ReplayFast.packedGroup 6 0x1542a784c318d2034c06f8c2d18c2073cb3f92970229130e07180a7283231b20e7c03b0a9e153492b40e381c6073c06b80cd1862029c63080cb0342472a0e7c1cf073a029ca1741c58c26187c0e284d8839f038c06c80a718d2035c1b88c9c838b0f349ff416582be072a071c0e3014e304c61481c5181e06a40e78c2301be30642618c1100120e1430f86210c1a05940b3826d1836307c2538c1506020b6c54f44c3814e304c06581ca839f30a40e292c5181d071606980d1184630641ce8c2a81c7038c61180df1832029c1b88c1281c7029c60996911851029e06a80cf014e508460792c51851029e0e280dd0986038c053804b2cc632d464681cf0a9e4a5c63e93d9232231220e7c0dd0986153c0e2929718fa038cb318c8d039e012c01d8083226603dc37695d918aa014c02a80cb264d130e06784c3038a0e7461d44c3838a020c06580c5056e4aea1edc54b0a9a3f8a1cec3db2ce10bbea8c8128838b036c06e8b550d96327404180b31941002665f800926361122060c6b50d92594c04e40af82361b24a464009a84e002202cc54f282a4a5c39440098986030402c8055041a002465f844927ea02bc2a79417189a0e7465781ed05a60bbc1278cb9031215dc0e28c2a8aef0024060839d0a9e4a5cb3c94148987030400493e3073b59e439440c1818233620e0d6790d41030665f854b221602bc65f844927ea333c06e941702a64a8c2a68cc30092130c61580330f7e1aa435586b50dd207040ca80c10ed60e7403a83f3013a044403f80c3187503060578153197e11249fa9417098630ac3df8ccf01ba4a8c661804900661aac37481c1032a1aa4364800908ea126c2558c4d095a030498e815b01ee04e2261ccc3009202bc65f844927ea333c06e941702a64a8c2a69411083231341ce803508ea1fca004ccbf08924fd495180af0a9a15dc261800919b2333c615941701ba504420c8c4d073a0e6401a84750796330c02487f38956576406044c3841a152c2a78cb30426081c64840098fe602bc06a8577197e11249fa92a30f7e130c23a849b00123132261c0af01aa00cc65f92cd0986330a3dfc0af197e061c3df8c4c8fe702bc65f844927ea505a3dfc49b0ed601e496d476781821fca277c215043232149f18cb28893509c66e42e38c720b8a0c0c3c90892060427746cb81b6035460c46ad896212aa350c049008e322a2bbc153081f05446584101841a451c39440e381ba30da060ccd92856330a057c0c119ba040405780c1197e0dac1b783710c1a169431085930a9e1534071849b28221daca06828500f61a82071c6210c1a0bfc0d28c3f01c631320d2c54f03de068491b40e39972329c2d285930502321499282531856063446c40af818202bc61d40c1815e32fc06080e30a9a517c24d8c3881c732fc05780c101c60f5cb388c310a9a517c2cd861f0b4a1834252916318660aa4b2d8c2f051e2994b038a6081c74c6c61c40c1997e0f5cb38854d073204042cd85a30b4a164c02580e30d5a069498d8167084a45740d0808304420a9406041a5997e040435686cb07ae59c4309861f0a9e5014b3687670e461efc91b81a50352135c20785768f7f32fc1eb88708aef31646148577194a0954641476787ae1b2ca0296710b4a164c1b582848d97038c02583d72ce215341cc945f0b4616942c9815f093645742129325044e0dac14046ad8202038c65f83d708a515de51a9607146d040665f8c7107ae59c484f9683197e02bc61686cb18e20f5c4388c6318d230f40a6854d28be11d41eb8399009601042d185930a9e08841138c5f18ba33542bb8c6b26361094041803101ee040408c4577808e318406f8c3d006a137c1e494050aee1ab2365c54d18e2517c24d8c6c822b3174b318c5f039e03dc04180e1187a1694310860d189e58549938c6506060c9c36386ed05be1c9c08a8331153115de2a7824f0e4659a2207c0e30c26187c2a587bf09ae06940ac81ca815f32fc3b380af0aee103a359c5b1296515de65f85770a96442c2b98579999e10b46614577978e32fa207c54b22161534633842d18d231bc1e993f5081e1dac1cc8c1307e600cc06681110d6e1b2c2bb966118d60f0c2bc8c4f25b208344388c708af306b4927457788ea187c3068c3d094a0784b2f8c4e815f1d9c2bb8cbf0a96442c65f86b307ae152c2bc80af0b36169411582211932322c153829111ed1aceb3b8cc28aef1d9c65f89530d6615dc6678bc787a61cce07884528d7f050cb01457787ae15dc06680d10d7e103cb388c188aef15341eb839907e615dc35b86c102221afc9fa80f1081e59c460c8733017a0654660473385160a44b2d8c168d7f15341eb8399015e1cca2bbc54d07ae0e641f98043015e1afc0ca92d10aee1cce6118419178e1fbca29822b0442325c64e829119191afe0578c8719121afc0408c9727ea03c466046bf815e3224643854d07ae0e641f9804301761afc35a809d192e15de20786cb0a9a517c23a83d70a9615dc8ee820d044e306c60a8037256a1ccc6089661184933065e381ca992f15341eb83990b36169461184190fde2f1c47b8cc128a532261eb9670990f0f5cb388c970516596c64382931911325e1488297192d1cce1e18732992f0f5c2a59149192d1ace2a5854d18d20f4c207839918260fcc04080cd013a1acc35e80bb0516) (ReplayFast.packedGroup 6 0x1ff642882df05b621ec803803b1a9a0d4c1b587fd030e3cf243dc03b007e0d9c1b6827e90ef16d44288635222e10dc2da85e12705219e2d5842290bb16cc3cf483983360674755482b85b63c3a412c5b123e10d4e34d83528fef044c2738e9c80af015c80782df1ce50d4e1a988768b1f199c2c747eb87c6446a1a9cc1b0fee0d1c1a985c70fd50d4e3fb8c1b10f6177c1a9864700da01bc2be8347104a01a400d82c110de00ec01f862b0b623e249b78d491fda0b5c4af482598360abc433887b0562209a3fbc06d00de306c2be864706a621ec01e803f0fee0abc1588867107220ac412862b06b222aca3582d710a70b6472747f79836191c1a9887b18460d44429887f10ba22ac19687f690a701b4037857d0c8e21ec2ef803d0c5616c49a585ed26de0d643d288530e7a015c2aa4c2390f6006c034806d0582308c41c963b1055308e036806f0afa21ec611887f10ba0d648a24c23807e4d2c7c4835903c6214a1a9cc1b10f6177c01e803f069e0d4c17d83070c8e21bc413862b0b620ac49b74c1f8b92108a60dc80710e5254e16f82db1a9522fe0db90b491570b1495f48878a22060a1a9c03d007e0d4cb1f94de90f7006c420486786a2537a02bc2d700ad215e01d803f047e0d149da48078ce645323f5c23f28691bb671e8e990a763a7a374c7892bc11afe2e885ec8bbb42a48c490a288ef011435f401b803656bc403401b803611dc2e0925088ef17744338477183e209a23bc47706521bb44134477803618a401d803f08ee20ac11d82b7050619e42e487d110f6544c43f4477900e006c31486470cca209c376834d0cf221443e887cf058a21bc8c5847680371fac00d86e9104d1fae00d87eb007600fc443883d04761724ac5401b803621ca3f8d0952b25006e3f5886f100e177400d87f110ae55bc40348578c5600f401f885705f60c1c50a47f18036177401e803f0fe2391408988668fe317743f8801b03c60b4c2ee806b00da0c4c035803d007e01bc27f96351c963e5c16c8f8c8037217c1a385c50d0e00ec00d80190082109c1f481828fd721cc43786e9104e22ac40388bf10a209843f548bf871200ec020806d00de0d3c2be85d1299235bc12b90349157177443348958ba258ca2eec5dd112a217a445c045239917764a985dc8edf078cb0445dd8bba22dc437888f100e222c45f86472b091776437880712a658c4403888f007a01041f085dd22861dbc45f88ab0c7a467a4a9c8070b7621ba458d0a12156564a2ddc5bb0ba222c245cc5fd0fad22c62209376912b201c345869d00d600f4020806f0c7a147c25184a908c213f2403c953100e21da445c463007a010431e88b0903b151c8bd481583c65132405c2571f0d201e34d881d0c52202c2308807112a1a6c40e86291836222a409d57b222d202e40a869b103a306c035803d008201bc25384df09fa54cc4058813115f18a4b134815900e1a6c40e8c1b0c4e2054a99888b112b22ac45b888f1172117485d488b902a54cc4458895115e1394b13488ba4321f3c3bc8c230eae222a40ac80b10262054611c5b929ed201e34d881d183600f402084631846128c61284a70a32202c4098627100e46f42df957a984701ac037938d09f922c628d84a8903b306c40e88bf113654cc45884e50c96308a612c03d0082118c9a08609094d308eaf988c4983706542f380690032306c1228c2306d2030c1544c239836065401e801b003201048eb915702fa1844311850d0951307e1a286ec9837065400d801902f530668b2858d2a45305e2df91d098233c4416f8f38981f188c2544b858c1218542544b558b6642ca374c3510dd1254e4a98876946f05447364a358caa4aca4a9c86712a61c324afc2591049254e43384e70c5a1a6c439962710c11fce3248f508f7f18a49cc476b876647e204dc081019a026cb0b47378c5647aa394d63517091bb615b94de8dd308ec2e394348dab013c02585ab0b3e0ab2365c0e52ac11ad698b80471d9a1da47864577868a05ea1e5c3cb2bc9158e14882b489ef443c9338202873b034c2b1438ba51a06dca3a4377a2f206fa0e7c485092e18920d2c70d12bd045690c893a81c70994909405785b639fa02ac5292389014e0538053189e015462a80df06e2314202ac0e32832315c029c0e3022a014c24f8413264a15dc35a40538d96045402a80e3007600241c2861f0c42153c30686e9034a0f640b3839d0952014c94b827321a20bf400f812080a71ba41ce847500aa032c0d281670396065408a80e300a64fe425681cf02561b5439b83db022a015402b80090c26187c26e81a909ee51c41bb83f30715073e07b81cf0d6913de64c80d118690e7602a80cb034a059c0e5811507b21ba4309861f09ee0dc435a83db035213720d2c6e9022a06941ce8cdc834b01543748009070a183430f84a10dda1b2c07186b50b26169414086210c1a1ca417f81a48e5350a4668943726411bb61b580548dd30d0408a805501c6032c00483850c3e183420980a90a4e0094a3884a70dd2057c1a681208dd30d0407181150826149c06580a9004a1884306861f290e1b2c02a8009070a153c253815f02420bf494b81e92aae329c0688c3a8d970dbc02a46b59942034461c4115822a15de1b88054822b015407192e10229130e34c869c822b50c461880d31939015607180a700a6)) (q (ReplayFast.packedGroup 6 0x29124e6c9dd08f627324cccfbb07e61a6c664851b02ea4d1464a891915d627d44cc8099088206d46c38d791a4a03c4a334fbb8d360d1c7dd869b16221a6cafd8aeb15aa2bc42d896350dee2b3204ec34702ee02727ddd3190a36325455f426183c60cdc169824f01320984a268d5b03e6146c91b960d13993e7ea6787de9f1b01e49164f87844e08b41804eab8b6a1104af748c5ab8e1292201c8c528b909a607682690112100a62ac03301ae456237bc5d308763aaa2c1c5850b0655d2177d2091df5003e1a18c54801b084437b86c1016e003400782ee9e3f06640974efd84460bf277dc7e122453b3625d8530843735a412c8fa083a3086c0e84eb58c7a129a755c53d1cdb54c42f54e5f8392071c03e4e5187ce0e0a725c033007235ba723c033006e00e401a8e4d19ea10647234459901218ec22c95009a6302140bd4d0d806600dc6988d3509623432722c0eb05810c6e19a831a913700dc02393df113537a607e81af02f51d4e104820b00f600bc1da45d98ca20e942ec83e308ba1d4c2174de58292053c7124019803259d243ac01910e913ee00c84fa9bab0064b0e4dc9803253aa08fc019023d363e00c953e99e700648624cd58032522a666c0192981330600c921c997f00649ee4cb580324d3a658c0192429329600c929e993f00648d24c9d8032471a64dc0192341326600c90d0992f00648bb4c8d803245c23dbc0190f6d322e00c913a87d700641f544678032119a644c01921ad00c600c803080fb006403e4c878ce219bc0bf46ad82921ab2641c21104323eea63fc25704a634ca63ec14707f131ee5068a29066a23821f8c09307e131be30f95c5001131a6336955a98cf0aaca284c618c3e185430d860f2b1d317e00c83d922dd0396072952698bb0da4a6b48638caa218a62cc5bd2935315e0c494f4916f059c45b456381a2158a060c0d501810e2e0b1838a98ab0b1c8d34c518c46529a5cbc037172d313e2d894f8989318ac8f64c398e1a2c9a171c5bd05c511fe0db847e873b010c1ce4b7f82b24b3a2e0c5c11999069e0ac81a68adb177c2b646cb8c522dfa1a4c1b70691159614d86ca841f083c2b24a358a5228d261bc45f2ac526ce2e889b2985b0334b0b4c29836e48aa5fac1b721e10bf60db82fc860706dc18142ff836e0bfa321c1b70c851ad602286b497c70684941495f8a5256da1fbc58d07ed230e0db91e490f7167cad6486d836e525a435d63517c5208e0db95a0903718ac9b945898cce1622303c6670c0d1ade337946e87f300e4a0d409d836e4d4a008c23b22d1001e1fc800b0d6e027400380110035206613792ba901f21b43ef48098c764a2a3e5d35f0f964cc22dcc5b9113e208c43d88c28b7321ac5fa802300ce219461b88190b7220241cc84351036203c4af85391852137c458481b8712418a2dccc37103221944358bf5185a20842dc951d103630e429c8811238a42cc4074c3980a2013c03280670afa005261bc86b10f62192619c19b033a3ad2618c21123b6158a617c6090c1e1362616cbf500c2007c00e802300ce0fa42e2952b083e0e6c98c9615235a05ec89b90ca90f7012c21d8e0b00a2012c0268c2d085a21ec77d4c2d80a2012c0268eff10f7067443d4c2988d2014402692070c121362612c4b10d9d2fd629b8bf498473bf42168f009837066c0cc8db097eb257c025804d101a384c784819d20b52726028804b1eda37142168f6692bf014402590768aeb45fc8dc8574918b0a3c10886f6860306dc18048bdac6a272c27289c8916f454c27e41cf82c6073c1c541c3829a061c0e19106914b16c42d98b4e913708541478564911f00cc06686a690ff0214286817c90fb19c416393a28f27192c2e983a50ab61e4c217487ba09a37fc216905090ef0f148304873806a00cc679486f8c961394ae648618ba61e24a73485f8db604ba42bc29305223f1a428cde51baa0a3c6ff484f888245fc8aa877b2b7d212e15b92670546443494c484797ea21061628235065649cc3c290c3063920f600c861d22e24452419c029005a060a413c5c90482028c14147fd8116060c0bd81af23891e660db82cb060518de220953a86930d2485a45bf8e4245b43ba87d50a1215fc33d444f848a0a92143c5c704fe0a140e981ee80d300640269186807f382c14b8fcc803700e41fc83c50e610066034886f0c62006c42080192b4a209a00cc87b003100f62c885a1050d006600d8841003200fc01e82fb069a209c034886f083718c4ad243538c5244b2037cdb7052e3c7a036cd8f1ca20a5c72f406b9b8e0a44792406986a621ca020cde91fe60a5c7dc403b816a0d5c701401980320d4c2d885b31189006600c885f10a218bc430806900de114c1a9803b0082108443985d3003601ac034806d00de198c88b912d0fa21e24af8884b114a0ac428c8833117a22dc42b8547256221f200cc85106a6006c00c889b108e18d42df85d5111e1104b144019803210dc2e98353003658dc4274019883610dc15885c3046601a400d806d00320b042f083df00de0fcc2278c9f19361e643d185ee883700641a9887710790066034806f07e6113c00c801b018a00fc21b88770ffa31ec63f8dc91f3e16d41498295083618dc3d047fd803201a400d80c510a200f401d803f0ffa365443f827f1cee0db416b8e6a90ff0da474182931cc1) (q (ReplayFast.packedGroup 6 0x11da1c0d1ff07660e04254520ba4aa0312356c0450d5948260cb8f0ca3e3065c71351eb832e34528f2c14f02863ada201c1990805388e0a281531c45387e0cb819b1c3d36ce0cc8db29deb065c0cd8ef4a3b7153c31081ed060147460a591092c9147360cc8d929b1b0a3c1498d8c827f133c09f51c7829a4cb408d51bd9c7e11dc75e51b980721cc28d3c66b0d3946961ac8a5ca34319b43378534a323164c2d184229f7b011c0218db49f733ee48c882111f7946467ee8fb9842608647dc4c619e4a084c7a244c9899231828c4c4fb07ba4812369c1ad09a504a610e82028027085c964870f0e221b4c377801302511b6e0a1918f0db60c328c3c45b273d45ee4ce835d14ad45e622d82ee9d23195c26c4e8d887611045ce400d85220032618ce911d1a30c472a4007878a001a3b6c4e50eda43da37fc6ff03be16ec49491230c5616c49a446ff8d3624ba2c1c45b0b061bfa463c39300611936ac98932885f10ec2e983e3085e193488c45bb8b76185c46386230d3624b447f852f25ee1a642e6891f124e24ac31485b30c9257c43d2911d2721240e3d295f091ff248c47ec91f124e21e449448f58c52204e2d988128bb3247c4938923124a24ac21d85d88aeb23f447f88f511ee23ec2ba8902a2ef0f4c22a5171a6321a722ddc5bb125a201c49745bb924e0d3c49791712c6a248498c891d0b7624a28b8d595123d231e8b79171118e0d6c4975171a2de45dc49391710d3624b28bbc8c706ae23ca8b8c6170bce1a64314917112461d5e31491190f9e1de43ab51718a5224949c9891ea2df0b1c48d46418306190401844b388ba12cc87b4fbb9f76564a8b4c3eb224920f6310883ca2cb06dcaac51638bca49928afc46109e2129a8a6c6110c4612828a3c14f02a6055471851458912148a05cc08b01220aa2000c0451f6602e400086a6a287106496b513b8dea03f40af90e5242e34c2899c0772b4544c6ac0925d2511446e2e891309fdb3fb44fb511583b2081a7d3cfa705b6406a883c2c5155943c603c81211189289e2208a269a6f0bd469b50d78aa6060a370c1b50dc1433e027822100f942ce89e8e809f3707540f84d4785ea189469bd20b0305348663f90b294f717542e985cf14f52b160c6818b1c79086e74490311ad2063410d4a25a762202e405825304b2351a405c80b1a6d086e74490311f42086c8674815973a2f3c562881514491d863b08d211e8e063471a47619f3606243b050d1886e29e24a3d587128d289e21b8a269cfb357473e81871e99433e16f88d8a18b0cac1988906a177281419595caa17310ec48650b580ea01ec16046378c6e2d7c21d8b58a1673e5412a8d56a14f09546ac458f8662163a423cad51462211c5bc47918b3216443c850a1948e0d744cb4fed9fda282a697c039006e00cc697509f96962bf41ac8a5ea0ef2c0c1ae899aa0c7291c4f0832b14a93c5679d8f1505b638d2618c3bf18614186a3b947b030541367bd8ea5204e070c6c4458f846a170c2c74ff39d160b6c8094fed86b227827e3c71b227a30627ddc7e10d4642e231dc63b219d3e6e8538e749e7b06d49d64cff859207b20edc1db0b5933de2348c6890eb13942ec43ed87da21d23a8c5410ea219ea59cd10b2a591ef631284a1070a002217bc2f7036e01dc112947505fd12be325911d0ef249b42ad84af0cb5098619b8a18813b1ef4130924b013a1a6c1a3866b1686299c596931916962c444cc85b50baa0b1c2ae884f167249dc32285eb0f4a29145a847bd88ea1ef4130c2610d362ab254bc3e108822772522c62b0e7a1de42aa865d03be0c1c17e49dd836a449c28349cd847e42da4cccb1108822d2a4a5cd4d03163cf23c6ce7d05b63e6a3b1c2d903123cf23b0ce35031633fa2f8ce2d031633da23ec5b5088217c2130c69b16a2098423e81df0d3624bc31c85c7068e16c42aa878d0e7a1d8c3d28761165a4c645a594b11622299c22085d50bd51d8634d809d168618e422d8113129511f634d892f013a2d0c31c91370e9e0abc15b8b2d0b62299c22d81130baa58d423e85ed0f121d824a5d63508f91d3e2e3823f068e4c64a654261813a1a6c5a1869b16a2098412e869b068e16f45968b4b26322c4449783e10132110493983f78e9e0fea130c69b0c7658d449790cf1641097634d8a0a813b0274169869b068e09741fb8cc9263205d49a2824903e224bc5058261176620546044261866e540c5db826116210fde1a3825d07ee1c0e2e394250d110fde34d8b2d0d360d1c12e809d05a60fdca0595a9125d0fde5f982d311de044c0ba940b13161fdc75181b525e6059c71d425d8a361a6c12e8b2c8713112c6ab425d84ba1a6c5a8425d8a3a1a6c12e894b08f625ea12ec51d0d362c4404e81130a3a146c169869b071205d4a058bf3139a06d45f9844108963a3471b9153073d02764cc8fbb0d362fcc22085b507ee2b549258a85013a25942ea8fc703be28c404c823305621c0c12e43f78d363eec4cc8bf308f626047e38fbb13321a6c5f984412c6a0fdc4fa853d0efe1d348af8acc87ef3eec4cc869b17e611ec220963502ea492c04e81df148a02641fb877f0a8a06d44ee43f78b6a1d34380878907f616141fb8a96948b29145f94fc7847e1a6c1a38fc7220a2bc27e3c9990d363f1c90b8ad49f8f266434d8bf308f63eea522ca3108f6) (ReplayFast.packedGroup 6 0xe62a0dc2ab0c12183c92a86990b2216842cf82830a2e5046718955102fd50160429462a7ff4bd420f50fd8cda53943bb824d21f94fd62e4842499db061c676518d8b2246329f4d48903614f7e0e981f0844316c49bc408f8a9601cc11080c3018e179404753798c564de4ae64be18ba22f82995d37729b93f5e99587769f033e047eb82db1cb91efe013808d27d11e7e5558aa10f7e2a9223bcfb908ee3ee43cf4477888a2e7c0f98476a65712ec9c44ff39fe63e8a13dcb4908762c7a058c27b01613f6e525843b14a13b1e2cb951a948f30c46ca447780ae393c23b8ec693772a9c54d8a99153a2094523479f9fb63a6c80e932b207d00ee5da89bb088a18dc868803b0f3e2f5c9eec4411749471e53d89e29fb739847f28fdb05b2471a9dbd65121a14ec6018846707054b760a58e6a9f2b43448098fdd052637ba735c1511ce538c60ae84fd00f64b740f74e2ba0aa0a3c7e846e58dca38ac71882d71c6539267248e6b1cee0b6c7ca53a382ba52227c8d01d1f520b6c74d482b9c5e20ac7934e499cd60b6416b8e4890a7214c7c8539f80ae3e727c1ce611fb60b6c7c14a218b6616dc51052b18b664e0c9234e6b9f1639ac16f90069ba3012402380431ba1340601a8039006634020fcc1ef25ca4ac206ac0d503f14e6643b9071077e41926fec199032e37f26d4c0491b513bde25d82ab21b1390e10c82151c853b5676a8e19028e38c24dcc9b713712aee51389f88dd701240228ef6888b2af4201c43b157504463bb82ab09fa01dc96180af222a3ee2057c05b27221ddc37580d5222a3b242018111015e111495153919d3648ac80e82db1f514dde1ee857d255e01dc8d94381a3f60e02761d0e71d854b2e705819b20a548269048e169d8707e476152898ae60c12771c20d04123ee2182c3051fba0c1496546eb828a054477146e7808e011475440d581b603520fcc0d501be035c69141e1a03a3a6c6be81c31f51046e70d8ce1037e1b9c37586c9023607e474d81e11d1d3e269448fdd1f120b6c7335373806a00dc0198cf48f830664744405b9e3a3d1479b8e3f05b6016a3ddc02929b51b7631b8abd0c5e196c3e087bb0f121a7ca8b86dd18153afe15b953694ff43bc6978f6f1e9e3c7475e8f451d7e0b5c0228a7e8183030437351cda39a3cd29b7c16926a70894189534f9b8e4d3c75e521da43a399a8d9c3cf23653c0e781819920a94d3e0ce8f5c90ef0f0443b4ec19dea3852743cec120490ede1db8e2503323a1a9a4c60d18dd2d365a795f51699303e3088c0ea68315cc31b90d113760d5c7ae92091c054cb61ec930ca64f1204247938902d219b4189807b09fa1954a2a878b07694c762cc96429da715cc76949bb8c6e43444db89bb137220944e0531787661dda3c5c54d0f15482e85a913309f946f623a8c110ae646f21cec0e10106482a0f0c39d1b39046e0f0811a9db3011476c51bda1de43fc8de4eef9b5630cc7774f13807203747894ec9808a3b226f0c0db1bc14b669c4926d8bce1d92608d26d1bc1046e608811aa59f19549c492ce9c37052c70d52d1828a55cc0df52cfa21613728e6d1cd1dad4afe95f8f6e9e23085410c8f10a4db037c93640978116025a182c21504320c147c852cb860a4ab295fd1bd07823da295acf9b03e24ac62a78624860b0c147dc52ad842e3e22789c3c5230126ee4dd844113a9223e389872c8d7b223c35e92ca9d9301240238ec89db3011c0218da09da737ac7a24ec3a1de46f2760c2171f5d3afe06c8d289bd7085c78e4dcda85a088caaf81ee9b3f01146cf4c119bd63afc16f8ed88dcb304416c82db1e2507e673982171c9d0446088844508721b9416d8d531dc607e46f746e59a72373476381f9832e1b92088cec103f23b8c0f08def032e04446a741f9842e3b1c0fc8dcc9d8311dc76082db1dbd3b0623b8ec29bd70b6416d8ec09b4b37ac0cc8da483f3065c0fc4ddf9da6368c0cc8dde9107110421d88829ffb14ec7fe46d38da613626cfc0431b3d4aae01e86989cb343447458d9d052e3962951c035283928de8a38a369a0b14ec6824e219d060664710529f84265112940c04d02ba5224278807c9dab05340a581431d591b1e3638e6099cb07a418782fa8d8f4a0476a46b9844608a417d41118d8e1b3435e86b9292210dc088438187021dda5cfc447088610f45cf40d599ca035406e8d4099cb347406c8f2e819b33946db80cd1a3933869518ce1255526de220843b136d36fe94f8dbe99c303640698ce0a557348c0668dbea547035406e80cf19d14a7e6198f54a39b065c6f34e1b82a2051470d51a78096038403e4de1a55a4aac6f0510998d2469a70fc14b221206fa057c14b015d362e70f91cd1b153b4e41c81971da54a2e2d985ef0f461a7c93d4ce581aa033c67252899e6e399c8e88d488bb716cc31485daa3cb2a4c1588a409f0f06dc7c390d50af5279671b8e21032e36524f1c9e521a258dc4f142a782964792047c247011e0a9a868d3b721a229ca936c0d11b7d49762bd92df00f941d61e09074a4af44548648302a4a331a42cd8698a45b06648ad522b9d3635f4781905503324742845d0850a76422a201ce9b1c7e38a472c8e8b01be100a90ec0db1c52393c7478e95028a08541fc4da9808636a202dcd2901ae016a90ac0d101ae338202dcf1d1d7a34a410a825500b6)))) (q (q (ReplayFast.packedGroup 6 0xadc4dd82ab092211d4633826305a64a04a9b80c7268248aa131c03b18ce078424693131f5e3b1c60f92ab056e0db44dd82ab092211d413190c7250229fc6858ebf2722031c9a04d0b9a16357c0c38e7e94ff318453f426383c231cc01d869b0a4a307c240848f0cda3734349851104c54aae11f926f220a185c97292aa983f26ec01d8faf091a4c4c0f0849108ea09fc0ef84070f623b1c1b98169062613f416983d9183e13f41ec86990c8a137c8d99489245740f47b6922b25c706240c58d02937700ec763869b1f5e078424884df06e24fe41b7827f080e077c34c90c90c2e191431f926f05fe07bc0e982850b9246cc81e89bb11fe4b1e196833b160146ce1108ba09f5f00ec24681e10902123c24886950d2e1a6c1558faf06da3e542e491b3242e0bec136941aa367172434a866d1b9a53848c6d64b08453ebe01d8ec70d361a540f08481091e19b497187b104fe18949be81f905960dcc981806723363e542e48cb49d8f01ec98841e186d20d340f04c478012311c620815107f10786155964b1f5e00ec0f0848d238a0d14155836b0b92108c2d58ec71c625042877d301085107861a681e0a09b16442d0859b22ca0a0a0f0cfaf03c2166c30986989f4f061c6c447659c7e43bc70d8ebd008a456436c918e83c300ec24784810d0e3ebc2928367091a4c4c1b58c6701aa0aac1a284911a02093c33684df04f21d9427e807b231a191434994890a22386c0f047658076123c24086871f5e14949898c67091a09e41b3836b01aa0aac1a284911a02093c33684df00ee05040ae8511231a191434981e184ce46cc0f091cb0eca4d041048ff70dd6291c7d389ba83c306540f08ba1209a08828d9ce3f1eda11147a282db1e394636336869903f246327d7c03b0d0e1234240848f0cda1a547d7807b07b20d341b481f91d8e307c7ca4fafa58e1a5401d848d0cda3ebc2e4842306d2120424785a30c4a16ac2e4828322ca075498881ee9f5f00ec3438f958a1a1492712ce25039d3b56336854b0ca64354712c2eb26b1344e68981871c4924e64888979065e24e242bc85710a135c688281ee97ab1aac38382b5173f0a3c1498db4969b061c6b845758146029426842e7843a44520eec46329024714aea403b9daa00ecaff82ab2c961a5c34a866d26ee2f5424b8485092a058c8d984fd0eee019c03d83bd285650c4169811d242e0b9c1b988b7034e14b40d49267169a082476481dd286a15d484293b7173e48f47d74b9f806e3ee45cf8f950c6e09eca228335028e3bb2a1ac0a307d61342173c2f305ce073c2c985a5050150c609081f9004a09fc97e8c48a8573b549bb8bd502c646cc3bb803b0556592c26f8371056e50ac3e2853301f6439407e8515242e34c49fa90fd119a0ee4a17cf03269d50ae76a803b06e22f54296816326ee46cc3bb84df21ca03f490b8183010a50a687e85d8a80b47ec98195db09f92f5676a8bd51c57068c45b4bd597aa3b549bb803b0556592c1b9816909fa01ec1ea8fd51c5614cc23188c5036e0c4a715cc0f24de14b4a024575877215d47158ff8a83b06dc99c540580f60214a028c490306231497e802b036e07ba5eaced500760db41b88697056e0af49bb8bd523f647e4a7283b3005e080a5ead47326924ddc155964b08ea19b45ea85330a2a098ca0e942584ca09d42d6541d81223de49fa83b927212f569bb84df0a5a326c2ec4b4da2d6137c13f92e303be48f4322822116992e865d08bd5174210dc5d752e38b261694142523d82c603fc97181cea32700740bd50fd9ef2361c0c590489fab10840488f4f8772421276ad3892626423a683c59f0d31312626880a8919b234c46888cd1892232a64dcf792092062475147b18b2e48f2203c5912ae1024620380911c751c2631787b12325101ea69818b0312341a048d4d11a4902267a78e3f031a34a201dc66d01221a54155964b0076125c24a816309fa01ec1a68121004a03fc2c985a3083e02a41b48c9a807700ec13e826b01224ddc04491fb21f902269a480910d2e19b401d826b055609f404480a9080e09dc13c93772c9609cc96192670b5a0fa429981a328e6093c1b38345030600ac1058e1b27321c2270dce1b1da91c267dc8ed9254a50746f085638d5e1c2470a90010ac63f52a0ecfb918223d7478e8f3711363c9201dc3510075506e33682f524624964296817aa4531a54336894782ba4ce21dcc947088210ec4a1403b81221a5434b836b06ce0da4a0d803a84f30f3c1dc403b868a0d3415592c3002200ec8fd82790a5a1c5c3b5427990661daa01dc2ab25864d24b25866d262609e40bf851527ea00ec133c267245100ee01d8f6b1e06078213cc2ab25864d24b25866d032a14b4419941d04ce09e42d6925907e20424a10d2f508415076155964b1d8e4fd498982ab2c964e967bc81e11c2a4e94800541ba8e602429d2c44521a20a4c7f9535982c6474a718d3890bce5622048c2ab06d60d14048826b0cda021496b91c502fe060c07e8103269255442f39255080e2e12048c34d27660d141b4836b069a0aaca0d8091118a4d6427e86170212018c0ae92552aa23752048c2ab0c2a118ca3192550d3205fc04885912aa238c41415359869a0dac1b4834528364d24155866d118a12a431284fd08a61a4c03b941d0b2e3b1c9ac93a524b1507628b93f51066) (ReplayFast.packedGroup 6 0xac0e992e91c6255421c0c1b70cda1a644a38262861b03040df8c67032a0b4c23a866d0d2a14b4186869b0a4a4d2404883b9070216ec17f92f502d213f48fd838d0a4a3f521c0ce831eaa47446b1430d8a5a1a5c34a80c1037e319c01d968f0d360da49bb81b707020d0c9a4852d1d8e0aac0db84df2586506c9e58a7b041217647bc8c6f10ae43444f18a5514ae2974662858e837f3b1c01d836f06d62dda060d3b300760c3423b80c1037e159436e8ec70e811b768e2817f22ae482c1b94565861a06fc8e280c108ee3b1c01d836706d24e24a2c931303d648ec9c482ab09be159436e88cc8acb4e2413c82ab2c963b1c1f984750aca10a4944879f1b32031c3df80c28f3f4dcc06a87651f4e48722b2c48d0f6506fe06084770556592c34d830d007619b426f86950a6614649a4842126ee51cc96183d525ea13f43898169037e0244466934f1e063bd46c58c1f1bf60b646d241bf86420d52060d3a30181046e210848f232248a2060c56508ee0c3426f80c1238a4e2498980890bb103062b2819508ee3b1c186847500761a543cf80c1091e1204246874126ee3b1c33682ab2c964644312920312964b0c08d40c180760c3423b81950aca1e7c155964b1d8e0fcc23a8421195a0f548ff8e1b255e07cc4a59391183e037402b81bf1a720304727494b9ede1b9460f479fa6ee022668580888acb1594186879f238a4e244a5479f8aca0aacb25803b0d360d54186852d0f3e252e26f85d88acb4e8c01d8ec7061a15949c4931303e64dcc13c84770556592c1b480d506ce06541f984751c36423c2469289121a1d940c3921c921b35bc1fc8d748f3f47ec3898421091e120419090d48e2747fc8fc45658d2a0aacb25803b0d360d54186866d0aca123c240848d232249822b2d3492716108223bcec70d3600ec26f816706d64c0c1b794ab23f607cc3cf430d9d8e1d044869389262611dc67f82ab18ce00ec34584df0d360dcc51082af241649548ab864527460c342b288c90dbb472c6cc456589be1b7481e92e31ed90c36905828b055e28840d8856511fe386c0ca84df0ec21b741b2872d0e2640fc971894b258e318418646dd8dba110421d8ba32bea2e9223bccff121a0aac633803b02ce0dbc1b894ab0d362dfc98191fb07aa0ef476388b708ee14940ba873b25b223fc6e6903d1fee418c96382b113cd3736510844521a218dc3178237065a0b14271827a88ef3b1c23a8b8524aa082423b8d871d4606348244cff921a3b1c1558c6700760dac67f86870a4a0d540ba836927124c4c91d817523964b646a283b911e63fe46d4c2b111b535166a28d99a4124d3a6a2c7a91eda0404691c9850562263267fc36b121a319c9c493130f663d3a486c69b1f2a243263ccf031edd243663c869b18ce00ec26f8e2b01220ee4656837322c239244858911121a32bc48b4ced9a6e4bd2464c8d5119e232c4648caf8c5246c2656c169295613f41ea8fd498f31a6c7ca82ab25864d241b4836706d600ec34d83550d2e319c336832318f214cc28a920098f30d5419182a91d8e06549bb81f3274931ce6768d9898df35140c38e6498a7164c2d1841e988b164c2d1842696ef2ddc17f48c787d6231c9d84c3b98de508260fd0b912212dde67f82fa95df3dac81d818b1af12bb62d2912a93830a5c7da49bb99820bfa4dcc64b0c922cd2429cf8105be0b647bf47a9936e26e421b89c08e2b058c96d437b808a36a2139c3d506f5098e2f3955083c30b2418041c180920114759403b807613d2080cd41030e398204dcd790136382a02cd16503f100ee23a803b0922123c240848d03c20aac7638273010a4b5c2e482630a961694aec931300a650f4080836f02d20db462184fb0502070465782d324ae01646268cb902965974951426380760aac0f092d70a3210242e4808504e6123c3d4836f02d2098c34986970e29098e042848f092219b487480b104c6060c34a879902064c9a3d4c03b0556078496b8519081217240428273091a1204247866d0f52168434985e30d2e26ec3128279030605f41c1824910a64ec494c8371295d1ea601d82ab03c24b5c28f8519081217241398ec7091e124433684df0162098c17d865324ea1e7a080cc450c261694310866d05fe07e43d48c3f06e20adcb3393210202507c6268c711966052c053944490a73b1c13781f906e6330403393028f3f214c3cf8aed2bea2bba3cfc5b105f61e7c429c05710a64e7a139c03b1d8e0aac247849109020784246847504e609dc135827d254a49d41b5834d06ce0d1404292d707e6102428c92f10306435408192891c3626ec2cd8613287a310c34c93f7049926ee33682f50d2616b238ac66d05ea098c0be85e7291255422bcc5791875098e8749540849b014ca01800922b20fe4623871518f232b462982db259107860f0938904c600ec0f089bb16ee47ec240848f21aa12342e482b7049a108c77b91f8849b538412681d526292dde286869b0a4929fe71b818d1a4526ee131940503c1098e01d81e1069a0d1499591fb0902123c3bb86530cda1e2c1d941e18076123424881e11f5e0aac60f836d04c626ec17f86170d32592c21449bb983e00ec76381e118e63ebc13191c50b9212349558481091e26eca708b77084526ee2e4866d1b9a07bc349802b24b1098e0f0803b26263ebc7638c1f2556)) (q (ReplayFast.packedGroup 6 0x4bcc0c183d5010a10842a983b91996415466786250b7634da0dfd2250c1606c4297869d0cd61a141a383510de206fc96a85531e9d06fe0df887b2a8135d66e888671eda4b748ad4ced86824402305cced08960f64986964d036213146ba860b0c222dbc34c8cac9aeb33b40d884c526025934225927507b24c340ca8461269235d46c5c67124c135d66ba869d0cda31a469b82e90f66070e2dd8fa31ad6404c7ae81c31d1535d633595f91a8d33b6b2684610896592c03093490a5e12f4656869d095235d433595f919d900663388321003218926bac671064200648804d3b852234ea6b7c61d0c4238923c1c7830aa90a7e7888f0f042e3c9a0ebc29f03ad358e752918f1e192d365a68e929a8b010c7044d3984ee434c03981ec94e316442cc82a4943b28741588a7081bb34e406e80db1fed34e679a80df1ed9045e0a581169a57398474192451ca934760a881451dbd1bfe17d86ff05fd346612982571a31342e35d820b05920bf267fc22318cd33e695d809099e339ec73782d71c9932b6340869c99471a741a790e4994343fc95f4c7da1fe219c95f4c798b6216dc5024c6f994632840e74c6796ee07ca069c0fd0305031e06380d31c2931868e281829877464c6ea4c1f81e2592a608c3dd22912e8e8e2848f29dd2e165c6832d15d12dbe2cd92f5091e22da4e2d5f5138923260c38d2a819b2324066410182023cba510cbf502fd214e4298f8093c7061c67849c19ec23da476983f8876f3a1c1db49958b421644141904d28f1255e0b8894b859a00c24a3c085064205ea349c6931ea924361f4853290a7214c72d82d71c8123362e785d51329232606d9214918b586c43d48b78b22574a433cde1182115967fa856501a2382a42bd01320660b647454851a8023264a6345658aca3fd23dfc4971c491b1e7c186c68f3f215c42889c11fdd12063cf848f090212348c886248f3f4d24a10476597ea4d62389cf6b1d2e061c6bc46dd9d7206746e146939ac6061c74145d99f7217646c481871d49176671f8ebd0db63d12241c5d9090633e40c58e5c8bb33ca468e818d1c5d159677f90191f9a382c242c1470019120e0c381891a7d0c362cc8866837f5954629411b884200a41cd411185524f2c433403b807613d2063d06b1e16409463e9078818337ec216903680b719b42c8859f0d264ffa01dc05b00760aac37840af8b9e174c4ab405b8236030408893f1018e02bc24684291d8e124402d91c500761a6430b81bf0605046e0608111018e016c8e2834302fd02be063811b015e185c30a80c1036e2314088805b238a00ec76384fd02d20c040dfd45903d9046e24a811a815f031c02d82ab10f61a6202dc0c7022222dc06081b708ea00ec33684df0d2a1a5c29982ab1d8e1464b258421263e4ddca3992c3092a0f548ff8c3b0e2613f4164911502d207b4156920b0aa63ee402d88cd015e377a063c0c702c613f48fd94ab037e044407d849118ce22dc26f90fd061a0ee463c430da1fa23320dfc0c70182124424281b70cda3b549898cdd1c4a1a5484740c7818200ec06391fb037e3b1c27e816916ed06fe06080c700761a6c1a193890ca6152c2e5830c818f319c08888b709be0aac98980c70d3648ec04483b91192472ca1740c7837e4c4c76382ab18ce044445b80c100761a1c1b38369068648ec7ca88ff09060c0430b9255018e3512241c1ed0703009cab541bf837e4c4c6338111116e3f5408881bf018206dc25484630a6648ec5c293130556319c45b803b09be0da492a80c71a8a17620dfcec7018200ec1ea84fd02d206fc5bb430d836e1a5ca0d41bf81820d0c1ea81110e2e0e62088c1bf02221254248811bad121082088c1bf022247ec38986530a960304155964b0842120428c8bf523f220cca47411184f206fc1f9819501820b4c23a803b05563b1c989964b0222108421491910902046c5bb925706de05a41b680d5061a1e6409d80891d86387c90e430d8cda0b940f68695005604ec186411b81820aacb2581bf022246442108519262609e49cc8d0100763b1c1f9819508ea0dac1b3836901aa120c1808617222a0e047dc811b0eca386c764915b243a061c486448386864c2c0f64111807603040df82ab2c963b1c1c2848d07aa002498f84fd260605a40ae8b7706d204441c095510c2e38c4180411187aa4c0c155964b007603040df93131d8e13f40b48b7706d205741c280090906123413c8195036e11d43368695187645942a981111f11154e7bc8ea3030e361a186d55129320a9412194af0aa619020dfc1bf02c6124463394ab061a15941b790fd1e9d15960df830d01821244633803b09be15941b9920b0dba4954322935503be46cc57788fe8dbb06fc186856502c60aac76384fb29561ddc24884df0a5a50a22b2c1bf061a058c27e83bd05563b1c27d94ab0eee124424a8c67018206dc169803b06e2392c0d194850aca0bf488a8ec91f724004785902516de420a2b2cec7092219b426f81df03da153c91e864523664212186c1bf02c652ac248830d211d11de12a8fa4861b03040db81bf02c652ac1758491090a19b434a8cdd0c49074e6378f32837f030401d82ab1d8e06fc186847716ee05a41b685650c2e074c18145658cda495434c95510b36507223bc30d018206fc76382ab00760d9c1b491db0702185c18081d383da) (q (ReplayFast.packedGroup 6 0x2f61bb827300ba12fc026805b01b212442468461091e02f4343869d0a4a08041b3836b271a4bdc0ba8c690b3e3b8c8908383035605cc6e8939919e6330443381cd03aa0d54952824f05a238fc72c8e6125ba291a168c2d1076f052c0a68f4485a3219c6e886af0de6409c99d8fb084e70ddc0ca805b01b2124423084f1091e02f4343869d0a4a08041b3836b0cda19549c6852f25ee05d4634816f0b2216840d884dd2aa2521c1da807300b200bc88a828305a209cc16985d886ef0ddc02e84bf00b60364230848f0d0e57ac34e437780b6036405e846109e2123c343869d0a4a19542948fd709ba0ed46c5871681b302f4b45805a817b016c343869d06ce0dac33686551fae036425c84bf02ba508c02e869924aa073c214839d06ee02141db819501790ede2478d8b174502f677181cf244a13fc8d686f100f60ef4952824f041237441db83f11c2e417405e900287e310ec8018f7b25ba4f1a1dbcdd110ce40747c88f6d02a251121bbc05d097e12e41bb848f2bd50dde91281030de202142bb41cf891a553206cc05b0d0e1a7406c852f0a5212d402d86870d3a1954291848f08ed036602d86870d3a3f5c32a866d06d6073c1ce81b101b20f3c25b83b506ee123c26040d9a8aa036426e43778052489486583450e2d073e02d86870d3a195434c8429091a4b3c06cc4690a45031e2b785e8811f00241c2930d188a112a02dc449011e11a402d836b26ca1a74656868506a20d3c1a38717018e13c49d981cf09520364a958398856b12f4aeb9100839f19bc4a3934522024ea206cc66f06ee12f488082f523a9031e912964d251a031c8e586f12a564b54b26855307723dac9658b8b0c15031e946964d244a4d9426f88cf0de254ac3d4871301b1023e02d836b018e023c3368655039e1b143df932b0aa60214960817d0206182a0e7c08f26561b1404780c700b60dac0e7908f0d360d9c7eb866d0caa1efc279846109e211d425f84bb0d2e386ca2c817f08ee0d145fa83210646124c9cc81f107e2165c2e58481010a0ad40be886706f631f407b83b687e344e42d683f109024b0476091bc8d8b4b5491280c700b60dac8478b8b2396182a047c05b06d6031c34e86850cd614dc847857324ea023c36240c7818e4cac6b748cf8e1a272a06cc8d72b2a232a063c05b06d6073c26f80d909e211846b7866d0caa0d9c34d8fd711a61efc33684750aa6312c960808528b244e40bf849302fa34e41da8345020602ac37883f300e6081c2b28e87018d036602d81cf01b219b432a838b244a0dac467855302fe0d1437848cf919e232c21d9084839f073c9809274839f59340e7805b06d635bc3368655265a06fc2258db30c222dbc34c84bf0c1536ce32a846108ed35be02d80d981b21a720e7c05b06d610cc6b780d90d3a19b432a932d039d35be26f8d6f0d363f5c469c8d52bea234a6b7c8cf11ae191c85f87d6839f154c6b781ce81b30d1c0bf400781b2001a39bc6490e6d1d2e3a58f4c9adf18446b74d0ba472342a4abc16d12ad28de0a58a36910f024c4434da9828a3c7a3d5c5b70f55368e0458de883af16ccaf8408d811a075a6c7c143265d251e084894695db166c5764d7584324ab2672c34d19c9358e0a58e22997f16d4a7c468f86b61a3a00dc0d900351ca631687289947173cb1b4ca18cae363a21bcbd9086e2eca625c4c10aa520e679588391b4606646db46c786b6312a362d62b1eed182e760934e8983189417a894688ef362c0bf4397a69e3bd46d9405b86ce016a1bbd3a908950ad604180e1234e4c8499290d3054208ba100c69d03bb1954a9741338c12552a05ec29301a202f436282b480b7065402d81af034206ac045813308c213c40ee866d0caa49549c4869926ca0e74a2a81bf018a16442d0859b260e0ed40399659005e20cc1908bf503de073c141855304e5077609984f109e6016c0d78cad0d3a0d1c1a8834f21ca0774100427387721b1c6d488f2840313cc87293490d3a19ac23a808b035606840d7818305ea195c2608573264a065470d81bf01aa154c65083771ac506fe073964a8267016c04581af0266195492a9225018904ce656805b0356068438a8e1b035e012c0ca92250d3a19ac1a38351069e4c94099816f08d20be49d48cbf19aa5934aa885ab0b3e09cc06a82a51a02076410085710ae6130494485531ef24e641dc86eb22b504ce04581ab034206bc0c1964d02660f74979807727ae15ec32b82f482674c9406a819509be12b42a9813325a23c3202dc36b00b504ce49389212a7a249202dc05b02c6439438a81b705d611840b18ccb194614bc928405b80b604cc278852b26ca32b40ee413380b614ac9d4817302de489496b852b275252041cb8d0108960be42d1819526ca461466594af036232b42b880310266076427f92f31f720ef42a983b91ae9016e0df93491996182c23b8611195a14bc34c932b0362016c0818f4f0aa602149a288c5868a060a23bc1bf2692332c23084a908ee4bc488492f488ef06fc9a4860b01ea11846658d8b1bc206c40818ddf0d3a19b492a93890d3231a489088c5132a34dc8b2879f21a2471c7fa84771af1377e6c58dde9bc311846c5852f0d3a377e335834f1a8d375626e8dcd879e0ed20dfc1bf199712f426281b0837f06fc3408642837f182c0df804d0266040c25c801909fe) (ReplayFast.packedGroup 6 0xe7e1cf89790f6d2e8e69391eb19dd2e167008ef3032e3d6a569cf771746062c07e94f31b09034e04280d2956b03f461d4a418fba1de43ef918b1186188cae8480f84d21a744078530945f2d1450fc62b0ba24d7c50a87df060e1e249b18372901f287c40795f9268a112c4938b0d2b362bba407c513143e14e40b7880f263218f48a590f1268a47644938373144f4bac87e480f8e1a2fcc5178bef0c8e2b4440787d6943f57fc61c4979873e0cec19e89f08f6b1ed44bc833d066a284a4bcca4106622e3236ec20b0f3d123624686dd2a8924e649c8b8512720cd419d8ab492bb289c50f48e9a2660dca3dac9790f6a23a247bc36d05f91ede488833911d10e7e5208979066e2ba2134c8f70d3a09a43db8d85073e234c82390691eee42240c58ad31ae62572569cad311a50e7e6c288d3208e0f4c569839f073635ccafc85c5005e20cc04886890c22422490f8d1303e209647d647b791ee234c823869d04d24fb456987b7174641a4844895d9d4211e44ae4be9a63257fc05646a784de33fa001c14917d100067d980010d4e1b0400192a892bb13944ae4d1389ca2392673c29d050d31ceb0f8a0497d3055475640cf819e3cc46e08f3f1d6e12147904a2382a2051476e495b98e63e5c8538fe692330a4c1478dd2920316ec17f48f191e2383a47dc44b11a51ede07e8085297a34d40c1926f242e1edca0548f784d214c2478ce0b0a76370a3e0cdcb1d8a065c78d432b927e245c19588ec8aaf01e469d426994461a742ab826911e2234c5f488f10f82286c3788d1919c51f064a393450f8123c6a5e809115a60582134c5570d3a288c8b585c719920a74307816106da09a40488515010a23c40fd8c4919c60f5ca3448f199920584048829d2602364a2abc55702ee05e40ba8d8c8aaf23c434e8a2311ee251c1b685572bf24d1446d8ce709ca248a47cc35b1235155e95088d30a2a251c9d3891926be31e43ef87dd23161de447c8d1304a64d14aa985c5083e189c48d83850aae42ea47cc8e510de281247bc8f10d3a288c47b95f9089523dea5e8d390896171421383d303f6114a478c69d144645ac2e38cc9053a183c308836d04d249bc28a891b1b5a28cc29c81af12b623c49329111054523c61ac88fb11f223c447b89012af246ba6d6ca230d3a0db414e9301050e364e986807906252e8e7bb81891d41288e6d688d317d21a746d68ba306e64aec50d89471b261f063e08aee94371714a9547c18c6e1f0427283310a7628e45118fbb1435364e34e8dad17460dcc15789471b5e554c6c9895b92b6260443c896c9b5f06dc48d90c511b5364e2e8935f0fbe24743c495e292332504477832b12312e8e6d688d30a2a1a74664829d28160dcc15782bf056e2e8c0b981ad02d632646c9809118920f5c6714d93923e26cc21d8d929b5b1a7469c83731b5a52f422593cf0b8a0f4c2134dad8d3a0dcc9e882af1a7210cc33785c7199235cc22593cf07a6109c13285ad0b9a326c6c9c92f26be1f7c3c485ef0b6224a26c6c249006214e4a404d73a5b6502cafc8f8c9adf23ccb17892e9adb193c4914d3d8b6616dc4764d3b80e2114a69cc3e9089534de1968b709a6b03b496b4d1980ea5802673cd7f04ae339a689cc731a263fecb234d1398fe14ec68c4ce79ff63cc2671d08b1ef131f62e2839b084d31ce6398d4304b23e12639c25704a634d2067cc7301b6033c6f14c739e6203446e04c4b8332066c6d64c459c1e066c7b84c2d828e3ada540c4e709ca2a023e0c7c103163dc25f4c1750a712e8e29c88d29717009c0f64b6f87a60f341c149e9867a27a2536c33311b524261998339121128ce82b90510a763d6232ec647268e1972134c66f0a2e234c2cf826925f9241648295b514d9225651d8a33112a287a569d3190895291e75c8f6509623dc24e5c4e711611b861ad86e08ebb1d7429e49c1ac6a13945f44947a0823d2c29d903a91a7234c7bb423d847a00c2469d0830a764222134c2690f611f8e07e957c8f834d146bf46318c624e723dfce8920220b6c7d046f39b8a067475d46c58de21eca305d2212b25176606c84292a81169e6898eb88b2b31cc6e145779a7a395c0c38f228a072ecc04c8a4289873fdc7e7828f20a5130610a82111ef912fe25f828f0526338a25fcd3b19cd12de6c68e530522364a249c2db04aa27aa246c48d0332065c6ff448d9de2066c6d743f19e02066482943bf8f82389a1dbce2d051e38d21bbc009077e330a168c62f0c5a2b4a139d16d0fc50936281913f0cf1080684a90ae839b13c427994768387167c2c8842508521234291405b9eee3c240cb8e1280b30da402c860d0a96016c98d85730d0e002401c86130b36187c310861906ce0dac0e6884318e251f496e81c304021a740ab86992d1e05fc29184bb07e60d0c9378475060a4ad412641cd86d6016c34380590b36152c26f83d9261e509ca3e81c3040231c46158c4d18b632f40c3819911a5070e309859b097e130a0dfd0b1185903662ca85a70845016602c805b0d0e4cac34e40bd999a515202cc05b017a0f64a19930f0d0e1a741b3836b0cda19547eb844b2c9a114c98081bf07e6102c23a848f08c21464065805918d203640ca93f32a6646147718d8b1a6e070c0e682731cd638fa139ce9507f23a3a0e6c3b71382061c6b683f91ae5036634e865508ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d5e3ab8ba7173218bc08991308eaf112c27a875708822b64ac087e10d4656fa56ccb7309ca205619690388eaf112c343844109ea1d7466d907c874b0b541a38249074a0d2c98c81f1268a05d440a43a5958e0b5404e83a5159e1946b0f8ac8874b502c56384f502ea14c45dd84e124450b5656382d5074a2b0c47a8ad889671f443c481d6874b0b5434e8ac70eae2b2c6068af30ca20e9470f8ae309ca12ca70fcacb15e60e94296803b09ca41cc984908c981b4e24296877115c52f4681e853b1e991d5e3ab8ac685ab0b5459b82d5162a2b1c19d85d308764ac216ac69d05aa387c5638771158e2f446064e2389ca47b23aec4e10eb93036563862f09ca21e48f68c0c97a34e24296887918091dc621d876c895f10ecadf42d58d3a387c56384af17a2192c22e86670ee21cf416a44af8a5a05d49c48b7117be19a416285490c92173c3178459095e2f043d296231d562e9270fcac724921f3c3bc864b09ca10aa139c35904e657a231dcb79170e138431d4e15a7f62f4a707c2b125151d763ae88089c171aec863923904fe52941b94d8186623f1a6a7d35f0fbe1f6c8c5913d24e6498c5f349e9866a27a23b8c77127f532c63438d7884c346641304c0b8c8e48348ba4bf19b023a7c343818d20852fb61a89598956f2e1c4278b64949348645024905920a0cec19a8a48887b285c21e8ab6942f0cdc196833b142d2fae85987da97cb0a4c0e94bdb8b621e0a5bdce6f1e82061c6a74add9a9639a479c4abf95960cdc51442d585aa2f6a40ec5e505511d1e9e490e500e255422c7c2bf2a490e8e1f0858f06620e8a37dc83326d5097e2db82b10466097a357cad517da2f0c19686ae8d631d1c89746af8c9620721d1c5f50745162e3258ba7175a207455f443d865a0cc44f9442b8c52196a0adc15b26710e8e30085fb0c06162a11cc2c50d6107de19a85490cc616cc31486490cf2176c3e887cf0f2a1e243bc95150ab617aca87865b04220e8c21e842b02aa1abc3cd86fb046e08e40fb4709858a1c2240ec45d1bfe43da16ac7790c5e16c416a881c8d63044c3584aaf86760cd45574ac7886e249a12dca8b15ba28ec12d8c00886f2b1c34d843695af2f5c2bf8506958f1c345bd8175158e2f945f892f917d618a49cd8bbc958f2d24563862922321f443ca8ad6958f10dc5bd81750a96194c96f8bb1158e2d225d8d20f19622fd2563c5b30c522b1c92487c922aa2cec59890f716312dee61c8b49176218a42d98c0b066a2dea605c5b30c522dec5fec5b30c522cec5ebc6770f92455428385050b1a18142714bb1886e14b48e28e0b17fa2ec42da93891816173c5eb955d0f4e52dc2f54e0b95fa0cd421b852d0b6618a433b87d10f2a4e2456bcb3116321e9c5a34ad18e1a2b42563cad715ba4e6c5634dd38b9202c42114b7b96f6374c5b5458b8b1614226c2c465245d35766c286871ab91d3e31e851b240d0d2e1a593190e9e01cc15e92d713993826acd8b0c90c316d44304437886e30e26ffc2c50c5e162a21bc4371695162e334858a886f10dc59d911b166137a61a895fe886f2d2c34e863d086e146c903838516622c648d787df23164cc45a24cfd8c2633f26e9d39b170510de01d843697d314c43624abd8e820dca517c531158910de26f843712f6587c4ba4a0797d20d443784437886e0aac27a869d140e28bcb0886f1068e32549d98090945f0aac27a869d0a3e4b5c2488a0702ea28ba3a7d26f0e9e485c9724a078d3a13d4503832926320aac763843725ae2af493a90fc957b1a7427a851b09220aac503832926324b5c517c4370a62372a503ca070a621a7427a82ab086e28bc55e93192bf20d449d986c4957b28bc34e82ab086e4b5c6f48dd2945f1a7427a82ab086e147c34392d71ba5281e155869d09ea592c28d843719921bc450d8a07276610541a785af15de28bc4cc4a0781221c4c1a786371332257455e8647046a0b145034de9869e4ecc3d947658ce21d926f1c617267107fe0ff93349bc345b43ea927a9bbf5854075931925ad1e363c6900c9ba7411ca3e8ac49ba335ec74c81871ed9372e3d98d098d0e2b1673e8ac51a4e062468444bf896e061c25f4db7a38a4b5a6d9c0430d7936be6fc900d1dd63fac2428fc4886f4fe421b448581a212126d6c293052e3eda05fd10f017d10de0b3803b29560dac0d184df09ea1a7498c843717f7146caf34437886e30245fd911b180110deb0f8437210d35ae745818d1ad5364e33785970b3e0fa4a664d8d8ca20e942594d7389ce2ee26aacd63054e38e2306c60d0c3e59940044d3b80120e148c84d35998e31aa696cf411c760b6c78c4cffac0a452a249c4931fbd33f630686210c3e1ef266dc4e51771124e6aa9005205239d42498f9299071884b378302988b1b9429d8e4892a733f44a98d2c98773a5c80c82d920752b3e27384e5159d2fce16c929e975f30a43dd89ba847708ec9f24ad3842a086464193c11f1525e68a5869c912b311482b438798960e1a407c28f04224f9a3dbc049008636f235bd1f11b351536134854d0a62336a2a6c2690b4a168c2c9859b0d6e15342a78cf30a7109a6134869d0e1a203c4bc809d15a61edc97c8a1f17dd1ede04e93192bfe2254823935f0ba21f7c3ed8c59227a1eda569c70d2bce2c9a4bccc392bce249c56990468f6f2fec600917f175d) (ReplayFast.packedGroup 6 0x10ec1588a2884bf1f44380878904be2814a7489fa949b15cc526924914fa10ec7c84a4d8f92455452e93d314b120ae0f192f72a66118429781910d3601741b48525145e04d441394af0caa4f2400c848f2a5a1d4c24c862703560d141b383290d3217342148433260207cc41592b1169120ae2b98a4d105612fc020482b9e2a20ac1498dc6949b29944098a58946b1184add952c904f149423086550a5e1a642cd866d06aa4c2c0c18d47010a209c24c90ef03dd28be23086550a5e1a642cd94af0cda135c0d8848f05ea00643fe405d8d3614940f184610caa14bc34c85a1032252bca99959725ee28bc124816d02e20c9c46390e50c22442c253805d230a0394aa84a2f8d3614940f184610caa14bc34c859b0b424bdc0c895330cda28bc1b99537026a20cc98581831a8e0214247952d28ca42d41da4a2f8d3614940f184610caa14bc34c859b0b4254ccacb866d06da0c4c0fd9301044a351ca3f8499085128b65288a4f149642f45264a079f8640bc14b8df693833d0c0c38d5092071a24048861110d7021487a41db8a9648c417a96131942221c0ed4815a5ee54cc32a852f2aa201d4912954890134f249ea84d68dc70f2425541318caa135c51a9620824b46ac092928d026106460f195330caa14bc0c892f70d36565c0e4837106d61b8c39b881508d2067c404481583c654cc29181a10f3e082c3afc24926151cde5288a5311ea292a371c1e30a5e0dc41b781c92a66565c34d92f70322067c3714731955e2b2a371c1e308c2195429786990b9a06cca9994550ebe135c1d0875302ea137c27d8573045e077c37187310e6e46fc9e9473795965824564473195c21cdc56f46e395ce57d45744191833e064216ece7905b63e5a0c8c36b06e20dbc0e481e30a5e54ccacb869b0caa1a642d092f703660b740ba816d04920c9c090820b0342184431184d72b1a4b3c26e8c1f079e13ec4ab857309fe08341ba822f03e211d425484070a4a02541f9873103220cec16c827b1d3506460c886e30faa492413d903e8e633b647ee8e73202a37bc80e8035021e0f14068873085bb07240f1852f2a66565c32a92c70ebe503416e852308d2202651a87f389ba1e2e92084fa85bb402c73d811305ba2c9c589881316551d7e32a852f0d32167c97b866d08c2515426b83cf076a1e2c247873910651d762308b3909451d5e11f85c7080e1ec42d646af88c61292327d3bd1bb9038e07580e30839192e53b8a8710f22a322c5cb6f08a515fe46986871e9913867b586871e9110d61e6844c840310ec2a0877d0ef644f410042d5a23a15fc48142899f8e1f6a0f1c43705aa1a6c144843503c613845618bb91ae62f345e2862f0226116c60544e185120b5421a85310c96155c8d593010ba6138432786af0b16104c5178371050d162e27a858b21111abe16a84350512155c8d581e30a62138427a875708261abc5f8475789ea4224357cacf10d627046a78a2c8c9f14c41a8868706d652f43d9464b8876174c27a907f0b1721ac92f89c085130b5421a84e10d364c6428f853106a20d1c1b58af311a64c04144908e89c30b540f184350d361164298844b21061a1c81e84e10b1618ee2a093750ef5162e0c581891af63a6496b807121c9138604e8adb065a2e0221ac43703c62a8416a869b086a13d40f182d509c22ee40ba8b671ae60cb42c5953508822e6c28e940b0fed162e2ab844b235614743fb44e1887610d427a81e305aa138428e940b0fee2c8a270c43503c6112c27084e71382564c3ef878929d22f9a270c1e309ea0b5483e868720720cb40ba8b5b11622e0221ac1e305aa193c21a8459887611045cd443585aa193c225851b19924d1431e81e309c2162c1b5836706d2116427584ed14661c4c950920727922b4c8ff86eb19623dac77f8c550db236a20f1c2d50d362b1c21a81e3087656fc3bd90952b2621e4578458b8a36138422c907c89c3146caf381a315dd116628d87f2886b0b5434d82d503c62b1c21a84e10a6213d4272864b19ae162c04e863b058a1164357458bab261f743ed875f227a202487b8b2489c30b54563843509ea078c27284e1013a162c28e940b0fee2cb22c5c44b08761d7483e8b790d0e205221acac70eae14c416a81e309ca2da42258a07013a2adc196858b086a420c343903c96d314c416a93190a3e0d441a3836b21122bce2e282ab2c962fa407e94b50305281e27295948eaf05d416a851b19922b1c32793450896078c27284e104c21d5c21a903b20fa1fce1b593b30e251d5e43c8bb68c9f146c231863d02de43c43278071055604848a5464f8b8a146c2298a072a55138656384e52b2a078a22cc4e119a611621d2d06d09623bfa0f1c2d50d36078a11cc7790fe5078e563823903c60b541d2911b0c9611742808b731c2a0cb46ff43a5a23602720f1cac703c608e656684e50ca1078e16a8239074a2b1c327851f263237a419484e50c96078cb0f958116da28143ed82c52435078e5158bdd18f2078c9bc464f85aa08e456384e50eae332428d93450c9e2d8c582464f88962e9c51589990c9d1d5e5e98b631739193e04c8d7884730e9456384f515b22a74327853117762da466b8cd30471193e56382d50eae1474a05864e95c73a747b881871afd193e56c84f5172a2f0c327862f23d256023abcac70eae0b5256cc4e119b5)) (q (ReplayFast.packedGroup 6 0x4bac89980310516475c12283750586185c3698ccd06fe0b9c2d68ed90b9a006c82a835f0e5a1cbc36b86c3025e36acb0b8d108037191c34687dd0fb61c2c36f801b066e2aea00dc62f05c2064c184801b206908c60f1801908c220cc118854b0c260ed4369423188c2112c6a392590c8a195c2e685e922920adc118903f0b170cb419b89f68463266431b85690d1a0b143ed913d0e360c742c682350a0e28020dfc1e3034606bc0d680b706da112c670846108ea12b470d876100ba129c0df834b049207c41e586e50b164dcc1bd82310f062b741e48309095506fe00c89990c8e0db40f184ad032a4c2c31b8701065a22ac15b92ef037d02de225801906e60c1c870805d133218bc32380b709be1d7432f40b78032112c1b990e100ba078c230866b0c1a129c05b880f049205b40b883cb00623a441c891dd0111203e9858d470e02195c9e282a280bb01743b1d2e314fd06468038ee71fca06446f9470193321c0431b475dab221ee2380c647065a22ac868401780321d5c0d181e300321a74335867f2632005c25e8ecd096a490416e870108124aec1a082b7284a351c2f4824924ea080c00a470183c6068c0d780190d3a19ac33f9319002e593425a82dd06da490491284bd281606b425681950ec234ec880870104920c940f793b50b160b0414581be8e03006434e867f0cd634ec6a342dda4822af200bc1e300321a7498c940b0cfe068c00b80e305ba120e9e8808881c719ac04292bb06820adc07185e90cae0bd40c1824924de333431186d285bb0db400c869d2632502c0d1848304920b7495c858b8dca06240c58cfb05ae33d216ec2dd1871120e0d180190d3a4c64a05836d261630e416e832d0eba1d8c9718e3685bb0db456e92b905b9005e0f180190d3a4c64a05868303460dcc00b824902da05c40fd80b7193e0fac01884f90de2162c24144f989f249ba241c37308460e3ca348088816f01940318312802f068c1b980170163155c9808312802f4c2c0d1837303c6006434e9319281619fc33581ad035e219c05b8085083210240c18109187207ec865824f1096005c1a0832d05ea436c32b837b0bd2082c05892a504c2120c0c48d631b2a30c473044839c6e0b7c78b42618eba30e200bc24f0212219c3358017196e0bd486d86570bd2082c05892a50ae6130481f837b208a21dc29d8f471d5e38cc0a18700816f068c9858373060e006434e93192816020405b827f27fa022205bc337065a09845079187142102060d181e300321a7498c940b09061d840d78867035a12b40ca8c3900ba1e0c68f8dbb1d5e38cc0408293179602da3c1c53b04611d7621d8af68eaf1a1c34e4569865a0cdc2b44753a64a0adc990471d9be23b942428fbe8e034f9c40785d98526373a2b4ca1308762832270d2cd09b1017673b805d09c113e69be946c837f1b944a981871c3a36440df8da8885f0d043ab42dd988a0b7212fc833076a0f3488585d904730f6c69d42319cf2061c6ac4191890a3f0202ec1871aad00660f192f70d36006402e8aa915561ca454f405d8032078c32a852f0d32173434d805d238a111455585b3270101760f1846100321a6c97b95330caa14bc02e836900b2135ca96813527920e843a9875d146a209c3138345154a15cc0d5819100820ac44f989ef085e27b20c8ca531026292a02ec19100ba097a00cc1e30caa14bc34c85cd0d364bdc0c895330032049440a856908d24d940ba92c703561c0411c941904620da402c937f07421d4c27c4231a58e08c4595811304f639da11cc69b258e195409286990b9a16842c8823906d20d5402c828326fe44341d084f98f06492459581132c6a12dc7314239a58e08c45a48b01058a2cac9e6871d04722d4a118c62f249216cc3e887cf0f921e243bc90c309f255b411847018c5e299492487d10f9e1e543bc938f14c515a60f181910032205409a852f0caa049434d92f72a66148c0d58701089615a48688f6b1d2e1c4c0c48085268a231481d4569905615a49a292d7068a163a415d2c72616082c3cf8369140d1c060f181910032205434d8523035604d42978655024a1a6497b9533123220ac2b48701132920ae291882b132a0d1402c94bd11a628a63868a82932b15cc64d491983060214415c87b2cb2154a380c369068a1e7c3788073041115a6048919d0b2a0da45f2401983c6195429786990b9a54ccacb869b25ee064400c8175238a4b1c872844b0ad20d9c1b483550e0236dc13b965900b24dfc1d0882b0f0649245a48f9108764f72415d0d11f211c060b793650a5e471423086550d32166c2e685a10b2254cc3368995050633dc0ef910d0c4e123c26b857303561c04035c041097e01aa3c1c7d10f921e54861956d2a0e08c2380cbb521a24ac43c18a948ad3078c2978019238a06442b493450b1e36da2b4c1e30a5e54ccacb90e503222b1200cc1e3032214bca99959725ee006412f90e500b21d7212fc1e30a5e52bca99959725ee1954872875d012202141ce81b1230a04d40c18249118e043e9a2858f25ad00660f1846108ea064429794af0d364bdca998655095a14941f9805d06520d9c1b48a2f026a4f244138345003206ac24784992a5a15cc3a9882b012a5064378807500e60ed40f9837504be3fcc52f8041096e2464147810f0ad23f2a12fc573149a097c9248f910082) (q (ReplayFast.packedGroup 6 0x20400c869d0cfe02cc00b940b1b9502ce20993e101664fb42908f8d004a04848af4081816e02f404080170d0e037456293c901fa435a06ec0b7017a020400b80dd295e1a1c0f1824902e2327c684940b21ca20241a5861723ae44ca06ec081016e02f400b80dd21c2372a040c0b70cfe1a1c05e80170032078c04080e10ea61c02070d4af01d609240b680851bbe4aec96b91430062327c15b8e512a6e44d40714081816e1a0c34380bd002e078c118808101ba05a438094872632490418940dd817a02dc343837281070214865934526324892040c1e3017a02dc34386830462005c256819506e61c0499280e10106521c12794a92632102427393ef03564c2ca798573278a30e407b835f27b6391c09582a701ba0202153c1bb02930a9c6aa81491c3104ae26090e71ffa315c73040818afe02040958047008a3b2a095c6ab22b21c1c36c8d2b02560624773408185c202022bfc6e70afe456435486d90dde162c0958e190e4e3a9a380c1b1026a53ca372c61719491b5e1b381fb0de208fca3f4651809235122c5cea90f3a38b2184cd010d5621dc1849080887b475c90f82c08833345c0c38e2886eb371c1498d6086bf0d7c83283c72101085610a8e43043223221afc3c906bd0986933910d0545049e51b914706e9044621e8a1713d1000e0a98002817b00641b8836b0d3a1a0c05e811108264f8495e80b3093e01ec140802703dd044605e80190d3a0dac00b81e3022214842048127049205b40d0819f010a1bd41a0926f224a212c30b86230bd2333426e4127833e078c00c869d0cd602f400b81c90de20d0433f836b02221484051818305ea195c1b7837108da0684425858b0812106409381950a4206cc2f48dd31b5e039c724832d04c1139e8b180c4890710ec59041db89ce2be2088d319294902f600c869d0cfe0dac0e4801703c6583c0cf81db00321a74088819f0d060dac0e3801703c602f42908651061a108c1938c8d0c2e188cac640bd80321a740cf836b038e005c0f19319017a073c1e584d4817b078c00b819f06d60444124816d02e202f400c869d263211841b889cd03e202740d0960f0cfe0dbc0d98eb522be137c2b984830dae397c117820b223e1734372934315491b9672483372686257236bc6d710b6182c42a46d79c920cdc41b8441105d02f632b80bc890715cc8254111833e583c00c869d0cfe0dac0e4801703c604440edc1db0cbe120a361d635153d197e1ec81e48907436426a41db88c24c64a289177094d04460cf81a12c1e006434e867f0d0619ac1b5837106de071c0d9801703c6044485b83411926101caa086150cae076c2908483061a073c26a41db84fe432400c869d0cfe078c0ca931903b6137c1bf81910326427c5a2929b1695064e2a2877b212a064c1968af5160622c457b437f8e0211120edc6c309a904460cf81a106e2071c00b81e303b60dfc29081110ca3073c249d2cd09a90dfe0f18019002e0dbc34e867f0342076c1b882a3278259cc98588332c1e19ac1b581b308c24c646a38657040e01ec1cc8eb509be0dfc32f84b518f22f84736854486ff40f43c6844483b7006434e836b06e20dbc0e3801703b60dfc201865f09264bcc82e4493a61607c4b0793190ca10dfe98580190d3a19fc0e381db039e07c40cf81a106d60dc41b78017032a0dfc92082031b5d0dfe0cf81a12c1e006434e866b03c6065423093190926427c2c5837f0321162e98596730416195c6a341dba616067c0d080190d3a19fc341866b06d60dc41b7801703c6065426a86d703b636bc201858b13ce0cc45588ab322f22ae20edc20b0cae159c0ed46d783c6005c0cf84d52c1e006434e867f06d6118498c86c38796129a32fcaa52afe0cdc509465188061efc4059053088227aa088c429022115a61e59102896b15a4222440388063fb2241d0b7259a0c32201c331066e2a621bfc70108050dd679f814d02a238e20dfcceb037e37021afc3c520cd0c261e183c720bd0b9e35d910d223d0b8629d81891d3d0b7602280431b4d06fe0c38d96810315fc29d9042802f020400b801915462a6c5f581928103068c00b81e3003202dc34386830cfe4c640408409037e092411880e325765a04766924124ea43a415b8203002a17a2118c37303f613e437841bf810a19ac0c18109037e038c67692ba837f02140c193190cd6068c1b981fb0de20d0417a864515462ab454e8451153d020600c81e3002e02dc343931901ce502c56881a301020274124816d02e206fc02e853b087619420dfc5572602102c1898373279e019c1e68031193e3942040c0b70d0e4c64a05801903c6005c0738c1d034619fc335808106e606fc25e84b51a8d06fe98c940b0032039c0d18ad1037e120c02e41bf837e1e0a040c0b70d0e4c640d1836d05ba0db40588019002e02dc343931901ce502c56881a3010201740dfc18903163412073cad101ce10ec2a0877d0ef644f484a81bf214a080456a41bfa6be2b920c9caad2b262a72073cad1159a2b042e893ac816f006434e401b81ce436200bc0172d1e068c08781ad035e068c0f180170a42149433f968f016e006c9ea84f1025f4bac044401b83c6005c29285212d1e19fc0d181af035a02dc2258ce108c211d4341866b095a06540df810d21ca03f424d807900c605041188315013a0d2c12481712d02) (ReplayFast.packedGroup 6 0x1bc4055841f00ea0e6a270d4c309c1038e31e80e32c7117c64db88ce8bb30f2483a416b89e605aa2d3c017098e4ecca05850d21ca01e428987170b4e1a7431e91f48007000c5118c2d1e7d169e2d384c70d3a171428e82312a55169e00b858a8b2f1e7c05e89928b1703f4698457f80b200ea0b2c0ef02c915de291860d08391596074959e84eb09d407591a1299a2434a12424780220aa412394a289ef40cc776819d1bf5139e34d8536899b110497d44c7802e05fa260d3e706ae1ea225fc171006106ee0dd864e89531184a2a84fb09ad125e20c8ebc850f0a4c147828687830f0479844939a92399c0c38f36890b17c40c68d1a886b3a240c38f5a885b125c3b2441385ea53ca116c22d293d100e11f921281cf05c412483270c2e039a15ace771aae061c7a44133856a1e2c09943ef8c221184add910284d7051c4454125824a202205ec56504d602f21bfc36706de024217cc46109aa0ad426b95bd09410a1e25f8db484d74a84478853b1e0a3f4c242901e83c7087c27b412588c204920edc9c11ce106ee14785d88343401438e8fde83273efc7ef82911be105265e89042819f000c0dd80ce816f19c4aa340b38012311c1fc8187184100666b18148802f00640f180170a56064c17c80b306e20da405b940b17f61a7205bc5a319f2024415f8d928167005c0f1819305f2165c29580190166067c0e3836b0d3a424c34482b5281e04ca059c01703c6064c17c85a30b2e006405b80b3276606840489093244a364a0d0c1e3002e064c9d9852b27520d449a287b281670be41f785ab0a564ea4225846911a630e44bc863d27921d1c90384d50166442a0c9c41306e2104c0cf81a12c1e06cc00b817504d6078c29584690032071c0e4836f06d602dcac1851b1872064c26f865f24824bcc27d84dd050e195c6338403207a11144cc860b12a62c1404c89fa8327005c05b851b003205d40f18413033e0dbc2958c390d06560c1b581a1036609ac234819509ae195c21692691c1636bc1bf819303b60cb4361442d8826005c0f180b72b06067c29584d5086a0dbc23484d70cae15cc00c817506d60684b07826b2096100e6b5857308060a8c25a90c91c92279c63f8ff88827005c0f180b704d614ac28d940b158a00643ab43c19cc6061c6a1426b84d6005c00c94ff294909f65578d370e6109ae00b80190d3a078cac18687021d0996135827d0b5902067de8bd4802f0204b07801681cf13540288ca4802f02040d18265002e020400c836b0d3a078c1e080e708c213c498c90930c7a166425483990796515430b83271065039e00c869d01020dac00b81e3078209940e384ff079e04cc34485c50b32019c60f837106de06cc0d093cb01ce09240b88327193e185c26e42658102068c13242e1889643642e28c2f0d1109960f1801700321a74b1c826503c60f04249426580321a74040836b002e078c25183c1056a1a242cc84d500a20724170837106de06cc0d082652796039c12481710dca0c9a073c0e706fe30ea132c5c508424c74344860904c90f060cf808085c3112c86c85c50d12182430784d284cb067c13284d6856b182430784d6816713540288657266e3292006cae31bca169c2ca800d0aed020604082310166020400b801903c60244a5e80ed056a4364986964b0da6019c235846d29e6255c93742b58c120a9e8b5869c8167020405982318aae4392059c0190d3a0d1c98586810cd6078c04080b3002e08c49f582b50f6508c60f18019010202cc00b869d068e4c2c340866b046206b40e282a70782060c00f82e08783006434e83470102078c05986810d0a112c00b92331066024c21383d307350b8664f8e910ae6154a153c4cd098e351a118c0191b961a72059d4bd06a21a72040c0b3002e08c49d9808119f20af493a8c9a8463020405980170032078c11880912792502c872869d00f21184aff93190c7a44cc2508399079620cc26c861723ad0996311846d10d508c604092bb057a09d413280eb06da02cc00b801903c61a743448ddf0c12183ca0586d3120604d40b58c89193502ce1b48081802e02cc040812b812243841b9408181024ecc04080b3002e00640f1869d0d021a141a3940b08c2128487280fd10664c2c03c806329420e62040c0b301aa005c00c81e30e2604ac65693eb0d3a0d9c3358351068e020423087b3097a351a040c1d316f6086498581e3095a0654912924103d61b140d781ad1d9a165470d85a701022d341e0842d000904ae00b801903c61a74b1c80190d3a0d441b380b3002e074c5bd8219024e1c4c06a81e3095a0654571812b11a614ec0d781ad01024f0405e412b8e1a228c45386e281bb45ac0f780dc81c3171c2e293448167021400b80190d3a038409580b310664c2c04195ff22d6489492094c3189250fc97e40b386e605a4059412b802e006434e80e1010a078c09595ff0b8e45ac11886090c1e4c2c36992cd06e64f6c97e858f189104ae07095250de1038600c869d0cd6005c0f192f106ce0d441a38681264a1bc4a7980d30e0201d403980e1244a038e9a4910081c34c2c0f581e3026a005c0ca80e1053e0202070c01703c6006434e846d229630e43358cc705ea195c2bd8ce281bb4bf494940bd9b863c8c75c8f41090a3cca059d3530dad020675c8d2d1e821b6c71d40178102006487c80bd03c6)))) (q (q (ReplayFast.packedGroup 6 0x37ac00040e3831614ec6c140bb9ede062c6be40b785ba403c6af8dfb1f3a085c35e40818016005c063800d0d3a1a5c286805f29723e548ca808123ae0ae415d86110c46042441e817d082e129c0e6803a81031a7434b94b91f2a005c2869459232a031c2998081064e04248b490b5025d020611f84db216a12649e7830c80bf002c1b990e1045a0222006c00b001a0dc439d80c7002e48dc02f824523ae0a8c40e909880bf005c91b80c700be27340f9809d06de583c6b39153016e02ec8508081066e28143e189fc81774c6467f40b7813a583c26f969701c64c64850961f1742392202fc73b002e48dc06382492c1e1a7403f81eb06de1f646b38081073e080c02f4081a0163fa473d8d5b1bee3e64b2782550526277a02fc05f002e12d203fd26f25ca09fa02fc79f00be3f6c21d833b14f9017e74b818d1af1003600580910256439403c8a2680170dac0638347002e04b4005940b001a127424484770d2a1a72006c00b21ca01dc096801701fa49f4a2c80c706460d1c1b4869d0d2e0aa4101800d0f3e2632006d3c90919002e00b812d28b2031c1908323068e0d141948671062a00347ca94b907e611d40f8937306d20d9c34e86950d2e1a2c05b80d50902049c29984ad08c231a424c805f24fa03248e580f702060a2c68c830506be01fc6b083630e5a1aac00588031002207c2ee881680ff0d7c18280d526e6358424b819904d63d1202fc01728b20aa402f807f010210ec05d91f306ad02ee3498101050e2632040c99313ae262420d89d480ff263c4e389870836270a02fd4b90932005c29984ad024e035434594591f2a07c49b9847507e6031c18a80810206133c0be807f00be0c14170865106ae358421d86e304ea3dd202fcc790ae64abc2ac83bd00be174c05d843b04b64f4c3b987750f121f4c2f6927b23c902ee2e981010bd61e8c89e869f27a649ec51e82b1151d017e09380d526e603d402f829f042a06d40c083c080bf0d840da87b70d56017c3608745075636f47968f53052602ea07ac12701aa1a4c0808ad301ea3d8c1fc8f5e81eb066c0da81bf112212aa040c0f5095a049c06a937308ea30bc0b5816504ca32243b4820d1db2020421c843b09560e1c6b243618eb2230445d88590ede20d21abcf6f1d36061c6be42e186be0c1409384931ac209d46e383751b6634a213ac19b13c63672132cd61092e06649a740819db2049c06a937310720594132838707924b9c3ac872b036a0204158836084cb049c9b98d650e320f24a2087590d9a06d471a8eb11e2a363a0b2c69313ca30cc6df818719d102de2088401016d003609680c7068e0d1434e836906ce1a5c0b2800d002e472c68c8552801b035438981d316f60864063919d0d3a005c191859501ea0aa4149857f024e0034514843b04c9003634e8017094614cc2a983d729da4abc86784cf091a0032132c04315c60f2435e8d25033614ec4c9416583a6031c8ce869d002e516419192c50b2a0aa4149857f02ca128c5149301145a07ac69687f713210596063844b081a0ffc05b412d818e0c841a383450ce21434289851502f21a7434a85290d2e362c05b816521ca502c09680710aae13442e5416582ca190c2e58421072a47fc957855282cb155c2259483081a128c32140dd89ca1162063c01701ba031c8d490e50b16059413294ed21f903ae7018ef51eb9031e06e837101ba131c13282e101d6005c38b85150a1a144c1c08d3125764b5c00f8103018e14a434b82750a962652063c2bd056e03ac337869d19920d048b594250c12080c0638575298613842a640c7a1b24f4406342e18a1a0242132c36901bb005c06e82650aca4384170431380f201ec189430b891e190a170c0dd06ce131c286822d1935099e3868ba914522ef45ba882517dd099606e801721c246a41bf42478f520d5c86840ed8a5200ea06ec4c701ba14a400b87170a2a14341c08265246e454c39d83b304ce1a6c34b80ed048e080c98a857b0f3e241482440ed8e76583c076877705c2044482442e1802e454c399923700224fd4104879f0e6e434461d426786d609961b984c70a1a145406e866f04ce1a6c34b835508920992133c0dd0d360b8406a80170702131c28685150e2e0374294866f06aa093c9fa869706164f24a0593b321ca368c67e807900ee050413383b306f64abc1cc91f9060a0d7c69782070ac50c2e9fa80d5002e074c5bd8713233a111418585530c6e2dec10c824f07a601d403c83bd07a20f5c8e5944f1a020dec26043d38e2e0ecc95742e1802e0e04263850d0a2a037429493010aae112c87282e10d360d52170d2c50022172421383d323fe4c542bd855281db005c8a992370af9038e912967a81bb005c0719153246e131c38b850d07020b8437a94a501da169c06e869c8b4f005c07184b5a2a61cca170c017098e14340719153246e169c2f882e101da1a7450d857d1b0e412425a818d1d2d0b8628682e08be3131c2868515002e1c5c0719153089a0dac34e931918f90b8691b836b19ce1a72076c36b01c7131c00b85390b4e1454286869d01c60244342919d01da0b84225842707a61c5c1cd42e1884a1c4c4cc863706b617c2076c09100b258e2071c69d098e143428a80170a72169c3378d310212040c071860b2c9a03b4a5e835105c1182e00b80850d3a1c5c1b983510d0a) (ReplayFast.packedGroup 6 0x84a0f9c68701f50786310854f03c207c207dc0fb03e61a7431085a5064e46a4297803a84271694310859306060a040008ca71972321494a825311b107ce07d857f0d3903eea1382130c1a18842a781f3068203ec17f800103e230fc487963519b103ee0f98341284e084c30680090c4203ec1818001197233649538c4c84271a1c0f9c60d2971078607d82fe821f002401c810e83a759bc47b41cda87231c2003c009199e001c61541bfa84e337a0b5cc3f0281059665982131921052e24881630c42153c9ea82fd252e088cb378c5f068234ec29341418a96244c48a9657122d04be10b92a2825b242c4888441199d04ae1298257182904660a581511881043e053918080930124b3186a081f7153c95b40e381c6103c63540498092010c61a40f588f20462071c15502a6318a067c1031a61033679282971b8d03060bf92d3220900161b58004817b019c032887080170f7426c4005801606b4000834f0d3a0d9c00580050686031c060408f835a46a2005c36900020d0c1a6834f000a166c2d2854b0a9e002c047869d0a5e14b421b8367019a06bcb35819500120e140d780bd0a4614941d494f31a7503362a5857300120e1442180530c2618842a78ec709ea07b410391db092250546368c8f1a3a32ec637889b1901023e0008343069e1a7404780c78a5205fa047c001069e1a74002800b0686166c2d2857f011e2bb41528cd100e6472a047c54b0a9e00040db820b235200241c286130b46187c31086190b26107c3de80c904ce1e7c5408d34801700142a5857300020d341a7854f0896155c98083db07e6023c10383670d3a476c2979483086e06bca0a819500a6002406792db08ea002a047c00500020d34980855706860d9c8ed80c7038a023cb2640c7a90600241c2861f23523f8496d408f87b2124404740c181f60d34310854f0602516c0f6400586d6001205bc5610ae502ce02480450dd6070429d8ef8800b000405982eb06860d3c19481b71b4603f406080c70cda14b429780cd2616060c21b80b706d21a5c34a80b924b218942d784570df60014245842108664c04101879f0c9614143ba91550fa61dec33d853d09ca2a2205bc0b301fa00041a180c1018e14b405b866d069e1a5c2e59258818302cc000834305d606dc0bf8c870a2603d2059c0c7016600040608343019b14b43368001036e1a5420940c1818e19b40598001068606dc698869505e902ce1b38369018e043c34a869700020d3c059852d0a461494297866d0d1606540718343016e06dc0d781ad10664c2ca0d80cd0552386c208841701823b6409582e903da13a43918481041a0eec184872d1ac2124c1438364825706dc180862302590306101812b041601ec98b40b3821e038c00081af018214bc1b48595233a074c14986970afe0aa40598ae2825b15fc253410f80020d0c8d4810e82571aec0f091f2821f00041a1834f036e05fc643919d06d2074c34e86970d2a14a417a914f02f6022c05c8595091a0a4c4c64101836e378a07ac6250d2a031a077c5a10b5216643f140e380020d0c06385a10b3200040db86952835032e42f90e2818f0004060c34f0d3902de1a6800081072b646b9402d88ce1292002c50b2289000606380050c42169419380c7068e001400483850b36169400080c70ce200b434e808528124d1437894bd1d0a314c0bb857f0aed00b61a280c68057016415540058002031c3388017000a03a4a5286f5080600ac05b887f083a0b3c2ce402b818e000400286f5068a52942e480e90806005cb498063010a1a7490f8109191a1a5c8794005802e001434d80cb000a031c1a3800101824d1498c86f100e2018403a85c5010652f434d80170d1209a4304860f00560e6c966802d237500ae015841e8183001434d80170182032e28685368183001406380b7868e1c0a015c5150a6d001600080c70ce2005c960869d0d2e02dc9a292bb0de252f488f807500e601c40fd909d06e60c8c20e802b0afe0012015c203041200bc0159459001a1ce43b540b7868a487c0878109001a4492059ca5b09ca297a049c647135d020660e8c1318ca063461e400d812614540be4005891a165a000c0c7000218842d2832706d6000431085a5018e0c9c1a38671000a3e5469d92c507e652e423a83690a9615cc1b3830518e2033411c855721ca183405994731c35002e1fc8cc2800b0dac9f58cfd2816309c6364001802e003428684e7018e002c006850d0002020400b94591f2a48d400280ef039602dc89987d90a6d02de11f9464810302045f14005802e000491b800d0a1a5164063800b0d3a1a5c03f91531f2a52e42be8305227219c43ec820329ca14cc1da84ad08c2001420b84050932136c2d64005802e454c3998c79246e15f4b0780c7061a4e641938611094e137ca39967b0196001437b839f018240fa002c00500bf2afc19d833d13d9001673f900f206e3bb40a680048003005c006850d09ce005c063800b001a143402f80b706da000205bc7c5010349f416791d68003031c005800d0a1a005c02f94b91f2a0abca2c91950ce21a7434a869701024f2407e90e52766127424d848904620fac8b48079028218947cd842322664bac2d7828b000254343d1869f016e0e7c21d80ba816f40fc93d843b169100061af8ce1016e0e7c05d80e31b3e4d3c7a28ebd1b8e)) (q (ReplayFast.packedGroup 6 0x287a209c109129605ea207c64723d2448a202c1b7198207ca18bc2350666378418b44018b660bd449142e5867a0b9217ac4e505e90ffe3b987df117214221fccdbf1bfa3bba0dfc07500f201ec0df43cd879a4c321eec2190bd90f6e045874a87b314ac5fd43d38ee61f7c85743d1a4fe135a083d227250a1954083437f86fe131491d43c1987233244938c3907822fec1a7869b134e30e41e08bfb06d6146c8e191c5268a0f4419593b31a721c4c8ce899906b618da1e8cc3907820d1c5fd43c19872146c231863d07821a6c4bd864726be1f7c3ee918b0ef257444ba43c18d36269c61c800526f616bc98c93450a360f049af8a430a0602745c783311ab50f0661c863d000a00043ed871b0782290c604809d14822e3c2ff95fc87831f6c38d8c39000a000431e8647148228148568c9517110cae31e851b06550efe030806708aa16e21d5c01711e508ee13f840704750ea6081819f244d0e6e12c94f285430a84b07414b8a1a052a17bc2f720410e2e6118db0870f14ec81042ef85de3bec2fe86050eea141c2c6858529f506fe09b84a8822304440df437f820e45f21bdc8f5133d0dd602691a286c714ac297836318720dec5ec8c0307c60dd41a793191766141c3b98789189e30221bdc52b16762c641bbc7cd26bd0dd600b897a86c714bc5a58b190a56564c5a48b3b124e0cd435243618b9e176a1aec2c711850d5e2a3879686831dd49fd432b956a1aba190c04f108a06ec1b781a0861b0cd4198883e861335b4497423d848208f2037cb9f00dd06fe0df832a860b10341ff821085ef12c480b42f58c524e5a175c9a506ba2972174d3c305fd0b962ea8e0e85c3022c92d40ef88c254b2003c00701dd0406003810085bb001c216415b800e056a168c00723a50aee0038bb08557001ca6642a1800e288214fc0072a510a66003941a852f001c8b44275800e33da139c00705ed09c60038c6884db001c1c5426b800e15c2134c0072bd5099e003923084cb001c86f41e7800e079a131c00717e9096e003829884b3001c17a4255800e51d211cc00705c908c600384ca842f001c93b4107800e041a10ac0070541084e003930481ff001c07f4211800e16b20f9c0070c4907860c38cee83a70cd45eb41cd868630a20e2c19b1db506fe48488dd065e23620d3c249097d05ae314911910c21f420a9c62922321f3c3bc87d10f1216ccafa86cb1946545ca8780470422110c0a94165866a1a3c1ad927b0be617e49b8415f8c22185c092919e82a7055437141518c524e4a0a5c0fd24f90516003867117ea474a0a0c6b71c7904be2e7855a825b022c999412b819e366205fc0ad298e01cc05f411986860b1c45f82ff044a49bc12481ec821f16cc9a887d10f1253e448f40fba71209c205fd487015602b41518027017d03c61df8e3c81c710d46b440bd8bbe09ca009c1450025029ea90886c808b01e4022408f8a3a286a040c62905a1004e0cc801280a70f0c35640498d2e098a022c07b2311001e2a5857319ba001c031806100ce023c040804909fe147c029945100890126003808f00a60122040c0070102023e05e8cde8103014c003854b0ffe1fe43fd80490c52486432484df2729014e003806300c2019403385a50c420014193800880935a3405e8051009a1d9a022c04b00a202f42bc87ee801314348304007837e01141b880f1284e0114310808100a6001c1a0966f2d0a0db417e8cb9190a2d5ca4a8c2a800f014c0228081000e03c4a1380fb023259bcb3e83db00920464a1682d301c60ddc0048039056e31c46599667014e0594a224053a84e02041ed8377008a0124003967d01e2002401c85a50c42000416980fb05fa038cb378ca9056e599c0b28327011e014ca224081800e03c4a13804500120e14421808101f6052c0718c712d0e0594a099417021d0466157862105fa2d5c0a040fb86da0112040c0f1008a188400080810682074a040c151000f03c4a1380450102001c07d83412cde320cb42836d187e236465c8c8504b230aa07dc04501e20204157862106da0bfc136816a800f01140788081284e00241c2854b01f60d04b378c83025634ec638836d187e04644888913122a242c3d68cab18ee085c003412b86824aea07dc04501e2509c07d836d04d903ee004838510860204310854b06060db461f87e91222245c489891518e257b40538119189a32140978cb2810318842a7800101024a5c18140f186d2011602280fb025606cc0af812d086659f407891b5034e1a6c0e2855d0c8e2b1c2e892910d1904b607d80450682509c343812b02a6153c1b78d3b039a00040f88b570259073607d804506821a1c095836f02be18842a782fd03da01cca03415382be03a4943931929e104ae02280fb284e054c1a096850d0e1a6c2ae837300120c1c9f18ca7197204ac50285d1190a154432e415381f60114a13868728fa310c0a993d92875054e0048ca7199e3364a0b84ef02a61fd4789404581f60114b4881e0808b01141b99427008a03ec2d285930a960c1c9f1828103c25a146538cb9025628140e688ed11d6478c90c41cd839a32e20f0c0fb02a34f6469d8f94808b03ec0028009070a152c2b98ca718e213bc1b38cbd19660544022884307b60dda022c0a7001200e40228c5b27920d0c0474045808a48b207dc0fb03e60d042a5857303c2) (q (ReplayFast.packedGroup 6 0x69c29b821b1b9635ba0f8c1fb062611843a08069233e0f2c7484021868e051424b90930cd618f4230865703e60b3c166887d2632027434d81f103de44dc11783b1075e0f2c24985e5268a100c0108537233e289417ac4df18e508be166887d064a0dcc39d881d0406005468c94ed24ea0bd4a03815e83e30d1c0a284610cae01cc03b81f106e62dfca0384dc83e3051424b865710fa19ac0ff84a50c7a11840f982cd0ace157c117834b03e11296335863d028a118432b81f3059e0b341338ca083ff09140ff44978cd618f4230865703e60b3c166887d068e4c642c885990d0643c4249807705a2303c1e581ff2771124e32b857d249a15ac10180b919990a861e594492409051604e83472632191c2e8868d0fb644f43ee8779028a446c59d886f167905165848e81165d00860a290e1054223a200fc69b003e005c184834726320274010892489034d84740401f857619141a39319013a124c24093610f1e007a240c2c7068e4c6404e8c0126be12044614493868e4c6404e8493068e09241a5834901fa4c6492582c70f8e1a6c24b80c086930b1c1a382ff2b4e0d2224bd3c308963a34298864b09860dc4a9b44938c8a008601087750fc21f5a247c7ab13f10fd689187df2316191c1a385470b6218ac9a5929b267e4cc42aa82af03be44dcb1a8b252632287422083f51516426c51d4093802e024c4d289a1132e16244cd448b80022fb2244c2591a61121e1b69354890316d42d88baa86af175411b835688f31e243a685b507f617bc04a82af24d1013e0278f4288ef10ec89393d288e7550c3e84467820600c21e4c3c920e1115e92582b7109610d6960823a885b10d446b89a71196564c21687de88a706dc52044358d3623542d98629222e23443e88789134e53a4465442d8f1253a4468421380ca084a209c4f511a500260048412880b0024202400f8012003a11ec0090479069e00481a6805b002401644258012397a15dc0090575107e0048bae883b00242a6441b801226ea201c00912ad0fb600493b087d70024463429780120a5a1dfc0090c810e9600483ec871700246e4411f8012047a1c3c00919e50dd60048cd48643002466041bd801206f2186c00919690bd6004915c854f002464f41cb8012327208cc009193101f60048c9680cf0024645406580120faa031c00908cd00c6004803080c3002403e40519ffa3fda027c3872035013682c853b20a5012e201931e804706dc336865504ea085c2914021a7f6007e28383e11611007634d9389163e007458e8b192bea139458a86550b6629ec3148729222e1f443e787950ef22c4c230938e803b4954a998645158e00745ef8bc90b660bd200ecb1f2bea139458a4009803e1a6c3f683bf02320074408801708a6002444688b5003e11541a7841d2b264c645fd888517d622a200ec01d113e114c004841e803b04641df87ed00c6019c22a84fd0039007e08c83bf0fda115408c869d0076007c459801d1139007e96f811908690076004845300a2012c026843b085a0e2a004c1cb0012007c08c81750a6100263f68005003e0464298806500c2018c0338009054e0194030804f05821fb400e90cb0396005c0db8119077e115403180210046019c190830d2bf220a427e81ed0732256c903841a86430efc025804d06ea0c841b943758fda04641df845508a6018c033836f09fa251a027c7ed00c2007415390cb02320efc22a845300c6013c025806500ce1b543c882a306e20da40048aef084a220a153c7ed0396005c1a6801f036e018c030806500ce0024153401f8396068c00f430d8fda0c34416833d1101007e0e587ed002e14b4031806100ca019c83083430fda072c00b869500c2018c032852d00ce418408c8023003e098c239869b242e007486582c7064e0dd43f68119077e1154229806300c2019403384fd24ba338a1bac5ab0b32114c7ca84870845072e1ba869b03950dd61ba81cb83960464286853486eb1fb408c83bf08aa208496f843483971fb408c83bf08aa204422985b900760e9421d880c8233072c4af8119009601348ca852f0361072e1df88050d3a072c08c87ed002e007c00e94af0a56060ca4c809d1366191c34687db227a21a49e9886483971fb4002805906e9046603180610396068c08c845712be1a7222bc1190fda018c03081cb002e06dc032806720c20d0c88284db0d3904661ba87ed00c601840e5801700ce0d3c27f8bfb00c61fb403081cb002e007c032806720c2325493f811888874e0c33d43bf80c601840ca81cb08860efc0ca850d2329114e030806708a5110e025804d09190e96028804d074a41f21dfc06100ce114c03187ed032a072c028804d077e135423b81b5115a224c1df805100960134367838b0962381c0ce8442877f0efc22b91c500c6019c27f4457832a46521dfc19500c6019c23c919509fa257c030801d0152065400f83bf24fe115a23cc06100c6072a23bc051009a3d9c75d8f731392460a22bc7ed009601345d18141030e4eaa22ac437134d11267cf912288870144026904f1de612c482c44358c5244643e986a3086a23d4446443589ca12bcafa88988867559c9af442d984a41ba20fc051112601340328067112e15f4786961f0f96421c83d96350962133220ec051009a018c03384ff09aa012c367841bac6a139445044178b62) (ReplayFast.packedGroup 6 0x43c48e4105826e04f4236810504e1083e9c481bf26424324ae041fb842a4c820dfc63f264105f630a846104a9054e56389a6824b512c37c820e81ff0b2c17e407b970a4b046b4406b924e07dc34d8c3900d6118432a817f2272098c0009389018e493c03d40c788c2135c26e84f1076901ee32a846102fe098c00093890cda040c0be808500f618441bf83ee80f71954230817f04c6000434c859f0b4216449c49139064e09c41b587b30a4a0c2c24c80ef1fc6108a035c5291872471423086550cda1a642c885a100d601ec9c28db7010a52949a2837326b608e42c7407b80d607dc32a85290d3216843368c3926ca01ec493869b158a454c063861106160c9c07d9510818f1954294938903ee19b461c936500f6249c03580c7051603245629153246e15ec34c85910b420dc4142836f0d3609d45bb839f206644840dd407b88c2127492780ff07a101ae0fb80c70516032429493891872471432a936508c2249c34d89a706d60da41b3807b04c605e41a28125015601ac574844505ca27c2035c57302a64f0403541538ae6465c6b0819b1c2d01ee1b486550a521a642d08591271207dc61c869b0e2e0e040a9835500f615fca88407b876a01d403d8db703de0a0a0a9c5292712118432a866d036e096413481bf0769031e32a80c702a6249c34d8a93171a4954925800082a7054c0638655124e30e4230862903f64954000826317064e4c5b541fb8c522a2c9c98a7882a71954256852924aa21249c48c39152211d48e2815314e5031e32a81fb0d362a4c92a81f7062a031a0fdc1fb0a52249c19a8bfc83f7195492a8a5e83ef1954493852f2a66005c34d92f717221a642e681fb109221345498a9114f207dc53441fb802e195434d852f17222bf461c8017169208dc3368655042e0b0c2d98629066a138a0e5d16d0faa4d420d2d45706b2072a0b5c6910ada55da097c7790e7a06dcae886231489043e115810f125901f603e822b123e07ec0878861124e1dfc1ef95df0ee614a4283897080fb4e2403e822b03f6247c0b5892708c219542da812f09be06942a4864929f21e943d087790856196c313862f04e2245c8b78543043506966578982825f0f7c2e980ef074204bc4c1923f26d21f42097c649025d01f61f9844b123e0f7c0fd803b271201f43c9907f09ca25da097c5b5025e52dca7c416b84560fcc293822b123e08b40b5862d034a58d485e91b112e108b648f822b045a05ae0b58962845b07ec1f9844b2c6a41f49b284f484571a6c01cc927123e00e4115896113962602115c47b29d225943f887a08073247c4938039123e249ca7487a1212a564c2da83df03f61e8c89e85d30d660e1437b84df0e9e141c4b94039930200e4ac9421f86b20ac4224421ba4aa23ca0ffc66d036e067c08341fb87e60ee20f8c4710061072e30085f50bf6180ca7141a782da069a0c0d35f007300e43ef407d8d3605ac4b540218cce1faa00fc17f002b00842d8809d002a191c3eb87df23161e2431585551eae1afa00ac09d002a007c5928c39004201f40a2c3f30b62151c2e8866526ba18acb0f87cb0fbe1f6c50a84ed09d6462c3c4913d07ba15542f594e90d7e111c0a283e5111246e20a2c79b0a12094422f8831237101f661c8b0707c20ffc01cc78926cd008600a801f013a2c942e8935d0fb644f4535401f802a30e4219809c802b02742e8935f0fbe1e2400a834b18f217aa00ac347013a008434d801f0a6a00542b993190ce60d2c825935f0fba1de43ef87890c8e174418a8c790d7e037c01c8a0504ae4d146c440398f121e548c5862b23de477cae68c590aaa00e41e283dd02aa0b5c19f8b970e4a545441d86aa803f007c010c015068e4c6431e809d00420d2c0a281cb03024d7cb0f87cb0fbe137c1c28789233e4d9ca74807d091e29ba0c0c3470696060404e8347263231e452f8b470cca280c58687ab04660f8476841cb967631e459f85d7162d0606a4c8017124d00860108145968a027432385d10d1a1f7c3c4834726324d9c58740218b6218ac04e85d10042005432384ad0c7a11d41a3961f0d1a1f2c50a81550fbe1f6c1c28789227a467c2f586bf07ba037c124807d041605141ae83c701fa583c61b8e8127a605f40c091b9011614ec7de4145813a0bac1fa407da496583c20b4021813a0d1c010861723ae174432393190d1a01f43ed82eb216645ea03ec021097a0d1c30b807d0922424c2cc832680fb0d1c98c824906960c9c1a4824b27be02ac10d40218cd618f4230869b03e60b3c010853718a10086278801522720ed200ac347263218f434d866b028a118443e865703e60b3c00a802100f601dc15c93bb0456214416883b10796467c25d8371034e2b146b7905c80430054335863d028a118432b81f3059e0b341a38021034e0ec436984f109e649d40e582030add00860a280150cd618f4230865703e60b3c43e834726321a6c01081fb0b8e01f40f884a083f700840a280150cd618f4230865703e60b3c43e834726321a6c849834b00fa07c629b815e80fb195c1e582a109b244cc09b40218cd618f40a284610cae07cc166887d03de00541a393190d3613c427982dd039601f442881190a6e2b146b7821a802b19ac31e814508c2195c0f982cf059a21f41a393190d3600841b7822d27b647641a5934503e2087c0ff80150762))))) (q (q (q (ReplayFast.packedGroup 6 0x412c19882e901320dfc2208b8f168a191c110437f9a06353436d8d1085d32d94586812f8ba24d0a05bc36b0d3a06cc98c837706762fec0e480ad016e2d2c1bf81b30b6a11040978a3f08ee28aa097c2d306de0dac256819f06e206cc0ca8099025e0cc45c38781040904be6878d4b019634fa05bc1b30d3a0dac98c837706760724056846105a60dbc256819f06e206541c182e914060264097849109ae135405b8d531a92032c68b412f8c8e16d45a2812f0f4a32fc58c42e983660dc40cf836b06de1a741bb931907060cec169819508821184256854105d21dec248909509ae19143eb4383a6320cec5fd8384867714ac19d8383070b2c14585820116190e0e1b184410c750d8e501836326be1ac45b5433b8a5626641bf833b0a821dfc3be874d227a0e0c5b98a2b1b022f4a1c1d12f07be141c51f437f974e2eb423b8bb286ef0dac34e931902790cee1b18b8e844b042411242e99e12408c7ff80cb828e032a03ac07505d10bbe1778b51168a1a6c5a788f516350bbe0b28aa706762bfc16282ef135224a419686c685df0dfc0b2c5d112520ddc4d482ef169e22940b28aff0c520ec2177c34f06ee26a449485d1168a4d7c3f086a305de2bfc00a95fb2b9e2c3a177c1b50c8e0ff41ad8a0505de171c59e937b275a2ca21bbc3830f9224a41d08385167a0ddc58d4383a12a564c58d433b92522d14553801713520cec5a78015068e0004acc8bfb07062c3a19dc1b50b660cec3a8843b16350ec688c87c9212a16cc2e8924b14c249c44d481750cea2cf21d0cb4f114a4d349478aff242e28121c2c385166624a400b95fb161e2d141c5c4e516c50e16295958312522c3c00b834f168a2fec1c1cb2913962c6a1bfc01712510d761d6806085430c441878060844b03f43cc822505fd08c66d68dd7051e379a0c4c14103120634693422984523bf209dc031027608c4150435991f224ba192c45b241a1ee47a8427188c209c218ac2630e2e1012185c00108590bd6002842c85cf09fc20d81ee847b034410c823c84c3005c483423d85264f9a0ded2c10545035eb278f8f05be402a020c041047a03a411f94a528fe035c03b81e92c1e5a4c0ba921f0616184431182f52742148a06bc23d01d208fca3f921725ca487a020c23d01d208fc020921726de51fa020c23d01d208fca3f823d037a059c970921701ae09841739693002e241c479804110ae0a3c1498dd8837b089c0de42f5858e0b3416780e9047e5294970947f2d260a5c425910d0f3e0eaa11ec23d064a1a7211ec4072aaa487a11ac249070105be1b88369158905561c590d6809b01347ad411f891a10b206bd60f264603f489d86f5294a02140d1921718c1027e06b82930e0a027a029cf751ed2014c75e40df8a26098a051c92711c2174c21d8a0501460e1435940a391c2249c051823d11d9028e49380df11de018c31e93190afe47dc05140df811e037c4768d3d023d037e0318a0501be18e40b740df80c6023c17a8c79140a18f42e887e50fce0fcc9af87cb2c3e28543ef838502aa0f1c3c491f70bd617b41ee88e51a26037cb0c875882df57e4483411fa2822382047c08f140a249c08f88ef0696238208fc08f124e018c4928a052ad22384051c87911c9023e49280a3011e45c2057c64708a64d7a047c92500c602bcafc811f00b2023c8729638823f249403180a3015e57e48e285390c7a118c0b790f1011e048427e86ae811f01c42ab86f1011d02be05183290b6e24b449785d10c8e02bc368897e815f16f431840a380c655a401d80632ad2249c0518907023e189c31e8315015e05e411a4315870a0e548ff91f9062a1f441ac90a30f0a1d0c854896b13061e9c4ac435992d22554711897c862b0e148c5879521460c544b4423587d2118c7f080710aae1342057c11f0c7a018cab480a3120e118c493891b02220d544918235058a0c7438f918b0f2a0c542518fe12c1e02ba18ac385072a47fc85191f912aa1e9c4be411f80c6028cab4892700761abc872960f29da155c67140af8aae251a051c0632ad206dc493803b240e479c1c291ff007647e495789b9015e028c4b4895512fa1394a8240a390361acc272843b129d018e28c806311ce147c4b889270c52494c3e8878912a253a44b7406380c6028c4974063823e0c541ac916f00c6249c28f802305761914200435980c6241c493823d21521f443e4918b22aa4f4c9398954847b23d4470411f8a3e24b411e811f06b10d061a087d286b30544470423d91ba24cc49386290966494a08fc2350666430460c831d0eea17e43e985c08147201c031c51f125900b60db8d850b9206dc9088063048208f408e802c80c717249088281050a07a405180a500c6047a1a5d593225253a21a4d6352c4d0cfe087894885233f247f882911c010856128821482fb0d44ace414f8c1e05f2083c66d020d03d60a780f4864b19c4217430ba88e0052175c3e726ad07de0fb8ac6839f0f0c1e44169835624f2080c169039d01d630e8100808b01d40224047808e2fca172c6690e110b761a284f885af0cd456b42d18cce160a150c2a707050a0e58183311415085610a891a84d3246c483832f1259094612883352c5909464fb833d1601092e23084f1075e3a42119c175002908be0db915f09e20e542b4422da6da40c210dc6a705f50856536892c827b) (ReplayFast.packedGroup 6 0xd3c98c810b0b6a11042e88a010662026410f806114b902ae005809d069e01f498c8039161a17442da80ab19922fec1e08363086d02ae0058b0d00722cec1f083a3034a280c0be8a5e813b0d3c03e9319001602ac04e8b5f17062dac1e98789189e2d12055c07d00720d3c005868b199202ac5fd93190c6e042c29c40ab869e01f49bd80e10a364c6401c800b0d160f64225863715de0dc491b91530e764f2c2be8a5520ee415204ec00b069e01f498c809d26be2fac5ac834b16c102760058b5d088202743ef935e813b16d4374800a80fb01f400595fb013a58d4005961f05dd02765838181187101f6005807d164a4d7c3ed913d27a62c4a03ec00b18720d3cb1a807d0c5a191c168845b230e0b0c906830705fe1d6ca84407dab2a2c5a039c33105124d7a01cc0390456247202ec0a311c500e601c8907001601741a888db26be1f7c8c59273125101760059319124200e448387c305dd00e600589270c8e0d3c09e95fb26322484192892480171a6c005803900f9002e34d8b4b016e093c03e83f301321104086800b089635e47d280ad015601cc5c5400b80fa0fcc22586870d0601f422080b701320434089824f0d360fcc04e866b023a039c005829f0b9a2e4c1d18c068017043403e8441016e026434d809d1aae34cc1988337170e2ae44278a97170226d4005837305e60172073c68700fa110405b8099049e1a6c1f9809d0a364d146ab833101cd0476343868300fa110405b8099049e1a6c1f9809d055e0dc4a63805d1aae51f41988d772c6a2de49bd811c821b01f422080b70132093c34d83f3013a043409781330d0e146c9a281451aae3504198837116f20174b1a87151aed051603e83f3089504ce099844b1af104ce24f94c71fe904be03e8441016e02641f982b104a604bc000824f02634d146ae412f80fa02dc04c869b07e60d3c533824f00c1043604e807d0d3602dc08e844101320fcc086834f098d0436129824f021a02b424f8d19207d047622080990b8611f43d187490dfa08141fd8b870b1a5362086c1df04a634846af8d1928cd02de12e810d016d044e2da8112821b332403e869b07e602740be810c822718ac5ed95c30b0a0fda086c2ef088216d45818b4314ce199c1f08356816f01f405b834f04ba171c220869b013a59145a8862b08f62de45ed81df2b822a144128bc28217146c5fd93450346031e2258aee816f01f4220869b07e6027400b8001018e262c05b8a97147e146c5fd832b21224d141b593b31a721c4a063c0170d3626bc04e807d0d36031c0738aad00fa06d42e3835108821a6c8b9832d058a1dfc3be871b0dbe55b418e818f0b0e163408984791509039e5bc847b1725031e2e38351002e02749bd817e816f005c50c8a3113ea262c8cc9635022606d40c785450dbe1df203ec07d05dd02a68e2817e80fb01f434d809d160501f634d807d1621023e9e9896729d101f62e2809d0152147c98c8de9082a0ca403e808f016e118402c914b220e0434063890705c623ba063c501098d023e521884115d501f60478001238a01f451f40b7816e139451c884115b502de280854702fe005c130896d0612117417240a981522cb45a18c39217a2c82054d5fb015202dc245892e816f57ec04e88ef010e211a054d5fb013a093c42380871082241a043d5fb002e502c1f4851d2c6a0004acc93a90a2e0dac27a810b1a622b8a03ec84115c9018605f8388808b043c4a24025804a1a741b5800b002e009402283a72632247c49789210c8e114449240458016005c09e40258016098400b836b06e20724297953327121a6c0ee88f30b2216840228025018a02a4142806102ea092429286dc80c30cfc2d98635022219dc3e490c32ada01f449840258a5e011422586550d364e240058261002e0dbc1b5819f038e00a401280c70242149c1dc8c3a808b002c00b953311e6067c0e381c9010e0184022408783ba168434d852f06d6067c1b8817500821bd40738c1f0385018632a81dd0d3614bc9c49533033e0dc40e48029004e031c1c3852310f60e7436e40458caa14bc9c4866d026201144198183018e04cc12c40458caa14bcb1184690fe5002e1b7836b033e0dc40e381c9032a002c336852f2a664e2434d81dd0caa2e442c885a1008a031c01488332c460314685844b01520a14030821521a206ec0d04061842a0642022c1b704aa0bfc31184dd0f16135a005c1b30d3a021c61c800b2bf601140308b072b922c12030cfbb162611ec0b2404596222cb423d82ee801706cc043800b18722f8402293ad164a08045894045964211dc5a1400b8d3a08cc0438c390cd606dc1b7836b033e0dc40e381c90366065432b825505f60bfc37f8623008a1aec005806109fe1ccc0f480b72b6616442e681a9082a148408e84830506064208ed3ad164a05141008bbe8017195c1d7800b0add011632b819f0bca02dc21283af008a136205bc1e909d1021e34e836b07b2005434e80b706d64c64335819f06e207242e394b1023a02a404382ab050207a42f4824b084904762e3836b06e2484414e81b706de42dc3d8827f048207a4212812f023a126c18683ad07d904be8af839105cd02de1bb836b0d3a4c6423082d306de067c0e381c903660654056833b016e0bec17f822f03be185c030844d09ae083411384df05d2280c0978a0a85d3)) (q (ReplayFast.packedGroup 6 0x249c17b84df0e1a07d4329865506860c8c18685e706ce0da415482a51c624b0404b91cb01aa01c4b2c90dd21ca024c6868d7500a635840cc8418861b06541848653019215cc6cc43098caa453a183c18704450bde0c38223030e249c30b926f031618a4322832b21f5061e18e8309030e0bdc0fa832d061a065418c8343064a241c1838252861b0c74329830d04a657d4495430d865a0c74184818705ee194c1868343002e0cda186c1f50ca60c3419e8181050a3634106432d863a194c0ba832d066f0974afa89aa865b0c2418e8175030e0bdc322831906860c94129890721520cae3e7877908550c960da800506d63dca18ec4e503e90c6630b91d70caa1a5482c914f1e0e06640ce8f7317c63842186c69520850c2630b926e860f24941a090a885ef195401d42f383da1e620fac1f50caa2cc2178c005124d07d630b926f0316194c32a8b3505e20bcc94787d10f1219540fa88f50f5629d20fac2f10c2e179c12291d706d20a940fa86ca85e7195449142f18caa0a0a12bc2f120623fc412b8d6885e307341788eeb04ae3b5a178c19d1bce37e412bc2570315073668a819d19dd03060bf80c101fa07320c7c195031d0ba611793a103710946296852b083907c633781f10809002e0058250842b002c10a4269801609a2173c00b067d008e00580228223002c08842e58016241213ec00b04f9017e005805e85c7002c3da42d180165572155c00b1a790a7e005839e853b002ca5c427b801609ea148c00b12710a360058c7a8513002c330428580162d02141c00b166d09d600589d084df002c5b842678016271a12ec00b1359095600588ec84a7002c496424b801624fa120c00b12c508ce0058958845f002c291422b8016274a113c00b17f1088e0058b48843f002c532420d80162c7a102c00b06a90806005852683d3002c5d241e78016172a0e4c00b1809071e00589da838b002c5ff41c380162caa0ddc00b178106e600585248353002c32141a59e3a3ea429d8faa83431224048419f9dce40ac0ce8df2832f19bc12c817b0a1a0f6a0c9c50d0361045e4a3850d02910426608838d06e503de0058f952972018c8d485c90a1a44e464385370d2e099c004926e8143249c084800b085a06640dc81b307f20fc49608d111dfe052c7ca94b90a1a38841f9847500c649f412780f7014249e408b4109801610b40cc853b1e0e312c78291a91f2a52e4286806324fa0424937408180162a7cb1a8c3901022aacb138a9c8323000448340d781ae33c20c7d24f0919062e5018187830e002c504818b1416564c4fd418b8fb61a7c524418793f606440c38a0103160a2c0c7418b830e28040ca843b0eda54e20c3c00b11b6065450485b302ea27dc9a687d30d46061c2579538830f002c46d8a090b6605d44fb934d0f92061c4fe962313f20f7c2968663046e53f4a8f41878016061c0db8195141216cc319933d16aa1f24a9c89ff2186062c500817504ea27dc10a82c3279906464fd843b130a06443e986a322e6236a0c8c00b26a228220c7c00b13c22824501862913f6062e88c87d10f121d542d9843b236e0a343008606830f005c46d418180162d4a0bec10f128505ae012923680bb017446f416584464b920a2d365082504ce3d787c9223217dc2fc926b0a09030e29680c280fb01f47568db9033a3cea098c3d7255d04be0878b06823b09bc7224113830e066c0cc8d15290e36c2086c6790cf617dc2fc85810b7e0c72085ce0d0a763842073c173080903860db950a816f06ec0c940af8b66110a056c0fd060102ae1188290813b1e7c52c40998bce447a049c2f71dc1021e7f88de703363cd203ecda5032e0712039c1e728b20a5a030c03502864f9a02cc26f04463912028c00b0d3900e67b68d7b1ba2062c178903c803f002c29280630a4500560288f348017018400580170071002e01c807300b20054005801f161a06d403e91230fc21a8c0439641160d021e039801500b2007c58681b500c20004005807d1eb60dac5fd817e80fb0d6c57a401f80c2000400a80a900c2000403980150016007c28e8087013a416a039c059002a01844ce80390002266c01c800b00fa4c648e28351134a01cc4c2407d8072002c34589a1010e024a02cc099134e08ac0308001001601f400a8481071626944d18bfb00b20caa04cc22b00c2002c04c80ab154a0d6c18c83c10e42459c59d40ab80160d6c0559122813308ac00a807d07e6018400080ad06520d444fb8099026102b60058bfb09022bea055c7e10d46573c115409d86b62be203ec00b18720274220800b0c8e1f5c3f086a322e608aa00ac0610016191c00a8039002e0f0403e8441015645cc85587d68157002c00a80610072005c1e0834700022fec03e809d9342191cb1a949d1396270a03ec00b00c2005401c801707820d1c000959917f617445838f3d133901860058061002a08cc0db834f2aa6492c03e809d22f62c1cb1a862d081d0276030801504660f040c0800a80fb005428d8c9480c3002c1a7803900fa4c6404e80ab00c202b44fc85b700e602bc58540ad80160d3c98c85c719922c2c0b594b114ad01860058039069e16d42408061015a02dc057c51b015e0bba05bc9a50dc22802056c00b1992269459e835b2b7101860058481069e4c640308cc902fa2cf48d295b880c3002c01c84810882) (q (ReplayFast.packedGroup 6 0x31d4100809100c5019661c86550d324e24a96821d21b2442c214820080b30af432a866d017e07bc0db821705da28d2023c6550d32101c15e803d0bce16849c4866d00b20364023846109ae040c0bd82491ae1011e06c93890ae619b432a86990bce101c1b68059057e553c01e81d1057a30e40d48259018a07cc26b952d25ca493c86c910b242e049c3768ce102920134027842906be34040238065048e3f4206cc66d2712195434c85e7080e0db402c82bd007a167c05f81a904b203140f981d500d219540d4866d03e64b940b18274818b188c234921f030902fe27984f1023101a615382bd057e046427d919b08ce137202cc407007a565c08c806903be0abc2e6805881375544225809b0402234a04dc4b9233610140fc406988c213c436983ad080a005c01040658c6e3f4202cc0592c6a0d4c0e1405986a60a2411082ee80970b741b9404586ce08d4a5f403f84ba23341a9400b8c460fa41b48021002e0b24005851902e60e1c0a9827b007d002e1b683690042005c16580450c460da4010801705920e1c16583e906e2145c0258c75024654dc03883690aae002a025c3690042005c17d881902dd01161b48021002e05d430b83710a1a037410d80908017008400b804b0c46185c022883306da146415b82b90042005c1b88b7718ea49fc14e84d7086e002c08b404b8042005c02582b700b2146403282a129aa0bf2032c07902465354181405980520adc9df8021002e06dc117846507260364a6a848703e5012e01480c50042005c114802900ca01140db8371009608bc337819318ea0bfc0348311071e04ea025c51910650116a4c9217058e08a4160402186e2014402c81750492069c0b68029026a00840dc822f003e01941f5846507260afc937829704f618442f1842904f201249e182e8804301640b681a704920084032804501e64c0413d86230879011602c824902da008403281a700520144029803f06fa0e4c131812d120e0114025832702ca046a022c07128860db407f403fac161342010c05902da069c0288175032a0b9c22583b9008a40ec841802105160adca4c80bf24fa241c19c809a804305f422583b9198a414417385b311e6178401f812f00420a54218403f91e64144014805304920aec4838155024201c409480c5007d055681d8e9718760b7c9ed8fa4826b01640b681a7049201440ba81f706e214bca9981dd10c611acacb836d0b3e241c090827b026a234c8cd811909fe4bbc0ec81f4826b06e4117801f02aa046202cc05103ee0abc02c82e702fa16cc3148473222d018e1dc962480b3014447f852f06da54ccacb81dd00c604d407f8059295a21ea09ac37100a223fc29795332a6e018c63a92f703ba167c2c8836d2b2e19540fb822f0a1e05a409a84ff25e6489407381cf120e0164134939e826b23fc1b884d322164ebc86c804d02922404134406391fe0dc429795332a6e04d40ee959725ee1954b11846105aa018c08c84f1072a05542698fe329e610a216ac573211d08761b888d309a603cc86c41d980524efc031839302aa4f3c21041ad852e06e20aac461075a0baa096c16d2816048ca4c9217226503fe07f89072356035a08dc36d01ad03fe1b682fb01fe0bf49aa882301b9003e34b800e81bb187413682c918ea0dc406e858b01a609440aa40dd824601e430e826d0592188c63a8371025a05541288833030630e4028852f11fe4f3c1d98aef0236251c22c80dd2b62291a096c12300e20dc4096817f06ea014434b818f001d04fe10e8103035a185c0ec8129222a04fc90242a988761e4c16a87a684f72dbc9e7425b804a23fa111c08b04464b040a5825b1589052e04580fd029605ec04b80c884eb1cd418a425b8002143420f422383562b1c00b81af27120dcca9b82af056e495430b822305fe1444a3e825b0292099e208844a82b306ac0ac425781ca0312125c195235212320f4c441087607a2111c18b04962d1c1b082228497092c141827b041a060443a8284849716dc31491cf06c21f44aa18b1c81cf11a433792ff1996057427f919b01cd08ae1b881a3008107d61dc8e4883af389c0c68eea8287051c0a18e7082b3022c8a8407582b201d20e7c3d523190436889810c823b1ae408e82fa822b249c08a810f12610456499824b0c5204549c98936822b073c1f4824b0c5204544a087390a320d2449a41158c9a1f6c34f81150495073e49188791275071e1698268830f0d0c15d882282af014c5c8409780a64952007c42d012e19540ab86990002003c0bf4097812e269c45e899f115e09720a9c2cb05920c841bc83ea812f025c3299389030e269c0a9862922321f443e787d30f121de435181c703ae16cc31489b1137e074c21641c78f12269c0ab81c7137a21bc4e141c7a9d212bc4e74153934e099c0e3815702a609d20e3c2670456071c4d34097934e025c32a81570d32061c21681cf04ce08ac0e3c08f038d073e31491190f9245540e782d711ea26fa0e7c8f51361061e15d830a812f269c0c389b9012d061e13a826702a721e40e34097812e23d44de409789ca2714272862923da57cc4ec40938bb2073c84040538caa061c0a9869500a60dac0ca805306e20c2430b926f23ae2f8c37a825680a70654184861724de061c493830700a6024c3a5833d1405024e30b91d70191014e0ca8309030e) (ReplayFast.packedGroup 6 0x11a025c017038e0982023c01711fe012c029801704b60dcc058804680a7014c00b892e80a709840258017022a0b1405e88f31fd6005c47e819504b60dcc7a680db25a23bac99481ab0545012e00b826111fe14bc295891f04a6012c4b983e32486491a025c24d124900fe01f89a6809329c40de9268801f0144004c00f0012007e52f821f11ea2962007c0492496025c00f817900961f64007404b81ca030a007d24b0092003c00f91d7271a548404b850d0002047a00fc09724960004007842d00d201248eb82cf0c2209142f3801f24fa1f6404c82ad091a0414a76813e8093025c92580010bce003c1b4836b0afe0d9c1a282f10132113c48393c101724b14024801f02b249f451980a101fa34b2024c097258a241c9c6850d02ee030c5198071027204840508d2c801f012404b800f035e0262007c36906da003a024c04b06860122025c00907550126124800900a619c41d58187058e485c04d827303d900f62cf859121d6442c45b930d2989003637a94bd11a5002600682af06d20db40078009022e0972004c00d06d20dc41b6800f00920a2c3e2800902ee09240338179006211bc13d803d2712014c34c85a1064e05940258573218e1644014806d00ae4bfc6cc406d987202949ad829e80af06d4066804c809715cc483892700da493c8be8057034900f6006836904920024033817702f200c4237827b06da003c14587c500920dc400080ed0a1a10b449388f1016a247a004c00d06d20db4007804904920dc414580530f8a44e4037823f24de0594004808528ca00f40dc8699000210b4025890680df00341b4836d001e0a2c3e2804906e244cc85a92bb21ca4bac037813700da0004562406f801a0da41b6800f05161f14024837100a60b3c08183270b421a64000806d808210b2025c18f01ad0126029815701be0302020c39701d5003e0108017013604b4614400d801e0104037800c80830dac93780dd00820b3c34b8073294a48dc03f400f801a003c025804900da01ba055c04d0526042c6e2406f8562062a036d26f068a009ca90404b80da0a2c006800f0562012c8f08372809700141a282550c520aac21682f10afe0ca4064804b11ce472460b805c809714342948d131129003e025800f049201bc03682f480df003c166804b001a0a2c024926f1a45003e037800e809300340ab804880df0a2c03680c8801f012c03780ab00da003a037c04b051601bc9c4820a80df0a2c036842d0002001416387c680db003407f804983ee005c130804901e5017e037819903360a3c6d0404b801a017c158806d0316014c34c8591068a012a036c195091a03dc14e809b0001017e14581950191003614580fb032a003402f806d019220e2036c19505160dac1b79283032a48dc1458249040602dc086806d023230a40c84119ac1e026c991406d85a60b64b07806c821b3f64767819d1bb5017e07d8195051604348a9836b246e0dbc0ab824900824a0c399820303d6583c7fb80b710a60a7c483843b00bd043600680fb032a0a2c06491cc801b03ec14583a9001a06540648086801b1a5c07d8195075219c402984c928c2098c8a7909d020614a4035800d0aae4b4c950821103721724000801e81f703ec0868117934e16cc314911708e6267a086c0ff0baa098431a912c809305d414580530ce249bc1a280dd0c220b34167808102e20dcc2c7825703c6056c3cf8049035903ee12e80fb01ff0b1c0ba828b0686055c04d82490f8e08bc0d7879e81f7005c12940f385620954470862f102501fe90b807e80db12dc03640e78cde096206ec3450455036630d814e81a714a407d40c5aa6602041a683aa817f0f8c19a810d0a0d02968e2809b0002249a04dc05305750206012806280d30d1422b40658b924fd45e3842680c714bc0134059a586022c20280e4808f01ac0a493890212412a014cf4d1bf2066c81840278caa1a642d08591271219b40138029008e03bc1e6910b00b201ac882832702be234a02cc66d0caa1a642c885a1008e118426b8103010a05eca7996231b6e4e14a65858f04720dca023c461017e13cc1b9828104724d4a014c027010a19541ce86990bce167c2d093891872011c084924100520924882874106e601a4acb815d1b3200fe1bd825c8053011c912964b187200fc0a280270caa00a4042938900b206143dd81031ba9016602392252c9630e401f8145004e034c92086550052021434c85e70b3e19b4acb84ff23360f5420294c50e8202040d4809b01ad00fe02380270caa0e7401486990bce167c9c4822f007e0164acb81b109fe039c189801700420dca02cc0cf0e2e375201fc027045e011c9209389021219541ce86990bce16840ba910502ee45f43a08373055e366401f4047804e19541ce8c3900521a642f385a12712135ca968103079a052402688d318ea080411786ed014a011c1248175220a47841058373024e013c157881905b215cc01f8907036a069406681251e49011e04286550d32179c3368d312b2e011c2028ce506b9011e00b81c7010100a6311846d08d2487ca7940278caa1a649c48407007a0afc023802700b230e4014846900c608bc43d88fa80c7195434c85e7080e00a4311921f08d20afcaa784b9036205fa014d3890caa1a64203803d008e00a40138059057e167c2c880651b9a13740ae8119039e)))) (q (q (ReplayFast.packedGroup 6 0x30e417c843680430034002800f00da1eca006c007012203f40288009002607dc010800d035e1ff4034400d8042001c02881f70026024400b81b7001a06c49c488d300d24f0c6c28fe301dd0086003805103ee004c004844b15de251c03083350c6d00360038017036e014400486950d2e0a640fb80130b920034577805f128d00360038017036e014400486950d2e0a642e4809101fa004c128818310661d7c29794bb0aae4c0420692db03da453417e836d01724c5486690fc800f00fc643800d0042024407e924f00a200240098001000e05fc39f81b700ae016c57786970d2a144c2ab844b03e64b6c182914c80430014006803f00a200243d980fd249e1cfc010400d80ce0014028806300220024006802c80cf321c960803f00a200242c580cf00ce1a5402d406fa1da102c2254069a64601a2036c0fd1b461ff4034406b84960082034d2db0aae234a02fc43b00bd019e00081b70341018e2bf8050805b00b40284047832a0fe40bf92c10e7e03f4389850d1ba100b60318c3900d607dc22a804702fe118c016844b00ce1cec960873f01fa3742033c1f702fe112c0358c3908c6453c01693890042454c91b80658af6421a023c00500c630e4035800103ee14cc22580ed008e06dc28687170d5e481c2c58aef22a60e62031cc39000206dc028806b03ee02a4002890d00c6118c016851901da1abc903858b23fe04c487e80652d220b8c81f406380a207dc0bf406183d20b4202fc04b051a0cf4198826e80bb46141df4059841a0cd457b40578012011c02b865500aa55a42348529000201ac011843b00b207fc26e929d079e079202cc5290caa0024ab48001036e039c02a80590afe1c5400e8001036e012c01f873f1a624bfc0c4819680b314a432a8009000206dc9599511003a041403c80d280af00b42898056805b002400080570a5a012c00280a7007e19bc8d48717005a1a5402c848c805b015c29680090e2e011c8a983b306e21cec8d4800100960014053803f007619bc02e8c39005a4abc17184f680bb48dc1b8800908761cec38b83812352000434a8697080a02e4101809c80af00ec0238009238a012c61c843b0106007401f81b50a7e3dcc3be873b06e248dc38d92d9041a2bdc18d801e808f3824220804680a70d0c00b804b827a014400488ff022a19b4129804b036e014c34b8529008a09c416182c9059616ec02b8213062e028a02bc051001223fc08a80530a5214bc01f825311e604cc4924053827a014400488ff0caa045412985b3009606dc92a88f300a601143148271058616ec33e83290666028c040817e80a70144004811511fe195492a88f3046e094c02581b704d60b0c2dd81cb063d012e0078000808f58f458640458096011c61c804505061dc4106404b808e012c0298b25165e2d5461c4053962e012e0238151162a0d049a84047808e01140258053187242f41f1843b13ba0902029cc39009606ec22d9635238208ca025c5b30c524e4c8e481d31299011e022803f25ee30e402388f516261ca458e40479872070c85e820c808b0a1458b8b250c5a58d4b138c38806b0044031403180220202014c61726aa05841814027856e1f12010c021170900461a680108043306c3794013801200ec00980292a6614bc32a857f0cda00040fb81b7006a4c2c1cd883304b200c404593890d32009c86b8591097207cc02284750042024400e84950876109c06340218002342c08a810f11e6017401080b70666094a022c009000200ec32a857f0cda09b404885bb20b500d601d80130a5e195468340298caa1ce423483a50001004e01d8009002603840004013801205fa008c345000300441b5804b000200441b88013022200d40148be325c208ea01ac011008e0e04a4980cf02d65592014c013009609f40098111049e00441b8960f00960dbc023803f0d6a00a411690111d1238047798ff10432034405a905b00c2506421c905280531ad40098111049e012c008836f06e2583c023803f00523b5c7708db11c4e075c0a682190526034401a81cd27ce3c24a0c84391e0100a601f819d0286366c6f38ded031a0b6407c8e13039a438cb4980e922861c440b38e050d9203d470840138022011c01f873b002640c4775819d1bf1004e1d480118026011c025803f00a600a40888291036a004415b87c505ca57dc13e40118096011c01f801300a600a40288291036a4e24088802706e643849c38f3500220b9402283b700ae063403d4057807e0a3c02f92c10909004602880470096004c0298029022210d40084029807e00a439f92c101fa2b12021c12b007d01062ab909c8027014c02080130096038c029804100260814127804b008e00fc02b8043033607846cd404386d2021c4398d271b8a38f4021836703b5010e021814d043208f404f83f3087e112c6e8405780a6011c01f816902fe012c020820501e20144064805704ca044a02bcf7b29ba0142020c047007e4f2487280fd0e7e53b40204013808e081413b92c1019e162c04a824f007e0d9c03e824b007e01ec0a087c105b61bcc0cd80131b61014e000804b84a6012c08a8907058a011c01f8635065e014c2d9811506b247f2029c907022a011c01f885d11e64e3447f404b82fe011e00b88ff008e0984102811500a20ca416280c5279a45b43ea927b04a5011e02580170042) (ReplayFast.packedGroup 5 0x3c00081b7000a0144001800d0022001ca0c80132712112c2ab930108224fa410480230caa188c005825f0da659f403181090111002e9f4938914f6506402a800b25b615cc0448329002a08c46b04015815e087a009c03f001a01440018011000e010403540118002495432a8011007e453c0354011a4aa194c32a861703624fa49e1807706220bfc1b4926c801b01440168057087600740bf4007800601440168007001a00441b480150156007a008c011007e06d47b64011829200040d8837300224f0c08e8016802300c410a400d800e0004002947d00c6005c08e8372800f000c028802d00020014187836706220db49c4800728fa00ec080838d002e008c04280430c460b2c976805c800f00540a480ab14aa0cd410f400380a200b40028169000e003400182e100220074a9b9551087600e400940178ec60ad2009c373005600540c582b1003d00460b4803f02fe015c0234003801a0014028866d24aa19540018011042a088a008c00500a2001c00692550ca6004400e8003002600b421d85e700020c3c1b682a5048607b430b8001060600a407e87fd0ae6112c05d903e802700b421d861700020a6c8648373060600a407e87fd089600e2001c02d00a2004400e843b032a495432a803b0ca6185430b85e7001a001400381690cda1a2c00082d306ce0da4009808d21920c0407e888721ae084400b802f03fa0eec1338003002a035402780b30032006c2bd83bd0cb1006e00c80930cb1006601b80331a65005e103847f0a32079a009c16900060a2c00082d3054a090c0098015009a013c1b2888f21c5004e04580010036112c980840b077e07b4056401180a2495432a803b0c2a185c0068005000e05a400082d3005a00fc0bf83810e7e052c0da805718ba00644398f35008e006c0e0801106ce076c10c818b056651141de8f8700dd004611282f2801b0014028800702d2022c01680010022003401f817f0e2e0e040a5802700ae07c420d80470ca64f140249096801b004400e8031271210ec01d800d0c7e0adcad5400d80220b84a9b814904fe0dcc3c38762800f19b49929487037e10240fd4005801a001401a9325290e17240288011041d00160078005000e004c128800d002e06dc028866d0d2a0e6a01ac0350027004c0284035801a001c01088d300a252f401a81b10aae5222010c00f005900360038017001a00841a1802c8043016c010800d000a001c469805106d2014c9c481b120b63ffc225855726025224936865503ba4d94104803d0da603bc06c8045050e295202dc0630019008600381ab001a0014010844b11a6016a010c00703560034002802100b7)) (q (ReplayFast.packedGroup 3 0x40347f280cb1dcd002e004819522a61ccc003c73b02fe015c0cf4005800a0144004802d0006001c005800f271200440288009005a060404082a90505004621d9153246e1ccc032400f800e002c0288009005a000c0d98477050a14a4141887905dd002e028800900b1001e0288009066a2bdc0288009005a4d443e986a3000606ccaee400580a2002410a400380a2001c0018005001246a2003c0510006003c010852f0a5a001c10693510c521f3c3e4877922aa002c16b8bcf10de2f12005cb6710de2db2003c0070016072443c8226801710ec3b6808f0389001e9a886292c4e1f44272878929d22df405f8bf68007) (q (ReplayFast.packedGroup 2 0x1440048001036e000c002800b004a454c0838733000e00fa005c003000a0dc41b7805100120004169802d0d1600ec03a800b001a13948048ee9205a3f9c0a390e30e1e1cec3958df505260d92006c00300a200141b78009000201d4005803f06e20b4c39d81a327120034007930125b2082405b8a5a801f) (ReplayFast.packedGroup 0 0x25800306d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33311 : (runProg 6 (evenMask 217) (s33311,get4 s33311 0) p33311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h27 h46 h47 h52 h56 h60 h64 h77 h78 h91 h95 h96 h103 h112 h114 h124 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33311 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4051,(R (R Z7683 u46 46) u52 52),(R u1 Z4 1)⟩,⟨Z956,(R (R Z5094 u27 27) u91 91),Z956,Z956⟩,⟨Z1952,(R (R Z5817 u112 112) u114 114),Z1952,Z1952⟩,⟨(R u57 Z2926 57),(R (R Z7006 u47 47) u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z176 1),Z4416,(R Z7835 u52 52),(R u1 Z176 1)⟩,⟨Z1124,Z5268,Z1124,Z1124⟩,⟨Z2163,(R Z6386 u46 46),Z2163,Z2163⟩,⟨(R u128 Z3197 128),(R Z7137 u95 95),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4778 u78 78) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,(R (R Z5429 u27 27) u91 91),Z1338,Z1338⟩,⟨Z2295,Z6740,Z2295,Z2295⟩,⟨Z3531,(R Z7280 u47 47),Z3531,Z3531⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R (R Z4893 u78 78) u114 114),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨(R u65 Z1700 65),Z5558,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2725 53),(R Z6875 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3762,Z7502,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4116,(R Z7724 u47 47),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),Z5136,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1972,Z6002,Z1972,Z1972⟩,⟨(R u121 Z2943 121),Z7047,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z254,Z4556,Z254,Z254⟩,⟨Z1174,(R (R Z5318 u27 27) u91 91),Z1174,Z1174⟩,⟨Z2183,(R Z6478 u46 46),Z2183,Z2183⟩,⟨Z3333,(R (R Z7167 u46 46) u47 47),Z3333,Z3333⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4803 u27 27) u78 78) u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u77 Z1479 77),(R (R (R Z5463 u27 27) u91 91) u103 103),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R (R Z2396 u78 78) u112 112),(R Z6784 u95 95),(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3595,Z7418,Z3595,Z3595⟩⟩,⟨⟨(R u77 Z733 77),(R (R Z4956 u27 27) u91 91),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1765,(R (R Z5657 u103 103) u114 114),Z1765,Z1765⟩,⟨(R u117 Z2745 117),Z6904,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3826,(R (R Z7536 u47 47) u95 95),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4194 u27 27) u91 91),(R Z7759 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5176 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u56 Z2044 56),Z6126,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2982 121),Z7083,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z328,(R Z4667 u112 112),Z328,Z328⟩,⟨(R Z1231 u120 120),(R Z5363 u103 103),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2223,(R Z6642 u47 47),Z2223,Z2223⟩,⟨Z3385,Z7205,Z3385,Z3385⟩⟩,⟨⟨Z546,(R Z4825 u78 78),Z546,Z546⟩,⟨(R Z1526 u32 32),(R (R Z5486 u27 27) u91 91),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6823,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3644,(R Z7440 u46 46),Z3644,Z3644⟩⟩,⟨⟨Z780,(R (R Z5005 u103 103) u112 112),Z780,Z780⟩,⟨(R u4 Z1825 4),(R Z5715 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2762 53),Z6941,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3862,Z7591,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4326 u27 27) u91 91) u103 103),(R Z7801 u52 52),(R u68 Z160 68)⟩,⟨Z1101,(R (R (R Z5216 u27 27) u91 91) u114 114),Z1101,Z1101⟩,⟨(R u121 Z2112 121),Z6302,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),Z7112,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4757 u78 78) u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1311,Z5392,Z1311,Z1311⟩,⟨Z2243,Z6716,Z2243,Z2243⟩,⟨Z3456,(R Z7245 u47 47),Z3456,Z3456⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4862 u78 78) u114 114),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1575 u27 27) u32 32),(R Z5526 u114 114),(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨Z2647,(R Z6848 u95 95),Z2647,Z2647⟩,⟨Z3712,(R Z7466 u52 52),Z3712,Z3712⟩⟩,⟨⟨Z879,(R (R Z5058 u27 27) u91 91),Z879,Z879⟩,⟨(R u53 Z1879 53),(R Z5746 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2822 53),Z6976,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3885,Z7644,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4076,Z7692,(R u1 Z9 1)⟩,⟨(R Z968 u91 91),(R (R Z5100 u27 27) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1959,(R (R Z5842 u112 112) u114 114),Z1959,Z1959⟩,⟨(R u121 Z2930 121),(R Z7020 u52 52),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4515 u103 103),(R (R Z7843 u46 46) u47 47),(R u65 Z208 65)⟩,⟨Z1128,Z5283,Z1128,Z1128⟩,⟨Z2169,(R Z6414 u95 95),Z2169,Z2169⟩,⟨Z3209,(R (R Z7142 u47 47) u95 95),Z3209,Z3209⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4785 u78 78),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u60 Z1409 60),(R (R Z5445 u27 27) u91 91),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z6745 u47 47),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3550,(R (R Z7287 u46 46) u47 47),Z3550,Z3550⟩⟩,⟨⟨Z664,(R Z4914 u112 112),Z664,Z664⟩,⟨Z1729,(R (R Z5566 u112 112) u114 114),Z1729,Z1729⟩,⟨(R u53 Z2731 53),(R (R Z6881 u47 47) u52 52),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3778,(R Z7510 u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4132 u27 27) u91 91),(R Z7733 u95 95),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R Z5146 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1976,(R Z6018 u47 47),Z1976,Z1976⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7051 u52 52),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R Z276 u78 78),Z4592,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1179 u95 95),(R (R Z5322 u27 27) u91 91),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2187,Z6494,Z2187,Z2187⟩,⟨Z3352,Z7189,Z3352,Z3352⟩⟩,⟨⟨(R Z514 u27 27),(R (R (R (R Z4807 u27 27) u78 78) u91 91) u114 114),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1500,(R (R (R Z5467 u27 27) u91 91) u114 114),Z1500,Z1500⟩,⟨Z2439,(R Z6791 u52 52),Z2439,Z2439⟩,⟨Z3603,Z7424,Z3603,Z3603⟩⟩,⟨⟨Z740,(R (R (R Z4960 u27 27) u91 91) u114 114),Z740,Z740⟩,⟨Z1789,(R Z5665 u112 112),Z1789,Z1789⟩,⟨(R u117 Z2750 117),Z6910,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3830,(R Z7555 u52 52),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4225 u112 112),(R (R Z7764 u46 46) u52 52),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),Z5194,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2052,Z6146,Z2052,Z2052⟩,⟨(R u60 (R u57 Z3001 57) 60),Z7089,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4739 u78 78),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R u121 Z1270 121),(R (R Z5367 u103 103) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2228,(R Z6659 u46 46),Z2228,Z2228⟩,⟨Z3413,Z7220,Z3413,Z3413⟩⟩,⟨⟨(R u4 Z555 4),(R Z4847 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1533,(R (R (R Z5492 u27 27) u91 91) u112 112),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6827 u52 52),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3672,Z7447,Z3672,Z3672⟩⟩,⟨⟨(R u96 Z792 96),Z5012,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u4 Z1836 4),(R Z5720 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2789 117),Z6953,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3873,(R (R Z7602 u47 47) u95 95),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4340 u27 27) u91 91),(R (R Z7812 u46 46) u47 47),(R u68 Z164 68)⟩,⟨Z1108,(R Z5228 u112 112),Z1108,Z1108⟩,⟨(R u121 Z2121 121),Z6326,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7118,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4761 u78 78) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1319,(R Z5401 u112 112),Z1319,Z1319⟩,⟨(R u60 Z2258 60),Z6725,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3471,Z7252,Z3471,Z3471⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4870 u78 78) u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5534 u103 103),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2659,(R (R Z6853 u47 47) u95 95),Z2659,Z2659⟩,⟨Z3729,(R Z7472 u52 52),Z3729,Z3729⟩⟩,⟨⟨Z901,Z5074,Z901,Z901⟩,⟨(R u117 Z1905 117),Z5760,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6980 u52 52),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,⟨(R Z3987 u78 78),(R Z7648 u46 46),(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4088,(R (R Z7702 u47 47) u95 95),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),Z5107,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1964,Z5958,Z1964,Z1964⟩,⟨(R u121 Z2934 121),(R Z7028 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z4527 u103 103) u112 112),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1135,(R Z5293 u112 112),Z1135,Z1135⟩,⟨Z2175,(R Z6442 u52 52),Z2175,Z2175⟩,⟨(R (R Z3235 u47 47) u64 64),Z7152,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z453,(R (R Z4792 u78 78) u112 112),Z453,Z453⟩,⟨(R u96 Z1432 96),(R (R Z5453 u27 27) u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u77 Z2330 77),Z6758,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3582,Z7400,Z3582,Z3582⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),Z4927,(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨Z1740,(R Z5572 u114 114),Z1740,Z1740⟩,⟨(R u117 Z2737 117),Z6891,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3786,(R Z7520 u52 52),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4151,(R (R Z7738 u47 47) u95 95),(R u65 Z34 65)⟩,⟨Z1023,Z5156,Z1023,Z1023⟩,⟨(R Z2001 u47 47),Z6054,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2951 57),Z7071,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z289,Z4614,Z289,Z289⟩,⟨(R u56 Z1186 56),Z5330,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2198,Z6514,Z2198,Z2198⟩,⟨Z3359,(R Z7193 u95 95),Z3359,Z3359⟩⟩,⟨⟨Z523,(R Z4814 u78 78),Z523,Z523⟩,⟨Z1508,(R (R (R Z5474 u27 27) u91 91) u112 112),Z1508,Z1508⟩,⟨(R (R Z2448 u103 103) u112 112),Z6799,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3613,Z7429,Z3613,Z3613⟩⟩,⟨⟨(R Z756 u95 95),(R Z4968 u103 103),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1805,(R Z5691 u112 112),Z1805,Z1805⟩,⟨(R u56 (R u53 Z2754 53) 56),(R Z6914 u47 47),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩,⟨Z3835,(R (R Z7564 u47 47) u52 52),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4254 u27 27) u91 91),(R (R Z7783 u46 46) u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1077,(R Z5201 u112 112),Z1077,Z1077⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z6186,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z3013 57),Z7095,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4745 u78 78) u114 114),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1282 u91 91),(R Z5375 u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2235,(R Z6674 u46 46),Z2235,Z2235⟩,⟨Z3420,Z7228,Z3420,Z3420⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4851 u78 78) u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1541 96),(R (R (R Z5498 u27 27) u91 91) u114 114),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2580,(R Z6836 u47 47),Z2580,Z2580⟩,⟨Z3680,(R Z7453 u95 95),Z3680,Z3680⟩⟩,⟨⟨(R u65 Z840 65),Z5027,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1854 68),(R Z5730 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6964,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩,⟨Z3877,(R Z7621 u52 52),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4361 u27 27) u91 91),(R Z7821 u52 52),(R u68 Z168 68)⟩,⟨Z1115,Z5250,Z1115,Z1115⟩,⟨(R u121 Z2128 121),(R Z6342 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7125 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4768 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1326,(R Z5407 u114 114),Z1326,Z1326⟩,⟨Z2270,(R Z6729 u52 52),Z2270,Z2270⟩,⟨Z3493,(R (R Z7261 u46 46) u95 95),Z3493,Z3493⟩⟩,⟨⟨(R u77 Z639 77),(R Z4881 u78 78),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5540 u103 103),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2665,(R Z6865 u46 46),Z2665,Z2665⟩,⟨Z3737,(R Z7479 u46 46),Z3737,Z3737⟩⟩,⟨⟨(R Z915 u114 114),(R Z5081 u112 112),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1919 u103 103),(R Z5772 u112 112),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z6992 u95 95),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨(R Z4010 u78 78),(R (R Z7657 u47 47) u95 95),(R Z4010 u78 78),(R Z4010 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4100 u114 114),(R Z7719 u46 46),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),Z5114,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1968,Z5982,Z1968,Z1968⟩,⟨(R u121 Z2939 121),Z7038,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z248,(R Z4536 u103 103),Z248,Z248⟩,⟨Z1158,(R (R Z5313 u27 27) u91 91),Z1158,Z1158⟩,⟨Z2179,Z6466,Z2179,Z2179⟩,⟨(R Z3263 u95 95),(R Z7160 u47 47),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z464,(R Z4798 u78 78),Z464,Z464⟩,⟨(R Z1470 u13 13),(R (R (R (R Z5457 u27 27) u91 91) u103 103) u112 112),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2379,Z6779,Z2379,Z2379⟩,⟨Z3589,(R Z7407 u46 46),Z3589,Z3589⟩⟩,⟨⟨Z711,Z4951,Z711,Z711⟩,⟨(R Z1761 u114 114),(R Z5653 u103 103),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2741 117),(R Z6897 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3803,(R Z7527 u46 46),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4166 u114 114),Z7754,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1041 53),Z5164,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u56 Z2036 56),(R Z6086 u46 46),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z2955 57),Z7077,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z303,(R (R Z4650 u112 112) u114 114),Z303,Z303⟩,⟨(R u96 Z1213 96),Z5339,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2219,(R Z6562 u52 52),Z2219,Z2219⟩,⟨Z3376,(R Z7198 u46 46),Z3376,Z3376⟩⟩,⟨⟨Z541,(R (R Z4819 u78 78) u112 112),Z541,Z541⟩,⟨Z1518,(R (R Z5480 u27 27) u91 91),Z1518,Z1518⟩,⟨(R (R Z2452 u103 103) u112 112),(R Z6804 u52 52),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3635,Z7434,Z3635,Z3635⟩⟩,⟨⟨Z767,(R Z4995 u112 112),Z767,Z767⟩,⟨(R Z1816 u103 103),(R Z5708 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2758 53),Z6935,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3858,(R Z7576 u52 52),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4287 u112 112),(R (R Z7788 u47 47) u95 95),(R u4 Z155 4)⟩,⟨Z1093,(R (R (R Z5211 u27 27) u91 91) u103 103),Z1093,Z1093⟩,⟨(R u57 Z2086 57),(R Z6222 u47 47),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u60 Z3062 60),(R Z7105 u52 52),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4752 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1300,Z5388,Z1300,Z1300⟩,⟨Z2239,(R Z6682 u52 52),Z2239,Z2239⟩,⟨Z3427,Z7238,Z3427,Z3427⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4857 u78 78) u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1568,(R Z5521 u103 103),Z1568,Z1568⟩,⟨Z2613,Z6843,Z2613,Z2613⟩,⟨Z3696,(R (R Z7457 u46 46) u95 95),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z851 65),(R Z5042 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1862 68),(R (R Z5737 u103 103) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2818 53),(R Z6969 u52 52),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3881,(R Z7634 u95 95),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4367 u27 27) u91 91),(R (R Z7828 u46 46) u52 52),(R u68 Z172 68)⟩,⟨Z1120,(R (R Z5261 u103 103) u112 112),Z1120,Z1120⟩,⟨Z2151,Z6374,Z2151,Z2151⟩,⟨(R (R Z3181 u46 46) u64 64),Z7132,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4774 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1334,(R (R Z5421 u27 27) u91 91),Z1334,Z1334⟩,⟨(R (R Z2291 u112 112) u124 124),Z6736,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3503,Z7273,Z3503,Z3503⟩⟩,⟨⟨(R u77 Z645 77),(R (R Z4887 u78 78) u112 112),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u65 Z1689 65),Z5550,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z6870 u46 46),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3756,(R (R Z7484 u46 46) u52 52),Z3756,Z3756⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z5090 u27 27) u91 91),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1937,Z5794,Z1937,Z1937⟩,⟨(R u57 Z2918 57),(R Z6998 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨(R (R Z4028 u78 78) u114 114),(R Z7676 u52 52),(R (R Z4028 u78 78) u114 114),(R (R Z4028 u78 78) u114 114)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4059,(R (R Z7685 u47 47) u52 52),(R u1 Z5 1)⟩,⟨(R Z964 u91 91),(R (R (R Z5095 u27 27) u91 91) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1954,(R Z5822 u112 112),Z1954,Z1954⟩,⟨(R u57 Z2927 57),(R (R Z7007 u52 52) u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4472 u103 103),(R (R Z7837 u46 46) u47 47),(R u65 Z202 65)⟩,⟨Z1125,(R Z5270 u112 112),Z1125,Z1125⟩,⟨Z2164,(R Z6390 u47 47),Z2164,Z2164⟩,⟨(R u128 Z3198 128),(R Z7139 u95 95),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4779 u78 78),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1339,(R (R Z5430 u27 27) u91 91),Z1339,Z1339⟩,⟨(R (R Z2316 u46 46) u47 47),Z6742,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3534,(R Z7281 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R Z4896 u78 78),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨Z1706,(R Z5559 u112 112),Z1706,Z1706⟩,⟨(R u53 Z2726 53),(R Z6876 u52 52),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3763,Z7506,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4120,(R (R Z7727 u46 46) u47 47),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),(R Z5139 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1973,Z6006,Z1973,Z1973⟩,⟨(R u121 Z2944 121),Z7048,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z264,(R Z4561 u112 112),Z264,Z264⟩,⟨(R Z1176 u95 95),(R (R Z5319 u27 27) u91 91),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2184,(R Z6480 u46 46),Z2184,Z2184⟩,⟨Z3337,(R (R Z7168 u46 46) u52 52),Z3337,Z3337⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4804 u27 27) u78 78) u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u77 Z1481 77),(R (R Z5464 u27 27) u91 91),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R (R Z2397 u78 78) u112 112),Z6787,(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨Z3596,(R Z7419 u46 46),Z3596,Z3596⟩⟩,⟨⟨(R u77 Z735 77),(R (R Z4957 u27 27) u91 91),(R u77 Z735 77),(R u77 Z735 77)⟩,⟨Z1771,(R Z5658 u103 103),Z1771,Z1771⟩,⟨(R u117 Z2747 117),Z6905,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3827,(R (R Z7537 u52 52) u95 95),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4195 u27 27) u91 91),(R Z7760 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5177 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u56 Z2046 56),Z6130,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R Z2998 u114 114) u124 124),Z7084,(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4672 u112 112),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1235,(R Z5364 u103 103),Z1235,Z1235⟩,⟨Z2224,(R Z6646 u52 52),Z2224,Z2224⟩,⟨Z3386,(R Z7211 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4838 u78 78) u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1527 96),(R (R Z5487 u27 27) u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6824,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3647,(R Z7441 u47 47),Z3647,Z3647⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z5006 u103 103) u114 114),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u4 Z1827 4),(R Z5716 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2763 53),(R Z6942 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3863,(R Z7593 u46 46),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4327 u27 27) u91 91) u103 103),(R Z7804 u46 46),(R u68 Z161 68)⟩,⟨Z1103,(R (R Z5217 u27 27) u91 91),Z1103,Z1103⟩,⟨(R u121 Z2115 121),Z6306,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7113,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4758 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1313,Z5395,Z1313,Z1313⟩,⟨(R u60 Z2245 60),Z6718,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3458,(R Z7246 u52 52),Z3458,Z3458⟩⟩,⟨⟨(R u68 Z587 68),(R Z4866 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1577 u32 32),Z5527,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2648,(R Z6850 u95 95),Z2648,Z2648⟩,⟨Z3713,Z7468,Z3713,Z3713⟩⟩,⟨⟨Z882,Z5061,Z882,Z882⟩,⟨(R u53 Z1885 53),Z5753,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2843 117),Z6977,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3886,Z7645,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4078 u103 103),(R Z7693 u46 46),(R u1 Z11 1)⟩,⟨(R Z969 u91 91),(R (R Z5101 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1961,(R Z5845 u112 112),Z1961,Z1961⟩,⟨(R u121 Z2931 121),(R Z7023 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R Z4518 u103 103),(R (R Z7844 u46 46) u52 52),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1129,(R Z5285 u112 112),Z1129,Z1129⟩,⟨Z2171,Z6422,Z2171,Z2171⟩,⟨Z3211,(R (R Z7143 u52 52) u95 95),Z3211,Z3211⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4787 u78 78),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u60 Z1410 60),(R (R Z5446 u27 27) u91 91),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2322,(R Z6746 u52 52),Z2322,Z2322⟩,⟨Z3566,(R (R Z7288 u46 46) u52 52),Z3566,Z3566⟩⟩,⟨⟨Z666,Z4920,Z666,Z666⟩,⟨Z1734,(R Z5567 u112 112),Z1734,Z1734⟩,⟨(R u53 Z2732 53),Z6884,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3780,Z7516,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4134,(R Z7735 u95 95),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R Z5147 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1978,(R Z6022 u52 52),Z1978,Z1978⟩,⟨(R u60 (R u57 Z2948 57) 60),Z7068,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4594 u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1180 u95 95),(R (R Z5325 u27 27) u91 91),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2188,Z6502,Z2188,Z2188⟩,⟨Z3353,Z7190,Z3353,Z3353⟩⟩,⟨⟨Z515,(R (R (R Z4808 u27 27) u78 78) u91 91),Z515,Z515⟩,⟨Z1505,(R (R Z5471 u27 27) u91 91),Z1505,Z1505⟩,⟨Z2440,Z6795,Z2440,Z2440⟩,⟨Z3606,(R Z7425 u95 95),Z3606,Z3606⟩⟩,⟨⟨(R u77 Z742 77),(R (R Z4961 u27 27) u91 91),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1790,(R Z5681 u114 114),Z1790,Z1790⟩,⟨(R u117 Z2751 117),Z6911,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3831,(R Z7559 u52 52),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4226 u112 112),(R (R Z7766 u47 47) u52 52),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5197 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z6154 u46 46),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7090,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨Z334,(R (R Z4740 u78 78) u103 103),Z334,Z334⟩,⟨(R u121 Z1271 121),(R Z5371 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,(R Z6660 u46 46),Z2230,Z2230⟩,⟨Z3415,Z7221,Z3415,Z3415⟩⟩,⟨⟨(R u4 Z557 4),(R Z4848 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1535,(R (R (R Z5493 u27 27) u91 91) u112 112),Z1535,Z1535⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6829,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3674,(R Z7449 u46 46),Z3674,Z3674⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z5014 u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u68 Z1848 68),(R Z5723 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z6956 u47 47),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩,⟨Z3874,(R Z7610 u52 52),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4344 u27 27) u91 91) u112 112),(R (R Z7813 u46 46) u52 52),(R u68 Z165 68)⟩,⟨Z1110,Z5230,Z1110,Z1110⟩,⟨(R u121 Z2123 121),Z6330,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7122,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4763 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1320,(R Z5402 u112 112),Z1320,Z1320⟩,⟨(R u60 Z2259 60),Z6726,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3472,(R Z7254 u47 47),Z3472,Z3472⟩⟩,⟨⟨Z595,(R Z4874 u78 78),Z595,Z595⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5535 u103 103) u112 112),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2660,(R (R Z6854 u52 52) u95 95),Z2660,Z2660⟩,⟨Z3732,(R Z7475 u46 46),Z3732,Z3732⟩⟩,⟨⟨Z911,Z5076,Z911,Z911⟩,⟨(R u117 Z1907 117),(R Z5761 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z6983 u95 95),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨(R (R (R Z3990 u27 27) u78 78) u91 91),(R Z7649 u47 47),(R (R (R Z3990 u27 27) u78 78) u91 91),(R (R (R Z3990 u27 27) u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4094 u112 112),(R (R Z7703 u52 52) u95 95),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R Z5108 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1965,Z5970,Z1965,Z1965⟩,⟨(R u121 Z2936 121),(R (R Z7031 u46 46) u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z4528 u103 103) u112 112),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1137,(R Z5296 u112 112),Z1137,Z1137⟩,⟨Z2176,Z6454,Z2176,Z2176⟩,⟨(R u128 Z3242 128),(R Z7154 u46 46),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z459,(R (R Z4793 u78 78) u114 114),Z459,Z459⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z5454 u27 27) u91 91) u103 103),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u77 Z2334 77),(R Z6760 u46 46),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3583,Z7401,Z3583,Z3583⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R Z4930 u112 112),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨Z1743,(R Z5576 u114 114),Z1743,Z1743⟩,⟨(R u117 Z2738 117),(R Z6892 u95 95),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3787,(R Z7522 u95 95),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4162 u112 112),(R (R Z7739 u52 52) u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5158 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2030,(R Z6066 u95 95),Z2030,Z2030⟩,⟨(R u57 Z2952 57),Z7072,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z290,Z4616,Z290,Z290⟩,⟨(R u56 Z1198 56),Z5332,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R Z2210 u47 47),(R Z6526 u52 52),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3372,Z7195,Z3372,Z3372⟩⟩,⟨⟨Z526,(R (R Z4815 u78 78) u103 103),Z526,Z526⟩,⟨Z1509,(R (R (R Z5475 u27 27) u91 91) u114 114),Z1509,Z1509⟩,⟨(R (R Z2449 u103 103) u112 112),Z6800,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3620,(R Z7430 u46 46),Z3620,Z3620⟩⟩,⟨⟨Z758,Z4974,Z758,Z758⟩,⟨(R Z1813 u103 103),(R Z5692 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 (R u53 Z2755 53) 56),(R Z6915 u52 52),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,⟨Z3837,Z7568,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4258,(R (R Z7784 u47 47) u95 95),(R u4 Z152 4)⟩,⟨Z1087,Z5206,Z1087,Z1087⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z6206,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u121 Z3036 121),(R Z7098 u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4746 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1288,Z5380,Z1288,Z1288⟩,⟨Z2236,(R Z6677 u47 47),Z2236,Z2236⟩,⟨Z3422,(R Z7229 u95 95),Z3422,Z3422⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4852 u78 78) u103 103) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1544,(R (R Z5501 u27 27) u91 91),Z1544,Z1544⟩,⟨(R Z2581 u52 52),(R Z6837 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3683,(R Z7454 u95 95),Z3683,Z3683⟩⟩,⟨⟨(R u65 Z843 65),Z5034,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1857 68),(R Z5731 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u56 (R u53 Z2809 53) 56),Z6966,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩,⟨Z3878,(R Z7623 u46 46),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4362 u27 27) u91 91),(R Z7824 u47 47),(R u68 Z169 68)⟩,⟨Z1116,(R Z5251 u112 112),Z1116,Z1116⟩,⟨Z2131,Z6358,Z2131,Z2131⟩,⟨Z3158,(R Z7126 u52 52),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1328,Z5410,Z1328,Z1328⟩,⟨Z2272,Z6733,Z2272,Z2272⟩,⟨Z3495,(R (R Z7262 u47 47) u95 95),Z3495,Z3495⟩⟩,⟨⟨(R u77 Z640 77),(R Z4882 u78 78),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5541 u103 103),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z6866 u47 47),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,⟨Z3738,(R Z7480 u47 47),Z3738,Z3738⟩⟩,⟨⟨(R Z916 u114 114),Z5086,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1924,(R Z5773 u112 112),Z1924,Z1924⟩,⟨(R u57 Z2914 57),Z6995,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨(R Z4016 u78 78),(R (R Z7658 u52 52) u95 95),(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4104,(R Z7720 u47 47),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),Z5129,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1969,Z5986,Z1969,Z1969⟩,⟨(R u121 Z2940 121),Z7042,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z249,(R Z4546 u103 103),Z249,Z249⟩,⟨Z1161,(R (R Z5315 u27 27) u91 91),Z1161,Z1161⟩,⟨Z2180,Z6469,Z2180,Z2180⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7161 u52 52),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z466,(R (R (R Z4799 u27 27) u78 78) u91 91),Z466,Z466⟩,⟨(R Z1471 u13 13),(R (R (R (R Z5458 u27 27) u91 91) u103 103) u114 114),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2380,Z6780,Z2380,Z2380⟩,⟨Z3591,(R Z7408 u47 47),Z3591,Z3591⟩⟩,⟨⟨Z713,(R (R Z4952 u27 27) u91 91),Z713,Z713⟩,⟨(R Z1762 u114 114),(R Z5654 u103 103),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u117 Z2742 117),(R Z6898 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3806,(R Z7528 u47 47),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4171,(R Z7755 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5165 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u56 Z2038 56),(R Z6094 u52 52),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z2956 57),(R Z7078 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z304,(R (R Z4651 u112 112) u114 114),Z304,Z304⟩,⟨(R u96 Z1216 96),(R Z5352 u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2220,(R (R Z6586 u46 46) u95 95),Z2220,Z2220⟩,⟨Z3378,(R Z7199 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4820 u78 78) u114 114),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1519,(R (R (R Z5481 u27 27) u91 91) u112 112),Z1519,Z1519⟩,⟨Z2472,(R Z6809 u95 95),Z2472,Z2472⟩,⟨Z3637,(R Z7435 u95 95),Z3637,Z3637⟩⟩,⟨⟨Z771,(R Z4996 u114 114),Z771,Z771⟩,⟨(R Z1817 u103 103),(R Z5709 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2759 53),Z6936,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3859,Z7582,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4288 u112 112),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u4 Z156 4)⟩,⟨Z1098,(R (R Z5213 u27 27) u91 91),Z1098,Z1098⟩,⟨(R u57 Z2089 57),(R Z6226 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),Z7107,(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4753 u27 27) u78 78) u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1302,Z5389,Z1302,Z1302⟩,⟨Z2240,(R (R Z6690 u46 46) u47 47),Z2240,Z2240⟩,⟨Z3428,(R Z7239 u95 95),Z3428,Z3428⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4858 u78 78) u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1569,Z5523,Z1569,Z1569⟩,⟨(R Z2634 u52 52),(R Z6844 u46 46),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3707,(R (R Z7458 u47 47) u95 95),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z854 65),(R Z5045 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1863 68),(R (R Z5741 u103 103) u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2819 53),Z6971,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3882,Z7637,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4374,(R (R Z7830 u47 47) u52 52),(R u68 Z173 68)⟩,⟨Z1121,(R Z5263 u103 103),Z1121,Z1121⟩,⟨(R Z2157 u46 46),Z6377,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7133 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4775 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1335,(R (R Z5423 u27 27) u91 91),Z1335,Z1335⟩,⟨(R Z2292 u124 124),Z6737,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3505,(R Z7274 u46 46),Z3505,Z3505⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R Z4888 u78 78) u112 112),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R u65 Z1692 65),(R Z5552 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6871 u47 47),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3758,(R (R Z7486 u47 47) u52 52),Z3758,Z3758⟩⟩,⟨⟨(R Z942 u27 27),(R (R (R Z5091 u27 27) u91 91) u103 103),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1948 u46 46),(R (R Z5796 u112 112) u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2920 57),(R Z6999 u52 52),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨(R Z4032 u78 78),(R Z7678 u46 46),(R Z4032 u78 78),(R Z4032 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4064 u27 27) u91 91),(R Z7688 u95 95),(R u1 Z7 1)⟩,⟨Z966,(R (R (R Z5096 u27 27) u91 91) u114 114),Z966,Z966⟩,⟨Z1955,(R Z5826 u114 114),Z1955,Z1955⟩,⟨(R u57 Z2928 57),(R Z7013 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z4480,(R (R Z7838 u46 46) u52 52),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1126,Z5276,Z1126,Z1126⟩,⟨Z2166,(R Z6394 u52 52),Z2166,Z2166⟩,⟨(R u128 Z3199 128),(R Z7140 u95 95),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4782 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1340,(R (R (R Z5443 u27 27) u91 91) u103 103),Z1340,Z1340⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),Z6743,(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,⟨Z3546,(R Z7283 u46 46),Z3546,Z3546⟩⟩,⟨⟨(R u77 Z651 77),(R (R Z4906 u27 27) u91 91),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1712,Z5561,Z1712,Z1712⟩,⟨(R u53 Z2728 53),(R (R Z6878 u46 46) u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3775,Z7507,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4126,(R (R Z7728 u46 46) u52 52),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R Z5140 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1974,Z6010,Z1974,Z1974⟩,⟨(R u121 Z2945 121),(R Z7049 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z270,(R Z4562 u112 112),Z270,Z270⟩,⟨(R Z1177 u95 95),(R (R (R Z5320 u27 27) u91 91) u112 112),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2185,(R Z6482 u47 47),Z2185,Z2185⟩,⟨Z3341,(R (R Z7170 u47 47) u52 52),Z3341,Z3341⟩⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4805 u27 27) u78 78) u91 91),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u77 Z1490 77),(R (R Z5465 u27 27) u91 91),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z6789 u46 46),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3601,(R Z7421 u52 52),Z3601,Z3601⟩⟩,⟨⟨Z736,(R (R Z4958 u27 27) u91 91),Z736,Z736⟩,⟨Z1782,(R Z5661 u103 103),Z1782,Z1782⟩,⟨(R u117 Z2748 117),Z6906,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3828,(R Z7553 u46 46),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4196 u27 27) u91 91),(R Z7761 u52 52),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5182 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u56 Z2047 56),Z6138,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2999,Z7085,Z2999,Z2999⟩⟩,⟨⟨(R Z330 u103 103),(R Z4686 u114 114),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u57 Z1242 57),(R Z5365 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2225,(R Z6657 u46 46),Z2225,Z2225⟩,⟨Z3388,(R Z7212 u47 47),Z3388,Z3388⟩⟩,⟨⟨(R u4 Z551 4),(R Z4841 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1528 96),(R (R (R (R Z5488 u27 27) u91 91) u112 112) u114 114),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6825 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3651,(R Z7442 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R Z784 u32 32),(R Z5007 u103 103),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1831 4),(R Z5717 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2787 117),(R Z6943 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3866,(R Z7594 u47 47),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4328 u27 27) u91 91) u103 103),(R Z7806 u52 52),(R u68 Z162 68)⟩,⟨Z1105,(R (R Z5220 u27 27) u91 91),Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z6310,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7114 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4759 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1316,Z5396,Z1316,Z1316⟩,⟨(R u60 Z2248 60),Z6719,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3469,(R Z7248 u95 95),Z3469,Z3469⟩⟩,⟨⟨(R u68 Z589 68),(R Z4867 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1578 u27 27) u32 32),Z5531,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2649,(R Z6851 u95 95),Z2649,Z2649⟩,⟨Z3719,(R Z7470 u46 46),Z3719,Z3719⟩⟩,⟨⟨Z885,Z5071,Z885,Z885⟩,⟨(R u53 Z1888 53),(R Z5754 u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2845 117),(R Z6978 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨(R Z3977 u78 78),Z7646,(R Z3977 u78 78),(R Z3977 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4080 u103 103),(R Z7694 u47 47),(R u1 Z12 1)⟩,⟨Z970,(R Z5104 u103 103),Z970,Z970⟩,⟨Z1962,(R Z5855 u114 114),Z1962,Z1962⟩,⟨(R u121 Z2932 121),(R Z7024 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4520 u103 103),(R (R Z7846 u47 47) u52 52),(R u65 Z213 65)⟩,⟨Z1132,(R Z5286 u114 114),Z1132,Z1132⟩,⟨Z2173,Z6426,Z2173,Z2173⟩,⟨(R (R Z3232 u47 47) u64 64),Z7146,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4788 u78 78) u103 103),Z440,Z440⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R (R Z5447 u27 27) u91 91) u112 112),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u77 Z2325 77),Z6750,(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨Z3568,(R (R Z7290 u47 47) u52 52),Z3568,Z3568⟩⟩,⟨⟨Z669,(R (R Z4922 u27 27) u91 91),Z669,Z669⟩,⟨Z1736,(R Z5570 u112 112),Z1736,Z1736⟩,⟨(R u53 Z2735 53),Z6888,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3782,Z7517,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4136,(R Z7736 u95 95),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),Z5148,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1984,Z6042,Z1984,Z1984⟩,⟨(R u60 (R u57 Z2949 57) 60),Z7069,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4596 u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1181 u95 95),(R (R Z5326 u27 27) u91 91),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2189,Z6506,Z2189,Z2189⟩,⟨Z3355,Z7191,Z3355,Z3355⟩⟩,⟨⟨(R Z517 u27 27),(R (R (R Z4811 u27 27) u78 78) u91 91),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1506,(R (R Z5472 u27 27) u91 91),Z1506,Z1506⟩,⟨Z2443,Z6796,Z2443,Z2443⟩,⟨Z3609,Z7427,Z3609,Z3609⟩⟩,⟨⟨(R u77 Z744 77),(R (R Z4964 u27 27) u91 91),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨Z1793,Z5686,Z1793,Z1793⟩,⟨(R u117 Z2752 117),Z6912,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3832,(R (R Z7561 u46 46) u47 47),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4227 u112 112),(R (R Z7778 u46 46) u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1070,Z5198,Z1070,Z1070⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6162 u52 52),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z3010 57),(R Z7091 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4742 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R Z5372 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2232,(R Z6662 u47 47),Z2232,Z2232⟩,⟨Z3417,(R Z7224 u47 47),Z3417,Z3417⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4849 u78 78) u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1537 96),(R (R (R Z5494 u27 27) u91 91) u114 114),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6833,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3675,(R Z7450 u47 47),Z3675,Z3675⟩⟩,⟨⟨Z811,Z5020,Z811,Z811⟩,⟨(R u68 Z1851 68),(R Z5724 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2806,(R Z6957 u52 52),Z2806,Z2806⟩,⟨Z3875,(R Z7619 u46 46),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4345 u27 27) u91 91) u114 114),(R Z7819 u46 46),(R u68 Z166 68)⟩,⟨Z1113,Z5233,Z1113,Z1113⟩,⟨(R u121 Z2125 121),(R Z6334 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7123,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4766 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1322,(R Z5403 u114 114),Z1322,Z1322⟩,⟨(R u60 Z2261 60),(R Z6727 u46 46),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3488,(R Z7255 u52 52),Z3488,Z3488⟩⟩,⟨⟨(R u77 Z637 77),(R Z4875 u78 78),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5536 u103 103) u114 114),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2661,(R Z6860 u47 47),Z2661,Z2661⟩,⟨Z3733,(R Z7476 u47 47),Z3733,Z3733⟩⟩,⟨⟨(R Z913 u114 114),(R Z5077 u103 103),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u117 Z1914 117),Z5767,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z6989 u47 47),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨(R (R (R Z3992 u27 27) u78 78) u91 91),(R Z7650 u52 52),(R (R (R Z3992 u27 27) u78 78) u91 91),(R (R (R Z3992 u27 27) u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4098 u114 114),(R Z7710 u52 52),(R u1 Z16 1)⟩,⟨(R u4 Z982 4),Z5110,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1966,Z5974,Z1966,Z1966⟩,⟨(R u121 Z2937 121),(R (R Z7032 u46 46) u52 52),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z228,(R (R Z4530 u103 103) u114 114),Z228,Z228⟩,⟨Z1143,(R Z5301 u114 114),Z1143,Z1143⟩,⟨Z2177,Z6456,Z2177,Z2177⟩,⟨(R u128 Z3243 128),(R Z7156 u52 52),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z461,(R Z4794 u78 78),Z461,Z461⟩,⟨Z1447,(R (R (R Z5455 u27 27) u91 91) u103 103),Z1447,Z1447⟩,⟨(R u77 Z2336 77),(R Z6761 u47 47),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3585,(R Z7402 u95 95),Z3585,Z3585⟩⟩,⟨⟨Z705,Z4932,Z705,Z705⟩,⟨Z1749,Z5579,Z1749,Z1749⟩,⟨(R u117 Z2739 117),Z6895,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3789,Z7525,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4163 u112 112),(R Z7746 u52 52),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5159 u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2032,Z6074,Z2032,Z2032⟩,⟨(R u57 Z2953 57),(R Z7073 u95 95),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z301,Z4620,Z301,Z301⟩,⟨(R Z1203 u32 32),(R Z5333 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2216,Z6546,Z2216,Z2216⟩,⟨Z3373,Z7196,Z3373,Z3373⟩⟩,⟨⟨Z532,(R Z4816 u78 78),Z532,Z532⟩,⟨Z1510,(R (R Z5476 u27 27) u91 91),Z1510,Z1510⟩,⟨(R Z2450 u112 112),Z6801,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3632,(R Z7431 u47 47),Z3632,Z3632⟩⟩,⟨⟨Z762,Z4978,Z762,Z762⟩,⟨(R Z1814 u103 103),(R Z5696 u114 114),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6933,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,⟨Z3840,(R Z7574 u46 46),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4272 u103 103),(R (R Z7785 u52 52) u95 95),(R u4 Z153 4)⟩,⟨Z1088,(R (R Z5208 u27 27) u91 91),Z1088,Z1088⟩,⟨(R (R Z2082 u112 112) u120 120),Z6210,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z3037 121),Z7101,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4749 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1290,Z5381,Z1290,Z1290⟩,⟨Z2237,(R Z6678 u47 47),Z2237,Z2237⟩,⟨Z3424,Z7232,Z3424,Z3424⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4853 u78 78) u103 103) u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1551 u78 78),(R (R Z5502 u27 27) u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2582 u52 52),(R Z6839 u95 95),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3684,(R Z7455 u95 95),Z3684,Z3684⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5036 u112 112) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1859 68),(R (R (R Z5732 u103 103) u112 112) u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u56 (R u53 Z2810 53) 56),(R Z6967 u46 46),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩,⟨Z3879,(R (R Z7628 u46 46) u52 52),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4363 u27 27) u91 91),(R Z7825 u52 52),(R u68 Z170 68)⟩,⟨Z1118,(R Z5259 u103 103),Z1118,Z1118⟩,⟨Z2136,Z6362,Z2136,Z2136⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7128 u95 95),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z384,(R Z4772 u78 78),Z384,Z384⟩,⟨Z1329,(R (R Z5419 u27 27) u91 91),Z1329,Z1329⟩,⟨(R (R Z2289 u112 112) u124 124),Z6734,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3498,(R (R Z7263 u52 52) u95 95),Z3498,Z3498⟩⟩,⟨⟨(R u77 Z641 77),(R (R (R Z4883 u78 78) u112 112) u114 114),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1659,(R Z5544 u112 112),Z1659,Z1659⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z6867 u52 52),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,⟨Z3739,(R Z7481 u52 52),Z3739,Z3739⟩⟩,⟨⟨Z917,Z5087,Z917,Z917⟩,⟨Z1925,(R Z5778 u114 114),Z1925,Z1925⟩,⟨(R u57 Z2916 57),Z6996,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨(R (R Z4023 u78 78) u112 112),(R Z7674 u46 46),(R (R Z4023 u78 78) u112 112),(R (R Z4023 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4114,(R Z7721 u52 52),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),Z5130,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1970,Z5990,Z1970,Z1970⟩,⟨(R u121 Z2941 121),Z7043,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z250,(R Z4548 u103 103),Z250,Z250⟩,⟨Z1165,(R (R (R Z5316 u27 27) u91 91) u103 103),Z1165,Z1165⟩,⟨Z2181,Z6470,Z2181,Z2181⟩,⟨(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128),(R Z7163 u46 46),(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128),(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128)⟩⟩,⟨⟨Z476,(R (R (R Z4801 u27 27) u78 78) u91 91),Z476,Z476⟩,⟨(R Z1472 u13 13),(R (R (R Z5459 u27 27) u91 91) u103 103),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2382,Z6781,Z2382,Z2382⟩,⟨Z3593,(R Z7409 u52 52),Z3593,Z3593⟩⟩,⟨⟨Z722,(R (R Z4954 u27 27) u91 91),Z722,Z722⟩,⟨(R Z1763 u114 114),(R Z5655 u103 103),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u117 Z2743 117),(R Z6899 u52 52),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3809,(R Z7529 u52 52),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4182,(R Z7756 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),Z5170,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u56 Z2040 56),Z6110,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u121 Z2978 121),(R Z7079 u47 47),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z306,(R (R Z4652 u112 112) u114 114),Z306,Z306⟩,⟨(R u96 Z1219 96),(R Z5356 u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2221,(R (R Z6594 u52 52) u95 95),Z2221,Z2221⟩,⟨Z3382,(R Z7200 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R Z544 u91 91),(R Z4821 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1520,(R (R (R Z5482 u27 27) u91 91) u114 114),Z1520,Z1520⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6814 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3641,Z7438,Z3641,Z3641⟩⟩,⟨⟨Z773,(R Z5003 u103 103),Z773,Z773⟩,⟨Z1818,(R (R Z5710 u103 103) u112 112),Z1818,Z1818⟩,⟨(R u53 Z2760 53),Z6939,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3860,(R Z7586 u52 52),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4290 u114 114),(R (R (R Z7794 u47 47) u52 52) u95 95),(R u4 Z157 4)⟩,⟨Z1099,(R (R Z5214 u27 27) u91 91),Z1099,Z1099⟩,⟨(R u57 Z2095 57),Z6294,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),Z7108,(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4754 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1304,(R Z5390 u112 112),Z1304,Z1304⟩,⟨Z2241,(R (R Z6694 u46 46) u52 52),Z2241,Z2241⟩,⟨Z3430,Z7243,Z3430,Z3430⟩⟩,⟨⟨(R u68 Z581 68),(R Z4859 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1573,Z5524,Z1573,Z1573⟩,⟨(R Z2635 u52 52),(R Z6845 u47 47),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3708,(R (R Z7459 u52 52) u95 95),Z3708,Z3708⟩⟩,⟨⟨Z859,(R Z5046 u114 114),Z859,Z859⟩,⟨(R u68 Z1864 68),(R (R Z5742 u103 103) u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2820 53),Z6972,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3883,(R Z7641 u52 52),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4394 u112 112),(R Z7833 u46 46),(R u68 Z174 68)⟩,⟨Z1122,(R Z5266 u103 103),Z1122,Z1122⟩,⟨(R Z2159 u46 46),Z6378,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3183 u46 46),(R Z7134 u47 47),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z4776 u78 78),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1336,(R (R (R Z5424 u27 27) u91 91) u112 112),Z1336,Z1336⟩,⟨(R (R Z2293 u112 112) u124 124),Z6738,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3528,(R Z7275 u47 47),Z3528,Z3528⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R (R Z4889 u78 78) u114 114),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨(R u65 Z1694 65),(R Z5553 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),(R Z6872 u52 52),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,⟨Z3759,(R Z7499 u52 52),Z3759,Z3759⟩⟩,⟨⟨Z944,(R (R Z5092 u27 27) u91 91),Z944,Z944⟩,⟨(R Z1949 u46 46),(R Z5800 u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2921 57),(R Z7003 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨(R Z4042 u78 78),(R Z7679 u47 47),(R Z4042 u78 78),(R Z4042 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4074,Z7691,(R u1 Z8 1)⟩,⟨(R Z967 u91 91),(R (R Z5097 u27 27) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1957,(R Z5827 u114 114),Z1957,Z1957⟩,⟨(R u57 Z2929 57),(R Z7019 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4506,(R (R Z7840 u47 47) u52 52),(R u65 Z207 65)⟩,⟨Z1127,Z5277,Z1127,Z1127⟩,⟨Z2167,Z6402,Z2167,Z2167⟩,⟨(R u128 Z3200 128),(R (R Z7141 u46 46) u95 95),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1394,(R (R Z5444 u27 27) u91 91),Z1394,Z1394⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),(R Z6744 u46 46),(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,⟨Z3547,(R Z7284 u47 47),Z3547,Z3547⟩⟩,⟨⟨Z663,(R Z4910 u103 103),Z663,Z663⟩,⟨Z1726,Z5565,Z1726,Z1726⟩,⟨(R u53 Z2729 53),(R (R Z6879 u46 46) u52 52),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3776,(R Z7509 u47 47),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4130 u27 27) u91 91),(R (R Z7730 u47 47) u52 52),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R (R Z5141 u103 103) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1975,(R Z6014 u46 46),Z1975,Z1975⟩,⟨Z2946,(R Z7050 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R Z275 u78 78),(R Z4563 u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1178,(R (R (R Z5321 u27 27) u91 91) u114 114),Z1178,Z1178⟩,⟨Z2186,(R Z6486 u52 52),Z2186,Z2186⟩,⟨Z3351,Z7188,Z3351,Z3351⟩⟩,⟨⟨(R Z492 u78 78),(R (R (R (R Z4806 u27 27) u78 78) u91 91) u112 112),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1495 u95 95),(R (R (R Z5466 u27 27) u91 91) u112 112),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R Z2400 u78 78) u112 112),(R Z6790 u47 47),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3602,Z7423,Z3602,Z3602⟩⟩,⟨⟨Z738,(R (R (R Z4959 u27 27) u91 91) u112 112),Z738,Z738⟩,⟨Z1787,(R Z5662 u103 103),Z1787,Z1787⟩,⟨(R u117 Z2749 117),Z6907,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3829,(R Z7554 u47 47),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4210 u103 103),(R (R Z7763 u46 46) u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5193 u27 27) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u56 Z2050 56),Z6142,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u60 (R u57 Z3000 57) 60),Z7087,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R Z332 u103 103),(R (R (R Z4736 u27 27) u78 78) u91 91),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R u121 Z1268 121),(R (R Z5366 u103 103) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2226,(R Z6658 u46 46),Z2226,Z2226⟩,⟨Z3412,(R Z7213 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4842 u78 78) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1530 96),(R (R (R Z5489 u27 27) u91 91) u112 112),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6826 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3671,(R Z7444 u95 95),Z3671,Z3671⟩⟩,⟨⟨(R u96 Z790 96),(R Z5010 u103 103),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u4 Z1833 4),(R (R Z5719 u103 103) u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2788 117),(R Z6944 u52 52),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3868,(R (R Z7601 u46 46) u95 95),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4330 u27 27) u91 91),(R Z7810 u52 52),(R u68 Z163 68)⟩,⟨Z1107,(R (R Z5221 u27 27) u91 91),Z1107,Z1107⟩,⟨(R u121 Z2119 121),Z6322,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7116 u52 52),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4760 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1317,(R Z5398 u112 112),Z1317,Z1317⟩,⟨(R u60 Z2254 60),(R Z6722 u95 95),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3470,Z7251,Z3470,Z3470⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4869 u78 78) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5533 u103 103),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2658,(R (R Z6852 u46 46) u95 95),Z2658,Z2658⟩,⟨Z3727,(R Z7471 u47 47),Z3727,Z3727⟩⟩,⟨⟨Z895,(R (R Z5073 u27 27) u91 91),Z895,Z895⟩,⟨(R u117 Z1903 117),(R Z5755 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2847 117),(R Z6979 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨(R Z3979 u78 78),Z7647,(R Z3979 u78 78),(R Z3979 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4084,(R Z7695 u52 52),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),Z5105,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1963,Z5954,Z1963,Z1963⟩,⟨(R u121 Z2933 121),(R Z7027 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4526 u103 103) u112 112),(R (R (R Z7849 u46 46) u47 47) u52 52),(R u65 Z214 65)⟩,⟨Z1134,Z5290,Z1134,Z1134⟩,⟨Z2174,(R Z6434 u46 46),Z2174,Z2174⟩,⟨(R Z3233 u64 64),(R Z7150 u52 52),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z452,(R Z4789 u78 78),Z452,Z452⟩,⟨(R u96 Z1431 96),(R (R (R Z5448 u27 27) u91 91) u114 114),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u77 Z2328 77),Z6754,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3581,Z7399,Z3581,Z3581⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R Z4926 u103 103),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨Z1739,(R Z5571 u112 112),Z1739,Z1739⟩,⟨(R u53 Z2736 53),Z6889,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3784,(R Z7518 u46 46),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4144,(R (R Z7737 u46 46) u95 95),(R u65 Z33 65)⟩,⟨Z1018,(R Z5150 u112 112),Z1018,Z1018⟩,⟨(R Z1998 u47 47),Z6050,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u60 (R u57 Z2950 57) 60),Z7070,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨Z281,(R Z4598 u114 114),Z281,Z281⟩,⟨Z1182,(R Z5329 u103 103),Z1182,Z1182⟩,⟨Z2191,Z6510,Z2191,Z2191⟩,⟨Z3357,Z7192,Z3357,Z3357⟩⟩,⟨⟨(R Z518 u27 27),(R (R (R Z4812 u27 27) u78 78) u91 91),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1507,(R (R Z5473 u27 27) u91 91),Z1507,Z1507⟩,⟨Z2446,Z6798,Z2446,Z2446⟩,⟨Z3610,Z7428,Z3610,Z3610⟩⟩,⟨⟨(R u77 Z746 77),(R (R Z4965 u27 27) u91 91),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨Z1799,(R (R Z5687 u112 112) u114 114),Z1799,Z1799⟩,⟨Z2753,(R Z6913 u46 46),Z2753,Z2753⟩,⟨Z3833,(R (R Z7562 u46 46) u52 52),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4246,(R (R Z7779 u47 47) u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1076,Z5200,Z1076,Z1076⟩,⟨(R (R Z2079 u103 103) u120 120),Z6174,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z3011 57),(R Z7093 u52 52),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4744 u78 78) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),Z5373,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,(R Z6666 u52 52),Z2233,Z2233⟩,⟨Z3418,Z7227,Z3418,Z3418⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4850 u78 78) u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1539 96),(R (R (R Z5497 u27 27) u91 91) u114 114),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6835 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3677,(R Z7451 u52 52),Z3677,Z3677⟩⟩,⟨⟨(R u1 Z814 1),(R Z5023 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1853 68),(R (R Z5726 u103 103) u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6961,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩,⟨Z3876,(R Z7620 u47 47),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4346 u27 27) u91 91) u114 114),(R Z7820 u47 47),(R u68 Z167 68)⟩,⟨Z1114,(R Z5247 u103 103),Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R Z6338 u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7124 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4767 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1325,(R Z5406 u114 114),Z1325,Z1325⟩,⟨Z2264,(R Z6728 u47 47),Z2264,Z2264⟩,⟨Z3489,(R Z7259 u95 95),Z3489,Z3489⟩⟩,⟨⟨(R u77 Z638 77),(R (R Z4877 u78 78) u114 114),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5537 u103 103),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2663,(R Z6861 u52 52),Z2663,Z2663⟩,⟨Z3735,(R Z7477 u52 52),Z3735,Z3735⟩⟩,⟨⟨(R Z914 u114 114),Z5080,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u117 Z1917 117),(R (R Z5768 u112 112) u114 114),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R (R u56 Z2883 56) u64 64),(R Z6990 u52 52),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩,⟨(R (R Z4008 u78 78) u103 103),(R (R Z7656 u46 46) u95 95),(R (R Z4008 u78 78) u103 103),(R (R Z4008 u78 78) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4099 u114 114),(R Z7715 u47 47),(R u1 Z17 1)⟩,⟨(R u4 Z984 4),Z5113,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1967,Z5978,Z1967,Z1967⟩,⟨(R u121 Z2938 121),(R (R Z7034 u47 47) u52 52),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z242,(R (R Z4532 u103 103) u114 114),Z242,Z242⟩,⟨Z1146,(R Z5302 u114 114),Z1146,Z1146⟩,⟨Z2178,(R Z6458 u95 95),Z2178,Z2178⟩,⟨(R u128 Z3245 128),(R Z7159 u46 46),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z462,(R Z4797 u78 78),Z462,Z462⟩,⟨Z1469,(R (R (R Z5456 u27 27) u91 91) u103 103),Z1469,Z1469⟩,⟨Z2342,(R Z6762 u52 52),Z2342,Z2342⟩,⟨Z3586,Z7405,Z3586,Z3586⟩⟩,⟨⟨Z710,(R (R Z4937 u27 27) u91 91),Z710,Z710⟩,⟨Z1760,Z5580,Z1760,Z1760⟩,⟨(R u117 Z2740 117),Z6896,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3801,Z7526,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4164 u112 112),(R Z7752 u52 52),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),Z5163,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u56 Z2033 56),Z6078,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u57 Z2954 57),Z7076,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z302,(R Z4622 u112 112),Z302,Z302⟩,⟨(R u96 Z1210 96),Z5338,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2217,Z6550,Z2217,Z2217⟩,⟨Z3375,Z7197,Z3375,Z3375⟩⟩,⟨⟨(R Z540 u91 91),(R Z4818 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1517,(R (R Z5479 u27 27) u91 91),Z1517,Z1517⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z6803 u47 47),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3633,(R Z7432 u52 52),Z3633,Z3633⟩⟩,⟨⟨Z765,(R Z4991 u103 103),Z765,Z765⟩,⟨Z1815,(R Z5697 u114 114),Z1815,Z1815⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6934,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,⟨Z3854,(R Z7575 u47 47),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4274,(R (R Z7787 u46 46) u95 95),(R u4 Z154 4)⟩,⟨Z1090,(R (R Z5210 u27 27) u91 91),Z1090,Z1090⟩,⟨Z2083,(R Z6218 u46 46),Z2083,Z2083⟩,⟨(R u121 Z3039 121),(R Z7103 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4750 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1299,(R Z5383 u112 112),Z1299,Z1299⟩,⟨Z2238,(R Z6679 u47 47),Z2238,Z2238⟩,⟨Z3425,(R Z7235 u47 47),Z3425,Z3425⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4854 u78 78) u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1567,(R (R Z5508 u27 27) u91 91),Z1567,Z1567⟩,⟨Z2585,Z6842,Z2585,Z2585⟩,⟨Z3691,(R Z7456 u95 95),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z849 65),(R Z5040 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1860 68),(R (R Z5736 u103 103) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2817 53),(R Z6968 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3880,Z7633,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4366 u27 27) u91 91),(R (R Z7827 u46 46) u47 47),(R u68 Z171 68)⟩,⟨Z1119,(R Z5260 u103 103),Z1119,Z1119⟩,⟨Z2138,Z6370,Z2138,Z2138⟩,⟨(R Z3180 u64 64),Z7131,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z387,(R (R Z4773 u78 78) u103 103),Z387,Z387⟩,⟨Z1330,(R (R (R Z5420 u27 27) u91 91) u103 103),Z1330,Z1330⟩,⟨(R Z2290 u112 112),Z6735,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3501,Z7272,Z3501,Z3501⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z4884 u78 78) u112 112),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u1 Z1663 1),Z5546,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2715 u114 114) u120 120),Z6869,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,⟨Z3741,(R (R Z7483 u46 46) u47 47),Z3741,Z3741⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z5088 u27 27) u91 91),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1928,(R Z5790 u114 114),Z1928,Z1928⟩,⟨(R u57 Z2917 57),(R Z6997 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨(R (R Z4026 u78 78) u114 114),(R Z7675 u47 47),(R (R Z4026 u78 78) u114 114),(R (R Z4026 u78 78) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4115,(R Z7723 u46 46),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R Z5131 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1971,Z5998,Z1971,Z1971⟩,⟨(R u121 Z2942 121),(R Z7044 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z251,(R Z4552 u103 103),Z251,Z251⟩,⟨Z1167,(R (R Z5317 u27 27) u91 91),Z1167,Z1167⟩,⟨Z2182,Z6471,Z2182,Z2182⟩,⟨Z3331,(R Z7164 u47 47),Z3331,Z3331⟩⟩,⟨⟨Z482,(R (R (R (R Z4802 u27 27) u78 78) u91 91) u103 103),Z482,Z482⟩,⟨(R Z1473 u13 13),(R (R (R Z5462 u27 27) u91 91) u103 103),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2391,Z6783,Z2391,Z2391⟩,⟨Z3594,Z7411,Z3594,Z3594⟩⟩,⟨⟨(R u77 Z732 77),(R (R (R Z4955 u27 27) u91 91) u103 103),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R Z1764 u114 114),(R (R Z5656 u103 103) u112 112),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u117 Z2744 117),Z6902,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3823,(R Z7533 u95 95),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4184,(R Z7757 u52 52),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),Z5171,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u56 Z2042 56),Z6114,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2979 121),(R Z7080 u52 52),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z310,(R Z4666 u112 112),Z310,Z310⟩,⟨(R u96 Z1222 96),Z5362,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2222,(R Z6622 u52 52),Z2222,Z2222⟩,⟨Z3384,Z7204,Z3384,Z3384⟩⟩,⟨⟨(R Z545 u91 91),(R Z4824 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1522 u32 32),(R (R Z5483 u27 27) u91 91),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6819,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3642,Z7439,Z3642,Z3642⟩⟩,⟨⟨(R Z779 u32 32),(R Z5004 u103 103),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u4 Z1822 4),(R (R Z5711 u103 103) u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2761 53),Z6940,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3861,(R Z7588 u95 95),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4322 u27 27) u91 91),Z7797,(R u4 Z158 4)⟩,⟨Z1100,(R (R (R Z5215 u27 27) u91 91) u112 112),Z1100,Z1100⟩,⟨(R u57 Z2100 57),Z6298,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7109 u95 95),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4756 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1305,(R Z5391 u114 114),Z1305,Z1305⟩,⟨Z2242,(R (R Z6702 u47 47) u52 52),Z2242,Z2242⟩,⟨Z3452,(R Z7244 u46 46),Z3452,Z3452⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4861 u78 78) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5525 u112 112),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2645,(R Z6846 u52 52),Z2645,Z2645⟩,⟨Z3710,Z7462,Z3710,Z3710⟩⟩,⟨⟨Z864,Z5057,Z864,Z864⟩,⟨(R u53 Z1874 53),(R Z5745 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2821 53),(R Z6973 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3884,(R Z7643 u95 95),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z175,(R Z4398 u114 114),(R Z7834 u47 47),Z175⟩,⟨Z1123,(R Z5267 u103 103),Z1123,Z1123⟩,⟨(R Z2162 u46 46),Z6379,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u128 Z3196 128),(R Z7135 u52 52),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4777 u78 78) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,(R (R (R Z5425 u27 27) u91 91) u114 114),Z1337,Z1337⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6739 u95 95),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3530,(R Z7279 u46 46),Z3530,Z3530⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R (R Z4892 u78 78) u114 114),(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨(R u65 Z1698 65),Z5554,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2724 53),(R Z6874 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3761,Z7501,Z3761,Z3761⟩⟩,⟨⟨Z950,(R (R Z5093 u27 27) u91 91),Z950,Z950⟩,⟨Z1951,(R Z5805 u114 114),Z1951,Z1951⟩,⟨(R u57 Z2922 57),(R (R Z7005 u46 46) u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R Z4044 u78 78),(R (R Z7682 u46 46) u47 47),(R Z4044 u78 78),(R Z4044 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33311 ok33311)
