import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s20166 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112158508154924) (lf 90117) (lf 90117)) (node (lf 12819194023) (lf 103363488743436) (lf 12819194023) (lf 12819194023)) (node (lf 122060220711062) (lf 14765555780) (lf 122060220711062) (lf 122060220711062)) (lf 3440975)) (node (node (lf 9887797105876965343236) (lf 1144040757645852724) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103916399583387) (lf 6789140490831622602772) (lf 103916399583387) (lf 103916399583387)) (lf 108203214782563297027211302) (lf 3416479)) (node (node (lf 10268893333) (lf 1008908577555562554) (lf 10268893333) (lf 10268893333)) (node (lf 7047028807) (lf 122058542628890) (lf 7047028807) (lf 7047028807)) (lf 17114718439) (lf 100063880069125)) (node (node (lf 55528894275619) (lf 1144027563506499662) (lf 55528894275619) (lf 55528894275619)) (node (lf 122609573945487) (lf 108862791794726) (lf 122609573945487) (lf 122609573945487)) (lf 3416479) (lf 139647037456474))) (node (node (node (lf 7158066364012550996100) (lf 126450683035692) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131953274978448) (lf 7305586271203111387150) (lf 131953274978448) (lf 131953274978448)) (node (lf 1558312547386998810) (lf 14899937368) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3539287)) (node (node (lf 3288473613) (lf 8265069186607118663734) (lf 3288473613) (lf 3288473613)) (node (lf 68723570810925) (lf 122060555845652) (lf 68723570810925) (lf 68723570810925)) (lf 132506789404841) (lf 100064618266668)) (node (node (lf 102264984453258) (lf 9372026955618059157562) (lf 102264984453258) (lf 102264984453258)) (node (lf 15638143177) (lf 96767761055776) (lf 15638143177) (lf 15638143177)) (lf 132506789224625) (lf 1144016568389681157)) (node (node (lf 15503646887) (lf 126450683117658) (lf 15503646887) (lf 15503646887)) (node (lf 62127843434513) (lf 936853188446388280) (lf 62127843434513) (lf 62127843434513)) (lf 3178773) (lf 126452159528967))) (node (node (node (lf 1630343) (lf 1144046255204073516) (lf 1630343) (lf 1630343)) (node (lf 11363446580124630417428) (lf 90169483231246) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 193520556769360) (lf 3424613)) (node (node (lf 1543675923) (lf 1008906378800791606) (lf 1543675923) (lf 1543675923)) (node (lf 4765294659) (lf 999900282412793878) (lf 4765294659) (lf 4765294659)) (lf 614443) (lf 8321859591)) (node (node (lf 14832607393) (lf 1035940071327088716) (lf 14832607393) (lf 14832607393)) (node (lf 44535388872717) (lf 999907979665391648) (lf 44535388872717) (lf 44535388872717)) (lf 7986798679) (lf 113258758176846)) (node (node (lf 11879653541) (lf 1144037459111149664) (lf 11879653541) (lf 11879653541)) (node (lf 132505178579089) (lf 999913479102660668) (lf 132505178579089) (lf 132505178579089)) (lf 3457325) (lf 6040223788))) (node (node (node (lf 1138699) (lf 112158508154932) (lf 1138699) (lf 1138699)) (node (lf 3825655861) (lf 114358739402766) (lf 3825655861) (lf 3825655861)) (lf 1013431976714698912) (lf 3375473)) (node (node (lf 819738705199775878) (lf 918836585276473402) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 56630687948871) (lf 122060555862038) (lf 56630687948871) (lf 56630687948871)) (lf 7315693613) (lf 918834388467810358)) (node (node (lf 157232310435854) (lf 963883578277150798) (lf 157232310435854) (lf 157232310435854)) (node (lf 8707800064226900869260) (lf 7231970443788607258660) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1711436586065690684) (lf 117656804884566)) (node (node (lf 26941055082509) (lf 6051198665889813790732) (lf 26941055082509) (lf 26941055082509)) (node (lf 186922882973764) (lf 120960776126552) (lf 186922882973764) (lf 186922882973764)) (lf 3522875) (lf 918836583665713196)))) (node (node (node (node (lf 1138821) (lf 1008919572671741996) (lf 1138821) (lf 1138821)) (node (lf 1071961176731369638) (lf 107761535320076) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53332287348761) (lf 122060556255302) (lf 53332287348761) (lf 53332287348761)) (lf 3244369)) (node (node (lf 1171471) (lf 837769592289312822) (lf 1171471) (lf 1171471)) (node (lf 103366643761306) (lf 96766955749396) (lf 103366643761306) (lf 103366643761306)) (lf 127558852591782) (lf 3539325)) (node (node (lf 10805780629) (lf 102262903619642) (lf 10805780629) (lf 10805780629)) (node (lf 5973352521) (lf 114359544709146) (lf 5973352521) (lf 5973352521)) (lf 2089199) (lf 1144014369836744758)) (node (node (lf 92370051022980) (lf 1144031961552732246) (lf 92370051022980) (lf 92370051022980)) (node (lf 8781650092566125297862) (lf 936853187909517360) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3178761) (lf 126452763508836))) (node (node (node (lf 565253) (lf 123152013983788) (lf 565253) (lf 565253)) (node (lf 3959873587) (lf 6493947546356924235790) (lf 3959873587) (lf 3959873587)) (lf 15034196172) (lf 3391835)) (node (node (lf 5436219409) (lf 9371873831031705026614) (lf 5436219409) (lf 5436219409)) (node (lf 17114325179) (lf 855768601662275606) (lf 17114325179) (lf 17114325179)) (lf 16175145129) (lf 102263641554988)) (node (node (lf 14832378011) (lf 927853680135880780) (lf 14832378011) (lf 14832378011)) (node (lf 6107537483) (lf 999902482107170848) (lf 6107537483) (lf 6107537483)) (lf 1085498367919390896) (lf 1035940073541779532)) (node (node (lf 3288670247) (lf 1080990361923141722) (lf 3288670247) (lf 3288670247)) (node (lf 101553901283135817486237712) (lf 118759604551736) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3162391) (lf 131949717749765))) (node (node (node (lf 1384583) (lf 100062269456436) (lf 1384583) (lf 1384583)) (node (lf 11437512781245968695334) (lf 999900281875922958) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 123710025212113) (lf 3408231)) (node (node (lf 10403094675) (lf 1080963973644058678) (lf 10403094675) (lf 10403094675)) (node (lf 13624729795) (lf 103364159832086) (lf 13624729795) (lf 13624729795)) (lf 1941675) (lf 139646432804871)) (node (node (lf 846764701211852940) (lf 8486511192379956658252) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 114912724082829) (lf 8560226086891635212320) (lf 114912724082829) (lf 114912724082829)) (lf 1908921) (lf 113258019799045)) (node (node (lf 15637815465) (lf 1144046255204073572) (lf 15637815465) (lf 15637815465)) (node (lf 8265082710607389065360) (lf 999917877149237308) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3424565) (lf 139646432870444))) (node (node (node (lf 5033271307) (lf 117653784674356) (lf 5033271307) (lf 5033271307)) (node (lf 12416639145) (lf 14765113358) (lf 12416639145) (lf 12416639145)) (lf 843875) (lf 3482023)) (node (node (lf 963870385950048390) (lf 9371864826031473524794) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 127007486189767) (lf 6493974574551758274586) (lf 127007486189767) (lf 127007486189767)) (lf 16175177933) (lf 963870384875814966)) (node (node (lf 794657) (lf 1080977167783510094) (lf 794657) (lf 794657)) (node (lf 44535523106831) (lf 936853187104210980) (lf 44535523106831) (lf 44535523106831)) (lf 1720444884832141422) (lf 123154362794074)) (node (node (lf 90673421238059478307651620) (lf 6493974566855176880140) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48934106488855) (lf 1802430) (lf 48934106488855) (lf 48934106488855)) (lf 3506497) (lf 1008908577555300396)))) (node (node (node (node (lf 1335431) (lf 1144027563506122796) (lf 1335431) (lf 1335431)) (node (lf 1450033) (lf 122060555780108) (lf 1450033) (lf 1450033)) (node (lf 15101272279) (lf 8560262142076933308496) (lf 15101272279) (lf 15101272279)) (lf 3424597)) (node (node (lf 13892706443) (lf 9371783759039157452854) (lf 13892706443) (lf 13892706443)) (node (lf 4094124077) (lf 103364025614356) (lf 4094124077) (lf 4094124077)) (lf 62129454243913) (lf 3441023)) (node (node (lf 14563942553) (lf 1008908579434659898) (lf 14563942553) (lf 14563942553)) (node (lf 14027399367) (lf 127553684439066) (lf 14027399367) (lf 14027399367)) (lf 62129454063665) (lf 102260621656069)) (node (node (lf 1368103) (lf 1035945570361720918) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125265038) (lf 107763951239216) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3293449) (lf 8322318343))) (node (node (node (lf 1613957) (lf 126450683117612) (lf 1613957) (lf 1613957)) (node (lf 31339638579221) (lf 84671925010446) (lf 31339638579221) (lf 31339638579221)) (lf 140202699579599) (lf 3539291)) (node (node (lf 14026940559) (lf 8855401025763917086774) (lf 14026940559) (lf 14026940559)) (node (lf 4094107681) (lf 6493974572352735019030) (lf 4094107681) (lf 4094107681)) (lf 893003) (lf 9060433964)) (node (node (lf 12684845197) (lf 9371873843126332932172) (lf 12684845197) (lf 12684845197)) (node (lf 13893214411) (lf 122058542678048) (lf 13893214411) (lf 13893214411)) (lf 974931) (lf 112159246745676)) (node (node (lf 3825541157) (lf 1144046255204073562) (lf 3825541157) (lf 3825541157)) (node (lf 132505178595533) (lf 122058542907452) (lf 132505178595533) (lf 132505178595533)) (lf 3408159) (lf 1144046255808168048))) (node (node (node (lf 1384581) (lf 927843783054671924) (lf 1384581) (lf 1384581)) (node (lf 105015777091735) (lf 103363622961166) (lf 105015777091735) (lf 105015777091735)) (lf 123710025113761) (lf 3178857)) (node (node (lf 3556941843) (lf 1035927978175676470) (lf 3556941843) (lf 3556941843)) (node (lf 6778626117) (lf 990899680227917846) (lf 6778626117) (lf 6778626117)) (lf 130857723052202) (lf 6711312391)) (node (node (lf 990895282450497676) (lf 1144026463994675276) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 114912724033677) (lf 122060555943968) (lf 114912724033677) (lf 114912724033677)) (lf 1024123) (lf 1144027563976278094)) (node (node (lf 3959791659) (lf 1144040757646032998) (lf 3959791659) (lf 3959791659)) (node (lf 8855446076609772716176) (lf 14765490236) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3424567) (lf 963870381587218476))) (node (node (node (lf 13624254603) (lf 8322236468) (lf 13624254603) (lf 13624254603)) (node (lf 32439015923739) (lf 6789077440436839301140) (lf 32439015923739) (lf 32439015923739)) (lf 13134568226422340206628) (lf 3506547)) (node (node (lf 3825410071) (lf 8855364999165921312826) (lf 3825410071) (lf 3825410071)) (node (lf 7896134315035445444742) (lf 87971265249306) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7584211023) (lf 100062269456389)) (node (node (lf 15100813457) (lf 8486511193479468286030) (lf 15100813457) (lf 15100813457)) (node (lf 12322920480632667160590) (lf 6789194543922755797030) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 140203773386943) (lf 126452897726554)) (node (node (lf 11879669927) (lf 87970325725196) (lf 11879669927) (lf 11879669927)) (node (lf 122610110881991) (lf 108864805060676) (lf 122610110881991) (lf 122610110881991)) (lf 3195205) (lf 102262903357484)))) (node (node (node (node (lf 1597579) (lf 117656066375724) (lf 1597579) (lf 1597579)) (node (lf 7583703057) (lf 999880490666328078) (lf 7583703057) (lf 7583703057)) (node (lf 15101272217) (lf 14899871824) (lf 15101272217) (lf 15101272217)) (lf 3408215)) (node (node (lf 2214731791) (lf 918834386253217846) (lf 2214731791) (lf 2214731791)) (node (lf 68723570860077) (lf 999907978860085268) (lf 68723570860077) (lf 68723570860077)) (lf 13282160193960348811304) (lf 100064618266629)) (node (node (lf 6107127819) (lf 8855473085556978401338) (lf 6107127819) (lf 6107127819)) (node (lf 14564270277) (lf 90170691190816) (lf 14564270277) (lf 14564270277)) (lf 132507192074449) (lf 102262903357445)) (node (node (lf 15503532199) (lf 1035951066443415642) (lf 15503532199) (lf 15503532199)) (node (lf 62127843434573) (lf 14765391920) (lf 62127843434573) (lf 62127843434573)) (lf 3244301) (lf 1080990363332509798))) (node (node (node (lf 581639) (lf 1080990361923141676) (lf 581639) (lf 581639)) (node (lf 31339638464533) (lf 7674566188674247294990) (lf 31339638464533) (lf 31339638464533)) (lf 1144037465621446862) (lf 3490145)) (node (node (lf 11879587985) (lf 1035927976699183158) (lf 11879587985) (lf 11879587985)) (node (lf 175925887434784) (lf 999887088273063958) (lf 175925887434784) (lf 175925887434784)) (lf 909387) (lf 131950321729580)) (node (node (lf 12684894357) (lf 8855401037858544992332) (lf 12684894357) (lf 12684894357)) (node (lf 13893197963) (lf 999906880153747488) (lf 13893197963) (lf 13893197963)) (lf 13651140118577370775602) (lf 1144026464598868044)) (node (node (lf 7046897705) (lf 1144037459110953056) (lf 7046897705) (lf 7046897705)) (node (lf 123709085556937) (lf 999906882032795708) (lf 123709085556937) (lf 123709085556937)) (lf 3260709) (lf 102258474123308))) (node (node (node (lf 1384601) (lf 1144016568389681204) (lf 1384601) (lf 1384601)) (node (lf 104465954168982) (lf 990899679691046926) (lf 104465954168982) (lf 104465954168982)) (lf 123709622460577) (lf 3391851)) (node (node (lf 1237015) (lf 7600977394952135344186) (lf 1237015) (lf 1237015)) (node (lf 112163408068740) (lf 990906277297782806) (lf 112163408068740) (lf 112163408068740)) (lf 7584194637) (lf 8926494772)) (node (node (lf 2214780943) (lf 1080976069077368908) (lf 2214780943) (lf 2214780943)) (node (lf 130306960629957) (lf 8560036937906308562980) (lf 130306960629957) (lf 130306960629957)) (lf 208915598884972) (lf 1035945571099918422)) (node (node (lf 1400971) (lf 122058139525176) (lf 1400971) (lf 1400971)) (node (lf 6107586627) (lf 122058945577028) (lf 6107586627) (lf 6107586627)) (lf 3391803) (lf 1035927976698888236))) (node (node (node (lf 11476885643) (lf 1144037459110920244) (lf 11476885643) (lf 11476885643)) (node (lf 94905178115550791936065562) (lf 6936696429023057936404) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 57731273252903) (lf 3187075)) (node (node (lf 5972893717) (lf 8486466146488078221370) (lf 5972893717) (lf 5972893717)) (node (lf 1646665) (lf 999900282681229338) (lf 1646665) (lf 1646665)) (lf 16175194343) (lf 1080963973643681797)) (node (node (lf 3422871587) (lf 113258019979342) (lf 3422871587) (lf 3422871587)) (node (lf 122609573945543) (lf 101166210285606) (lf 122609573945543) (lf 122609573945543)) (lf 140203706269886) (lf 8322236423)) (node (node (lf 11879637135) (lf 96766418878476) (lf 11879637135) (lf 11879637135)) (node (lf 122060287959238) (lf 114362363281476) (lf 122060287959238) (lf 122060287959238)) (lf 3375437) (lf 112156226453548))))) (node (node (node (node (node (lf 90119) (lf 1144026463994478636) (lf 90119) (lf 90119)) (node (lf 12819193999) (lf 936853185493598220) (lf 12819193999) (lf 12819193999)) (node (lf 1777753) (lf 14899773508) (lf 1777753) (lf 1777753)) (lf 3457359)) (node (node (lf 9887797121270329483268) (lf 131949717749812) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015911211163) (lf 855774099086278676) (lf 105015911211163) (lf 105015911211163)) (lf 128108608413863) (lf 3441021)) (node (node (lf 10805780631) (lf 102261293006906) (lf 10805780631) (lf 10805780631)) (node (lf 5436416069) (lf 990899680496353306) (lf 5436416069) (lf 5436416069)) (lf 16040911055) (lf 100064484622390)) (node (node (lf 55528894308389) (lf 1008923970718351446) (lf 55528894308389) (lf 55528894308389)) (node (lf 131405666967695) (lf 8560118009296671146032) (lf 131405666967695) (lf 131405666967695)) (lf 3514795) (lf 1035951068658057312))) (node (node (node (lf 106501) (lf 131948912263212) (lf 106501) (lf 106501)) (node (lf 3691421747) (lf 990874390923231246) (lf 3691421747) (lf 3691421747)) (node (lf 12765696388194831515674) (lf 1818844) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227993)) (node (node (lf 5435957261) (lf 927841585507975222) (lf 5435957261) (lf 5435957261)) (node (lf 1548474) (lf 14765162516) (lf 1548474) (lf 1548474)) (lf 15638257865) (lf 102258474057733)) (node (node (lf 10805797013) (lf 1144016568390221882) (lf 10805797013) (lf 10805797013)) (node (lf 8560262142083443769540) (lf 6936804522011184791584) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1085498367919587536) (lf 1144016568389681159)) (node (node (lf 8486322021408760414342) (lf 131948912345178) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750395921) (lf 1044939579503476792) (lf 53331750395921) (lf 53331750395921)) (lf 3195157) (lf 126452897906790))) (node (node (node (lf 79791760605869320014184452) (lf 139646433460268) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11363464594523139899412) (lf 7305658328797149446158) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 193520556769312) (lf 3457381)) (node (node (lf 1812111379) (lf 8855446061760190873654) (lf 1812111379) (lf 1812111379)) (node (lf 97322144410151951708749891) (lf 101165136543766) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 109412288176133264657432618) (lf 9060712492)) (node (node (lf 12684796045) (lf 1080976068271882316) (lf 12684796045) (lf 12684796045)) (node (lf 12249124497688531386436) (lf 108862389141536) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7986798647) (lf 1035941173053407310)) (node (node (lf 12416524453) (lf 126452159529060) (lf 12416524453) (lf 12416524453)) (node (lf 132506252353737) (lf 8560226102284798001212) (lf 132506252353737) (lf 132506252353737)) (lf 3522861) (lf 123151745187884))) (node (node (node (lf 1006739467) (lf 1144026463994478644) (lf 1006739467) (lf 1006739467)) (node (lf 3825655849) (lf 999917874062229518) (lf 3825655849) (lf 3825655849)) (lf 1013431976446263456) (lf 3408241)) (node (node (lf 963853893275631750) (lf 8486421110491804434490) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 98530627489893313900199942) (lf 14765178902) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8389501005) (lf 918834388602028086)) (node (node (lf 1318945) (lf 1008919572671840334) (lf 1318945) (lf 1318945)) (node (lf 8707854109071898132620) (lf 7674692301558441803812) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 208915598770236) (lf 1144031962022789206)) (node (node (lf 33538393350157) (lf 7231790286609372577804) (lf 33538393350157) (lf 33538393350157)) (node (lf 1531272257321074708) (lf 122060287754328) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 3350935) (lf 927843783054671916)))) (node (node (node (node (lf 1204357) (lf 113256409186348) (lf 1204357) (lf 1204357)) (node (lf 1071953479747289230) (lf 108861046964236) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 6510288969) (lf 14899789894) (lf 6510288969) (lf 6510288969)) (lf 3260753)) (node (node (lf 5301739535) (lf 837769592960401462) (lf 5301739535) (lf 5301739535)) (node (lf 104466155389082) (lf 101165002326036) (lf 104466155389082) (lf 104466155389082)) (lf 130857387475110) (lf 3359103)) (node (node (lf 12416393365) (lf 1144016568389943354) (lf 12416393365) (lf 12416393365)) (node (lf 7047094345) (lf 122060555894810) (lf 7047094345) (lf 7047094345)) (lf 1958095) (lf 927843786745823290)) (node (node (lf 92370051022980) (lf 1008923972597448790) (lf 92370051022980) (lf 92370051022980)) (node (lf 8191291231262545068174) (lf 120959031181360) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3211529) (lf 131950321729636))) (node (node (node (lf 1155205) (lf 1080987063388209196) (lf 1155205) (lf 1155205)) (node (lf 3959840803) (lf 855768601125404686) (lf 3959840803) (lf 3959840803)) (lf 123710025162959) (lf 3440987)) (node (node (lf 9731956877) (lf 963870381855916086) (lf 9731956877) (lf 9731956877)) (node (lf 17114325175) (lf 990876590483390486) (lf 17114325175) (lf 17114325175)) (lf 1080992019110232232) (lf 113254932512773)) (node (node (lf 10403094669) (lf 8486430127586663841868) (lf 10403094669) (lf 10403094669)) (node (lf 6107553867) (lf 103364830920736) (lf 6107553867) (lf 6107553867)) (lf 1085498367650955440) (lf 112158508154885)) (node (node (lf 3825541159) (lf 126452159529050) (lf 3825541159) (lf 3825541159)) (node (lf 101553901350691461298454544) (lf 14765457464) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3211543) (lf 131950321827952))) (node (node (node (lf 1646727) (lf 1080963973643681844) (lf 1646727) (lf 1646727)) (node (lf 11437512781245968695318) (lf 101164599672846) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 123710025212065) (lf 3424615)) (node (node (lf 10403111059) (lf 100063880446006) (lf 10403111059) (lf 10403111059)) (node (lf 1613893) (lf 120959030968342) (lf 1613893) (lf 1613893)) (lf 1958091) (lf 139647037456428)) (node (node (lf 990879889287708812) (lf 1008918475039309900) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 121509793849541) (lf 114359947362336) (lf 121509793849541) (lf 121509793849541)) (lf 1777849) (lf 113258624155726)) (node (node (lf 15637881001) (lf 139646433460324) (lf 15637881001) (lf 15637881001)) (node (lf 8855378520966094717072) (lf 118759872987196) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3473717) (lf 837769590141796396))) (node (node (node (lf 9597722763) (lf 1008923970718318644) (lf 9597722763) (lf 9597722763)) (node (lf 12416639129) (lf 14899331086) (lf 12416639129) (lf 12416639129)) (lf 811075) (lf 3359091)) (node (node (lf 1253401) (lf 927843783860142138) (lf 1253401) (lf 1253401)) (node (lf 127008023060679) (lf 855771900465643546) (lf 127008023060679) (lf 127008023060679)) (lf 1957999) (lf 100064484343862)) (node (node (lf 6509830169) (lf 113258019897422) (lf 6509830169) (lf 6509830169)) (node (lf 61028331806735) (lf 12752027684) (lf 61028331806735) (lf 61028331806735)) (lf 210015244730486) (lf 9060515930)) (node (node (lf 90673421238059478307651596) (lf 855771899526119436) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12618104419557713788998) (lf 1818814) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3522881) (lf 102261292744748)))) (node (node (node (node (lf 1597575) (lf 117653784674348) (lf 1597575) (lf 1597575)) (node (lf 3288703017) (lf 14765096972) (lf 3288703017) (lf 3288703017)) (node (lf 14564384969) (lf 118761215164496) (lf 14564384969) (lf 14564384969)) (lf 3473749)) (node (node (lf 927820697673220230) (lf 7600977392753112088630) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8389107771) (lf 120959030951956) (lf 8389107771) (lf 8389107771)) (lf 62129454243881) (lf 3473791)) (node (node (lf 14564139161) (lf 9371954898024021098554) (lf 14564139161) (lf 14564139161)) (node (lf 14564270279) (lf 6789140497428692369440) (lf 14564270279) (lf 14564270279)) (lf 13577312605488510992464) (lf 102263507599418)) (node (node (lf 56628540137507) (lf 1080981566635507798) (lf 56628540137507) (lf 56628540137507)) (node (lf 8781650092016033906830) (lf 108863462883376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3326217) (lf 9060712548))) (node (node (node (lf 122887) (lf 131948912345132) (lf 122887) (lf 122887)) (node (lf 29140480991253) (lf 6493974567954688507918) (lf 29140480991253) (lf 29140480991253)) (lf 123160269340878) (lf 3318163)) (node (node (lf 10805715085) (lf 963870384137617462) (lf 10805715085) (lf 10805715085)) (node (lf 4094042145) (lf 6789122477532624715798) (lf 4094042145) (lf 4094042145)) (lf 892971) (lf 8926298156)) (node (node (lf 14832328845) (lf 963882476483821644) (lf 14832328845) (lf 14832328845)) (node (lf 13758980291) (lf 12751994912) (lf 13758980291) (lf 13758980291)) (lf 974899) (lf 1144026463994478597)) (node (node (lf 7046766629) (lf 139646433460314) (lf 7046766629) (lf 7046766629)) (node (lf 132505178595529) (lf 12752224316) (lf 132505178595529) (lf 132505178595529)) (lf 3440927) (lf 139646433460229))) (node (node (node (lf 1253521) (lf 102260621656116) (lf 1253521) (lf 1253521)) (node (lf 101717107859607) (lf 120959030902798) (lf 101717107859607) (lf 101717107859607)) (lf 123709890961617) (lf 3309929)) (node (node (lf 3556974613) (lf 1080963974449463350) (lf 3556974613) (lf 3556974613)) (node (lf 97926681079912863791333380) (lf 999906879482658838) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1941613) (lf 126452763508788)) (node (node (lf 990895282853150860) (lf 8855473095452583051340) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 130306960662733) (lf 14765260832) (lf 130306960662733) (lf 130306960662733)) (lf 1040507) (lf 1144027563506122759)) (node (node (lf 3020251147) (lf 1144046255204171888) (lf 3020251147) (lf 3020251147)) (node (lf 712787) (lf 14899707964) (lf 712787) (lf 712787)) (lf 3522871) (lf 100061598367788))) (node (node (node (lf 10403045515) (lf 139646433181748) (lf 10403045515) (lf 10403045515)) (node (lf 11585104750433446281258) (lf 999881590580625428) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 13134550210374361710628) (lf 3539315)) (node (node (lf 5972893719) (lf 927843786141843514) (lf 5972893719) (lf 5972893719)) (node (lf 8486430125394151096454) (lf 91269800181786) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8523735143) (lf 100064484425782)) (node (node (lf 123156108083344) (lf 8855446074954330406990) (lf 123156108083344) (lf 123156108083344)) (node (lf 114912858300615) (lf 8560081975002093977638) (lf 114912858300615) (lf 114912858300615)) (lf 17114710238) (lf 131950455947354)) (node (node (lf 12819243179) (lf 6936714439023520940044) (lf 12819243179) (lf 12819243179)) (node (lf 122610110881943) (lf 7969930296323065118788) (lf 122610110881943) (lf 122610110881943)) (lf 3162439) (lf 1144016568389681196)))) (node (node (node (node (lf 1335443) (lf 1144031961552699436) (lf 1335443) (lf 1335443)) (node (lf 11216124826914660876304) (lf 81373390077966) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1008925627905540248) (lf 127557308317776) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3424599)) (node (node (lf 3288473615) (lf 918834387863830582) (lf 3288473615) (lf 3288473615)) (node (lf 4094074925) (lf 108861583835156) (lf 4094074925) (lf 4094074925)) (lf 13282160193960214593576) (lf 9060712453)) (node (node (lf 6107389979) (lf 1035930177198932026) (lf 6107389979) (lf 6107389979)) (node (lf 15638012101) (lf 7305658338692754096160) (lf 15638012101) (lf 15638012101)) (lf 132507191877809) (lf 102263507877946)) (node (node (lf 127005875314855) (lf 1080987063388209242) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535523155985) (lf 14899609648) (lf 44535523155985) (lf 44535523155985)) (lf 3260685) (lf 1080990363466727526))) (node (node (node (lf 1171591) (lf 126452159529004) (lf 1171591) (lf 1171591)) (node (lf 33538661720085) (lf 990879888481452046) (lf 33538661720085) (lf 33538661720085)) (lf 139652943757518) (lf 3514795)) (node (node (lf 14027071633) (lf 1080963973643976758) (lf 14027071633) (lf 14027071633)) (node (lf 175925887369248) (lf 87970996813846) (lf 175925887369248) (lf 175925887369248)) (lf 909355) (lf 131950455947308)) (node (node (lf 14832378005) (lf 963882478765523020) (lf 14832378005) (lf 14832378005)) (node (lf 927853687049044106) (lf 8560172043696106668064) (lf 927853687049044106) (lf 927853687049044106)) (lf 8523800679) (lf 963883579015348302)) (node (node (lf 11342766245) (lf 1035951067919859808) (lf 11342766245) (lf 11342766245)) (node (lf 132505178579145) (lf 8560172059089269456956) (lf 132505178579145) (lf 132505178579145)) (lf 3162407) (lf 112155286732844))) (node (node (node (lf 1646745) (lf 927853678659469364) (lf 1646745) (lf 1646745)) (node (lf 101167352037526) (lf 999906878945787918) (lf 101167352037526) (lf 101167352037526)) (lf 1013431976714764496) (lf 3457387)) (node (node (lf 5838921751) (lf 7896125300132025040954) (lf 5838921751) (lf 5838921751)) (node (lf 112163609419908) (lf 999913476552523798) (lf 112163609419908) (lf 112163609419908)) (lf 7584194605) (lf 8321925127)) (node (node (lf 1812127759) (lf 9372026965513663807564) (lf 1812127759) (lf 1812127759)) (node (lf 121509793800333) (lf 96768029491236) (lf 121509793800333) (lf 121509793800333)) (lf 1711436586065690684) (lf 1080981567373705302)) (node (node (lf 12550758563) (lf 5903597691702104670220) (lf 12550758563) (lf 12550758563)) (node (lf 6107586579) (lf 13289111622) (lf 6107586579) (lf 6107586579)) (lf 3440955) (lf 1080963973643681836))) (node (node (node (lf 13624369291) (lf 126450683117620) (lf 13624369291) (lf 13624369291)) (node (lf 11585104749883086422042) (lf 990879888884105236) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 108203214782563847118798918) (lf 3219847)) (node (node (lf 3825475609) (lf 8855401027962940342330) (lf 3825475609) (lf 3825475609)) (node (lf 4899528773) (lf 999902481704517658) (lf 4899528773) (lf 4899528773)) (lf 17114734831) (lf 1080963975053443126)) (node (node (lf 11208532131) (lf 1035941172315209806) (lf 11208532131) (lf 11208532131)) (node (lf 131405666967751) (lf 7969840207837843128358) (lf 131405666967751) (lf 131405666967751)) (lf 3162371) (lf 9060712538)) (node (node (lf 12819243151) (lf 990895281510252556) (lf 12819243151) (lf 12819243151)) (node (lf 122060287959190) (lf 8560262135479863541828) (lf 122060287959190) (lf 122060287959190)) (lf 3457357) (lf 1008918473160097836))))) (node (node (node (node (node (lf 548875) (lf 963883575726948396) (lf 548875) (lf 548875)) (node (lf 12819161231) (lf 120959030886412) (lf 12819161231) (lf 12819161231)) (node (lf 6510288983) (lf 114362497499206) (lf 6510288983) (lf 6510288983)) (lf 3490127)) (node (node (lf 13758505101) (lf 1144046255204073524) (lf 13758505101) (lf 13758505101)) (node (lf 104466222637226) (lf 7231862348601457147924) (lf 104466222637226) (lf 104466222637226)) (lf 130857454854342) (lf 3473789)) (node (node (lf 12416393367) (lf 1035930175722438714) (lf 12416393367) (lf 12416393367)) (node (lf 5973286981) (lf 108861986488346) (lf 5973286981) (lf 5973286981)) (lf 1958119) (lf 100063880069127)) (node (node (lf 55528894341157) (lf 1080981565830021206) (lf 55528894341157) (lf 55528894341157)) (node (lf 122609439694991) (lf 101166881374256) (lf 122609439694991) (lf 122609439694991)) (lf 3547567) (lf 1080987064931844192))) (node (node (node (lf 172037) (lf 8322236460) (lf 172037) (lf 172037)) (node (lf 3959857203) (lf 999881590177972238) (lf 3959857203) (lf 3959857203)) (node (lf 12765696388194831515674) (lf 15571058792) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3277145)) (node (node (lf 3288604689) (lf 8855364996966898057270) (lf 3288604689) (lf 3288604689)) (node (lf 12819325111) (lf 14899380244) (lf 12819325111) (lf 12819325111)) (lf 15638257833) (lf 102263507337260)) (node (node (lf 10805797005) (lf 7896134317226884448332) (lf 10805797005) (lf 10805797005)) (node (lf 1663051) (lf 999900283083882528) (lf 1663051) (lf 1663051)) (lf 1085498367919587504) (lf 112159246467148)) (node (node (lf 1384489) (lf 8322318426) (lf 1384489) (lf 1384489)) (node (lf 62128917192721) (lf 12752191544) (lf 62128917192721) (lf 62128917192721)) (lf 3227925) (lf 1144040758115811430))) (node (node (node (lf 1187975) (lf 918834384642424884) (lf 1187975) (lf 1187975)) (node (lf 1499191) (lf 91268994875406) (lf 1499191) (lf 1499191)) (lf 193520556703776) (lf 3506533)) (node (node (lf 1812127763) (lf 1008906380411404342) (lf 1812127763) (lf 1812127763)) (node (lf 13356277955) (lf 990895282181341206) (lf 13356277955) (lf 13356277955)) (lf 1958125) (lf 139646432804869)) (node (node (lf 14832607381) (lf 112158508269644) (lf 14832607381) (lf 14832607381)) (node (lf 12249124496039062568972) (lf 990906277968871456) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7986667575) (lf 1080977169192976462)) (node (node (lf 15637749925) (lf 1144040757645852772) (lf 15637749925) (lf 15637749925)) (node (lf 132506252353681) (lf 114361826410556) (lf 132506252353681) (lf 132506252353681)) (lf 3309873) (lf 131948911951916))) (node (node (node (lf 1812045835) (lf 113258019799092) (lf 1812045835) (lf 1812045835)) (node (lf 3825655833) (lf 118756785979406) (lf 3825655833) (lf 3825655833)) (lf 1013430876934635680) (lf 3441009)) (node (node (lf 7896026202252887867526) (lf 8855355991966666555450) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 98531217821732469624815622) (lf 14899396630) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8389500973) (lf 927841587722567734)) (node (node (lf 270361) (lf 113256409284686) (lf 270361) (lf 270361)) (node (lf 8707854109071898083468) (lf 990895283120865316) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2089087) (lf 1144031962157006934)) (node (node (lf 33538124849165) (lf 990874390789013516) (lf 33538124849165) (lf 33538124849165)) (node (lf 186922480205844) (lf 14497071192) (lf 186922480205844) (lf 186922480205844)) (lf 3375425) (lf 963872580610506796)))) (node (node (node (node (lf 1138823) (lf 1080977167783411756) (lf 1138823) (lf 1138823)) (node (lf 1071961176731369614) (lf 114358605185036) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 6510288921) (lf 127556637229126) (lf 6510288921) (lf 6510288921)) (lf 3342673)) (node (node (lf 9961593089371192508422) (lf 8855274924974350483510) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1548349) (lf 990895282047123476) (lf 1548349) (lf 1548349)) (lf 1908841) (lf 3383707)) (node (node (lf 14563877013) (lf 8486511182484352008250) (lf 14563877013) (lf 14563877013)) (node (lf 7047159881) (lf 14765211674) (lf 7047159881) (lf 7047159881)) (lf 1974385) (lf 927843786880041018)) (node (node (lf 11074289796) (lf 9371954913417183887446) (lf 11074289796) (lf 11074289796)) (node (lf 8781587041621250719886) (lf 1044939578966605872) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3227913) (lf 8322318341))) (node (node (node (lf 1220741) (lf 123153624596524) (lf 1220741) (lf 1220741)) (node (lf 3959840787) (lf 7305604285601620901902) (lf 3959840787) (lf 3959840787)) (lf 140202833862871) (lf 3473755)) (node (node (lf 10805715087) (lf 963870382527004726) (lf 10805715087) (lf 10805715087)) (node (lf 139650796044470) (lf 999883789738131478) (lf 139650796044470) (lf 139650796044470)) (lf 909421) (lf 6040158213)) (node (node (lf 12684845205) (lf 8855365009061525962828) (lf 12684845205) (lf 12684845205)) (node (lf 6107521091) (lf 936853186835775520) (lf 6107521091) (lf 6107521091)) (lf 1085497268139327664) (lf 112159112527948)) (node (node (lf 7046766631) (lf 1144040757645852762) (lf 7046766631) (lf 7046766631)) (node (lf 101553901350691461164236816) (lf 14899675192) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3277079) (lf 131950456045680))) (node (node (node (lf 1187973) (lf 100063880069172) (lf 1187973) (lf 1187973)) (node (lf 11437512780695877238806) (lf 990895281644470286) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 123710025179345) (lf 3457383)) (node (node (lf 84672462880915) (lf 1144014369366769718) (lf 84672462880915) (lf 84672462880915)) (node (lf 6778560579) (lf 122058542596118) (lf 6778560579) (lf 6778560579)) (lf 1958059) (lf 100064484048948)) (node (node (lf 990895282853200020) (lf 9371954907919625748556) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 112713566560397) (lf 999917875270189088) (lf 112713566560397) (lf 112713566560397)) (lf 15638143161) (lf 113258758373454)) (node (node (lf 1400875) (lf 1080990362728530022) (lf 1400875) (lf 1400875)) (node (lf 8855446076609906966672) (lf 122060556173372) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3522869) (lf 918834384642424876))) (node (node (node (lf 10403029131) (lf 117656066375732) (lf 10403029131) (lf 10403029131)) (node (lf 101717040758936) (lf 127552879132686) (lf 101717040758936) (lf 101717040758936)) (lf 57731139018789) (lf 3391859)) (node (node (lf 1677910037) (lf 8265069188806141919290) (lf 1677910037) (lf 1677910037)) (node (lf 127008023044291) (lf 990879889286758426) (lf 127008023044291) (lf 127008023044291)) (lf 7584211047) (lf 1008906381015384118)) (node (node (lf 6509830161) (lf 1144027563506221134) (lf 6509830161) (lf 6509830161)) (node (lf 12322920481182758551622) (lf 990899681167441956) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 210015244730478) (lf 126450683035653)) (node (node (lf 90673421238057828838834188) (lf 7674566187574735667212) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12618104419557713788950) (lf 999907982081310788) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3547567) (lf 1035930175722176556)))) (node (node (node (node (lf 1204363) (lf 1008923970718318636) (lf 1204363) (lf 1204363)) (node (lf 3288702993) (lf 14899314700) (lf 3288702993) (lf 3288702993)) (node (lf 14564384921) (lf 122060556337232) (lf 14564384921) (lf 14564384921)) (lf 3490133)) (node (node (lf 1187857) (lf 7896125297933001785398) (lf 1187857) (lf 1187857)) (node (lf 33539064504365) (lf 122058542579732) (lf 33539064504365) (lf 33539064504365)) (lf 108807456308923179341512744) (lf 3506559)) (node (node (lf 1269787) (lf 1035930175722520634) (lf 1269787) (lf 1269787)) (node (lf 15638012103) (lf 6936714450018637217824) (lf 15638012103) (lf 15638012103)) (lf 13577312605488510992432) (lf 1008908580038639674)) (node (node (lf 10846928731713944436742) (lf 9372026971011221946454) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1712209) (lf 114361021104176) (lf 1712209) (lf 1712209)) (lf 3178765) (lf 139646903238756))) (node (node (node (lf 188423) (lf 8322318380) (lf 188423) (lf 188423)) (node (lf 33538930286629) (lf 6936696425724523053070) (lf 33538930286629) (lf 33538930286629)) (lf 139653010940118) (lf 3375457)) (node (node (lf 11879456909) (lf 1008906378532306998) (lf 11879456909) (lf 11879456909)) (node (lf 3825606689) (lf 855771900197208086) (lf 3825606689) (lf 3825606689)) (lf 909411) (lf 126450682658821)) (node (node (lf 14832607387) (lf 8265105227498765598796) (lf 14832607387) (lf 14832607387)) (node (lf 13758980235) (lf 7674728328156437577760) (lf 13758980235) (lf 13758980235)) (lf 811059) (lf 1144026464464650316)) (node (node (lf 3825606697) (lf 1035951066443448416) (lf 3825606697) (lf 3825606697)) (node (lf 132506252353743) (lf 7674728343549600366652) (lf 132506252353743) (lf 132506252353743)) (lf 3490079) (lf 139646903238780))) (node (node (node (lf 1384593) (lf 1080966172666970164) (lf 1384593) (lf 1384593)) (node (lf 105015642742935) (lf 122058542530574) (lf 105015642742935) (lf 105015642742935)) (lf 123709890961569) (lf 3342697)) (node (node (lf 10182836929063844724740) (lf 9372026953419035902006) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 918844288368394372) (lf 999907978994302998) (lf 918844288368394372) (lf 918844288368394372)) (lf 7584194661) (lf 131950321729588)) (node (node (lf 2214813719) (lf 1035940072803582028) (lf 2214813719) (lf 2214813719)) (node (lf 121510062301325) (lf 14899478560) (lf 121510062301325) (lf 121510062301325)) (lf 1007707) (lf 1144027564110495822)) (node (node (lf 1400995) (lf 11811971120) (lf 1400995) (lf 1400995)) (node (lf 745555) (lf 127555966140476) (lf 745555) (lf 745555)) (lf 3277113) (lf 1008906378532012076))) (node (node (node (lf 11476787339) (lf 1080987063388209204) (lf 11476787339) (lf 11476787339)) (node (lf 11585104750433446281242) (lf 6051252713483388846100) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 13134568224772871192612) (lf 3252619)) (node (node (lf 2214797333) (lf 9371873833230728282170) (lf 2214797333) (lf 2214797333)) (node (lf 8486466154191170060422) (lf 96767358402586) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449927759) (lf 100062269456391)) (node (node (lf 1335331) (lf 1008919574550937678) (lf 1335331) (lf 1335331)) (node (lf 122609573945547) (lf 96768163708966) (lf 122609573945547) (lf 122609573945547)) (lf 17114710206) (lf 8322236421)) (node (node (lf 11879669903) (lf 90169349013516) (lf 11879669903) (lf 11879669903)) (node (lf 119311441649815) (lf 999913479639531588) (lf 119311441649815) (lf 119311441649815)) (lf 3211591) (lf 927853678659469356)))) (node (node (node (node (lf 1597587) (lf 123151745499180) (lf 1597587) (lf 1597587)) (node (lf 16174686377) (lf 6493929531958414721038) (lf 16174686377) (lf 16174686377)) (node (lf 1558312547387064394) (lf 122060556402776) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3473751)) (node (node (lf 5435957263) (lf 9371864823832450269238) (lf 5435957263) (lf 5435957263)) (node (lf 8389107765) (lf 999913476418306068) (lf 8389107765) (lf 8389107765)) (lf 16175145191) (lf 8925904940)) (node (node (lf 12550627475) (lf 9371981919621785370682) (lf 12550627475) (lf 12550627475)) (node (lf 14564335817) (lf 91270202834976) (lf 14564335817) (lf 14564335817)) (lf 132507057856721) (lf 102262903357447)) (node (node (lf 12282290339) (lf 123153624596570) (lf 12282290339) (lf 12282290339)) (node (lf 62128917192783) (lf 127555160834096) (lf 62128917192783) (lf 62128917192783)) (lf 3162383) (lf 126452159528965))) (node (node (node (lf 1237127) (lf 1144040757645852716) (lf 1237127) (lf 1237127)) (node (lf 11363464596172608782372) (lf 999887087736193038) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1843297) (lf 3375461)) (node (node (lf 14027202705) (lf 100063880364086) (lf 14027202705) (lf 14027202705)) (node (lf 1441184869865881632) (lf 7305658333195195957270) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 811083) (lf 8321859589)) (node (node (lf 12684894349) (lf 9371909871923351961676) (lf 12684894349) (lf 12684894349)) (node (lf 1679437) (lf 107762877497376) (lf 1679437) (lf 1679437)) (lf 8523800663) (lf 113258758094926)) (node (node (lf 12416524455) (lf 1080987064193646688) (lf 12416524455) (lf 12416524455)) (node (lf 132506252353741) (lf 107764756545596) (lf 132506252353741) (lf 132506252353741)) (lf 3309863) (lf 113254932578348))) (node (node (node (lf 1646761) (lf 963882476215304244) (lf 1646761) (lf 1646761)) (node (lf 104465886920854) (lf 107761669537806) (lf 104465886920854) (lf 104465886920854)) (lf 8302034753247350751392) (lf 3506539)) (node (node (lf 84023517546404981246148614) (lf 918836584605384762) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1630279) (lf 114359276273686) (lf 1630279) (lf 1630279)) (lf 8389501029) (lf 9060712500)) (node (node (lf 157232310468630) (lf 1144026463994871884) (lf 157232310468630) (lf 157232310468630)) (node (lf 8707854109071898132676) (lf 855785095276462116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 208915598884924) (lf 117656066375685)) (node (node (lf 33538124898317) (lf 7674485122781442850828) (lf 33538124898317) (lf 33538124898317)) (node (lf 5570600981) (lf 120960239255632) (lf 5570600981) (lf 5570600981)) (lf 3473723) (lf 100063880069164))) (node (node (node (lf 1155085) (lf 8322318388) (lf 1155085) (lf 1155085)) (node (lf 105016045559979) (lf 999887088138846228) (lf 105016045559979) (lf 105016045559979)) (lf 108203214782563847118798886) (lf 3375485)) (node (node (lf 5972959257) (lf 963872583160873018) (lf 5972959257) (lf 5972959257)) (node (lf 5436416071) (lf 103364428267546) (lf 5436416071) (lf 5436416071)) (lf 16175194319) (lf 1080963973643681799)) (node (node (lf 93469629776035) (lf 1080977168588996686) (lf 93469629776035) (lf 93469629776035)) (node (lf 114912858267791) (lf 103365233573926) (lf 114912858267791) (lf 114912858267791)) (lf 3195139) (lf 139646433181701)) (node (node (lf 16040583345) (lf 999902480764993548) (lf 16040583345) (lf 16040583345)) (node (lf 118761685827734) (lf 118760409858116) (lf 118761685827734) (lf 118761685827734)) (lf 3490125) (lf 112156897542188))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 113255738097708) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040583311) (lf 12751831052) (lf 16040583311) (lf 16040583311)) (node (lf 5973401625) (lf 999917877820325958) (lf 5973401625) (lf 5973401625)) (lf 3211601)) (node (node (lf 918813498284261508) (lf 139646433460276) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 104466222637210) (lf 6936723450620822208532) (lf 104466222637210) (lf 104466222637210)) (lf 130857454854310) (lf 3506557)) (node (node (lf 14563877015) (lf 1080966172667232314) (lf 14563877015) (lf 14563877015)) (node (lf 7047028805) (lf 990906277566218266) (lf 7047028805) (lf 7047028805)) (lf 17114718415) (lf 100064618840118)) (node (node (lf 88253503491431971867082756) (lf 117656066408534) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 122609439662223) (lf 103365904662576) (lf 122609439662223) (lf 122609439662223)) (lf 3383707) (lf 123154363023456))) (node (node (node (lf 303109) (lf 139646433181740) (lf 303109) (lf 303109)) (node (lf 3557187619) (lf 82472901722126) (lf 3557187619) (lf 3557187619)) (node (lf 15101305037) (lf 15571075176) (lf 15101305037) (lf 15101305037)) (lf 3359067)) (node (node (lf 5436088337) (lf 927841587118587958) (lf 5436088337) (lf 5436088337)) (node (lf 140200551866551) (lf 6493947550754970746902) (lf 140200551866551) (lf 140200551866551)) (lf 16175145161) (lf 102258474057735)) (node (node (lf 12684894363) (lf 8265069198701746569292) (lf 12684894363) (lf 12684894363)) (node (lf 5302231115) (lf 101165807632416) (lf 5302231115) (lf 5302231115)) (lf 8892402629997261095088) (lf 1008918475777507404)) (node (node (lf 2751782949) (lf 139646433263706) (lf 2751782949) (lf 2751782949)) (node (lf 101553310987325458780586000) (lf 114361557975096) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3277077) (lf 1144040758250029158))) (node (node (node (lf 1253511) (lf 100061598367796) (lf 1253511) (lf 1253511)) (node (lf 31339772698647) (lf 96766553096206) (lf 31339772698647) (lf 31339772698647)) (lf 123710025212121) (lf 3359079)) (node (node (lf 10134659219) (lf 1035927976699265078) (lf 10134659219) (lf 10134659219)) (node (lf 13624713411) (lf 999902481436082198) (lf 13624713411) (lf 13624713411)) (lf 1941707) (lf 139646903238700)) (node (node (lf 14832607373) (lf 1144026463994593356) (lf 14832607373) (lf 14832607373)) (node (lf 121510062301387) (lf 999913477223612448) (lf 121510062301387) (lf 121510062301387)) (lf 1908953) (lf 1080977169327194190)) (node (node (lf 12416589993) (lf 131949717749860) (lf 12416589993) (lf 12416589993)) (node (lf 8855446076609906966728) (lf 990910677894496316) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3375413) (lf 8321925164))) (node (node (node (lf 2885787659) (lf 1144027563506122804) (lf 2885787659) (lf 2885787659)) (node (lf 11511025036863824265240) (lf 122060555796494) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 827491) (lf 3457393)) (node (node (lf 963870386017198214) (lf 918836586887086138) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 118211393167559) (lf 127553416003606) (lf 118211393167559) (lf 118211393167559)) (lf 7315497005) (lf 927841587856785462)) (node (node (lf 270353) (lf 1035941170838716494) (lf 270353) (lf 270353)) (node (lf 1695823) (lf 103365099356196) (lf 1695823) (lf 1695823)) (lf 1720444884832141422) (lf 123154228576346)) (node (node (lf 90671650296583557193433100) (lf 990876589812301836) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1761367) (lf 14899970238) (lf 1761367) (lf 1761367)) (lf 3408193) (lf 102260621656108)))) (node (node (node (node (lf 1204359) (lf 113258019799084) (lf 1204359) (lf 1204359)) (node (lf 1071961176328683662) (lf 118756651761676) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 12691792317210438467608) (lf 999917878491414608) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3375445)) (node (node (lf 13892722831) (lf 837769594571014198) (lf 13892722831) (lf 13892722831)) (node (lf 4094124085) (lf 999902481301864468) (lf 4094124085) (lf 4094124085)) (lf 62129454243941) (lf 3408255)) (node (node (lf 12416458905) (lf 8855446063959214129210) (lf 12416458905) (lf 12416458905)) (node (lf 13490512069) (lf 14899429402) (lf 13490512069) (lf 13490512069)) (lf 62129856716849) (lf 963872583899070522)) (node (node (lf 11275640964) (lf 117656066490454) (lf 11275640964) (lf 11275640964)) (node (lf 8781650092566125297806) (lf 12752126000) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3260681) (lf 8926494820))) (node (node (node (lf 1351813) (lf 1144037459110920236) (lf 1351813) (lf 1351813)) (node (lf 31339638579237) (lf 990876589946519566) (lf 31339638579237) (lf 31339638579237)) (lf 140202833862863) (lf 3490139)) (node (node (lf 11879456911) (lf 8486466144289054965814) (lf 11879456911) (lf 11879456911)) (node (lf 4094107697) (lf 84672461881366) (lf 4094107697) (lf 4094107697)) (lf 893027) (lf 6040158215)) (node (node (lf 14832328853) (lf 927853681746493516) (lf 14832328853) (lf 14832328853)) (node (lf 6107521035) (lf 120959031050272) (lf 6107521035) (lf 6107521035)) (lf 974947) (lf 112158508154887)) (node (node (lf 3288670245) (lf 131949717749850) (lf 3288670245) (lf 3288670245)) (node (lf 123709085573325) (lf 120959031279676) (lf 123709085573325) (lf 123709085573325)) (lf 3326231) (lf 1144046255673950320))) (node (node (node (lf 1253509) (lf 918836583665713204) (lf 1253509) (lf 1253509)) (node (lf 105015777091751) (lf 999902480899211278) (lf 105015777091751) (lf 105015777091751)) (lf 123710025179297) (lf 3506535)) (node (node (lf 1220629) (lf 8855473083357955145782) (lf 1220629) (lf 1220629)) (node (lf 6778593349) (lf 12751912982) (lf 6778593349) (lf 6778593349)) (lf 1663147) (lf 8926298164)) (node (node (lf 990895282853200012) (lf 112158508351564) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 121510062301381) (lf 118757993938976) (lf 121510062301381) (lf 121510062301381)) (lf 15571026104) (lf 1144027563506122757)) (node (node (lf 3020251171) (lf 9372026979807314968678) (lf 3020251171) (lf 3020251171)) (node (lf 8855446076609906933904) (lf 1044956072446328892) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3408183) (lf 927841584031383596))) (node (node (node (lf 11476770955) (lf 123151745499188) (lf 11476770955) (lf 11476770955)) (node (lf 1531963) (lf 5903633724897170210836) (lf 1531963) (lf 1531963)) (lf 13134568226422340206660) (lf 3424627)) (node (node (lf 2214797335) (lf 8486430117691059191866) (lf 2214797335) (lf 2214797335)) (node (lf 127008023109831) (lf 999887088541499418) (lf 127008023109831) (lf 127008023109831)) (lf 8523751535) (lf 1008906381149601846)) (node (node (lf 15100813465) (lf 1008919572940324942) (lf 15100813465) (lf 15100813465)) (node (lf 12322920481182758551566) (lf 107763145932836) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 1720444884832141422) (lf 126452763508826)) (node (node (lf 90673421238059478307602444) (lf 990879888347234316) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12618104419007622332438) (lf 8560181070686570725444) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3457347) (lf 1080966172666970156)))) (node (node (node (node (lf 1335435) (lf 117654455762988) (lf 1335435) (lf 1335435)) (node (lf 7583703085) (lf 127552744914956) (lf 7583703085) (lf 7583703085)) (node (lf 15101272265) (lf 14765654096) (lf 15101272265) (lf 15101272265)) (lf 3359063)) (node (node (lf 1140973581) (lf 918834385582129206) (lf 1140973581) (lf 1140973581)) (node (lf 68723570860085) (lf 12751896596) (lf 68723570860085) (lf 68723570860085)) (lf 13282128667113555558440) (lf 3539327)) (node (node (lf 6107127827) (lf 102262903701562) (lf 6107127827) (lf 6107127827)) (node (lf 14027399365) (lf 855774099891585056) (lf 14027399365) (lf 14027399365)) (lf 13577312605488510795824) (lf 1080966174210916410)) (node (node (lf 10847144912192706764806) (lf 1144031961553010774) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 53331750412365) (lf 118759067680816) (lf 53331750412365) (lf 53331750412365)) (lf 3195149) (lf 139647037456484))) (node (node (node (lf 319495) (lf 139646433263660) (lf 319495) (lf 319495)) (node (lf 33538930286613) (lf 855771899660337166) (lf 33538930286613) (lf 33538930286613)) (lf 139653010940110) (lf 3408225)) (node (node (lf 14026940557) (lf 100062269751350) (lf 14026940557) (lf 14026940557)) (node (lf 175925887434800) (lf 990879889018322966) (lf 175925887434800) (lf 175925887434800)) (lf 1007727) (lf 126452763508780)) (node (node (lf 10805747853) (lf 8486466156383682871372) (lf 10805747853) (lf 10805747853)) (node (lf 13893198019) (lf 990899680899006496) (lf 13893198019) (lf 13893198019)) (lf 679987) (lf 1144026463994478599)) (node (node (lf 7046832169) (lf 123153624629344) (lf 7046832169) (lf 7046832169)) (node (lf 132505178595473) (lf 990899682778054716) (lf 132505178595473) (lf 132505178595473)) (lf 3522847) (lf 139647037456508))) (node (node (node (lf 1646737) (lf 102262903357492) (lf 1646737) (lf 1646737)) (node (lf 104465954168998) (lf 12751847438) (lf 104465954168998) (lf 104465954168998)) (lf 123709890896033) (lf 3359083)) (node (node (lf 83572884127876) (lf 1144014369366966326) (lf 83572884127876) (lf 83572884127876)) (node (lf 109964384813188) (lf 108861718052886) (lf 109964384813188) (lf 109964384813188)) (lf 8389533805) (lf 8321925125)) (node (node (lf 2214813711) (lf 9371981929517390020684) (lf 2214813711) (lf 2214813711)) (node (lf 130306155323533) (lf 127554087092256) (lf 130306155323533) (lf 130306155323533)) (lf 1007675) (lf 117656670388310)) (node (node (lf 1532075) (lf 11812167728) (lf 1532075) (lf 1532075)) (node (lf 6107619411) (lf 120959433949252) (lf 6107619411) (lf 6107619411)) (lf 3359035) (lf 100062269456428))) (node (node (node (lf 13624270987) (lf 123153624596532) (lf 13624270987) (lf 13624270987)) (node (lf 11585104750433446215706) (lf 6789122476433113088020) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 1892455) (lf 3449251)) (node (node (lf 3825410069) (lf 963872580879171642) (lf 3825410069) (lf 3825410069)) (node (lf 8486466157489704943750) (lf 6936804518712649908250) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8523735119) (lf 1035927978913873974)) (node (node (lf 2617548835) (lf 9371954909019137376334) (lf 2617548835) (lf 2617548835)) (node (lf 114912858300559) (lf 8560118003799113007142) (lf 114912858300559) (lf 114912858300559)) (lf 17114579134) (lf 8926494810)) (node (node (lf 12819243175) (lf 7674638245168773726220) (lf 12819243175) (lf 12819243175)) (node (lf 122609976533143) (lf 8560226106682844512324) (lf 122609976533143) (lf 122609976533143)) (lf 3342663) (lf 963882476215304236)))) (node (node (node (node (lf 1597603) (lf 6711623724) (lf 1597603) (lf 1597603)) (node (lf 16174686353) (lf 855766402102116366) (lf 16174686353) (lf 16174686353)) (node (lf 1558312547387064346) (lf 14765719640) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3490135)) (node (node (lf 2214731789) (lf 927841584836886582) (lf 2214731789) (lf 2214731789)) (node (lf 8389107757) (lf 118757188632596) (lf 8389107757) (lf 8389107757)) (lf 132506789404873) (lf 100064484048940)) (node (node (lf 12550627467) (lf 1080966173472718906) (lf 12550627467) (lf 12550627467)) (node (lf 15638077641) (lf 7674638256163890004000) (lf 15638077641) (lf 15638077641)) (lf 132507057660081) (lf 102263642095674)) (node (node (lf 15503515811) (lf 1144037459110920282) (lf 15503515811) (lf 15503515811)) (node (lf 53331750412305) (lf 103366441533496) (lf 53331750412305) (lf 53331750412305)) (lf 3244303) (lf 126452763689062))) (node (node (node (lf 1368199) (lf 131949717749804) (lf 1368199) (lf 1368199)) (node (lf 11363464596172608782356) (lf 87970459942926) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 53332287299617) (lf 3391845)) (node (node (lf 1204243) (lf 1144014369366687798) (lf 1204243) (lf 1204243)) (node (lf 1597507) (lf 96767089967126) (lf 1597507) (lf 1597507)) (lf 811051) (lf 8926494764)) (node (node (lf 14832377997) (lf 1008918473160212556) (lf 14832377997) (lf 14832377997)) (node (lf 44535388921869) (lf 990900780410650656) (lf 44535388921869) (lf 44535388921869)) (lf 8523800631) (lf 1008919575289135182)) (node (node (lf 15637749927) (lf 9372026976508780085344) (lf 15637749927) (lf 15637749927)) (node (lf 123709085556881) (lf 108864268189756) (lf 123709085556881) (lf 123709085556881)) (lf 3375405) (lf 117653515960364))) (node (node (node (lf 7379454317793767374980) (lf 112156226453556) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1515577) (lf 108861181181966) (lf 1515577) (lf 1515577)) (lf 1013431976714764448) (lf 3285391)) (node (node (lf 118209782161559) (lf 8265060181606887161914) (lf 118209782161559) (lf 118209782161559)) (node (lf 56630151012419) (lf 999917874599100438) (lf 56630151012419) (lf 56630151012419)) (lf 7315693645) (lf 139646903238708)) (node (node (lf 157232310468622) (lf 963883575995449422) (lf 157232310468622) (lf 157232310468622)) (node (lf 8117504253868195217548) (lf 7231952429390097743908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1711436586065690684) (lf 117656670666838)) (node (node (lf 33538393350181) (lf 78074720927756) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973254165) (lf 13960200272) (lf 5973254165) (lf 5973254165)) (lf 3506491) (lf 1144014369366392876))) (node (node (node (lf 9887652990688889487364) (lf 126452159529012) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105016045559963) (lf 87970862596116) (lf 105016045559963) (lf 105016045559963)) (lf 108202919607636519910162470) (lf 3391869)) (node (node (lf 5973155865) (lf 9371909862027747311674) (lf 5973155865) (lf 5973155865)) (node (lf 5973286983) (lf 120959031001114) (lf 5973286983) (lf 5973286983)) (lf 1974511) (lf 1080963975187660854)) (node (node (lf 29140078338083) (lf 9372026966613175435342) (lf 29140078338083) (lf 29140078338083)) (node (lf 131406606508239) (lf 12752044070) (lf 131406606508239) (lf 131406606508239)) (lf 3227907) (lf 139646903238746)) (node (node (lf 16040468623) (lf 8560136003903971360780) (lf 16040468623) (lf 16040468623)) (node (lf 999917878962077846) (lf 122060556238916) (lf 999917878962077846) (lf 999917878962077846)) (lf 3408207) (lf 1080976068271767596))))))
set_option maxRecDepth 524288 in
private def p20166 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x339e27e849d19cd353e02083fe9a9b119c23489c29a972eb415a8b549a9314ec29e899099b709ac66d4d11882e34426a3c4fd06620e3a66dc26900bd2a76024801103152a6654e8a1906d22a62576c03d007e097251dcaed156e056c51d4cd189fa0ec4294467f99b619fa345c5510d15175e66885d69a8b13742adc5510ab51a9614f82930d49350e224814a9a83172c2e0c6690b8134fe1958c309a7b30dc15c4d3b89ba329a2aec5510ab934e624e8d1e9a6f13946534d35853a329a699c2a71a4131a61eb841e8d17156c634868a8c0719a43014d318bce0aea697c169057134b6016802b001600240908148994f1544653855a8c87061427084670536088c1308471047a190c33485ca8493088c13082489a5713342944c5d98ba14e2694c42b08c5343668680429a4f075c152828a9a4b07d40fd828a9a47010c686808296df0b445b74d2189f615d268fc4f9090d189e313868d0c6a110268ec4371a3705a45aa4d198cd2190a68bc4f308f5163633a858d00850eae1d58cfb99f6010a68ac6410cee1a0a689c10500bd16a633c85a89a23106402f4d01821e3402336c6810cda14e22d1c67b0b45343e021807f1a1b165c2c54d0b878a017a684c53b0a86235a2e8c6770ba1341e21481528cdf19dc33785388b3b19e42ce4d0583a20a446394d038a820fac30e847a8c0f181c2cbc67b0b2d340605c805e99ff0a7c14986a899fb0b2c1f04cfb99f61632311c62319f719d43044cf9986e0ada317c53d07ae107c317863b0bbe1a5413b84bb0add33de27f820c99eb03c407f83ec996732cc618442584ee33c42124cf384ba095c065810501c5327e2848c9e99e317842f6863099df1114629cc530c4d09362a2824c99db02e40b9461b8cee186a675c63b0c0933a62f685e08c9b19a43264ce785de1212345c68b0bae15a62a985690a6609ca672c67d0d1a1a2c2b34ce38c6e110a670cc550cf931ce2ab8c7298cb155c08d8c3904ea13046324cdf87ae107266ec557023610822c3c62702d2161c31a844499b71a0431b4c7588d231d266cc0af0125093606d824c99af0b8423d4c8b8c72322a66ac3b10719163e2c7804299a70f5c1f64cd18b0e16fa667c4e90a45196e32d84c2999b13ec2b94ccb81b62b92664c5510a7a15aa2c0c5810cfd331e1cc8516990315542718c80998b075c2684c7f8aaa18e463f8c8a995732ac30d4cc3855214242bc4cc18342121a65fc5e5057531fe63f8626997b1a343134c8b8aaa108420f84b9191515b62a9856c99770bbc6154cb989ee15b265bc2bb196b19fc34085e68c731544345868f0b0e160433e86291969160e2c18638996b1084659c4b10ab132c606580e8995f13bc6314cad89c632a2655c6770d2132a62a98559194f31dc652c5530a7613cc2b4448188d21202651c50305de122a650c4e30ac5327e1548574993b0aac2ba46578b0e195c2614c9b8b0618ba64cc5530ab220e633e85870c4e1a2c41c4c978d0218a264ac33506660082649c567079b0f343144c9189b61a2c2c38661191f085c28a4c8d8c961a42645c5310acd322629e85668bf719a42fd4c878a2a321633f86810cc52d760dc81b316b9320e61a866099031a2c63fc5870cfa156263ec4ef0acd31ee10b851698f3075c1064c7798d21a2a325c6770c9531d617084808c3b1934334861c98e708a41394c71820e03822b3c5530acd17e6313868d0bf131be3138c698d1a19f25a4c0c701ad163e32f858e83770b14179417b805e06ec0bd448384a209b21bdc31106f60f2a18ac02d0216017a0c4c483062a31a20bdc17b03112cee02082c906620bc259acb3516760c0c5a44b3586160c1c59a4c69807e31a2636c03f037a017a635c509055929e6095813114f131a60d1801f05e900165ab85111695000e087817280030014001800100860b8c2c485f38cf217ca1dcc3b900bd15862a884210c4e161c33e856098cf15442eb85df0b0e160c33e862f084212c42b04c658a6e108a631c5530a7e15ba630c31f00bd317e62f85610cfa161c2eb866b04e612fc29c4c5f895e12cc29c827318bb19bc33b85da98b7014c20d4c598bfa130c2c1865c98af142c1c94c558d1a175a629c68d0c690f362c0868e878f0f1c02b83cc9887119c2708c4298a3098415c49cf8c4e0f5416885870c1e0f8241cc55309ee0cac2b385310839157e2af89cf107227322f5c697057616162c285ea989f046c13d4c4d986a18d2622c0db02b920e62a98839123231142c3867d05261572622c5530bae1a2c2b5856d0a6612ec622827a9073154c62388390cfa161c345856b0a7e0a9446748398aa630cc41c4c3d89ca30f2623c1d7050930f6150855a8abf273c2a98c470b0e19f44e6828d187a157a623c68b0c4e273c62689190aa615ac2b685310a7e12e446781d7054a0a2c08a8c46989b0a342a989cd189a19f42c385d70d1615ac2b68533097609ca626c28d0aa61572625c5530ada12b42ad4c498d1e176634085d8988f10944d44c45823626a2621c18508e9310613b84b30ab530fe2a986270c52161c2c0867d0d1e15642568566987b139441c465989861a3c3408658986315546184c3b858a0c3c16b4c398aaa046c13b4c378bca30d6346868a9867139414f855e98630f5420e4c2f8a7e15aa616c5830d2930ae28281a1091530a602980590441) (ReplayFast.packedGroup 6 0x379e2c8867c9bcb088c42a4de381b615142028cd29bc3036c2a28cd29bbf10c447d4c6798ce09d26eec10701cd17362db86308a73173429c4ddb866210ca6ecc5090ae9375e260842295bf2b7c0ac8a629bab35b4637868c9ba70a440e882769ba3142c2684dcf989a110a6e6c27f0559372e2028dc98aba19fc2214da583ae0a2267dccfb075122ee34785810ab122c626e855882f322ec45881791b42369446a4c3f87aa30fa6e3c2ef0711371628182ef090a151c1fc4dbb85de36ba6d0c5010ae522c66d088b1085e235445d8da591a636ec46448b191a6230c6d088c9116223546dd88ba916310c46d288b09b871a3c2c0865a99cb33942ac4dbd99361a542b54c3f8cea30fc20e868f1b793706624856a995732ac1f64dbf8ab212b42b34dbd8972159a6ddc3d50cea137434785590cfa32f420e8db9897215b26dbc48d05ba12126dacc9b083d36ce63b855a9b6319f461a856c9b5f14142424dad8c2a1a1a6d2c8d31b4a23226d5c2c505e136a60aa83ec9b4f338413a4da589ba10142ac8d8b9b161a1a6d0c8a511760cac4698da11191368e0b884649b4313746b38c309b3f326c6cec6950ad9361e27b8d870ad92d0e5a58b4306d228fa6cdc3df1549366664b841c9b2f329434a8d8b8b0634026bac553044a159c6b5c66d0d1d338e1688cd6919f032c339c10501c105e66ba8673119e338c4588d6b085e22ec0bc88a499c7233c215842d1b162292339c67311aa22ec4678ca51aee234a339c67311751bf62028b4e8ce7230c33988b111a61be60b4864f880a187e33a8ce2880f071c13641798df21bf40bc43eb86560f5c324864f192e33ac30f842306e2056c1f7417985c213d419583d70aaa15042348c310c5a18ac301864d0c3619bc1b8836d0ce212041f5808b061606b40bc84071b2b162c2de81949b27325c6184d9187d6186c31545e18bc218a26a5cd4b173530ce26f8c3299af335c3464d8f8d1e363664b868c9b17235445d8d89994a361e3478d85992e34fa6c1cc6f0ab53606272855a9aff109c2324d7b80b235ea6bec0dd0b5215fa6bdc4ab0a9d35e603980929aef1a3c33ac581192e19d26bac8cf1ad635ce28485729ae3314c2214d6b91aa329434785811ad6234a6b7c6150c8935b627185589ad7156426e88c8988301542554673993e22ec446811b0ce5212e637855c8ce731043188c9b19d21a1c42588d3052e19ca6b4c4e31aca359e63785589acb0f5c691c3290839345e283842f0ae5340e587815515c931062188c409a0305a42214cf38382063a66fc32b0839335e1f08cb38c2218aa634c01d01c1313e06580e09883229469f88ba98670b442374c2f8382062a576c5070ae50e2e265838a94f30b1417a468d865230c21d5c03907551a060118d22884b155c212467b8aa2317a33cc4691a0519de5768cf28c5f155c31746758aa232ca339c551188119c62a08cd68cd7155c627460588d21812334c4691a2d199e0e38d008cbf154c634465d8aaa337a32dc5511865120e08284828cab154c6174647824a29e231fc0b5044111fe234847e84ef155c13b446f88ce11ba06ac02501a911ee234847a830f009c0c342d380520b4a03fc02300fd020601180808107008c04140dd806a0372046c0330119065601b8194832f00dc0cb42e580720b92171c03905c515ae2a9856a88fb11a423e463b8d0218fa2c8c68d0b21185e34686468c171a3430b45b98cbe16e22cdc65f0b3517b632f860a800f19d400345a58cea16922e9c5ed0ba517362f685cc8b8717b42e145b78bda16da30fc63b0c3d185631d86148bfb18ec2fe45b58c7616d2329c6690cb50b0e33482c28c8319a433345c98cee1722308c6770c2118ce33b86408bc7178c32a460d8bc618322fbc5e30bed17c631986528b8b18cc2e245bd8c6616f22bec67b0af917be33d85f08af719e42bd45bb8cf216ea29cc6730a71164e33885388b2319ac29c44c38cba130a161c5ef0585010e2c980428b17164402145898b16010a2bfc5890085001e2bf80068afb15f400345e18bc217b434b85668c53046c13a85370aa609dc26085330976159c34786810c52108a65cc553197109ce2ab827284f7155c13d42758aae09d213cc55704f115662a8855888431554210441d8aaa107220fc555083d108e2aa842288e3119c238447388ce11ca23ac46708e935660208d589ab701046ad4d578076355a638c03d18e1336601d8cd89a8f0ec46a34cd189d233425a4c02d169106ee02081ba996300f465841bf89ee32220c4c1bf0311068e01f81a285eb010417a42f780820bda179c04105e50bc602082f081c700f407140e5807a0392074c03d01d1039e01e80e6812700ec04940878056021a06bc02d01ad038601e80e0831f00bc0c7418b805e062a0c6c02f03190b5601882d485b300c416c42d780620b5a16dc03105b530f62a88c3c86ef00ec1bb4d518aa2354254ec02f153930ee0188c3a93eb078c0ef89f48af715ec0034d63889e106a1d5c2fd075501de03b84d095e72bcc58e81571489358653681571621357e5958bc5087e2f2a6aecb2b173e0ad45c34c2d82a6053403680868c0b13cc23e456f8aa613dc1b7856f185a18121bbc0b106ee355a6adc3731ab30b241794d5780ee024a106c1d7054a08326aac1a11a71354e270818503d135462aa85531365)) (q (ReplayFast.packedGroup 6 0x3a9e18783871b55318605e8c609d4b18ec3244e8787aa3a1a751c3410146020a750c23701ee03520c3c23b030d3a7e04f806500fd3a761c0806a8be317c42c54e61816e3982255c05b00b212aa74dc63119d209d274cc31f0a421b4605e83ce831300d45138037148a06241298a4b0072297c5a48a1b1d32299461d854714ba05ec3688a6c9d332d2474c41898072297c0c483f714d506260c48a6501d2031c74cca1b0072297c61d83df14b9062601c8a5f006e29140c48a6d020e03940638c3b0a96286c52e8a4b02f61b46520823908da1b425a4c1011691076e0ed82848a37147c28d84d08c8b0b443224e978386063a74ac01b03153a4e27c849d0a4537fe24686429acb37fc6b24e919b66159a747c1850a7114b61eb8e888a5714b4262852a9d1b13a41de85228ce311a43384e8b8206038a744c55918de337a743c62719bd321632d8c85191d366e08280e69807300c6cd8c209d0b046c5574e83891e13b46474e81842e07a2647c4db191d14e672282230a7139fe16a82c507f139f668c862c8c8b11bc1a185fd8bfa19120e2c1c5031d39ee18d82da9cf313bc2974e77842e0ada73ac1d104e5198e31d86629ce70444738c0bb02e539be247846e9cdb036412c4e6b852e156a734cc830acd399e282820886cb122c255435f86ca131c1af45c58046028c2bf43918a3a1464268438b87160e4210dc58b0b8a086a732c43f1841398e05e83d09cc30d541e84e5f80ba016420d4e5d822205ca5d3cbc5055e2e9a72bc43d1cad396e2cc80809cb3131426583629caf016c0b94e558a22309a169c48f05a5394e180858c9ca3135c14e855a998314146604e37815638da727c37907ee0bc2724c063011901ae03580ab012515a661a8c550ad114d62f385e50bb230d42b4452f8aae14bc32985dd0d2615a2297c52f0a6a391e2b38c4904e5391611182610479215e42b82910f8d38f614d828f0fe138de03580869c6b14cc139424f849e347a542c0250052009c5424e2784a2039a710c58b0be2126a53cc30f14f1061e0bb81868f730a7c149829d0f7131360b4856d044f3134222417f844e05fc1214e1d8346082a702c10301cd093612689af049a327c4d88e05084e250c27185591c2219f429e8c351c3938161268c9f1c0a386634785811c3116ae06a85a30b55387665c8985085625a251bc15b146d08fe2e4823e9c33196c4114e098366163a702c9b1086a10dc65286551c7a26a2701c2a71c6a38da6fbc405088537ae26f8e1a8fff166c2d3460b844a0a3c13a45cd86520d121f7c0db0a8a3902126c60b049a1ffc702891f0c5618c408d85d119d20fbc71789d287df10b4217899312fa0cac1f7811b0452036c2a282750b9a0ac412547ff849a327c4e987ff1bcb05e46efc2a51c7d1ffe126860b1c0614fc6de424d8c161ffc7028631193633a4343824d1c76377c4904c678236319a6efc2931c4e30e2126c60b0ffe3814315861b0ba210b4217824d07df38a40bc424d9c1e23ec47883d701b615141f782dd05c22464280848b0322379412647ff8c16377c2138e1d1c76326c3ff8c990d1a24b461f842b0a7a24e26efc5651c123862645c0cb01c5182e6f58c8b0c16247c08d8cdd083e130425c832b0a6214dc1eb827b12fa264c67484310d2e159c4e9460b991626f40b48deb0c160f5420f81151c91182e645860b02f2274c2aa8df71105182e7048c8b137a05a46f581791a7e25f42188993080a036c2a28cd30886182c31a4c8b9bd639146ef8435086e388464581789c43383c72189209bbf39146f58e150236243c0b48e210c9e377a722cdeb1c8a391c70a81151c9205a44df882b0cb619f4726cc350ad615b4725c53109721072724c2a5166605041434e479c8a0a9c723811503ae0a2a723cdeb1c2939160bc8e191c8714fc61f4e4184c2088c1254e3f83ae381a707c11b1c1d37ae64d8deb0d2a159421a84371c76329432a89cd1c7b32ec0bc4e3b8d2a1a1c2b68e39895a1562633c29318cd38de15385749c6b13341454deb99361a1c6f589d30ab213744e44deb993e38a40bc863119d237ac48f8d05107d383e1498e0e9bd7326c34385590cb637ac3f74e2f8c62326c67486951c5d38ae0c284709c0b0f5420f841d02360ca47024c8b9c6a322c08d86750d1e38aa71ac9211c67046c70a4e039c06264c2158d3f12f938c608d8e2f8ada38b62b584bb0a6609ea715c921194a32ec2af4e298a123272713c4b30ab5389604f80829c47046c13c4e219c2a046c69f88f09c3f061411e4e09854e38242ba45cd8b9a108270ccc9f1c32109c70ecdd512b5386e16884749c33327c0bc89bf02d219d42f38c5111091ffe27187fe98a30a746284e1785ba0ff270ac3d5083d384e599827f15e137e61148df88b9b17340ae4e118ab231dc2b54e0f8452319a706c3af1b8f0cc42818dc69c1712f420e4e09899a381e14581350509381621388e49c070f5c20e8329084e25626f8c2231be1380627b8c629bcb08a46f24dff89c6360a6fec0db05c20fba6fdc10101c137e63188c9b19d21a5433584bb18c537de1ea853f044637d420e84b9097a35ac6314df58a7e18ac64d866f0d2a12d463147ff89ca1ffa6f9c30b19f537c623485430cdd37be31c856a9bdb046c13d84c119b937ae25884b30452046c13d8cf119b937a60e8829918e5) (q (ReplayFast.packedGroup 6 0x392748ce471d2133961ea8ce49beb088c6fa49b5936a0b444a44dbf801e3eea25ec2290aaa12f2670c2991bd233842ad4ce59b7e12bc25a8ce49b6713bc6d94fbd89ae15627ddc04701ad3ee60e383149bcf119c6f388b09beb37d420f423f847e1a0a76dcedb05c536de19385131b6e0db2705c6830cfa19bc65e8e0a917713bc45d4dd79bae09ea62ec1d105323ec467082728aaf08a42ab83d5097b046c7dc8423098212f462e866a9b7f1544336866f0d1e1a0c6df4fb98452046c25f465f8cbe0f346444fb789de32227dac66f0c561072659ccb30839141e2838574833b06747964fb389ee159a240c4f309013ec614c8d809f5f31bc70a4fad85b20c8a7d5c0ad012518862b485be8ba7174c310465989e619626c7cd8f0ad5324e649868c9f530f547d3c11b1c5e107a7d2cc9b0d193e8e5518c1f07be30027d0cc971c153c767238f1c9f3f136c63d4f9d85ba30aa6decdbd0cbd3e6e1e68cde905b3e6c43b829b10593e6e14e829f0f85331627f8cc49f332f2c5de83df15213e5e5a98bab056a2e627cacd4719a13e4e148882c9f23142466245078a0e10cc2bb4281850213427c7ca53159605645974f8d87623e2e19883609f130c5c16d4d719ae234fa777c169057538ce6808637192e38ca18cc31905b5316662c8eee884b074414884248c4f0e5c313868c98a73404629868c99c70f546714f8798aa39d27c2c46909ea0cac3294f8398de22c27c0c65b19c239d262fc2930aa208a42a28c5e8cf708a433d4f7f861a3b7233dc3d30cf53df618580a31cee02027bdc30b0b193de61688eee9eef0c2c1d34f75853e1fca7b9c2931ee33dbc2ae467b8a8a19ea7b7cc650cf93db62468cc098cb315465e829318c93dae01f804109153da62ad8f530cf93d9e341855c9ecb10b46614f63822a349a73bc607074d32d632d8cb51ced3d8606180d49ebf009401483e49cef0a7c73b4f5d8bbe326c7adc11b1e7d182e08d860a9873074461c4e2398aa388a7acc11b1e763d5e678860a9eab35bc23a45fd8bfa17322c9c3e10c2a164a7a9ccbd18aa319213bc423098209da7a8c4f10732144a7a7ce3702953d3628084869e97032406b44bf8aae18ac318866f19d212fc13d43eb85c20fac3384f3d86623bec79e4f49842e0aea212c3d502360ca4212433f867e145a7a3c01d0241067e0cf8d1e9e8b02d40434f4381963baa163c2c706753d065638159149d3cfe1ea832b0845331e2788cc69e7b0ebc1c74f3b87aa0ca42114f398b2218f279bc31905ad3cd60a980b51859311e1528c468c1b010c30683a6892f0c2c24b4f33821a035a176c04105da00820e0c1c11e4d3cc624789d08cc713542478e830cc638aa797c10701c5399e0d08e669e5b082466c820e9e5731c42004f298032024a0f5c4db03d53c9e05782209b3332241eb8d990d1d195e64786570cc13c965b581e5140d3c8e0ab8a509e4310b46b941d583aa06740be44718976159a1dfc4dd08e10ee61df83b898e731cc2ad4f1f851e135478f85d78bae39d275ac4ef0536085c75a4c7399c231ca78fc18503a23a0278ec2930ab619f462a853f18e612ec7484f118cfa12ec7884f1b823615b42b584bb097214c42124f198ab63c5e63b86548b87170c3444f0b8a9e11642954d0b8786342a73ac225052a39d232cc5530cb122ee26b88ba9b67135c6d94df58aa637d22b4c2910ad1335e1ea8cd69d6703cc785446b81ee3aca0c3c1a7030d0b0e23582c29d8704047614ebb889a3aea78ac10b01ad19c627a86709c9f0c447274e49812e3922713c1051c4d181629d86048cd314ec3344189806606226d5c30f1b55356e1888d5a83770c3c0dd465988d2196465248bb9176318a64acc95023a0a226d9cdb318c53c4e2ef8c9b08453c4662a82729e1f33c413c4e47895a12cc7234f0d861202a42bf4f0b87d2031406e4f09806a03cc2c64f0780ba015c27f82209e0b02c41c08d789e07131c1c743ff88220ffa780c50b07193bfe07f858c9dfb165c7734efb840613421a8c0b706a131860e48c609df301ec03c84d09def0e0405883c89deb13f41988ef389d21342778c4e306520d0a6a3c4e9066207fc6a34eef864e0d0a179c31105e539be26a8e6e981f02b46bc4c078caa31142da869494c7298c6078369180d3bb61fb80e29dd7041412880e09d9b165c766435186a2021a24bc5f1092d3afe1788ebf05e93b9e0318ee69dd3016402a81729dcf025c0404ee585820b8a771c17703293b86189805e9dbf11440b94edd8b1e18942074edb8bee010a76cc01d062e0d4416a4ed581623b526b1c31302220fc46b14ed78b32020419e82d49a1b01940518d0d1d9d3b561be80929da70b1418782d49da30c6420d4ecf81460d040404ecd80ca0202765c4310af10b8e17e82e28397072c02f4ec9822202b40b94ec7837a09b2762c31305e13b0e06380e29ca700e4729400b8016003c02f40098012003402f4ec1858e0b5275fc503090d01be037807109a13af61f98eb89d770c7408383f308350c6e18d82d69d73041c64545798a0e15e275bc431198515a60e8856895db10c45764eb58a7e098467c856683ff07d40ff84d09d67030c11c80d483df014c02d83cf09d20f220f3c1e7096607ba758c10707e6038a757c01f03153ab61c28d569d570e1c1784c5b80ae316a754c3871af1) (ReplayFast.packedGroup 6 0x327c027804d0d4a10f40b98d2d051a38a438d877707aa046c38582290e051a9664f8e29009e0134352873502e61d9c37687151a5a0f5408d8229051a1c2e74d841e8d4b327c7148713193e1a947b987148d4b327c68b8f730e161a945b690008e6b327c7148f210e061c6c3af8ff70eed1c4e3b386eb0e263c843ab83d318be1dda2c3c5871a7d1c2626b8e6c8dbf088410b8b5a8d8f1b7c3da87950efe1b1c0c284e505421544015803107aa156c342867d1a3232f47158e1b091a1cd469f87511f1a1e948348dbb0e121d8c11185451bcd41a62468cc10f492db626e84e50d651ebe0c282d116d91e963d7848f0f49419e1688c429cef00fc01d84cf0996083a5facee706d239da322c4df0c892fb65fa836917d9419617e858e9d9b3b342c45063820605ca77fc2ff1dfd21461e983e48533214443282990f7911be26e846ea0c3251408d88e6a0bf00f402083fca0bb031c758407f80ca028403f505b80c601fa82cc44d0835415e0518588a0ab17ac6525053807600fc1075051822233b2827c05b00ba09b2826c33d05b1412e1f48edc9eeb0a4c7ba50498f72210c1488922a08f116473950459c7e0a8a821c28b05453cc679889ca9f930614421447d8a8211f27c3c32106c911be7e4846e9883015c6204d4189da321211ec22503a206146a98d410479171e7c385c6a0830c741e74525899213342924577885a15da81fc53b1f3540f65a98c1f087e305a781c4c51e0508fe11f855aa0770a4c2b15039894e12a402f4c09982a299c1b48c08a06f29a4571815916a540d660c8c0b06d229aa819c5811ad9335627e804100760cc466a45018a023daa6b0cd6116ad40c62818f6aa05f13f426383750a4540b6189831d071140ae24e848485e3007417842498a7e09223a2c7470e8a0082814c32d08450dee1f48ae486e70acc5d9431186220dec1e5837309a137ee0638dfa9dc301047704a8d976e2a341ef8bc6a04f05a46284fbf8a7a3efa238c15714a909ee1eb8fbf1bae09ec34784708c0b32946468604a01b40343494c758a8231d2812c3d50cdd195e26d86568d17074414c868aa047135c2ad44c388ce137c19384c2a043326c34a863119d238d2199c3331a61407e564815914a131d627a8c749e2317247224e9183a20a4413944818c9a1202723ce471d223c442ad4fd386623f4a561ca4b158605645934ccf89f6333a801c11b2005086e054821a86c338cc491435d86c20d7280ec4dd1cd9406e1a3852286c3051c1b05013a02630ca80cc5230a4a02f41e45015a02a111280bcb9108da2d6a80ac67f1161404e68a8d6ca0230b74807c4fd071107a60f680a103d10f3669f83cd1f65403668c8c32a017064433b4c9189de3242459ccc11165402661a8e34a00f30c4802cc9b1c7538d62b6856b097638d262cc2d118b1400e20f853718cd40066c18d3e9aff0ef46bf4ff78a8a155a7f9c3d505a20f922d5c0c101da16aa24cc32907aa137c168855308ce1fb43468ce30c5a18ac68c85fb0ca618446198345068613cc1f281b30616028c07c84988bfb0b442fe8dea9e573cac1fc4ff189de3fb27f4c53d187d3cf629d8c3e9bef156433f8df687d715041f54e899f5e1562289c48f0a2539b61ea8e889b3304546cc4dcb8cfe15726cfc1690c3d366679d8c6f1ad935ee01c8037090134c62748cc498ef0a4c2b3891d98ee157248dc4e90ff92466149891582d23722486c32b1b312416736815c91f3317c0bc48ef80b635ea2f8c1850fd912662f8849889d713ac48d48e39b3e1a323f6c68d1cfa37aa275cf3d1b960e54275890d2002238c48a891d11f223bc1ce891909d213ec2948211120a19d43f68d3091f33cf447c49159fe219f465e8c350ada12e4618890491f313ac4868aed122a23e26e5cdcb1e7b13ac0b4890c9b9713ac48684450c6e16047f849159b961fb614f87ec89d713ac47c8915123a14f461f8904922b241427588f907a6345c4778e8909ba2452275c90507aa13ac48e8aed1f9623bc48c8fe91d1113ae80088e3120a19d43478cb91fe615b47fb8beb11de13ac79e50019ada19f465e868d1209359e27185311ace348a7ffc6370c6a325c61a8d231ffb14c42b54ffb802a038a7fcc36915b93fde215842d11de32e448e41cb863e072a7faca6b02b22b927f9c4e912321fb42778dc30ad9366627b8d989fe3196c3f64fef844619b27f6cd770ad93fae277856c9fd3135448a4fe788220fea7f2c4e911cd3f8e5cb8a8907be2e427f0cb3d169e0f7c53f4fdf86620ec41ae4fdd876213f46674dd183ae374266fc3d719bd3f6e1df8d1511613f562748fd49fb30ca43294fd787ae317a240c53b09013e362748f8c9c5713847154d95806e365272cc4e90a49382e1ea8e0b0ab612bc2588fb486c70ef41b1835f1cb20ccc18d8e8c9fab0ef42944fd1885a3f427e9c3b1071133862728ce09fa315cc63585769f9b016c7e64fcf80a60f2262cc32718b13f3602983ca8a2713b42894fcb885a3332663c4d9198d369e1498da70ab93f2668a85589baf176464b8dd69f8f13f41c64fc5872a149a7cdcf9b1f653f0e06d8986867338dc7a28339071d3f06215845a9e3718a46248f1a9f7f33a434b85df19360f5c2b384b908453c761148f1c9f770324799449f893e13e417584848b27119c16885929c1b10ac70640e58202)))) (q (q (ReplayFast.packedGroup 6 0x32cc3b643e387c61aaa2fec6c507c70a7c1f141e78046009c10b81e68b87070c1364475878a368a239c24108e61ad423a87110b8634dc35645c3993e1df223ac6ad0046009c27281d10cb6170c0f64473853e1ab21f1c76d1b5a3602120c2410d7a1e34013802909c211d46b783e284831ad423982408a833a943344473805215043498d1908e61ea4737878c88e7009c01484fd0f1a37ac239872b091a3a322a0cd17194a1eca120c5410e021e342fe85cb04821b5a2fec027005234645a084748483009c0128261044609022a0c6b50c2e1d243ae863b0dae150434d8023004e1e3424787a90a9e09ac1348adb16462cdc39585fd0ee92cde667856b0f652c8e3c68029166d1d2635a874909ea00a459187a91f961ecc3c6853b0dae159c59bc6931a32310c35e4b238d6a123c3c646178d6a1d243c68b230c7a185c3388b370eb918ee35a87490052009c246878d166e1d7433886490c7611ca59bcb3f0e022cdc3498e011e421eca59bc02700522cda5a0c4e10d792cfe27a8029004e38a43d9853b0ace1a4c59bcd1908e52c8e013802908e51e7606d8cab18c5155e2a1855687c700a4012840308220f8c1e9875c8d6b1ad43ce476d87aa3d7a35ac76d0d6a0f547af86111ecd1ad614f86b4909f0a74149884e8b73070c2414187830e08ec2dc85a70be900ae0159038962700ac77042ed80560bb2571c02b1e690ee601583b895b700ac6854ad58056325255cc02b18592ade0158cda956b00ac68846678056199a540c02b18d90086015802080bf00ac02f49e58682279253dc77b0ec21d341f587a294b328040f08b6680f701ec19d41bf98ea32340df4a379b62408a2a8c5511c15168e01c85a29447155481249ef80723bfa13dc53d04f51e7e26f8f788eef10b47f3423d852a08f21f5c4f507d517f626f85fc8beb03b42fa40c381863a8233bc2a50ced1cfe0d38ee287b30f64814436389d20d8a393c53d1b5119ce26d8e808beb030406a45af84a619ca2d1c0a720c909ce2c085d9044a39ac2598272873700ec020873f071610d43cf873f0eee0e6c392877b195a40c43b8439b8e7e1e7c3938777008e01142d181730735168e2d18c3f0e61168e01f853b19461ca21cdc01300960b541cd83e7007601041b3803d13de05a45a28a3b167e2adc08a812b1dca29ec2fa85f7018203b42d185af01aa03741ea8df493df0e6c0b48b45068227ba4f3c34113cd2816571815b14d11ed60ab8a228f4b05545714785823638bc66e47278f3e1cfc3bb87690e4e1e943c284fd1ed61e0c3d5c53b09e6324a3d2c76909de142c7b587830a76324a3cfc73f0f33010401d878f86623c023bbc73f0a1600ec020873f071a0cc439c87811baa1eda3b7c4c5098e0e321cdc03b007a2cdc52c815915a10dbe4f78b4506822cda045c3270736022c1b7473f807600f421b876f0f1e1da439f87950eee32e43478c970f3228940aa8f3e8f33010401e815915aa0da456d4795808e01140b9478f808e01140b9878b82d22d423bbc04100762d1c51e836916811dbe21b8755008200ec60447678d1a39f4619476387e637721e7c0ad000501fe0f1807e87930ddc04983cf079201d427f8ef2839700ac0e5475180463b323a5c4d509ae232a39ac1c31d2a3c52396c26904ad1c0e28384348df700e420684051db51bce0158c610a4230a2113c169044e3faa375c30306162fba372c4f10c82180c1cc8db68dc32ccc15a8ba48dbf041413646d9804e3822104c2a509fe075c10446d5805600f468946cf97ba28141a08bd68d9b2e1c4fc81e516b51afe08d83d70e151ae65f68a5a8d6f406c80c46b3a0661a3a352c67d186a3faa34fc4f920551a76111866e87bb138c6c1868c80a30b443bf404f8cfa013662a9008805f14fc1498f1c805700ac01786be806333e42b6402f8d6600ac45886830ba219f461a802f0d4a3fac35c402f8d4a143434e829d005e1a7c1248d3b03221d8a017c6a51aaa329435b402d89de1452015c6b30d4a00ac01886cd030a01340168d55005e1e7c65286930d1e346464b8deb0e5a3e343bb8d3f0e9500be6aa86a5187a19f465e8c3518aa329473a84eb1a4e045470a876e805b1acc366829b009a0614233804f005600c4028826d005a00bc3708f8d0dca1bac80e8702805f00bc0188b6e805b1a942a9802d005e00c41ee404d8d9a1acc0c2804d0d9d0f7629f82610a722a041ee8b5e8d9f0a6c3678d810f551b4e0eb82a51ccd1b3e0c2829b0d4a1a14341867d1a32172461a8e2b1c8a123437d404d809a00bc028850d0dbd1b3636c86b30d4a196c33e8c350d9e1b5436986550d991b4e3528d55194a1b4a367c65b0cfa30d434286410d4a13bc7418c85195e1b4c2468cc10d991ace36786b30f1e1cd461e867d186a1a1432086a50f163ad43c486f3091a1d4239acc3d0cfa30d435287670de6355439a478989de323a3bfcc3d1a2a310a3b3c29f0d4a139461e8683194e17443c48249032234e23b1c6b91a721ada37dc6fb198232943cc475f806a35f23abc1851fb519de6938cbb034219da3a8ccc10e6b32943c4466f88ce19ba38dc15b15711c5651f8abb02b62bc2389cb1304762c8a363caeb146e2ad2352c6a50d8d1bb68018c6f20751a9664f804f009a1a9421e81731a5a0a3401680310dda1574343858302d234042018fe08ddb) (ReplayFast.packedGroup 6 0x2b72502ca05161928f6158901e942f076451e44bf800a12fc0aa8a290f6a14445734a0d93f2285c2888a0c95e324ec473889b1fee2512558cc9f05452aae60b8b990a22309253ec06b143b1c5450e8a3102b22aba4fbc3851c5227da51dd017173928ce18e83d08faf1f5c38a82b5158528760ab8155144d1f5e3eb8a3302ae055450e4a339466056c55847a58f4a2d4a3daca7d15e91e963d28b0c8f532aac3d487b514752bbe252805e800b00145904ae1961605545704aeb84fe2ae24f6c51113d92ba6036808681cb031c0724a21806a2882555c7a915552af662d8e5c94b307243b741a384aa068a517ca2f14b127162338469138929de0e48f268013002c004812094df14241054a4396c62f0c2368bb493db2cb45c482b51741278e01c80370066290a19bc017066d00a601280290046278a4eec9dd13d9288601c8a2094b3296453780f114ed2ace5c682b51745277605289dc93db277405480a113d92786012802700462782389c0191e8d1bae198838c871f0bf437543378036048211ac131025608d217ac38f07160cdc17a4647806a1c4a11ac64704692aa60aa8b00945f03d45174a759df200820efc46d03be013a389c039006e2af2323c713046e08e458a42358c8e29dc11a8a74954f02b48314a8f9642291c0ac8abe94fb2c840aa8abe94e7295c5998159159d29c605180a713e1296607b80f501da2aca3b7c03b0edd229e00480868d8f1b1c453491b964e2cf448d8af1169603dc4bd4a3d96422e1c51cc2b1170927de6358efa84cf091c13349e993d2306c1808c0493d30c2c17e8c0c93bb277404f80a713ed27764f480a3163d276e4ee8a39014602744ed4a3993da025c51c49dd813e029c04c89dc943329840ac8adc941f29f45078a18945f03ec0778a70815700ec055805e86a30c5c1a84a2b82de05c402f4351816e0d420ecc21103b128a65848b4b02aa2b720eccd5d032b0acc1578b2680ef076403b820a82eb05d40ca4a2580820c3c02f4a218066288250fc14b002a021a509c0c101b9078e0f1905a941f0564539435180120d42505cb5705662f52501c4e91fbd27d60888ed0939f0cf4214497b8606343248dc039006e2c6a482c905123606dc0d48b76923724145b881ad170524160d581b9036a2dca459cb7903522e12457c1b91ef51e7629e879c8c2f0f5430b48a795522bac0ac8a2a8d8f1b1c0ab8155143d1c6e453871b02aa2892453caef0e3628f2452cc1714260d04600488d948e2bd40ad8abe906f283c1a08bfc906b291c1b48b929067277c1b48a0a906306c40da8b5a8d9b1b344fa8a5890532e9c5ca481f873a33ba40bc3d71b22337a405c4111a510f2e70a8c6f1b010c7e0568eab070e3ca205ec0bd0a420c7c1e547fd8222106a3f5ccdd02363d5a1f6ccf5057203bc07e83ec8e37055c38d47d794522ba40ac8aa68f670f4c2a28dfc8f53036451d815502b228ba3c2cb69140607845c4477d8a7e14ec29e88ae8edf02bc02f4635809a18d4221475d939e3cea3a4ce65183119265dc8a8f07be2f2225fcaf516121444588447b89921314829436b88da0c1c710420390a6088c444415d84060ddc268404f906a057441b881f009e1fac1b58e430fad0dae0ae88371aee11ea027c15d106e20d4149804f0ab905766b9815d15da202c2168829103e327c3f5811b02d236142d886370c920dac222415d902e207c6b9815d105210bc25f880a82bb38a43eb816902ba046c64f87ea897f0f5c1958c9f1c521fac3eb811b0452151425f84228cff16042ae4563888a19fc2b145b382522c8223dcca5034220c20aec0db02ba16cc30d8de286d70e541ce839710661ff448d8ccf1d2612340af883106d60da423d8e290a861f5a388c05304d91ad6111855507ae19b606d866d0b9e3902297c48f1c550cfe27781d1042e0a442b484b30a5e198419f41a18a0a075c15281a11a4e19dc7968073041d023e1db821f011e1aae3b7852889cf139c63d469b81823a82335cd3d0ca909ce14b8272896b12e425a8fb48c2f36d425645fd9f4a12b22f4c4ad0ad615b464d8e4a8bbf159c2afcfef0d1d12b634a856b0d2a15b427b84bb0a7e14cc34a8feb1c7617a421e8565095a177c2af88a5086e19ac5f382a511e1157e34a8feb1c7617a429f817909721a546528feb0aca38ec2f4855f09ee14f429f86770f0a1aaa2f4c5e90d2a185a2f4c5fd0d2a32942f484eb0ad615b432a8531097223446238d27054a0a3408a816908460ae4318825f0b6e241230bccb90ad6195429e86b48bfb1a542ef8e3084eb14dc13a44ad8d2a329434384ad0c761a6c65c856b0caa14f435a8617023617f235ac49d1166339c6aa88a68d371a54343863b194a3fac2b2855f197215ac32a897d0a7a234c65d89928c7738e47f645fd994a13ac7f586550d3512b62fe8695095a18ea34dc91f1aaa223a256cfeb197215ac2b686550a7a12b4744869b11fa23cc65d888e8d5723c44468cbb11f51a6e21e84291bbe075c4538ef511a518ee34a8ca50bfa13ac21e85650ada12b427784f70abe10a4744897b0c43075c77a46179bbe23422fec6950bbe38b46ce44b383a213bc10b862103d51286769831907f111ce19585611e7e12cc787406f80de021a0cdc19b0942347a1f1c5551fb1090612084730d6a3cf430b83e31a2e17f230bc32b07aa)) (q (ReplayFast.packedGroup 6 0x239a2f7c3cd1d0e13e47e243cd9a7e0f34810853b09d515fe4a684e30ab61a0c30883e105a226e2283c84b1a7d12fe41c855c88e30984335429980020a342018299080310042388915133620ac61f83cb0a7e045469388c288e326fc6cf89b08803274c4de89af07eb05a41e8c4430b0612b214cc001051a100c1e88299120e24644cd429987aa0fd47d3890f02d20a621fac9bf1c6624821e8c9bd071f247c71989ae870708a4112884686bf23743f3890300a2214a171c4dd200107d6415897303ea266a160c4dd009d0a666e4890e83eb1394800417d9b9611020a2cf45029502460578d5703fd00162388b008003000416083f107e60014828829907ce0d7c0fa809103f2051409681350262191c01d83670a1a07047938a7713c206940e389e9182e28bc53880430b1e05f415185f70b5a047401082bf17560b8c2838a9b14262b5a0a2c00506be05140fa904286bf0b041f98145000a414453942c1858204d461142c1800a4144414800105320fd42858389066200a20a2c00520a2000414c814507e60fc40fd878f028f10a481b414585320004002905103f60e2c1fa8a8a80030004002814507e610dc21490510a1215d40fd9036828b0004014c42918450006000800520a20a6461183f3086e327c284857503f628741af87131e6d000609a8005028200046b9850907e615d40fd8a1c8003001400081fb2089000621b8beb028204d40a28147086e0a6460c833d000a07dc54582990546152c152800119e627b4542400195e60fd481a89db0a8e27b46b0838f035a00a41fa818907ce0b040008a1486ff0fcc50e437d84c222821afc131026a0d7a172c4d7190e408a169c4d718fd07ce0f981fd09a10a66739850d05ca0b4c14c8a0d14e50a662868005063a1b4473982e505a60a6453942e585a639cc2868005063a1b441728a0d06fe0df453e8a0486fb0c7473186d106620d4c0f984d085cb0a6454542d387e62fac1fa83f30a1a001418e8e630da20cc40fd8c5685330df4200415d86ba10a2014c91b14fd00162a387d7028200141f98b550fae10a428684130fae0574730800507ea0fcc0a283e7067a0d3c60582c1184e2e6c14c80288583152c11a4029836e029401c80291ca615fc2c485990be617bc1608a09042e3892160c2c105a60b920aec7d7026a12fa002c7d7026a14340ae80051052283438a415d8fae104c28684bf155e05540ac8a3113d602c4506838307a22aa41a9815c955f143455781571a0628345134aab9af22a2e7fa8b54941b0e044f544bf897e0fcc5064a3789de28da516c2fd145928f67a08b28947715547c2408f89fe023a19fc4d9067d284e0768a12946b13f47e94a33820633b23a8c09f0ea128b60518bf4899f133c56a4a2194d22d4c0ab8b0c8003008c2c6859901023b9c0328001145927b6638801d1e6d1f5e2a589ed0fae104c5198b3f166d1f5e5588a2113da04e409687d7105128865a489ec8faf27b409c812d07e610dc1c087d693db27b409e8f9693db28844f68a338a8e2c7a4f6ca2113da0fcc2a38a0c93db27b40938ec9140927b6510835f08260b5c0a5871304fe151c00289ed171d288620a8e711f2d28466788dd28dc31b845c749eb816241020f0c9eb03c22c5a4f6c9ed1565283660c8e55173527fe5728b0f02b629aa4fbcc1514220d045ff49f198fa320c01649dd9cd2145a482cae116a120a66818b548ffb3f5c39d471b826a285a2b8cbbb068227fa283c50717010e86194856085330c1c1808bf0846b03d407d8a8a80db01b46b941d98e362c3a036c06d1f7628ca0cad01f165502fe7698ec1071901b65198ebd032a10bc227844d088e105c20c857100da01ac64f871302423b1400d80bf1e6e152c0ec80850a8e00240c681a5046a04c403586cc846b2a145178a2102622cd453f8235168a03542d3858f0742027414c8a3483b3152c2a3813115c60762366ca3d158507660ec80048ae314240ca844f088e054c5198a7d0ae90c4e04c809f13bd06562868313063a106c0898c5b0ffa397c5198f050ae2088409a8a331d7a06522b8c50d0626316c519831d0ffa3c1472f841b0226088475e8a8f13e22b0a283c24715ad0c4e2a38312832b35740ca8a8e862728cc18981331cbe0c4c286863f15550c4e55e8a331d7a2c7419e8ddb0a0e15c472f8c5b14fa054c2198c9f0e26152c517831303f63aa410289f713ba28341ac818f10522414323838f0d9a1a02189c54b071a0c4c61d8ebf03ee05ec41486cd009e2c8c51d4b1d963a2af46834b1d8a0e28cc53ec27f0545286650c8b4a946728cc5a0842f089e11342238a7d082e2c740358b46963b3b0c50e4abb964e2aec1238b1c968f0d7c59fc2d7003a3cca53ecb41088e113c59f8b41089e10bc53e8b41088e113c0a54b418a1a316c5a09041063a106c3fe83811d76044c72f82210fad2d0672f8c5b0a1a088428485751c52377472e8433143a0e1c1028f87097d11e623c8b9c93e30ad45a9491b923627c259fcec31bba380c51cc2a3029907666ae81d914712b9e5738abf0a222b7223ccb7508f22e4a59bc14306bd2c8e2888a0a9637091c5d24a339466113c5588447029a3b0c2178a7d029d28ce2868e5f18b60884558850d18b628cc72e842916352c7e2148aaa96372aac2a68bd1032a2e6258ac57109a12c465308b0902b6) (q (ReplayFast.packedGroup 6 0x10ac6e248ed87321e7c4e547e787aa13bc7f8889b0fce218225ac22307aa12d464948b5885e118a459c2930cf522866cd88ef01cd15062a08c3290af075c28d40b1816235e2425c11b0ac119c627284e3100518763d9861d0ce120e62748e928d4b1a947de47ff89de13cc4e647e78a7e088c33a8c628faf13242668522884303a4073801500a6024a13ac42104ea0ca4473464795be2d32314ccc109d500160028b308c0f0c0c30344b38c8e0e2a03ec07d0c51099e0788266858f0a44259407180e20b1a0ccc50503311eae6408d6718f91bee17e86fa8d6b00944bd44b78a8a1ad21b5c02706d512d625b84b484cf06ac133478f820639c2303c34101463b3c30383ac8f17031c776475d851e1b723a4c0b5114d00062088000816f0fdc0734087816e021a38ac7b91c7a215a388c17d1f8d0e161c284fd070207fc29446eb87020f1a372c1b9035606c45ac46358c6a22ca141c28316291b465bf8b1b159d1ade2888bd48d3b0ed422d4623899234aa1a6c4fd1e0614a2163c34d058d178e31185e318220c1c5f9468b81821d7a311c30906060c2c5fd44878946121a2f1c305061a2fda24ac309074e188c24a4415836e3dfa209c4150826017a251c4a315dd1256184840e80ab01543884181830a13840f64043808616242f1857d03021252252c5450d390f3623483cc85d3119c62c42c98a060ba4251848483330664252848684ef0b2403d427584ea09da33ac6910d1e3e84511466b89b21b9213dc22504f5132e4f9834116c1131e26384cb0a4515c62b88bc28c8f40bc7e345f78bee2cc231ac1ab036a2dd2314c313012e28fa0e1c1c30315189e5298acb02b62bfa30ac74916a901fe03f8b0e8a3f0ddc28f81fe80ff2e6c50a8aa517a62eb406187ff00fd184e05d80028bef17dc5548aac86e70dcc5c745f782aa2b321c1ca55159a056459842038706080a2f9ce7b0a9d017616d82d900ba3aba2f7c0b715d10b0627282c08b27370c664457f89ca1a2a2afc5811f61100602d8fce86d706cc1b543c98536210a1b0c435184509c627e83b104e2334219bc0b10791087e19b8713019629d20aecb2f1596055457f404d86420c74295402f84e6179c628400b994a38d42754001805e104c151800120a2002c27d8d21199a2bb413f827d03f60fcc2a3821f0f51002e0058001051a100c0ae804d133a20742728361194e19f44cc8c3519ce0e3665c8962809b100c005800102ba01341b0867d197a3932026c02f00160004201815d009a13f467389bb0a7613cc649894b09d2351c1d8833107e209c60ff838c809b21dc1ea8d51082a10dc4ba8271118a0f546aa804c84e3091429f82611c02101c4ec855e82bb0a344cf89c104e220bc1ea89771b021a0c30883e1059626e4168894d09d20ec4198815d140507d629f822319c900060058001133610040fa89be880312fc4de437f807601041c5404d937640fc4ba400b88020134017905100163484666827f03f60dfa10fc42909d21adc268400b809a00bc200821f0afe10a400590510b261e2c1f9854b04b1164e13f859307e6152c12d81f90f51164e5a88b0b120a055c5a48f4f14cd087e01790511a39002e017804d0802087c00583f10afe10a45f4827f04fa151c692902f0a363c022bfc5471fb9002e200800b005d087e0178401086e002e20a8413043a087c0058b131e5510060268c9f009a0004146840308010d760b48470809b01341ae8d21005e10546668ced07e607ec209821d043e002450e43f589fa1baa026c02f0afe100c1088299051a01341fa89088aff100c1468915124626cc42183d50236284420f4441843a087c02f404d82d2013465f41f5800226f41468aed03e90e3e21487a8805f0a8c64f802e86bb0a3420189150002100c1c7429982d2164a0bec4c7099614a2017c29902fa00bc1ae899d06c219f461a8cb9194a258c673899886c30a342ae435d880605a41ae8593080625ac6738d97135500be14c817d06c200bc22084bf8cea401c3478db8888325d46738cd113761eac4a5402f853200bc0be83610656401c1ea84411f36231429d86d313750d8620183f482fb0a34201817d136624544cf417d88060f540be89c104e225dc668857e84e3400426e89b882fb100c0b48d710c3e26046688c5312b900be1b0829902fa00bc480899d04e2258c67385f309e62662138c901133a13dc2f9402f8aa610541468403097e00bc13844bf8656401c4888f5d0c5105f6146840302fa05a425f85938886160c71d44bf880618d4484435d82d2373c65c417d851a100c1ae817d02d238cc30f85fd11cd05f62018cd102f90d761ae84e9097d0d8614683611382244c7b8899e86c3100c1b0859312150d86201891508060d822c9c9191365110629f8f9a87c7251c413887300a2269a1e6c5530a7635ac652435d879a12742f74271851a0f54138855d0d0619f43088c3507c232941ae8ce713690d7649382d112dd09c64a5891112ea339c4dd846909e614ec4db83d505a2137c3ae859307c209c41f18612805f13a4668897511da1574017867d114230d465289710d3e13e424e819b16260f04293417d89d20a341ae88f3187e05f429d839509d613e424e852686bb0f541469021095a10742c18615064a11041ca8cfd06b917ce01788b518ee14ec6aa8998897f34fc31384bf2042) (ReplayFast.packedGroup 6 0x66c2a7824f1c0d066e21285511a66002c24e84991d2614ac27c819b1d1a1a7c769850d087a111c208841708321dbc3a48f031d8a007407185590aee080c14e829f0f7e3fa43e44577949e27f45e08bb900c7018c3034559826a07622a8c00b093a10942a8854f049e1ee41518bb28aa3002c24e8425093214ac74984f903363a3434f84470822105c20c876f0e923c0c1518ec5003a035c38981488933114c1e283c3156e153a212c00b093a0144229841708320e66220852a85eb13f417a400b8016106420b84410016114c295854d088e352a1afc2e1102d002e0288e2900150b0e3dc829785820b0a005c051084e0d7c6ef82c10f72156c33e8c3518aa002c14b435f884e377c171c57504060d7c2ad867d186a315471a83e2852f19c482483dd11d20a5c43142c387ba1dd42ad42758c3a22cc275405180a2022c02182c3199a34842248275093a34e40fb852a84eb3f2c21382e3193e1c5413a8399084a226a13ac5db0c5609d4346906087330f542aa861b0732219443687b310fd0e662e88df107de2642171c8bd130e21c44b589ab07de174c3d942c3876a22d2101c29d053e1f02068c29d07de22cc2e788dd0b023282028c08b00863f2c2138d1700a1033e14e82e280a301440688c9f019d03ae111829d0aa1033e42782c1019e400446c40d19baa01460688897108e22dc02887d281a3327c10187b906be19ec033cc5d1025010e1cc8043110e0e64021842712ba26cc346842712ba18b468c89cb20ce210a021c3990116143421385590e0222f4382889b07aa0ca4346862d0c56326c2fd86110d2a3294468849d0d3e34e42a782dd037a09b4465884d01d6137c16884990ece1fb46718ff30b9a0d0c1618067061a060c06880a3008515661cc808b084e15dc2ac44bb992612ec27989c30f4212622bbc50d0aee0ed440584b510c2253c49d8467096d12d629f8c93096a12ec36d86d7093221f22bbc3d50a7e3e6c49784b510c915661cc88710732022c29f8d51044615641da880b134a261c23383d30cd915661cc8427128a25ac7008693104a346483389a4899b2f8c5ec83df15290e662138399099a15d448a85590cfa315470885330a7e222474887d2899b0e6421384bf0fce3dd41ee43998116109c2668463078a0f0c1cc8577093a34e40cc854f1c7e1b541028a8a8733022c266846307860f141da8d51084e3e241cc849d0332153c18a8c02897b0a7c800439983ae150c1cc84bc8a870fec26c81050a9e0fe46ad8390897b375425e44cd8116109c22484cd0a8615de2ba831107c515d627284e30ff10c467088ca906211336224808b099a150e24e8d390a5607dc71f44cd9aa2109c6ea84bf097b0f544e2889d12ae25444018543053e3a3c431441587ba0a7414f87c887331df461f43118a7e22e2045c08b062212f471488bd084e25144d784151f86345c4b585091ae60c9c1cc8575089213342bb854f1e9a366c0fb8ae68aef123432289a4899b26bc1cc88bd1f86228456e44bd811638a4188808b097a05e42138415130a22cc64f8906897b022c1888427082a345c64f85091ae6112425e84cd11ba24cc4598896899b0e642bb8889052613345e280d9026a28a22bbc3990aee23dc1148da716960554266457781b613361cc8d6d15ba1a1433588a0897b227c4af88b311d50c4604583111c52109c25e895902f2133420a8992899b1a34315861b1a2e25f43d989cd1b420934262cff7123d12f62138415084e12f464f8af0897b345c64f84bd084b223c21287dc897b12f447e8425103112f6346862d0bf60f542a284bd11e60e643cf89168623022c21384c5085a2bb46d084631f9a0c4426c44c5898a109c71484cc89cf0a4c14e8854899b05e468b8dd5125a24e469f8ff70c56239430d824d0f6636844a944c5884e139a188c42d0ae6133426284631b4215dc3bb82510a9e0fe462083108eeb19f465e8d3f18ca2362273c4d71a2e327c6ea8e6d1f7a3dbc46c44d987f20bcc63483fa882b345c2168da108c61ddc7e680e107f2007417940cf852e21147fb885c8117033c47189b3135e109c4a2808b12120cfc412408b819e238c4d789b31fd61a4c3208603084e2514277891b0116118c1ca84e71049022e1f384d90ef21dd421e8449085625ac1cc8cc71ea2022c5a58c1302ca105248dcddf130e1a442e888bd07de21c2471c0cf084e238c48d894309c635b433e8c35199232e4654898512d226a46dd848d2026268a48dc6a511c5246634785811f79238e06788e31216109c4a38d6d0cfa31544398e75104d245648588bf19c2209a471cddf019e26c445f887304c232d441340cf884e033c4718919122a0f541648fa7123d246648c83d51f4e3fc447249198652401a48acfa911cd238e067842711c62574476c9231eb2221a471cdd512b623a426b86ec852f046c11282970ab6158433e84c11c451f9e44e8e0f11d1033e6ef80ce859313bc47140cf819e109c16488ed0fce2562476cc3f0a7e3fc40bc42c9819e1a3464d86951baa3fac0bc853f096a220a067cddf019d08fe3b389ca819f354421388ed12ba256c26b8fbd0d0619f465e8d3f1262174444e83d510c60a74130822307de37c411f893d12ae033c21582c91cfe300a476c3d51aa21a34316862b0bf617446ea89d311ae221c1f78df1132e274447689811207))))) (q (q (q (ReplayFast.packedGroup 6 0x1044037905f0a9e3f2c044820d03e214ac29283c3078a2adc0288379047a0ff455b85250a5613fc0de83150416067c066806b0162052a066ccf7143a033408f82ac819b0ab4176811d0199082e1798019003e024c70e41bd837a066410582f300323b5211ec10501c23b1c00a809309fe082a0f8c089041a1044037905f0a9e01c40e381f1020a1b7c1298adb1a721194005894512aa362449741f188220ff41088089041a01c413a8d39047e07dc11e851f03e2146c13b86c6847b1044037905f0a9e097c03884651d260b4c7f2894f10c208f4400423f88220ff4106905f1f9601c411f885703ae09dc0fb828a84eb10441fe8089041a01c413a82e91ab6215a174c41120be3f2c11fc4651bbe010a044c41100de417c2a78071011202e40878407038e2b6c02f84c7093e08fc13a82e783ae0a94140c28b024e0a1213ac2751a9a25144aa886111ce0f5429d84f31ae909d64278275128215d465342758eea1572044c41100de153c087852b0a4a0f0c1da83c508a22a0428b8d390111066e208806f0a9e043c7e580710e72066c69c849f037a199c56d852a833701bc7e5807112ba218c39c829d12a21374208854f0336199c1e184c7128e4004498823f88560b9c807419b80de10442a7852b0a4a0f0c1da83c508a2022655b854280df01bc0388089128a01bc03880891f96251c24e8101928215d469a885e81130404037849d00e20f540cd8089207e2552044c101095209d42538a2b0111066e08084a904ea129c515820d00de01c4497808983360222106c3b5101502262548275094e28ac037849d082201c41748465072a148428c808910b624bc4958929053a34ea044c3d50aaa13dc19590071a9a2554430853b194a35d42b7869111ce02246f8820d113504060378275094e12a47e5841100e225444ae84dd1456066c174893120020a74431406f895209d42538a2b1f9601bc24e800b02020904246850d047e0a041b1c53b09750a063b389c280df12a413a84a714563f2c208807108ea119403785210952129c55c8315142d01be15185190a3a148425384a900be1274037836307220a0413e814b062a1b821b1cd5b07fa15245a480df0296373437042e9876a3f02080c4a704ea12a45158363085609d424e848d1f9610440808465001626cc4b589a5135630cc29d863d186a3eca080c3630856129c24e848d1f9610441ca8d5102020ff416e8d590722073426189ad1366269c4b684f509c60ba2261c4c312ca15044b344c3864e13dc1b6860119d6192c26186691341040613a84a915b604041b1844900e2129c16d84111f450d8e13a84a7095210441fd8a2b08c60de406f8ada84eb104482f424f8ed61dc48068ca481571e4c3bd87670e61021639c87810ece1e5a038c50b094e12a404280711afe417c5154071884e0214038850b094e12a41de846508b628ac66a843a810b0d8c28584a90156021455a40ab80e20d8c28584a9094e106405584110806148c1de8cd5087609d43aa86e70e7a093c39d4275808240d2038c50b00e2181a09ec03d143901c669084fb1faa0d8c66684e91a2e3f2c291850b094e12a424683bd1072112c2278a2b026e29ec09e8c9f03e601c430c861d04ea1ba41f586f684eb09d43ac85570e1d1876358829f15191866373873d0ffa1c32291c52306c7109c1b145238a16148c303c5471afd17e635c8a9907be298a291c50b094e12a40928a2b084e04dc09e8d270e2a148c009831b1519148e2278bcc8a170ef427484ff0a4506ee28585050375176e5228247144d173e5958f2315fa32c40ca45b1882201b21bcc05108bd0bce1bc82f28a2f00f46a74509867e145a239ccd1066207ca1e3cd3f0bf21e7a125c29308e508a610b87f9042e092c3f082290aee200c286811b15da3c843fa83c70ff60e740b48b4b161204a460b424b842e15dc40182290bb61f3428482110a1a0aa463c8eb71eca1fd41e387fb073a05a459683cf174209843dd4229842e176c3e68577100615443fc8229193e1f82114c3d70a8a036c114811b1bae16c42e78c45056a092a2edc2170aee38a440145d382360f546eb4577842e20047f887f88a2f13bc26d829103a20b1c10b8dd30ce60adc28b82bb03620c2c07d87508aa324ec017c57711b60a4c0178551127a345c492857711b638a444a893308e708a408d84728aef154464f893c8aa315dc46d82930aee236c78d893288bb3c5c2ae427381161172017c935127609cc49e802f10ba0a742a888950b9b0984697867f0bcd154642e87f7053a349c08a83cb126500be42e893b11b605a40178e29112909ce42e893b053a173446d82250aa2391c139853b0d1e24dc6aa8feb1271173649d857790ba1fdc61e867d186a139414e8cb9194e3c6449289370cee22522accfeb186e13e22a8c8950a7e1fdc49d8dc11bd113e60b48f4889cf0a7c32d8217196d13263488654884b188c10543218642131c81642038406377c169c19b0116111c1018e2905a61a947ba82a317a50b4e15184e717a5080e0cd808b0822109403684471bba080c21388bb1996262449e8d991051080e2138203113a375445f42039f7a20a433e8115186a0b4c10144258336022c20884471bba05e46b98ccb130a390c4ca424f87a637843ce86190972364a101cfb71155066e005849d084a126474984c90aa2) (ReplayFast.packedGroup 6 0x16600d80171642007c037888d157e2e3c1e78b85048e0162037cb99002e16ca029c0b31cb900de1c08336803f007c01b8af4803f040c00d8aa720c6015c7388b9500de291c05989f91c92014c5448b8f00363ba42418b8501ee167c2d2801f170e01ce0a08b9880df0d9c41a8b9b1dda0fdc178405382762e6200fcf61018608ec5c285b916b5006e00d801f173100de0948b98803f112c5cd401b9642005e0b180170f6a006c0978b98803700dc4fc8163002e1ed4547801f157e2e6c7828b95003601cc04a803500de2a24029858d0b1e16642d385f5173204d45c3823b05362d6c3408ea3067a01745c84053802e2afc0b4803702c62a3c5cd87b51e0a2e5400d8073012a2e3c0378b99026a02245ce8b87151203044fc89d713aa014c06a85a70162166c2f68083074e0eb404081dd09e201a432b40b1867a0d0473d8b9080a7014c5ce8089835a01661028b7480a72e1c544823b038a2d6a01bc01702c61ed40998b98803f00940118a89025627e200dc30905fa0c0c5cb8b9317220e1c1f88daa802f2e6c0b4801b172e005c1f383f717262d245448025006e0bfc01c806f003e3b7201bc0a7013e02645ca89f91d3a291a00fc01f170a18d40bd8830803f02242d78b75035a15245ce40178112058c76180e300b6005c5ca801f07023c1474e8d43066d007e04480e3020a02c200bc08901c60414074801b002e006400f80b1172e10fc05381051d862a24012805300b201bc0b1809306ce0e1c615803703461b8201bcb93007230ac5cb8309048a2dd431a858b075616f42868197095611e200bcb8f00362e5c18480a70112038c0828b851d862a24012805901d2091401e806f04aa2dd431a80370b16163c2de85a7002e02c6523815715ea058c38d8b98802f2a24058801700e62bd4235818b16b502c60ba80208113006c5cb806f002a032c57a8157148e2e3c04a808907022e5421f80b11c4e031c00e8fe30636153a058cb9706ce031c00e83e71fc6413424a408981962bd40ab8a47018e005400e801b0126015c16b8fe2803701bc0448b9b171e2e1475e8eb107e61d8c57a801b018e09540ab8a890c6a291c0588e290872111c5cc40b1804a0e041c38b951726168c2d3846b031a2d6a04ac095014e024c1c08b9481132e3c71383f3173501be07d80ef01ea2e1455f8a89018e3c52033c1630d99010e27284bc805f00bc021807100ce348468b82a90585019e6ea8862805f010c0338dd51a2e002c038802f053a0a5c699806f2002224c2a280ea80df12bc26e84b71131019e0218067001601c403788e9053a00bc1ea895108ce351425b867d113a32f47b1841e80df010c14e83dc80cf08946334043801601c4021806f011221a447b822500cd02260448853116638a44234089853a38a404488b30162328444b40b18cfa315473a87d281130344444406f85523482021c07107c5002e03884111f9601bc2a780890016010c05883fb094203345a4852b08b6071c241812902820a1c0cd8f750c9102c67e584510a5602c40cd8f7507ba0b8a0cdc8ed136502c608782e7080d010e208806f0016153c08780891f9601c402180b108a214ac20382e71baa0b8a058c41100de002c2a7810f011201c428683fb094203345a4852b08b6178c0e3840709060914129813f025205041438e970e2a15c45de80b1033606cc24d86510b761cfc5bd83df150d066e2658b62816315c4521846d0995010e208806f00e2153c044800b20be010c1fc82dd09420f9c21e80b1019a14ac2f18667093e07c2066c41100de153c005810f20be0f0c1da83c5156e2a0469c84d8816301bc20880710a9e0224005804307f62d24250850d134a12d426682511195010e82f843d085611442958667093e010c4bc89a51b12270a021d05f0a56199c24f8043033606f2021d05f0a56199c24f82f907ce0b440f88039033d002e208806f0a9e417c7e580b108ca010c135852b0406002c106808900e2033422085e307ce143421e849f0646090416e81f1134a0d8c4e141f185a2066c0de868d033e18b401b84810f4106f665289aa83371a4c3478d19192e1a340cd8870819b3f2c6a883e7087a0b2c16d82d9061e0be424f8019003a0ff46a68cd90b5e3bac4f1819f134a25ac4d584df064e13dc65280cd0d25067e19483d50d1a335c316862b193617ec308869507ca03e42078625033e137c3b387ed06860d1405186d8833f32944e140cd8ca60734783820e816302c40058089082201bc82f854f00e20f0c1e28f89089203346ea84e3156e3e8c188819906290336208806f0a9e417c1e183c5156e002c1068089019a269445e896b10e238043498d190337419c41240cd882201bc2a7905f07860f1455b800b0112143406684b51195033605883c5041a01bc03884110a9e022400583951f12112482f83c3156e3a5c0cd80cd033e385a0cdc19b101d067e0828b4901c2233c50f419b8f5e2192066c32909ee0db46c685fe81631044037905f08be118c24c837880171044037905f001602c402983c50731002e044841120be3f2c1e1849f08ca002c4d9888713963f243f640b1841a0224208806f20be153c7e58ab700a211941ca80b11366272c1e38980816310544b689a710e61e7c2fd8685053a3282044cfcb00e202244a8895d10c6066c26e820d1262251c14e90008113)) (q (ReplayFast.packedGroup 6 0x440238e71018e00260098011008e011476f8013022a011c022804900960024031800d0aca004401f84490196006c3b487830a7637bc3c3401b801a15940088449086e00fc0658395044e31340b4824d09e6111466a87711ffe1ca2009c0850252308a007c53d1b79003600d80410156004c006828d1c5201140248221001e03743d6400f808a01241108501001e1e6c37f87170d7613940e88d050bba345c07a8a3b0ee5003e01f803b09ae005c10b8a6f0d521a840e68c72801b38a4023800f001a012413680950ef61c1c38f875d0dba048408d826115ed02567e8801119fe00ec5e984510b9d004e04a8011077a0ed4007800d00260cec0908ccd089200441de8045001e3484666828304fe1144226851d15723c542a740d588a2031a04ac011007600f4666845114390106008801b012a11240208062812b0104042c03b007a2a2a020c01b0022116422885170eca010401e808506f6302a042c01b0022114422c8c2080c700ec01e90368037011c02280f100361e043db8011072a1e5c26e88b10d0a19f43208cbd139e1ce469f875519aa1ec428980d4803700ec0088047007a39c481b401180c6021400880450092006c0758221012a005c2bb86b31fd503ae0088045009203aa00dc063010a00440228049003603ae11080dd802e085c361401b80c60214008801b012b011402482210d96085c00b401b80c60214008803b00363fc43cc873d01ba056427386b080231eb4007800d0022004c081809501d61d1204ac1030f62011c022803f007600f40958ca30f3605cc3b98ca5012a2872095c37f086a040e3d881030e8e0dfc21587731fd21d6a081c7b11b0e1dca042c047008a0214078c1730156003c006803b007a048450e40eb8f2a03aa042c085015603c471480f581ea1cec386800f001a00f437380db02423a1439e40f5808200f421683fe81e304ac055c2a91cee11ec7c84085885e0dfa031c0631a4203c4055803b00821d5466a84b3091a021206ec03b0036010401e80dc81e3018c020803b019a006a06ecff915ad03365ef836917b5018e06e80cd0e9a02ac06687b70a02143402380450082004c024804b01e201c400582d5114e1d8439887a305c2018c60240f1815603343db84fb008e03d427480f10a5103d60668731008e01140258049114e004c16a80cd0a1a018c5fc82d10f25018e01d801b00820da41cb883300c62fc2066c0dd015600ec02380450082004c024804b01ea1d5481a80eb02e6112c03880cd0e7103d606e80f5020609bc095c03b0036011c0228041007a0124025800916220da456b815b1609040e27d803f00760aa421286a9042203ac14f8d8102c632da07ac0f5193e1c3207ac7410526351433e8f530e7903c667680eb807601045a1801b007a28640ac836915ad0376055803b008212cc2468cd5010a335401d804109fa1aac1bf8047007a10bc6768146819b0b5445388a48157010401d80ab071640d43a6803b00820e2c06640ab8156159403880ea8157010434f803b01ba12cc24680ab01e21ca479e872481e3375412740dd8aca0374077c00b087503762b280dc81d7335421b40dd88520e6a06ac041007e1d543d38503091503462b486610f110336020869f0e863cf439e40cb886e328c21a40c7807604f2062c14f1f76054a061c10f04d902c627484731a41025608a863881132ce452d815915a5020e6d282ac80fb06d40dc851480ef36bc275406f80ee024a02ccc49004f13bc2848c8e803f138c1d0401b803e006c528803d143a04d4534401f803629440a08a688037006c51f8027026e286c01f8a45007a289c0088049003e061c044401f803628fc01381371436007c52580110386290411d829f0db9009e00d8a3f004e04ec53440279436277c01e8a27007e29140138a9d1481009e0f28186803700440248089007a289c077804114be00fc52280470092009c0d3805914ba01bc6df8a1b0036169c1a885a314c101be01f8a45007a289c4ef81e5030e020a02cc03f148a069c013803d144e03bc0208a5f03120bec02c89df062607942c481870b2e286c5348e9f025e28c202cc083007e29140d38027007a289c077804114be011c02280490096006c2d388a70b4629841aa8a68803f00fc01e8a270bb601bc04a801f00b2286a00fc0b113be008c0208a5f0026030c51f807d003e0c0417d8a6d0636297200fc06f007e00f45228a2701e2007c06282b1146204b452840c393be01bc01f803d0bb629140d58a2701e2011c0c481390246294451880c514d603742d482af002e33b4228844f14c2299418485c4816304dc0a180b1147d0306157801681630ac4528406f80de025600880491b7e286c11c808983162902037c089007a289c01f8a4500de02542ea8266812b010452f8a6105fa00fc01e85db0d32289c53583e914ca29140d580f10312168c2c78a3f089e1bbc1cf83a507461b9c37f83f50dc5022601e803f04be096a041cdbf143501be0208a5f007a289c1f48a650096011c1f3905914d501662d58a12803f06ac123875e803708ec2fa401780de006c00b8b2100b2007c4468073815a04240b94059802e2c840398a890036005c590801f00de223455f83cf170a2e1c34d85a10b52016450983e7002e2c8400f8abf00de2bd45cd888d015a006c7648173172e016c759831f1725) (q (ReplayFast.packedGroup 6 0x16b41f381811425020e18e808315fa00e4564815b029e2f4a041d047007206547828bd280e72f4c041812315fa00e4564815b14a202940398082814b112c5e8409f824a2bf204cc44717a1020e01c8ac916562f44097805d82aa2bf2029c0a7178a029404f8099170e28045288e3706920d5c0ff403997a603f40418b9f030e2bf402e844f07e6417454880f71ac62efc01c8ebb178a05d407f8053140103fe35a89f51779017607e805d01fe28040518bc508a21e3a02ec05d140203fe07e8081827e2f4202ec083179601745df83f702863b0c0118b9f179603fc7cc816b1d4e05d47698a510b120cf477e405d830e2bf4032802301062e7c5e580ff00720bfc0c689ef0b1e16642d38081067a2d245488f9908d601745b3418d810605d20c3c0fd030b04a45e8408381fa2ecc2418e2704a23d0c774842d010503f659581851d7a2bf407e8b9f02ae29445d981fb056a005a07ec0fd030d061607e8ec301fa06140c3ce27176506165958b9f056a2e1c7cc8bd1032e0d641a581f3176505d65cf81b102e903f659583f307ee2efc5a480fd173e06145008187056a2e1c5e8818d032f17cc7cc417582ea2d9a0c6c33d1f320d3c1ac834b178a28b40ff8a50830f357c5e88187069e3e620c3cf891f31061607e8b4907e62f447cc835b0be503f60c6818716920fcc5e583f7177e0bfc01c8b2b01fa0f9c0c28bd11f320d6c20786250a922f5402e86d916cd06360c38b4907e6357c5d98eeb1db23e620c3cb4902923d0c5d94185814e027c04c8bc514023a7452841438612050c7278bc48307022c22f4181848e05fe1028b7c82eb2e7c0d5817b16f905ae01c81891d4e2efa0a7c03714a1051e0948afc82870bfc1828bbf058a2ef207cc0f9004a0c2482b40d381da009401a82ff2095033e28f86eb07020d4c048401f803e033c038801f019e034c31083b109fa0d9c82483d5028e046c70a8c9b0d0e050c112870a828f412427483d5067a248c48988590e421c8c26e855b02d21a1433e861f202a34642e08cbd081a102c20e84c1028e354c3f941478a1a0844054852719f612340c183be81a70f5400f833d029e051c43387530e9e260408c811709ba20441508c3d030a1d5c3bf86850d0619f416782cd0b82172465e841d098206046a981e9010206dc2cc858d000e034c0bf4147819e007c0a38d3e829f033c00f8e15028f18ac2e48c9b0d0e050c0a78d4513020cac3f58923028e391409e88d6829f0a741e4403d807a34c20a3cfc9110d033e0a78147019e248c49084d507aa15543f99049187a1d5c341848d091e13ac2828cc1090a224425288ff05de400447a40cf82ea05ac0a780cf022a063442081871021063608a84dd054230f42b0868509820cac2e08d53042e25fa067c17509ba05ac0a78d27053a156c34185c9031a06140678e451151033e0a780cf02e9063626e829d200220420c3cf3f19361a1c728417582d6053c4e9898102ea210c693811503423cfc4e8862d1a3214ba0bac8d709e20cac1ea801f08ce15540ba89d10a0a066442181850536190c29c8e45091a15142e58485132e180c16e82eb06da0e541ce89c10822109c024846482eb235c11183d508ce1554684848f0b2218f4715884282d7053c1ea84670aaa05ac0ba89d31086235c111818713a214bc6848f38830f210c6ff84671b7612dc4cb417582d6053c00f8175030a0a8461e86850d0619f42e08cbd1e22235461884c10ce505d61ea855510821f7c72886830d1212946f88585103620f47069027105d05ae00f813509a6349c6238115051a05ac7d7855a82d719dc0a789d310863cc471586330cca274c33b89d109da3cc4647884282b3207c69f414f829e21e444288870f923ef43448585053e13e20a7c14710b2007c4438885084e1f240a781a11102123c6a0414f910e221414f821717a2005c2738be91b9a058c0fd8a20828f051c443814710863c7c4e9814784de3dd426e8f68827b34c419981d71a4e13fc1528335023a067400d40f5865a0cbc2bd401f82b2051c0a7801f0e6e1ccc40188e909c20614112829503a203d40b58d5303d206dc09e80d30b8e090a0b5c5c10d0a30f44ae413d83a20a540c284e10b1a166409e85d703d904f609e808081eb0f54186830701e904f614a8065065e04f20a7c01f12ba200c0a3829b030a30f434185c91c8a227469381150795007e0ac814702d61b14364884305a2137c194829d0ab6007c34286831a3217ec3088deb068a3bc40a7818300ca0c2c0518d0e82d717c40a341598ece051c4ae87571005051e0a38862829f0f541688ff301f20f820a3c68d19361a1c0a1c8b1110d04f61ea81d1044a3c4c13c413586623742095c10f08c9040e225844700a103d67aa83e081e3100473840eb886a10dc1fb8fc681bb104413940d189de034206ac4ad0bd2326c34785d91f4e14dc6f640cb8896031a004c00906f101460048050818f002410140ab8012121a04ac00909450216004841280c700247dc405f8012087a025c009088101260048a2a808f002437940458012072a015c0090055010600483b8807f002456d403d8012133a01dc009156d008600486668037002401040138012017a008c40902d6110a006c4ef13b900260068009002200ec01e80130036115c502401b807600f40ec4013801a002406a8010801b) (ReplayFast.packedGroup 6 0xc2c2e081e70d1e160464b864d1a4e068408a80d31af6162481189a508460f641ed857c81a7270c728887a819f14fc29d8011034228dc4e140cd820e0fcc6458ec30295032e08d827a818f329465c89a9120625a2053caf91492055c592409b86123c22036c04f003e209a00cca3b0d263292008c8cb116e00447b9888a802300444648c9f119a029c04d88c0802322dc05288cd003211dc06386f10dea01b44518d1708622304456816911961d2c027829f042e196c2b186850cfa1a1c34483a50c8232f42c185850cba004415e84b900fa125c172406d91961d2c73640198032032c4608169014a23340368aed1146056445b406d814a2334456806d0df9032e46384ed018e0294466842d085e16c404c88b7115a228c1ca832b05c20db46c285fe8033029446680c711961d2c00c842f116e39b445140198a1a00646768017042e013a063c0a51ae62332052c0a51195029e465800b115a01c444c88b707ae401469140a58136230426b88b70f56226473688a3075e3fa461f88ad0a7610ac6e388c6813722dc2f4868f0b02212461e804e812f0a2c09882848117004c00b82b314162c640ef8b3c80f7026c0f1407586ee3312035c435076a10ea031c37500f5014654b823b16d501262188ccc808b00242a7403f9362007c4e44039825e0d8201ac10b1e950086045846480130084004810f02e200ac666845100ea14aa010c0351aaa00240878171005600d4134803f0fae14ac01081f7008a0a041518baf01022ec2010c03504d2002c0388009021e05c40158021007600fc024801d1d1600240878171005609a401f852b0042002c21d845b0252050401c404985ee3eb201cc25d03f601145638a4f02b62bea01ac009021e05c4015803500e2101c295845708a23e245ff8aa107be3072010c009021e05c4015807100160ed429584c7004200e47e3832303f207ec16c801d1d16097482740398012043c0b8802b076a14ac3eb800b0092389c14082a3008a00e2024c009021e05c401583b50a56071c512803518060024087817100560ed429581c7144a00d4040838700922a34093862705460a942034049821e01161468407188e1c52004c099078a0f0c01d8035008a071c36a8051206e0264038805100123c147a74045806a02641e283c3007601c403580511f4500d6038800b021600d404c83c50786011401d806300a2039406b8f4b00d6005402487a8806b048c03881371692042c286813b08ea04e40158f150e6a007400a82d90092369438a8ac5006a2d945e78bc713f62edc52680f3012e0daa024c47501260ed434e83870a56071c23283230091028e2a9853f0bbd027e0668a56810711540638447199a100c03880831366257467189ca810711540638453088e105c20c840300e2002c04180a307a6027c025852a813f123424e82f5013e2964279867902fa4042051c9870aa2338c4c7408388aa031c0058083130e361c4b0408388aa031c201807107a6020c4a2896b134a13dc16883e10c1e30d46444083801601c4201845508a6031c29e80a30a56123424e809f01060d7c4bc40a3882e1064025409f9356270c6718954813311942318081820638a404040838ece15444aa83eb125d02060658025019602042a98427128a020c4c383d30a7a15ac34986911a32184443889a50cde0b446f5823310a1020e22584470016022a040c1030896111c04580810856031c0418d551a91020e6c780810856112c0638427020615446ef871520c218bc47340818aca112c22380ef011501d627d85730a9e071c64e8103025609b2039c2a30e2a004a035ce7b1f1214aa032c4e30652212a030cb5d0dca2e8a00cc10f0031017600580dc80ab328c1778503040a0e4a029c1c90056088201bc3d50ce900964e5801f1365006608888ee8027004c00c805316550066009803915920064528809702b6027c50040198026006460781251402028c5e2838117a500665e98081002601cc5008151014602842258bc5019e2e1a009c01314a200e4564819502b6061457e401397a6020c21e80551796004c17c8309006e2f12009c08300aa01745df8075178a357c5e88129015a2bf400c8367027e28040528099010601545e58073152200e45648013004a019405382bf0df500660568055179600e4564807315223eac035801900c228047cc80a5014e004e0d28175021e004a053c0251e123b5a052c0ad1cae020a03ac055087a01cc01b83171f310176041805500722b2403a8b2b1abe3c1402e4075870e02b47d58ead00ea2f4404c81bb09a20d64769409980aa01cc7cc408380aa2f2c04c8bbf00e62a4401c8ac9014a06545d981fb002e020c06940a597a2051c04c8bbf00aa2f2c0398a9117a200e45648bd30896034c0ad8175079e294204cc07300aa30ec7cc405580aa02645e94083835205fa02ac083178a00e45648073152203b401280a5165606540538bd3176607ec00b80fd18b60f9c1f88bbf05fa03dc345824500aa285a07bc1b7036a03dc5ea40fd80722b245958bb3032a055457e81fb002e08145be81a917a63aa45df8d7906ce029c0398a9101da00940b48a170756153435b40f78a9a2e7a052cbd10222020c5e28039159201cc54880ed004a00d4094813f15fa28040ad80a317a629445d98d6319da0f3c5df8017173e0bf40da858f01fe)))) (q (q (ReplayFast.packedGroup 6 0x26e01e8f2113a6234c29f8411135e026c010897d072a13dc1958fb30d261a4430185d106da0b7404f8e411105027e06c83fc807b00f448f8993135e220c112828f0d7d00f64d7809f11a638a44e9803d022a027c46989930cbe06843ff40598c6233a402c403d813e234c01e8e2913a500f64d7803d13263efc04f88d31a4e247c02cc059107d00f604f88d3023600f2050cd2711a5027e12280a1013e274a050c99311060fbc2e884c8813f264c0bc89af193e131204dc4110856060a03dc1331f1610a2028c3e7201611f201ecd27123d00d601a8123007900d659982b1174a00d401ec715152e0a340ed803d174a0ac411b8b33024a01ec0888c2f1e4a1f1a01ec28d00f6076c08881c7031601443e38f25016a2ba401e863e80f701ec5f5808117d101ee00b8143140e028401180c1051a0dcc599854b17ca043c0018613015a2f7c0c48a5700f616642ca85970b3a2fac724809f028e03e404d8a970f162b3a0a3c1af03522dac0bd8b7e82870a341b98b33027e2fa2060c0c1174902ee05d80b9015a0d3207ac127175d02a65d58017056a2d4c0b7817100563c2a028c051002501b617583fc80bb0e5402e405580aa0294036801b015219f461a8cb9194a332440388211206204a054c06d014a044465090230ff201c4411406d80aa01b2052c055014a20bc25f881c814b01540b4811100da1abc356801b0d4a38ec14c855d081a102c2c18689088a161415c82bb036a086a036c1110cfe1a3c2ae867d197a30c425c856d00d901560ac8055193e02a4052814a8153050c0888f710fd102962868143022205a40a6867f0b0a18dc6978eef1a0211141328263006702a433f8637088a0c240a685b70aba3754283868307521844304876d0b1a3c24019816080ab050c02a80f5014a052a07ac82b0e122022052c14902d2044433f8637088a1f141ce87bc80ab01547148049014a20ac0a487c4814b044481186830d1217442c280a51d6e053c40a40a5a04e050c0b4864f1d6e1efa02ac14301ea135c37687e902d2193c05287e50fc63b2c02a82ab009103d60888f710fdd01561b381430222135c81186ed0d0a19f434386890fd21a9c351864d197a160c2c281690c9e34bc77781471d120f5420e8d01088a1f9413282630a1e144408b8325065a3c34765843100aa1bec07a84eb032611fa0acc14302b2327c68b8f211c5201240ad87ef049620320adc11109ae40044028fd70fc5056668b8fcb028604440ac88051aca01c43fa415981ba050a0a8c6890d2e312a0a7c3ef0f850536344855c829738a40244149822217320a3c16d074a11120a1ce2900921f041308111026e1a0c34485d10b0a050c697881c82871f041f78f21102504de088855c825f0444009412b851a311a088c111193e1c52088c29d053e1f0425f87c8821705241aa814c81273fec049409d813a057a081c6410b82085c26084b906560cbc0f58f9f1efa323a07fc8dd11ce03f425f88e881fb03f407f88de81fb03f42a888e71a2e236446e88e11f06337a07fc16901fa154447388e109ba37da07ec8e711ba03f421888d9203a238207ec0fd199a239207ec8e711ba03f446f80ff0df2154207fc8e709ae2bb473688d881fb345c46c88e70e12237200dc873104e042c33e8c55003639d4485401b93660a7408586830b92006c07e88be803721cc0d089ad104e269c00d86631361006e413810b0d06172407f88bf0cfa31544d38e750206006c485410b987a26ca00dc6850d0634642e480ff117e0754693811f023a006c1999067128d040e413818f02f61cb408182a51215040e7c089b281ff26cc14e80fd8446098470f89a681f72b644f28ad081ef03dc0b88c5a81ef397422a80f3889e308a077cd31055903b607687e9053e2442076c2931f2503960508d0e81a72f845eb83df152502c6152825880cb2c1c4f38b0280931f7403287df01621f6c26b80490faa034c3e887d319321f3c48187d90a76039433e8c3518f903963ee80b11f7a1f6a069c7dd01621f6c48c80650fbe02c47db87da816301943ef80b10fa21f747f487d28163012400587d480cb327c3e587dd052601943ed90230cfa3d4c3e940658fa6327c3e587dd052601243ea807100ca1f32024c0d301621f743e980e50f9e10c402487db09ae3a24661811b0f95012606980e50f9e012405840e58fba03761608e6c81a71f4c3ef87dd019f033c33e863a819f30d42f440b18fa202c43ed80cf080a362a058c7d30fa203743e680b101a61f3a06ecd690fb9034e3e887dd058214b43e940cf9f7a1f72052c39d0b0d01661488c38809f17ac2b540119c56004200cc04f0032004402c829f1b6501660528019803213bc02c80d1190a033a02cc48d0032311c6608059019e196c33e8c3509de18a429d856680b313bc2bf81d10ad20a4429a8791138632942df866100b1033e62389168033034c00c80a580223ad443e40198546034c3c8878d014a0a3410b84db09de06844d28559019e270c4f884930922415432c8019001a00c40b380fb0652183206bc8af1cb5034e1468a36814b074414684db09de029448b8ca71b6632142758f6d002102960e781d309820a3410b84ef019e159c34786970b02161415b80d3014a09846c0887c81a713bc06785670d26190426d82170d2e161415b807d0576059c0b289f11f3e) (q (ReplayFast.packedGroup 6 0x2522027c101001d002e013804f00163fa4007400b804e002c2a8800f0b261fe2027c00b0aa1009e352800f801e252c013889b10c2200414d835c804f003c4a5894501aa185c7b180fe801f1cbc02e85510a7a003c07f804f09de159c349868f0d2e170432085d90b0a009c400404f81d6226c027814912a9013e0078ca501f21a3a007c05d0aa2018443088010536031c29e856b009e2514348816307ae003c486861b0e4e24bc201809f0131031e400806101d6226c02e85510e5e1cac10882150426075c62381a1054a349c0b68097024e25540c8817b037e078449781650c0a027c6f9878480c308a403080eb113613bc02e803104be377c1528d270162047407180c717150186075812b11350176430800b128a03dc075889b00c215b4349868f0c82176430580ff188e349c093880100ba3e7a030c945085624bc1958861001603ac44d81210342349c4aa811500c2200431e852f129d04864a280ff20c238bc79f40f789e613dc4aa8903125d03ae07b855110c203ac00540f98bb2251407f860b10c103de32a86910ba20fbc43040eb9d6a2002064ca7317d603ac0508436810f03d41a384d080f3151c02c40638e060a9c21a4035993e00d40b88125089e02ba01ac125010200d451c812502b23b0c01a80810f4900d601a8045024a020401a846502b61c4c031818300f2021c0928081006a11940ad871300c6060c03c812101920a8c0a940359f76049404080f900e20a8c0a98ae30a8e00d2070c02b0a9d02de53c838902ea3b02057c16f00560112033c4350705018665e8c351ffa108a028c4ef1a4e0a940d080510f1220ea029c429120900d60b085ef00b1005e0398017054a377c5f44017842e005c0398c9f018e101c0298c4f006a3734098812d024e2ccc503823514e62fac0b38023015e05fc0fc817d1d523c140308b7f0da22dac4f481771b2900d60398217002e014c0638c4f022a327c203812f00260a6c01a884d110e07dc0fd84ef0316019c2468abb180e153c676841110d9014e03981d7018e101c14581f703fa349414480530a9e000407380f71439014e06380530392015c05c8a1d0a8e37ec070801d0636052c05b8c02831732442b64011802201220c4c0f5026a04f205dcc9f00e5008605d8020815302a401040ef81de008209ec13d004100260048020808b0114010406b80d6008203ac0750041020e041802081d703ac010400b80160082017c02f0041061e3888020808301040104185870a00820c1c391004106061a68020807b00f4010404b80960082026c04d004105fe2868a7682fb14340e04179940600820baca350041023e047802082db0824010402b805600820b5c69f0041058672c802082b735fc01041599f960082038c0710041053e7ca8020829b3e34010414b8a1a0d920a4cd550041051e67380208287348401041399a720082099ccd100410496666802082471464010410f89fe008207ec4fd004103e627d802081eb13a401040dd894e0082063c50d185103061e08020816b0edc01040ab87660082050c3b10041027e1da802081370f140104095843a0082037c3bb004101b6294802080b314ac010404189fa0c8201ec331007900fe048806e807b13a41384021807a05a401f802102822d5412682a2804304bc010403f804204440098021007a05a45a981110aba1a242c282b904be1a1c2c1803f088604e420180210a9e2a8c24683df08de268a01fc021007a00ce088855d0d0e160c0b48443081a1114344858505760ae40da8032807b010401e803f00423fa40108e191991010601e8041007e008425f8984807b00f464f890700b237641e98021055623e202cc03d0082261201ec021007a01040888f73193e23ec6b280fd084e01642178c2280b300847b98c9f01ba23c2020c059008200fa02cc021022200f425f891d018d0106790803d804204442ae867d0042044401e890f1ea6266a01ec021133600f402089bf10ea07d46f240418042266c088855d0cfa32f401e82a9049a34fc2bc8972807b2fa4010899b007a0a9c25f89be807b266c461802110ea07d464f89be804326bc010891f0236016470a4021910600f408a8021137a05a441f829b0026049c709403d80820aa401e4041804226f40b489d31a4e234c4418471053620fa01ec021137a05a4441883f053600f44e98471014100f6441883f053600844de89af007a38a476588d312fa09846978d850bcd0086020803d1e42274c01089cd0a761ffc04d8883135e01b4152891e808300f479089d30042273429d87ff110626bc020891f00db0a3c2f04041807a3c844e98021139a32943498d190a761ffc04d8411110626bc41f8c9305362564213806d04b209a4135804108ca03d4693406d91062d2406982cb1886271a010c9af013600f4481897d06563c844e984f70822027c298806d00420e5404a82dd06da17fc64b84230236068448f40959856026a036c41102de05c404a854f00760bac03682530911027e04d803d120625f44d78f2113a63ecc3498603065613dc208809f00420e547ce836c813f026c0b78171012a330204dc03d11a63c844e9853f0136220c04f897d1f661a442e88249032205bc0b880b5139a141405540b5844614fc4d784691445027e441803d1e42274c20888d3135e10ac1fc82ef139a1ffc1ea84690145) (ReplayFast.packedGroup 6 0xc0a3800b0002100c00e80190852308c0b48b53002626944d584f305a231346008395187600541fe40138bfa0072001c03700510006002801d003205a40108001169e004c00183d110e1004e00380fd00ae02d405c80ad0166304c09980bf106e002a001c00302e62ea40848a9f046e004c0a08c1e8003001c01b801902d200141f880251cba2ccc01e802700e6001c02682a5005a153408985c300020b6c045402d8002285a013c007012a0212012c007011e0012010c00718422d540108e5c802b001c51983f7154e061a002c0150009008e0038179027e053200fc007014203d400c803d207a06141fb8c3b00f62872008c011108d006e05d801a803b02ec0124015817610da002cc23003a04a400289ff003a308c0a0813b025204fc5f581fb079e01fa002c005003200a468d800701ea28cc01f4005803e00a40028c23000e03040378347066e0fec3c7801501be00ec07040158176001c07780c8800b02ec6118007003e001400a80f10c262fac1a3802f01de080412d4015800a001c014806f066e2a2a002c01f000e1e3c00a805700b603740498c8b0a9e389c00240159d861e3c00f8007004604140f784010a9e048c00a805f0546042a011c78f066e007c64580051c4e153c74c8d4a803f411c00ecd1b0033001c05d8019003a007c4e0899f131a01540888d65001602ec4e08043006225da00fc019003e008c4c185931039008e00c84bf003f02ec00e8015086a26744c5853d003e363c011401f90ee262c77488c50186381406d82611581007605d801d138201744cf401d803a12fc4c1890119921a3c2af80a4803b26744c58911019621da00cc019003a267400f8911004e26ec0a389751eb637e40a488c4804f2444279853b01da178200fc01d133a21dc1ea801f137611a4279853b0146363c46280238312002a00fc139028e06444ba8cb90d2217440a48026803b12fc40e811109ca3604654867d133230d40a3838c803302ec4cf80bb003e26e200bc171015d005600a8007002e00d402280090132011c0358d4a802f001c01b8125007200c409e80370082008c7618007002a00b40928039006232c407480191b36039c6d280a7003a09f4077805b16760b5c1b08007024a00bc2fc837d002d01060038037024a00e401880f5012201d401fc10f00d900e62148360806f02ec21a402d805a346a018c0f5026900be04381230a9d008e0038125002a07643238039141e008c1ef80888047001c09281d9002a0e0c13f8361085228f41a78615105900662108cb1000900560038019002a411c55e80710106113c0058037063227da00ac0150032001c0118eb9005e01c4041809f00163e3c18c8e370d9d00be0a18435029e10a45f34023802a001c0118d271bb9008e0a185f7086a020c0ae40158032001c0118015013e02ac05a80a1005e3bdc0318ddd08360e3c086827f15d2341a017c019000e005405080b50156027c011802f083604340838aeb120900be00c8007002a027c0508428802b008c0038019002a053c020800b005e00c401b842913ed00de07e8e3706720602018c0fd1da605ac05b402f8106118200ac007004600b4038808300160c6400a80cd06de03ec062815504fe019200ace37002a047c7a28078802b1ea47978ec3002a051403c402d993e10d2011c023089e2af2011c0070032008472e808301e500660038023028610ec0168c5b157a006475c810701260012016c1430876020c5f34023800e008c01a80830876308a011c023054a3772011c00708662af462d8aab00a6076407a8207040a00fa00cc5f71af2019a00bc87910ee21ac7f4886e801b037420b8044800f005c02787c7002e013c0038049005e32bc41282230a7e00da003c00d002e013c41280230032000440c8403005e14f4277856d0d22186c66980d907ae1a5c2c283ed0d1e325c34986410c9a001c02780170d7a1b040eb81a1054a349c02880b11076025c08a849104be124c5038423006201a40724019804600bc277804f002e15b43498d19000e00b410886d3054a349c6ef883b025a034c1658e6f003100b601784ef009e005c412800d0f8e001c018825f03420a94058883b04ae2d241ea83cd02f608bc1188a828047004c006c12b000f00bc003802305920032011c6a51211003601784bf005e001c006816702ca05a42778061031615b434986411f3e0c2c34b85850d1e325c30185c1091a136c10b871d0e320f5438a82b7020601f4211860d0b12046408b81570ea20dc40f582dd039e15f416f8076801b00bc277856d0d2e161403082170e2a0aea003c4ef0046015436086bd104a0b2478d811b07aa15b4717861708460f64349868f0d2a3d6c258832f0c82174c2da8533045608b4003859f0c12003410c82b3011a057a006c00d005a3ddc0b3809c804713bc10b84db0afe03442b482c7067e0a440e885e50cc2008c78d8e7905760adc7cf877900d205940b380d680c301543f8402f805e01ca02ecf73122500be017804f802e0152017cc9f002e210a013c87704922312007cddf1a4e311c0938b528017003c00580bb12b9003e00780bb0016005c401400f801600bc05d800b129a04dc3448585128e04440b482bb045200ca005c00b001e0444067802708ba225a005c00f001612fc49f40278016009c007814900aa139402780cf1952))) (q (ReplayFast.packedGroup 2 0x2f40408d4a8007000400380710132002402280a9013e02f2000c073000e00640008111000a02940b484e50006033c0a8858505760844099800b1942158c342867d072a346461a80590caa123400780108007000400c801b000e00ca000c0070002100c0028003029e00f401b801f1876008a001c007000a) (q (ReplayFast.packedGroup 1 0x1c001800d000a152c041804b015100160038001008a001404d802a800b000400380170131000e0008419000e00040b78071013200240228003013e) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20166 : (runProg 6 (evenMask 217) (s20166,get4 s20166 0) p20166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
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
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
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
  intro h15 h31 h32 h42 h46 h47 h64 h78 h86 h87 h96 h106 h109 h122 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s20166 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5136 u86 86) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1166 87),(R (R Z6847 u64 64) u128 128),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R (R Z2241 u105 105) u123 123),(R (R (R Z7814 u46 46) u64 64) u128 128),(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3683⟩,⟨⟨(R Z250 u14 14),(R Z5411 u90 90),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1481,Z7084,Z1481,Z1481⟩,Z2639,Z3875⟩,⟨⟨(R u68 Z574 68),(R Z5559 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u4 Z1828 4),(R (R Z7367 u31 31) u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2843 117),(R Z4361 u126 126)⟩,⟨⟨Z873,(R Z5752 u126 126),Z873,Z873⟩,⟨Z2012,(R (R Z7617 u64 64) u128 128),Z2012,Z2012⟩,Z3331,(R Z4648 u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5167 u86 86) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1234 u86 86) u96 96),Z6910,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R (R Z7847 u47 47) u64 64) u128 128),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3724⟩,⟨⟨(R u4 Z346 4),Z5457,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1518,(R (R Z7167 u46 46) u47 47),Z1518,Z1518⟩,Z2699,(R Z4132 u86 86)⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z5583,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u68 Z1864 68),(R (R Z7433 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2904,Z4417⟩,⟨⟨(R u87 Z961 87),(R (R Z5823 u109 109) u114 114),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2040,(R Z7699 u31 31),Z2040,Z2040⟩,Z3412,(R Z4703 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5189 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1312 u58 58),(R (R Z6958 u64 64) u128 128),(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3778⟩,⟨⟨(R u1 Z389 1),(R Z5488 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1663 1),(R Z7245 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2735 53),(R (R Z4183 u86 86) u126 126)⟩,⟨⟨(R u78 Z694 78),(R Z5682 u109 109),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1937,(R Z7471 u47 47),Z1937,Z1937⟩,(R u57 Z3013 57),(R Z4532 u114 114)⟩,⟨⟨(R u68 Z1008 68),(R Z5852 u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2072,(R Z7756 u47 47),Z2072,Z2072⟩,Z3531,(R (R (R Z5080 u86 86) u90 90) u109 109)⟩⟩,⟨⟨⟨Z175,(R (R Z5361 u90 90) u126 126),Z175,Z175⟩,⟨(R u32 Z1395 32),(R (R Z7026 u64 64) u128 128),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R Z2504 u128 128),Z3826⟩,⟨⟨(R Z540 u79 79),(R Z5526 u114 114),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1782,(R (R Z7287 u46 46) u47 47),Z1782,Z1782⟩,(R u53 Z2760 53),Z4322⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),(R Z5723 u126 126),(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨Z1973,Z7523,Z1973,Z1973⟩,(R (R Z3183 u46 46) u58 58),(R Z4616 u126 126)⟩,⟨⟨Z1088,Z6734,Z1088,Z1088⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R Z7787 u31 31) u46 46),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,Z3596,(R Z5103 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5141 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1177 87),(R (R Z6862 u64 64) u128 128),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2249,(R (R Z7827 u46 46) u47 47),Z2249,Z2249⟩,Z3691⟩,⟨⟨Z281,(R Z5423 u109 109),Z281,Z281⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R Z7117 u64 64) u128 128),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R (R Z2663 u113 113) u123 123),Z3879⟩,⟨⟨(R u68 Z583 68),(R (R Z5564 u109 109) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u4 Z1836 4),(R (R Z7387 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 (R u87 Z2847 87) 117),Z4366⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R Z5795 u109 109),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨Z2024,(R Z7654 u31 31),Z2024,Z2024⟩,Z3351,(R Z4674 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5172 u86 86) u114 114),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u57 Z1248 57),Z6920,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2395 u106 106) u109 109) u126 126),Z3735⟩,⟨⟨(R u4 Z353 4),Z5463,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u87 Z1594 87),(R Z7179 u31 31),(R u87 Z1594 87),(R u87 Z1594 87)⟩,(R u124 Z2710 124),(R Z4136 u86 86)⟩,⟨⟨(R u78 Z682 78),(R Z5657 u114 114),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u53 Z1879 53),(R Z7450 u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R Z2909 u128 128),Z4496⟩,⟨⟨(R u4 Z976 4),(R Z5828 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2053,(R (R Z7726 u64 64) u128 128),Z2053,Z2053⟩,Z3422,(R Z4713 u126 126)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5321 u90 90) u114 114),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1363 u31 31),(R Z6989 u47 47),(R Z1363 u31 31),(R Z1363 u31 31)⟩,Z2482,Z3786⟩,⟨⟨(R u65 Z418 65),(R Z5495 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1698 65),(R (R Z7256 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2741 117),(R Z4187 u86 86)⟩,⟨⟨(R u78 Z699 78),Z5688,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1954,Z7477,Z1954,Z1954⟩,(R u124 (R u122 Z3093 122) 124),(R Z4545 u126 126)⟩,⟨⟨(R u68 Z1015 68),(R Z5859 u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2078,(R Z7760 u47 47),Z2078,Z2078⟩,Z3566,(R (R Z5087 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z5382 u90 90) u109 109),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u124 Z1429 124),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u124 Z1429 124),(R u124 Z1429 124)⟩,(R u57 (R u53 Z2518 53) 57),Z3830⟩,⟨⟨(R Z545 u79 79),Z5531,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1797,Z7295,Z1797,Z1797⟩,(R u117 Z2782 117),Z4336⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5728 u109 109),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1984,(R Z7533 u31 31),Z1984,Z1984⟩,(R (R Z3233 u31 31) u64 64),(R Z4624 u109 109)⟩,⟨⟨Z1098,Z6781,Z1098,Z1098⟩,⟨Z2198,(R (R (R (R Z7793 u31 31) u46 46) u64 64) u128 128),Z2198,Z2198⟩,Z3618,(R Z5108 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5147 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1182,(R (R Z6878 u46 46) u47 47),Z1182,Z1182⟩,⟨(R u124 Z2274 124),Z7835,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3710⟩,⟨⟨(R u87 Z323 87),Z5430,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u32 Z1502 32),(R (R Z7136 u64 64) u128 128),(R u32 Z1502 32),(R u32 Z1502 32)⟩,Z2672,Z3883⟩,⟨⟨(R u68 Z590 68),(R Z5570 u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u68 Z1851 68),(R (R Z7397 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2878,(R Z4389 u109 109)⟩,⟨⟨Z917,(R Z5809 u126 126),Z917,Z917⟩,⟨Z2028,(R (R Z7666 u64 64) u128 128),Z2028,Z2028⟩,Z3357,(R (R Z4687 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5178 u86 86) u114 114),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1291,(R (R Z6931 u64 64) u128 128),Z1291,Z1291⟩,Z2444,Z3741⟩,⟨⟨(R u68 Z367 68),Z5477,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1618 32),Z7190,(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u53 Z2724 53),(R (R Z4160 u86 86) u109 109)⟩,⟨⟨(R u78 Z686 78),Z5662,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u117 Z1900 117),(R (R Z7458 u31 31) u47 47),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2921 57),(R Z4508 u126 126)⟩,⟨⟨(R u4 Z984 4),(R Z5834 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2059,(R (R Z7738 u31 31) u47 47),Z2059,Z2059⟩,Z3462,Z4720⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5329 u90 90),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1373,(R (R Z7000 u64 64) u128 128),Z1373,Z1373⟩,Z2489,Z3793⟩,⟨⟨(R u42 Z450 42),(R Z5501 u126 126),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u42 Z1729 42),(R Z7268 u46 46),(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4291 u90 90) u114 114)⟩,⟨⟨(R u78 Z703 78),(R Z5697 u114 114),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1963,(R (R Z7483 u46 46) u47 47),Z1963,Z1963⟩,(R u57 (R u53 Z3110 53) 57),Z4550⟩,⟨⟨(R u53 Z1032 53),(R Z5868 u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2082,(R (R (R Z7765 u46 46) u64 64) u128 128),Z2082,Z2082⟩,Z3575,(R Z5093 u86 86)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z5395 u90 90) u109 109) u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1464,Z7042,Z1464,Z1464⟩,(R Z2582 u58 58),Z3840⟩,⟨⟨(R u4 Z554 4),Z5538,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1813,(R (R Z7306 u64 64) u128 128),Z1813,Z1813⟩,(R u53 Z2809 53),(R Z4345 u114 114)⟩,⟨⟨(R u78 Z799 78),Z5733,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z2003 u47 47),Z7567,(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z3257,(R Z4632 u109 109)⟩,⟨⟨(R u87 Z1156 87),(R (R Z6792 u64 64) u128 128),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2220,(R (R Z7802 u64 64) u128 128),Z2220,Z2220⟩,Z3633,(R (R Z5113 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5163 u86 86) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1202 32),(R Z6898 u47 47),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u124 Z2287 124),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3718⟩,⟨⟨(R u4 Z339 4),(R Z5448 u114 114),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1509,(R Z7155 u47 47),Z1509,Z1509⟩,(R Z2691 u60 60),Z3914⟩,⟨⟨(R u15 Z614 15),Z5577,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u68 Z1859 68),(R (R Z7410 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2891,(R Z4413 u126 126)⟩,⟨⟨(R u87 Z950 87),(R Z5818 u109 109),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2033,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2033,Z2033⟩,Z3375,Z4694⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5183 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1302,Z6940,Z1302,Z1302⟩,(R Z2452 u79 79),Z3762⟩,⟨⟨(R u68 Z377 68),(R Z5483 u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z7199 u47 47),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,(R u53 Z2728 53),(R Z4174 u86 86)⟩,⟨⟨(R u78 Z690 78),Z5676,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u117 Z1913 117),(R Z7465 u47 47),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R (R u57 Z2929 57) u58 58),Z4512⟩,⟨⟨(R u4 Z990 4),(R Z5842 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2067,(R Z7745 u47 47),Z2067,Z2067⟩,Z3493,(R (R Z5074 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5339 u90 90),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1390 u89 89) u123 123),(R Z7012 u46 46),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,Z2498,Z3803⟩,⟨⟨Z493,Z5521,Z493,Z493⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z7279 u46 46),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,(R u53 Z2756 53),(R (R Z4306 u90 90) u126 126)⟩,⟨⟨(R u15 Z710 15),(R Z5703 u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1967,Z7499,Z1967,Z1967⟩,(R (R (R Z3179 u46 46) u58 58) u64 64),Z4604⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),(R Z6521 u47 47),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u57 Z2100 57),(R (R Z7773 u31 31) u47 47),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3591,(R Z5097 u86 86)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z5402 u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1472,Z7072,Z1472,Z1472⟩,Z2623,Z3866⟩,⟨⟨(R u4 Z561 4),Z5554,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1818,(R Z7350 u47 47),Z1818,Z1818⟩,(R u117 Z2833 117),Z4353⟩,⟨⟨(R u1 Z825 1),(R (R Z5741 u114 114) u126 126),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2008,(R (R Z7587 u64 64) u128 128),Z2008,Z2008⟩,(R (R Z3263 u123 123) u125 125),(R (R Z4643 u109 109) u126 126)⟩,⟨⟨(R u87 Z1161 87),(R (R Z6828 u64 64) u128 128),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R (R Z2236 u105 105) u123 123),(R (R Z7807 u64 64) u128 128),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3671,(R (R Z5130 u86 86) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5137 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1169 87),(R Z6850 u31 31),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2242,(R (R (R Z7816 u47 47) u64 64) u128 128),Z2242,Z2242⟩,Z3684⟩,⟨⟨(R Z254 u14 14),(R (R Z5413 u90 90) u126 126),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1487,(R Z7086 u31 31),Z1487,Z1487⟩,Z2649,Z3876⟩,⟨⟨(R u68 Z577 68),(R (R Z5560 u109 109) u114 114),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u4 Z1831 4),(R Z7373 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2844 117),(R Z4362 u126 126)⟩,⟨⟨Z879,(R Z5789 u109 109),Z879,Z879⟩,⟨Z2013,Z7641,Z2013,Z2013⟩,Z3337,Z4656⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5168 u86 86) u109 109),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u57 Z1239 57),(R Z6913 u46 46),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2320 u46 46),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3727⟩,⟨⟨(R u4 Z347 4),(R Z5458 u114 114),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R (R (R Z1548 u86 86) u90 90) u96 96) u126 126),(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R (R (R Z1548 u86 86) u90 90) u96 96) u126 126),(R (R (R (R Z1548 u86 86) u90 90) u96 96) u126 126)⟩,(R u124 Z2700 124),(R Z4133 u86 86)⟩,⟨⟨(R u78 Z679 78),(R Z5586 u126 126),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1865,Z7434,Z1865,Z1865⟩,(R Z2906 u128 128),Z4419⟩,⟨⟨Z967,(R (R Z5824 u109 109) u114 114),Z967,Z967⟩,⟨Z2045,(R Z7703 u31 31),Z2045,Z2045⟩,Z3413,(R Z4704 u126 126)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5192 u86 86) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1313 u58 58),Z6964,(R Z1313 u58 58),(R Z1313 u58 58)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3780⟩,⟨⟨(R u1 Z392 1),Z5490,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1680,(R (R Z7247 u64 64) u128 128),Z1680,Z1680⟩,(R u53 Z2736 53),(R (R Z4184 u86 86) u126 126)⟩,⟨⟨(R u78 Z695 78),(R Z5683 u109 109),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1945 u46 46),(R (R Z7473 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z3014 57),Z4536⟩,⟨⟨(R u68 Z1010 68),(R (R Z5855 u114 114) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2073,Z7757,Z2073,Z2073⟩,Z3534,(R (R Z5081 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5362 u90 90),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1399 32),(R Z7028 u47 47),(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R Z2505 u128 128),Z3827⟩,⟨⟨(R Z541 u79 79),Z5527,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1787,(R (R (R Z7289 u46 46) u64 64) u128 128),Z1787,Z1787⟩,(R u53 Z2761 53),Z4324⟩,⟨⟨Z758,(R Z5725 u109 109),Z758,Z758⟩,⟨Z1974,Z7525,Z1974,Z1974⟩,(R (R (R Z3184 u46 46) u58 58) u64 64),Z4618⟩,⟨⟨Z1090,Z6740,Z1090,Z1090⟩,⟨(R (R u42 Z2160 42) u58 58),(R (R Z7788 u31 31) u47 47),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,Z3613,(R Z5104 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5142 u86 86) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1178 87),(R (R Z6868 u64 64) u128 128),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u42 Z2253 42),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3692⟩,⟨⟨(R u15 Z290 15),(R Z5425 u114 114),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z7127 u64 64) u128 128),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R (R Z2665 u113 113) u123 123),Z3880⟩,⟨⟨(R u68 Z586 68),(R Z5565 u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u4 Z1837 4),(R (R Z7392 u46 46) u47 47),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 (R u87 Z2848 87) 117),Z4378⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z5800 u126 126),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z2025,(R (R Z7656 u31 31) u46 46),Z2025,Z2025⟩,Z3352,(R Z4678 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5174 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u57 Z1253 57),(R Z6923 u31 31),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2432,Z3737⟩,⟨⟨(R u68 Z361 68),(R Z5473 u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u87 Z1597 87),(R Z7184 u46 46),(R u87 Z1597 87),(R u87 Z1597 87)⟩,(R Z2715 u114 114),(R Z4145 u86 86)⟩,⟨⟨(R u78 Z683 78),Z5658,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u53 Z1885 53),(R (R Z7452 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R Z2910 u128 128),(R Z4505 u126 126)⟩,⟨⟨(R u4 Z978 4),(R (R Z5830 u109 109) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2055,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2055,Z2055⟩,Z3424,(R Z4714 u126 126)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5323 u90 90),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1364 u31 31),(R (R Z6991 u64 64) u128 128),(R Z1364 u31 31),(R Z1364 u31 31)⟩,Z2484,Z3787⟩,⟨⟨(R u65 Z424 65),(R (R Z5497 u114 114) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1712,(R (R Z7261 u31 31) u46 46),Z1712,Z1712⟩,(R u117 Z2744 117),(R Z4188 u86 86)⟩,⟨⟨(R u78 Z700 78),(R Z5691 u126 126),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1955,(R (R Z7478 u64 64) u128 128),Z1955,Z1955⟩,(R u124 (R u122 Z3094 122) 124),(R Z4546 u126 126)⟩,⟨⟨(R u68 Z1016 68),(R (R Z5862 u114 114) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2079,(R (R Z7762 u64 64) u128 128),Z2079,Z2079⟩,Z3568,(R Z5088 u86 86)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5383 u90 90),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u124 Z1430 124),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u124 Z1430 124),(R u124 Z1430 124)⟩,(R u57 (R u53 Z2524 53) 57),Z3833⟩,⟨⟨Z546,(R Z5534 u109 109),Z546,Z546⟩,⟨Z1799,(R Z7298 u31 31),Z1799,Z1799⟩,Z2806,(R Z4338 u109 109)⟩,⟨⟨(R u32 Z777 32),(R (R Z5730 u109 109) u126 126),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1987,(R (R (R Z7538 u31 31) u64 64) u128 128),Z1987,Z1987⟩,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R Z4628 u109 109) u114 114)⟩,⟨⟨Z1100,(R Z6784 u31 31),Z1100,Z1100⟩,⟨(R Z2210 u47 47),(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3619,(R (R Z5109 u86 86) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5157 u86 86) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z1193 32),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u124 Z2276 124),(R (R Z7836 u64 64) u128 128),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3712⟩,⟨⟨(R Z329 u79 79),Z5443,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u32 Z1504 32),(R (R Z7141 u31 31) u46 46),(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2673,Z3884⟩,⟨⟨(R u68 Z592 68),Z5571,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u68 Z1853 68),Z7400,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R Z2880 u64 64),(R Z4390 u109 109)⟩,⟨⟨Z932,(R Z5812 u126 126),Z932,Z932⟩,⟨Z2029,(R (R Z7672 u64 64) u128 128),Z2029,Z2029⟩,Z3359,(R (R Z4688 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5179 u86 86) u114 114),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1296,Z6934,Z1296,Z1296⟩,(R (R Z2449 u79 79) u109 109),Z3756⟩,⟨⟨(R u68 Z371 68),(R Z5479 u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1620 32),Z7191,(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u53 Z2725 53),(R (R Z4166 u86 86) u114 114)⟩,⟨⟨(R u78 Z687 78),(R Z5672 u109 109),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u117 Z1903 117),(R (R (R Z7460 u31 31) u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2922 57),Z4509⟩,⟨⟨(R u4 Z986 4),(R (R Z5837 u109 109) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2062,(R (R (R Z7740 u31 31) u64 64) u128 128),Z2062,Z2062⟩,Z3463,(R Z4729 u126 126)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5332 u90 90) u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1375,(R (R Z7005 u31 31) u46 46),Z1375,Z1375⟩,Z2491,Z3799⟩,⟨⟨(R u42 Z456 42),(R Z5504 u126 126),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1735,(R Z7269 u47 47),Z1735,Z1735⟩,Z2753,(R Z4294 u90 90)⟩,⟨⟨(R u78 Z704 78),Z5698,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1964,(R (R (R Z7485 u46 46) u64 64) u128 128),Z1964,Z1964⟩,(R u57 (R u53 Z3116 53) 57),Z4551⟩,⟨⟨(R u53 Z1033 53),(R Z5871 u126 126),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,Z3579,(R (R Z5094 u86 86) u109 109)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5396 u90 90) u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1469 u31 31),(R Z7050 u47 47),(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R Z2584 u58 58),Z3841⟩,⟨⟨(R u4 Z555 4),(R Z5540 u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1814,(R (R Z7331 u64 64) u128 128),Z1814,Z1814⟩,(R u53 Z2817 53),(R Z4346 u114 114)⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5734,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z2004,Z7576,Z2004,Z2004⟩,(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4636 u109 109)⟩,⟨⟨(R u87 Z1157 87),Z6796,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2222,Z7803,Z2222,Z2222⟩,Z3642,(R Z5114 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5164 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1205 u23 23),(R (R Z6900 u64 64) u128 128),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R Z2290 u106 106),(R (R Z7842 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3719⟩,⟨⟨(R u4 Z340 4),(R Z5452 u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1511 32),(R (R Z7157 u64 64) u128 128),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R Z2692 u60 60),(R Z3966 u126 126)⟩,⟨⟨(R u15 Z615 15),(R Z5579 u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u68 Z1860 68),Z7416,(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2895,(R Z4414 u126 126)⟩,⟨⟨Z952,(R Z5819 u109 109),Z952,Z952⟩,⟨Z2034,(R (R (R Z7686 u47 47) u64 64) u128 128),Z2034,Z2034⟩,Z3376,Z4696⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5185 u86 86) u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1305,(R Z6942 u46 46),Z1305,Z1305⟩,(R (R Z2453 u79 79) u109 109),Z3763⟩,⟨⟨(R u68 Z378 68),(R Z5484 u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z7201 u64 64) u128 128),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,(R u53 Z2729 53),(R Z4176 u86 86)⟩,⟨⟨(R u78 Z691 78),(R Z5678 u126 126),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1919 u109 109),Z7466,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u57 Z3010 57),Z4520⟩,⟨⟨(R u68 Z999 68),(R Z5845 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2068,Z7746,Z2068,Z2068⟩,Z3498,(R (R Z5076 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5352 u90 90),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1391 u89 89) u123 123),(R Z7013 u47 47),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,(R Z2501 u128 128),Z3806⟩,⟨⟨(R u15 Z512 15),Z5523,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z7280 u47 47),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,(R u53 Z2757 53),(R (R Z4307 u90 90) u126 126)⟩,⟨⟨(R u15 Z716 15),Z5704,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1968,(R (R Z7511 u64 64) u128 128),Z1968,Z1968⟩,(R (R Z3180 u58 58) u64 64),Z4608⟩,⟨⟨(R u117 Z1067 117),Z6716,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2102 57),(R (R (R Z7781 u31 31) u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3593,(R Z5098 u86 86)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5403 u90 90) u114 114),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1473 u31 31),(R Z7078 u46 46),(R Z1473 u31 31),(R Z1473 u31 31)⟩,Z2634,Z3868⟩,⟨⟨(R u4 Z563 4),Z5555,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1822 4),(R Z7359 u47 47),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2834 117),Z4354⟩,⟨⟨(R u65 Z840 65),(R Z5745 u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2009,Z7592,Z2009,Z2009⟩,Z3317,(R (R Z4644 u109 109) u126 126)⟩,⟨⟨(R u87 Z1163 87),(R Z6844 u46 46),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R (R Z2238 u105 105) u123 123),Z7810,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3675,(R Z5131 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5139 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z1172 87),(R (R Z6852 u31 31) u46 46),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u42 Z2243 42),(R (R Z7822 u64 64) u128 128),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3686⟩,⟨⟨(R u78 Z269 78),(R Z5414 u90 90),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R (R Z1495 u89 89) u125 125),Z7087,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R (R Z2660 u113 113) u123 123),Z3877⟩,⟨⟨(R u68 Z580 68),(R Z5561 u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u4 Z1833 4),(R (R Z7382 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 (R u87 Z2845 87) 117),(R Z4363 u126 126)⟩,⟨⟨Z882,(R Z5792 u109 109),Z882,Z882⟩,⟨Z2018,(R (R Z7642 u64 64) u128 128),Z2018,Z2018⟩,Z3339,Z4660⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5170 u86 86) u109 109) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u57 Z1242 57),(R Z6914 u47 47),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2321 u47 47),(R (R (R Z7851 u46 46) u64 64) u128 128),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3729⟩,⟨⟨(R u4 Z351 4),Z5460,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u87 Z1590 87),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u87 Z1590 87),(R u87 Z1590 87)⟩,(R u124 Z2701 124),(R Z4134 u86 86)⟩,⟨⟨(R u78 Z680 78),Z5654,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1871,(R Z7441 u47 47),Z1871,Z1871⟩,(R Z2907 u128 128),(R Z4484 u109 109)⟩,⟨⟨Z970,(R (R (R Z5826 u109 109) u114 114) u126 126),Z970,Z970⟩,⟨Z2050,(R (R (R Z7704 u31 31) u64 64) u128 128),Z2050,Z2050⟩,Z3415,Z4706⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5315 u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1341,(R (R Z6970 u64 64) u128 128),Z1341,Z1341⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3782⟩,⟨⟨(R u1 Z398 1),(R Z5492 u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1689 65),(R Z7253 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2737 117),(R Z4185 u86 86)⟩,⟨⟨(R u78 Z697 78),(R (R Z5685 u109 109) u126 126),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R Z1949 u46 46),(R Z7475 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z3015 57),Z4538⟩,⟨⟨(R u68 Z1012 68),(R Z5856 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2076,(R (R Z7758 u64 64) u128 128),Z2076,Z2076⟩,Z3550,(R (R Z5084 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5371 u90 90) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1400 32),(R (R Z7030 u64 64) u128 128),(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R Z2506 u128 128),Z3828⟩,⟨⟨Z543,Z5528,Z543,Z543⟩,⟨Z1789,(R (R (R Z7291 u47 47) u64 64) u128 128),Z1789,Z1789⟩,(R u53 Z2762 53),Z4326⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5726 u109 109) u114 114),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1976,(R Z7527 u46 46),Z1976,Z1976⟩,Z3211,Z4620⟩,⟨⟨Z1093,(R Z6760 u46 46),Z1093,Z1093⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R Z7790 u31 31) u64 64) u128 128),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,Z3614,(R Z5106 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5144 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1179 87),(R (R Z6873 u64 64) u128 128),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u42 Z2255 42),(R (R Z7832 u64 64) u128 128),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3696⟩,⟨⟨(R Z304 u23 23),Z5427,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1500,(R Z7133 u46 46),Z1500,Z1500⟩,Z2666,Z3881⟩,⟨⟨(R u68 Z587 68),Z5567,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1838 4),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2859,Z4380⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z5801,(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z2026,(R Z7658 u31 31),Z2026,Z2026⟩,Z3353,(R (R Z4685 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5176 u86 86) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u57 Z1254 57),Z6925,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2433,Z3738⟩,⟨⟨(R u68 Z365 68),(R Z5475 u114 114),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z7185 u47 47),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u53 Z2721 53),(R (R Z4157 u86 86) u109 109)⟩,⟨⟨(R u78 Z684 78),Z5659,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u53 Z1888 53),(R Z7455 u31 31),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R Z2911 u128 128),(R Z4506 u126 126)⟩,⟨⟨(R u4 Z980 4),(R Z5831 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2056,(R (R (R Z7731 u47 47) u64 64) u128 128),Z2056,Z2056⟩,Z3427,(R Z4716 u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5325 u90 90) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1367 u31 31),(R Z6997 u46 46),(R Z1367 u31 31),(R Z1367 u31 31)⟩,Z2485,Z3789⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z5498 u114 114),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u42 Z1720 42),(R (R Z7262 u31 31) u47 47),(R u42 Z1720 42),(R u42 Z1720 42)⟩,(R u117 Z2745 117),(R Z4254 u90 90)⟩,⟨⟨(R u78 Z701 78),Z5692,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1957,(R Z7480 u47 47),Z1957,Z1957⟩,(R u124 Z3098 124),(R Z4548 u126 126)⟩,⟨⟨Z1023,(R Z5864 u126 126),Z1023,Z1023⟩,⟨Z2080,(R (R Z7763 u46 46) u47 47),Z2080,Z2080⟩,Z3570,(R Z5090 u86 86)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5388 u90 90) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1441 u90 90) u96 96),(R (R Z7036 u64 64) u128 128),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,Z2576,Z3835⟩,⟨⟨(R u4 Z548 4),Z5535,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1805,(R Z7303 u46 46),Z1805,Z1805⟩,(R u53 Z2807 53),Z4342⟩,⟨⟨(R u32 Z778 32),(R Z5731 u109 109),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1998 u47 47),(R Z7542 u46 46),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z4629 u109 109)⟩,⟨⟨Z1101,Z6787,Z1101,Z1101⟩,⟨(R Z2212 u47 47),(R Z7800 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3620,(R Z5110 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5158 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1196 32),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u124 Z2278 124),(R (R Z7837 u46 46) u47 47),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3713⟩,⟨⟨Z334,Z5445,Z334,Z334⟩,⟨Z1505,(R (R Z7142 u31 31) u47 47),Z1505,Z1505⟩,Z2689,Z3885⟩,⟨⟨Z599,(R Z5572 u114 114),Z599,Z599⟩,⟨(R u68 Z1854 68),Z7401,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z2881 u64 64),Z4394⟩,⟨⟨(R Z938 u23 23),Z5813,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2030,(R (R Z7677 u64 64) u128 128),Z2030,Z2030⟩,Z3372,(R Z4690 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5181 u86 86) u114 114) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1299,Z6936,Z1299,Z1299⟩,(R (R Z2450 u79 79) u109 109),Z3758⟩,⟨⟨(R u68 Z372 68),(R Z5481 u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1623 32),(R Z7193 u31 31),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u53 Z2726 53),(R Z4169 u86 86)⟩,⟨⟨(R u78 Z688 78),Z5673,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u117 Z1907 117),Z7462,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2927 57),Z4510⟩,⟨⟨(R u4 Z987 4),(R Z5838 u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2064,Z7742,Z2064,Z2064⟩,Z3465,(R Z4730 u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5336 u90 90),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1384,(R (R Z7006 u31 31) u47 47),Z1384,Z1384⟩,Z2493,Z3800⟩,⟨⟨(R Z461 u14 14),Z5505,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1760 u106 106),(R Z7275 u47 47),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2754 53),(R Z4298 u90 90)⟩,⟨⟨(R u15 Z706 15),(R Z5700 u126 126),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1965,(R (R (R Z7487 u47 47) u64 64) u128 128),Z1965,Z1965⟩,(R u57 (R u53 Z3122 53) 57),Z4552⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),(R (R Z6489 u64 64) u128 128),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R Z7768 u64 64) u128 128),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,Z3585,(R Z5095 u86 86)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5399 u90 90),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1470 u31 31),Z7068,(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R Z2585 u58 58),Z3854⟩,⟨⟨(R u4 Z557 4),Z5541,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1815,(R (R Z7342 u64 64) u128 128),Z1815,Z1815⟩,(R u53 Z2818 53),(R Z4347 u114 114)⟩,⟨⟨Z811,(R Z5736 u126 126),Z811,Z811⟩,⟨Z2005,(R (R Z7577 u64 64) u128 128),Z2005,Z2005⟩,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z4641 u109 109) u126 126)⟩,⟨⟨(R u87 Z1158 87),(R (R Z6805 u64 64) u128 128),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2224,(R Z7805 u47 47),Z2224,Z2224⟩,Z3644,(R Z5127 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5165 u86 86) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1215 87),Z6905,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z7843 u46 46) u47 47),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3721⟩,⟨⟨(R u4 Z341 4),Z5453,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1513 32),(R Z7160 u47 47),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u124 Z2697 124),(R (R Z4126 u86 86) u90 90)⟩,⟨⟨(R u78 Z631 78),Z5580,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u68 Z1862 68),(R (R Z7422 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2897,(R Z4415 u126 126)⟩,⟨⟨(R u87 Z954 87),(R (R Z5821 u109 109) u126 126),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z2038,(R (R Z7687 u64 64) u128 128),Z2038,Z2038⟩,Z3382,(R Z4701 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5186 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1310 u58 58),(R Z6943 u47 47),(R Z1310 u58 58),(R Z1310 u58 58)⟩,Z2454,Z3775⟩,⟨⟨(R u68 Z379 68),(R (R Z5486 u109 109) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R u32 Z1632 32) u64 64),Z7220,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,(R u53 Z2731 53),(R (R Z4181 u86 86) u126 126)⟩,⟨⟨(R u78 Z692 78),Z5679,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1924,(R (R Z7467 u64 64) u128 128),Z1924,Z1924⟩,(R u57 Z3011 57),(R Z4524 u109 109)⟩,⟨⟨(R u68 Z1004 68),(R Z5848 u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2070,(R (R Z7747 u64 64) u128 128),Z2070,Z2070⟩,Z3505,(R (R Z5077 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5354 u90 90),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1393 u89 89) u123 123),(R (R Z7015 u64 64) u128 128),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,Z2502,Z3808⟩,⟨⟨Z517,(R Z5524 u109 109),Z517,Z517⟩,⟨Z1765,(R (R Z7282 u64 64) u128 128),Z1765,Z1765⟩,(R u53 Z2758 53),(R (R Z4308 u90 90) u126 126)⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R Z5707 u126 126),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1971,(R Z7513 u31 31),Z1971,Z1971⟩,(R (R (R Z3181 u46 46) u58 58) u64 64),(R Z4613 u126 126)⟩,⟨⟨Z1084,Z6725,Z1084,Z1084⟩,⟨(R u42 Z2145 42),(R (R Z7783 u31 31) u46 46),(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z3594,(R (R Z5100 u86 86) u126 126)⟩⟩,⟨⟨⟨Z228,(R (R (R Z5406 u90 90) u114 114) u126 126),Z228,Z228⟩,⟨Z1475,(R Z7079 u47 47),Z1475,Z1475⟩,Z2635,Z3873⟩,⟨⟨(R u4 Z564 4),(R Z5557 u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1825 4),(R (R Z7361 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2835 117),Z4355⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R Z5748 u126 126),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z2010,(R (R Z7596 u64 64) u128 128),Z2010,Z2010⟩,Z3319,(R Z4645 u109 109)⟩,⟨⟨(R u87 Z1164 87),(R Z6845 u47 47),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R (R Z2239 u105 105) u123 123),(R (R Z7811 u64 64) u128 128),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3677,(R (R Z5132 u86 86) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5140 u86 86) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1175 87),(R (R (R Z6855 u31 31) u64 64) u128 128),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u42 Z2246 42),(R Z7824 u47 47),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3690⟩,⟨⟨(R Z277 u86 86),(R (R Z5417 u90 90) u126 126),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R (R Z1496 u89 89) u125 125),Z7097,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R (R Z2661 u113 113) u123 123),Z3878⟩,⟨⟨(R u68 Z581 68),(R Z5562 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1834 4),(R Z7384 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2846 117),(R Z4364 u126 126)⟩,⟨⟨Z885,(R (R Z5794 u109 109) u126 126),Z885,Z885⟩,⟨Z2021,(R (R Z7651 u64 64) u128 128),Z2021,Z2021⟩,Z3341,(R Z4668 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5171 u86 86) u109 109),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u57 Z1244 57),(R (R Z6916 u64 64) u128 128),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u78 Z2389 78),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3733⟩,⟨⟨(R u4 Z352 4),(R Z5462 u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1592,Z7176,Z1592,Z1592⟩,(R u124 Z2709 124),(R Z4135 u86 86)⟩,⟨⟨(R u78 Z681 78),Z5656,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u53 Z1874 53),(R (R Z7443 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2908,Z4488⟩,⟨⟨(R u4 Z973 4),(R (R Z5827 u109 109) u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2052,(R (R Z7722 u64 64) u128 128),Z2052,Z2052⟩,Z3417,Z4708⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5319 u90 90) u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1349,(R (R Z6981 u64 64) u128 128),Z1349,Z1349⟩,Z2481,Z3784⟩,⟨⟨(R u65 Z415 65),(R Z5494 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1692 65),(R Z7254 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2740 117),(R Z4186 u86 86)⟩,⟨⟨(R u78 Z698 78),(R Z5686 u109 109),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1952,(R Z7476 u47 47),Z1952,Z1952⟩,(R u124 (R u122 Z3092 122) 124),Z4540⟩,⟨⟨(R u68 Z1013 68),(R (R Z5858 u114 114) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2077,(R Z7759 u46 46),Z2077,Z2077⟩,Z3563,(R (R (R Z5086 u86 86) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z5372 u90 90),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1418 u60 60),(R (R Z7031 u46 46) u47 47),(R Z1418 u60 60),(R Z1418 u60 60)⟩,(R u57 (R u53 Z2512 53) 57),Z3829⟩,⟨⟨(R Z544 u79 79),(R Z5530 u126 126),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1796,(R (R Z7292 u64 64) u128 128),Z1796,Z1796⟩,(R u53 Z2763 53),Z4328⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5727 u109 109),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1977,(R (R Z7530 u64 64) u128 128),Z1977,Z1977⟩,(R (R Z3232 u47 47) u64 64),(R Z4622 u109 109)⟩,⟨⟨Z1097,(R Z6775 u46 46),Z1097,Z1097⟩,⟨Z2189,(R (R (R Z7791 u31 31) u46 46) u47 47),Z2189,Z2189⟩,Z3615,(R (R Z5107 u86 86) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5146 u86 86) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1181 87),(R (R Z6877 u64 64) u128 128),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2267 u60 60),(R Z7834 u47 47),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3707⟩,⟨⟨(R u87 Z317 87),(R Z5429 u126 126),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u32 Z1501 32),(R Z7134 u47 47),(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2667,Z3882⟩,⟨⟨(R u68 Z589 68),Z5568,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u68 Z1848 68),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2869,Z4388⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R (R Z5805 u114 114) u126 126),(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨Z2027,(R (R (R Z7659 u31 31) u64 64) u128 128),Z2027,Z2027⟩,Z3355,(R (R Z4686 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5177 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1290,(R Z6928 u46 46),Z1290,Z1290⟩,Z2435,Z3739⟩,⟨⟨(R u68 Z366 68),Z5476,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1617 32),(R (R Z7187 u64 64) u128 128),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u53 Z2722 53),(R (R Z4159 u86 86) u109 109)⟩,⟨⟨(R u78 Z685 78),(R Z5661 u126 126),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u53 Z1891 53),(R (R Z7457 u31 31) u46 46),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z2920 57),(R Z4507 u126 126)⟩,⟨⟨(R u4 Z982 4),(R (R Z5833 u109 109) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2058,(R (R Z7737 u31 31) u46 46),Z2058,Z2058⟩,Z3430,Z4718⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5328 u90 90),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1372,(R Z6998 u47 47),Z1372,Z1372⟩,Z2487,Z3791⟩,⟨⟨Z440,Z5499,Z440,Z440⟩,⟨(R u42 Z1726 42),(R (R (R Z7264 u31 31) u64 64) u128 128),(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R u117 Z2751 117),(R (R Z4290 u90 90) u114 114)⟩,⟨⟨(R u78 Z702 78),(R (R Z5696 u114 114) u126 126),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1961,(R (R Z7482 u64 64) u128 128),Z1961,Z1961⟩,(R (R u124 (R Z3103 u123 123) 124) u128 128),Z4549⟩,⟨⟨(R u53 Z1030 53),Z5865,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2081,(R Z7764 u46 46),Z2081,Z2081⟩,Z3574,(R Z5091 u86 86)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5390 u90 90) u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1447,Z7038,Z1447,Z1447⟩,(R Z2581 u58 58),Z3837⟩,⟨⟨(R u4 Z551 4),Z5537,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1808,(R Z7304 u47 47),Z1808,Z1808⟩,(R u53 Z2808 53),Z4344⟩,⟨⟨(R u78 Z797 78),(R Z5732 u114 114),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z2001 u47 47),(R (R Z7545 u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R (R Z3237 u31 31) u47 47),(R Z4630 u109 109)⟩,⟨⟨Z1102,(R Z6789 u46 46),Z1102,Z1102⟩,⟨(R Z2215 u47 47),Z7801,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3627,(R Z5111 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5159 u86 86) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1197 32),(R (R Z6883 u64 64) u128 128),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u124 Z2285 124),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3716⟩,⟨⟨(R u4 Z335 4),(R Z5446 u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1507,(R (R (R Z7144 u31 31) u64 64) u128 128),Z1507,Z1507⟩,(R Z2690 u60 60),Z3886⟩,⟨⟨(R u15 Z612 15),(R (R Z5575 u114 114) u126 126),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u68 Z1857 68),(R Z7402 u31 31),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R Z2883 u64 64),Z4408⟩,⟨⟨(R Z942 u23 23),(R Z5816 u126 126),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2032,(R (R Z7681 u64 64) u128 128),Z2032,Z2032⟩,Z3373,(R Z4692 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5182 u86 86) u114 114),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1300,(R Z6937 u31 31),Z1300,Z1300⟩,(R (R Z2451 u79 79) u109 109),Z3759⟩,⟨⟨(R u68 Z373 68),(R (R Z5482 u109 109) u114 114),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z7198 u46 46),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,(R u53 Z2727 53),(R Z4170 u86 86)⟩,⟨⟨(R u78 Z689 78),Z5675,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u117 Z1909 117),(R Z7464 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2928 57),Z4511⟩,⟨⟨(R u4 Z989 4),(R (R Z5841 u114 114) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2066,(R Z7744 u46 46),Z2066,Z2066⟩,Z3467,(R Z4732 u126 126)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5338 u90 90) u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1389 u89 89) u123 123),(R (R (R Z7008 u31 31) u64 64) u128 128),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,Z2495,Z3801⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5508 u126 126),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z7277 u64 64) u128 128),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,(R u53 Z2755 53),(R (R Z4305 u90 90) u126 126)⟩,⟨⟨(R u15 Z707 15),Z5701,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1966,(R (R Z7488 u64 64) u128 128),Z1966,Z1966⟩,(R u57 (R u53 Z3123 53) 57),(R Z4590 u109 109)⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),(R (R Z6491 u64 64) u128 128),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u57 Z2095 57),(R (R Z7772 u31 31) u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3589,(R (R Z5096 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5401 u90 90) u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1471 u31 31),Z7071,(R Z1471 u31 31),(R Z1471 u31 31)⟩,Z2613,Z3861⟩,⟨⟨(R u4 Z560 4),(R Z5551 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1817,Z7343,Z1817,Z1817⟩,(R u53 Z2820 53),Z4352⟩,⟨⟨(R u1 Z814 1),Z5737,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2007,Z7586,Z2007,Z2007⟩,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z4642 u109 109) u126 126)⟩,⟨⟨(R u87 Z1160 87),Z6823,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2233,Z7806,Z2233,Z2233⟩,Z3651,(R Z5129 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5166 u86 86) u109 109) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 Z1218 87),(R Z6908 u31 31),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R (R Z7845 u46 46) u64 64) u128 128),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3722⟩,⟨⟨(R u4 Z345 4),(R Z5456 u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1515 32),(R (R Z7166 u64 64) u128 128),(R u32 Z1515 32),(R u32 Z1515 32)⟩,Z2698,(R Z4130 u86 86)⟩,⟨⟨(R u78 Z633 78),(R Z5582 u126 126),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u68 Z1863 68),Z7428,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2901,(R Z4416 u126 126)⟩,⟨⟨(R u87 Z956 87),(R Z5822 u109 109),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z2039,(R (R Z7696 u64 64) u128 128),Z2039,Z2039⟩,Z3385,(R Z4702 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5188 u86 86) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1311 u58 58),(R (R Z6945 u64 64) u128 128),(R Z1311 u58 58),(R Z1311 u58 58)⟩,Z2472,Z3776⟩,⟨⟨Z387,(R Z5487 u109 109),Z387,Z387⟩,⟨Z1659,(R (R Z7237 u64 64) u128 128),Z1659,Z1659⟩,(R u53 Z2732 53),(R (R Z4182 u86 86) u126 126)⟩,⟨⟨(R u78 Z693 78),(R Z5680 u109 109),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1928,(R Z7470 u46 46),Z1928,Z1928⟩,(R u57 Z3012 57),Z4528⟩,⟨⟨(R u68 Z1006 68),Z5849,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2071,(R (R Z7753 u64 64) u128 128),Z2071,Z2071⟩,Z3527,(R (R Z5079 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5355 u90 90) u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1394,(R (R Z7021 u64 64) u128 128),Z1394,Z1394⟩,(R Z2503 u128 128),Z3823⟩,⟨⟨Z529,Z5525,Z529,Z529⟩,⟨Z1777,(R Z7284 u47 47),Z1777,Z1777⟩,(R u53 Z2759 53),(R Z4310 u90 90)⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R Z5717 u109 109),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨Z1972,Z7514,Z1972,Z1972⟩,(R (R Z3182 u46 46) u64 64),(R Z4614 u126 126)⟩,⟨⟨Z1087,(R (R Z6730 u64 64) u128 128),Z1087,Z1087⟩,⟨(R u42 Z2151 42),(R (R (R Z7786 u31 31) u64 64) u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3595,(R Z5101 u86 86)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R Z5410 u90 90) u126 126),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1476,(R (R Z7081 u64 64) u128 128),Z1476,Z1476⟩,Z2636,Z3874⟩,⟨⟨(R u4 Z566 4),Z5558,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1827 4),(R (R Z7366 u31 31) u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 (R u87 Z2836 87) 117),Z4356⟩,⟨⟨Z869,Z5749,Z869,Z869⟩,⟨Z2011,(R (R (R Z7604 u31 31) u64 64) u128 128),Z2011,Z2011⟩,Z3321,(R Z4646 u109 109)⟩,⟨⟨(R u87 Z1165 87),Z6846,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R Z2240 u123 123),(R (R Z7812 u46 46) u47 47),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3682,(R Z5134 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20166 ok20166)
