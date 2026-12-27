import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s36471 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424627) (lf 13960151120) (lf 90117)) (node (lf 1384489) (lf 1144052852273938460) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 8265105228598277226574) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484301) (lf 1153049057351761932) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403029131) (lf 138549069389948) (lf 127557845188696) (lf 10403029131)) (node (lf 3959857203) (lf 1135032461027147876) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 9371981942711529554020) (lf 1744981) (lf 1744981)) (node (lf 139654554501334) (lf 1044936278552674324) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 12013723795) (lf 1144027563976278094) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 1135033558256893996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1008925627905638552) (lf 1022413883442593828) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3260687) (lf 8560009910810986151962) (lf 3260687) (lf 3260687))) (node (node (lf 33537051025429) (lf 918833285130780700) (lf 33537051025429) (lf 33537051025429)) (node (lf 125908377247941) (lf 9298113878533520130106) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208364209916567371814) (lf 17181925470) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3375437) (lf 1153049058693939232) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597579) (lf 3416479) (lf 8560181066288524214332) (lf 1597579)) (node (lf 15637881001) (lf 1008905283181477940) (lf 15637881001) (lf 15637881001)) (node (lf 100949364581849158054887438) (lf 9371972923417646891086) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7315726385) (lf 891813890819145742) (lf 7315726385) (lf 7315726385))) (node (node (lf 79174300680324) (lf 138547391594540) (lf 79174300680324) (lf 79174300680324)) (node (lf 93091568025196665124454420) (lf 927843783054671916) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 972894631594852500) (lf 1044959917515800588) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1711436586065690684) (lf 127553281785876) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 954846693886673028) (lf 1144031962022789206) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8389107741) (lf 9371864822732938641460) (lf 8389107741) (lf 8389107741)) (node (lf 69825364451415) (lf 1022425978875985968) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440925) (lf 8560181047596826542106) (lf 3440925) (lf 3440925))) (node (node (lf 105014032031887) (lf 1026922976333217820) (lf 105014032031887) (lf 105014032031887)) (node (lf 127008023044291) (lf 9371954898024021098554) (lf 127008023044291) (lf 127008023044291)) (node (lf 860261) (lf 5903651734897633214476) (lf 860261) (lf 860261)) (node (lf 3359063) (lf 1153040263003439142) (lf 3359063) (lf 3359063)))) (node (node (node (lf 188423) (lf 102263641554972) (lf 17181425726) (lf 188423)) (node (lf 90671650296583557193433100) (lf 1008918477321011276) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1071970524325265550) (lf 8486529211176512684116) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007219) (lf 5903633724897170210836) (lf 2007219) (lf 2007219))) (node (node (lf 7600770206283894702214) (lf 963872583899070522) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9002839869819446395028) (lf 1135019264605519916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 1022435872601735188) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304358953199) (lf 7305658333195195957270) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2214797333) (lf 1144039658738401380) (lf 2214797333) (lf 2214797333)) (node (lf 12819325087) (lf 1008905279020679220) (lf 12819325087) (lf 12819325087)) (node (lf 141302345441441) (lf 1859768) (lf 141302345441441) (lf 141302345441441)) (node (lf 3457325) (lf 8560081971703559094304) (lf 3457325) (lf 3457325))) (node (node (lf 123705863954585) (lf 1008919572671741980) (lf 123705863954585) (lf 123705863954585)) (node (lf 7047094345) (lf 8265096220299510841420) (lf 7047094345) (lf 7047094345)) (node (lf 909355) (lf 7231862344203410636812) (lf 909355) (lf 909355)) (node (lf 3375457) (lf 7969930285327948841008) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1187973) (lf 10604306476) (lf 972886377472131142) (lf 1187973)) (node (lf 12819161231) (lf 1135023664934125652) (lf 12819161231) (lf 12819161231)) (node (lf 941365585509941392) (lf 9298194958719975735382) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958517) (lf 8560009907512451268628) (lf 958517) (lf 958517))) (node (node (lf 10805715085) (lf 1008918475643289676) (lf 10805715085) (lf 10805715085)) (node (lf 1531963) (lf 1026938369496236076) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 1022435873004388378) (lf 5973401673) (lf 5973401673)) (node (lf 3416479) (lf 108861718052886) (lf 3416479) (lf 3416479))) (node (node (lf 50031738707987) (lf 126454441230364) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624713411) (lf 8486421110491804434490) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1044959921408114758) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 7674737335355692335136) (lf 3522875) (lf 3522875))) (node (node (lf 88255274378863047984037892) (lf 1135024762163740700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893214411) (lf 8412724216084984234060) (lf 13893214411) (lf 13893214411)) (node (lf 2056395) (lf 103363488743436) (lf 2056395) (lf 2056395)) (node (lf 3506535) (lf 1044938479991849020) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 286731) (lf 3252619) (lf 14497022040) (lf 286731)) (node (lf 3288670245) (lf 113260301500460) (lf 3288670245) (lf 3288670245)) (node (lf 1062963875027697860) (lf 9371909873022863589454) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1040495) (lf 1153003977508569102) (lf 1040495) (lf 1040495))) (node (node (lf 11476787339) (lf 98964972404780) (lf 15570108510) (lf 11476787339)) (node (lf 12148170915) (lf 1144052854421438588) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 1022399588180606988) (lf 48933972254741) (lf 48933972254741)) (node (lf 25233784920) (lf 846758100114833428) (lf 25233784920) (lf 25233784920))) (node (node (lf 7748434236364146507923) (lf 1035944469373550597) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124085) (lf 7822257255745224917044) (lf 4094124085) (lf 4094124085)) (node (lf 12765696389844703002698) (lf 1044959919126413348) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227925) (lf 96767358402586) (lf 3227925) (lf 3227925))) (node (node (lf 33537319477261) (lf 98962086723612) (lf 33537319477261) (lf 33537319477261)) (node (lf 8412670172895966150788) (lf 8412679170193105797178) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805324288199) (lf 828740406157099020) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539277) (lf 855785095276511268) (lf 3539277) (lf 3539277)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 118759872987196) (lf 7158066364012550996100)) (node (lf 3959775243) (lf 954865386187817018) (lf 3959775243) (lf 3959775243)) (node (lf 114912858300615) (lf 8412679184486756958292) (lf 114912858300615) (lf 114912858300615)) (node (lf 1657385143260282928) (lf 140749837549582) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1171471) (lf 837768495797583924) (lf 1171471) (lf 1171471)) (node (lf 103915996995749) (lf 1008908577555300396) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098997070629994644) (lf 1022407284896333838) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1153060609606975724) (lf 1153049057888632852) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10256777027746147745798) (lf 126450683035653) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 68723570745373) (lf 8265069185507607035956) (lf 68723570745373) (lf 68723570745373)) (node (lf 12913288357932668993614) (lf 124806381682736) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3211553) (lf 118757591285786) (lf 3211553) (lf 3211553))) (node (node (lf 855771900802187414) (lf 927853678659469340) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8486466154191170060422) (lf 9298194943326812946490) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541542600) (lf 84671790792716) (lf 128108541542600) (lf 128108541542600)) (node (lf 3227993) (lf 855785096081817648) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1237127) (lf 123154228576284) (lf 8560226106682844512324) (lf 1237127)) (node (lf 90673421238059478307602444) (lf 1144026466142371916) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6510223439) (lf 9372081013107238862932) (lf 6510223439) (lf 6510223439)) (node (lf 2023603) (lf 8559964871516177481748) (lf 2023603) (lf 2023603))) (node (node (lf 3288473615) (lf 1008908580172857402) (lf 3288473615) (lf 3288473615)) (node (lf 4228276247) (lf 113255738097708) (lf 4228276247) (lf 4228276247)) (node (lf 118211661586583) (lf 1022413882503069718) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099734106302) (lf 846777895082229782) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10805780631) (lf 1144052852743716988) (lf 10805780631) (lf 10805780631)) (node (lf 139650796044446) (lf 8412724202890844700724) (lf 139650796044446) (lf 139650796044446)) (node (lf 140752589619360) (lf 17181728952) (lf 140752589619360) (lf 140752589619360)) (node (lf 3424565) (lf 936849888300892192) (lf 3424565) (lf 3424565))) (node (node (lf 123156108132504) (lf 1144027563506122780) (lf 123156108132504) (lf 123156108132504)) (node (lf 14564270279) (lf 9371900864724097204300) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133264657432618) (lf 7674638245168773726220) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3490145) (lf 972874282844225584) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1253521) (lf 113260301951054) (lf 140750776680518) (lf 1253521)) (node (lf 1071953479747289230) (lf 1026938373388664918) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1728595) (lf 1135030259721961562) (lf 1728595) (lf 1728595)) (node (lf 7852564565) (lf 7231862348601457147924) (lf 7852564565) (lf 7852564565))) (node (node (lf 14027071633) (lf 1144026464464650316) (lf 14027071633) (lf 14027071633)) (node (lf 94905178115550791936065562) (lf 123151745499180) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510288969) (lf 1022408385615937568) (lf 6510288969) (lf 6510288969)) (node (lf 3383707) (lf 936831192174034966) (lf 3383707) (lf 3383707))) (node (node (lf 102815008776339) (lf 102258474057756) (lf 102815008776339) (lf 102815008776339)) (node (lf 14161633475) (lf 7896134307331279798330) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 1044959922079203408) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440961) (lf 1153030366995988512) (lf 3440961) (lf 3440961))) (node (node (lf 125906229469349) (lf 126450683035676) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893197963) (lf 9298185946023162839116) (lf 13893197963) (lf 13893197963)) (node (lf 893029) (lf 1153025967607234572) (lf 893029) (lf 893029)) (node (lf 3457387) (lf 972881985465417790) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1507422) (lf 1204357)) (node (lf 11879653543) (lf 123155906297900) (lf 11879653543) (lf 11879653543)) (node (lf 1062962225558880396) (lf 1135020364117262414) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735119) (lf 7674566188674247294990) (lf 8523735119) (lf 8523735119))) (node (node (lf 7453250302387237781643) (lf 102263641554988) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 837768498751226002) (lf 954862082686615596) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311307530437) (lf 1022413881831981068) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007675) (lf 8560172037099036901396) (lf 1007675) (lf 1007675))) (node (node (lf 46732801187861) (lf 1008923973201428566) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064504365) (lf 8486340042399976734772) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825607806998102042) (lf 1022431475763118118) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211543) (lf 855785094605422618) (lf 3211543) (lf 3211543))) (node (node (lf 88521357615255) (lf 1135006070465789980) (lf 88521357615255) (lf 88521357615255)) (node (lf 47834057990211) (lf 1008908577555562554) (lf 47834057990211) (lf 47834057990211)) (node (lf 9076870068535266394278) (lf 828743704692031500) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490127) (lf 1153035864822644772) (lf 3490127) (lf 3490127)))) (node (node (node (lf 303109) (lf 3441023) (lf 17181409340) (lf 303109)) (node (lf 12550758563) (lf 1026922980225876026) (lf 12550758563) (lf 12550758563)) (node (lf 131405666967695) (lf 1008922871206723668) (lf 131405666967695) (lf 131405666967695)) (node (lf 958547) (lf 114358739402766) (lf 958547) (lf 958547))) (node (node (lf 9731956875) (lf 1035926877187244037) (lf 9731956875) (lf 9731956875)) (node (lf 103916265447573) (lf 1144016568389681196) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775721031) (lf 1022435872199081998) (lf 52232775721031) (lf 52232775721031)) (node (lf 1139548161054703804) (lf 7305631311597431685142) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 711652314142883974) (lf 1035951068523839584) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 138551150198964) (lf 954862083089530932) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332689952801) (lf 103366442049596) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178789) (lf 1153049058291286042) (lf 3178789) (lf 3178789))) (node (node (lf 1318945) (lf 1008918473160097820) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 927853679464792140) (lf 4899528773) (lf 4899528773)) (node (lf 128108541313192) (lf 6936696424625011425292) (lf 128108541313192) (lf 128108541313192)) (node (lf 3391835) (lf 101166881685552) (lf 3391835) (lf 3391835)))) (node (node (node (lf 204817) (lf 125351036682247) (lf 127556503011396) (lf 204817)) (node (lf 11879637135) (lf 1008919576832639054) (lf 11879637135) (lf 11879637135)) (node (lf 6510223377) (lf 1135024762163773526) (lf 6510223377) (lf 6510223377)) (node (lf 1859795) (lf 1153006176934510612) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 1035930175722176519) (lf 5435957261) (lf 5435957261)) (node (lf 170428463366166) (lf 1144027563506122796) (lf 170428463366166) (lf 170428463366166)) (node (lf 1108004270019068054) (lf 1022435872735952918) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141304359002337) (lf 12349259798) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12416393365) (lf 102265185058844) (lf 12416393365) (lf 12416393365)) (node (lf 4094042145) (lf 9371981916323250487348) (lf 4094042145) (lf 4094042145)) (node (lf 827491) (lf 15235252284) (lf 827491) (lf 827491)) (node (lf 3408183) (lf 140749837697056) (lf 3408183) (lf 3408183))) (node (node (lf 2617548835) (lf 1026937269984591900) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 8486466156383682871372) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 1153018271025725452) (lf 1941707) (lf 1941707)) (node (lf 3391845) (lf 17181311024) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1646745) (lf 117658348478550) (lf 8560262142076933308496) (lf 1646745)) (node (lf 1450033) (lf 123155906297946) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 1144039658134208602) (lf 6107586627) (lf 6107586627)) (node (lf 16980549845) (lf 828759098391920660) (lf 16980549845) (lf 16980549845))) (node (node (lf 1812111379) (lf 113258758094926) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559963) (lf 139646433181740) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311441764553) (lf 1022424878290599968) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260681) (lf 1153049058022850582) (lf 3260681) (lf 3260681))) (node (node (lf 102265185853586) (lf 117653515894812) (lf 102265185853586) (lf 102265185853586)) (node (lf 97926090784102505085681668) (lf 8486430117691059191866) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134705543946405) (lf 124809066037336) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195205) (lf 1153035864554209312) (lf 3195205) (lf 3195205))) (node (node (lf 1026919682161262724) (lf 1035951066443415580) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 42336231399437) (lf 7896161339924160348238) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501029) (lf 8560226075896518934540) (lf 8389501029) (lf 8389501029)) (node (lf 3408241) (lf 140750240546878) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 140753059119208) (lf 1204359)) (node (lf 12416524453) (lf 139648580960300) (lf 12416524453) (lf 12416524453)) (node (lf 44535523106831) (lf 9298167932724164952142) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718415) (lf 7674638246268285353998) (lf 17114718415) (lf 17114718415))) (node (node (lf 42334217805837) (lf 123154228576300) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538661720085) (lf 1026919677798285356) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311307415701) (lf 1022431474018287628) (lf 119311307415701) (lf 119311307415701)) (node (lf 2072701) (lf 8560226080294565445652) (lf 2072701) (lf 2072701))) (node (node (lf 83418980840616371656237060) (lf 1035945571099918422) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4094074909) (lf 7896125296833490157620) (lf 4094074909) (lf 4094074909)) (node (lf 53332690001999) (lf 101166881726512) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162395) (lf 103364428267546) (lf 3162395) (lf 3162395))) (node (node (lf 105014166282391) (lf 954865381221548060) (lf 105014166282391) (lf 105014166282391)) (node (lf 98531217821732469624815622) (lf 1144016568389943354) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274597) (lf 666609716973174796) (lf 7047274597) (lf 7047274597)) (node (lf 3391829) (lf 936849888703545382) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1351813) (lf 10603429893) (lf 118760007204926) (lf 1351813)) (node (lf 33538124898317) (lf 927853684028194892) (lf 33538124898317) (lf 33538124898317)) (node (lf 936862535504150670) (lf 1144030862041104468) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13651140117477859147826) (lf 9530228750) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 10671480971) (lf 927843786880041018) (lf 10671480971) (lf 10671480971)) (node (lf 103915996881045) (lf 112156226453548) (lf 103915996881045) (lf 103915996881045)) (node (lf 12617996333166656897094) (lf 1022413882368851988) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1720444884832075838) (lf 720658410059857942) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 963857191810515078) (lf 1035953267547095140) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516155) (lf 963869282344288308) (lf 516155) (lf 516155)) (node (lf 1585320401457250336) (lf 118759604641880) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260711) (lf 6936768493214165762080) (lf 3260711) (lf 3260711))) (node (node (lf 53328528777233) (lf 1144026463994478620) (lf 53328528777233) (lf 53328528777233)) (node (lf 5436416069) (lf 9298086866831360507980) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 720652912501719052) (lf 893003) (lf 893003)) (node (lf 3539291) (lf 7969849220534656024624) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1187975) (lf 126452897726492) (lf 114362497499206) (lf 1187975)) (node (lf 16040468623) (lf 963886879093735508) (lf 16040468623) (lf 16040468623)) (node (lf 123709085573321) (lf 9371954913417183887446) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007157) (lf 7674566191972782178324) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 1144016568994218042) (lf 9731956877) (lf 9731956877)) (node (lf 12416614552) (lf 1026937269984591916) (lf 12416614552) (lf 12416614552)) (node (lf 1777753) (lf 1022407285701640218) (lf 1777753) (lf 1777753)) (node (lf 141304291885280) (lf 7305757412386998288406) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 14564139161) (lf 117658348077084) (lf 14564139161) (lf 14564139161)) (node (lf 175925887369248) (lf 7896125300132025040954) (lf 175925887369248) (lf 175925887369248)) (node (lf 1876195) (lf 1022431477910601798) (lf 1876195) (lf 1876195)) (node (lf 3391803) (lf 846764697184600096) (lf 3391803) (lf 3391803))) (node (node (lf 8338730055520019054755) (lf 117653784674332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 1026932871938129996) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 936849886958714892) (lf 1958091) (lf 1958091)) (node (lf 3359079) (lf 891816092660973628) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1006739467) (lf 125354929856612) (lf 17181573200) (lf 1006739467)) (node (lf 401425) (lf 1035951070201561184) (lf 401425) (lf 401425)) (node (lf 14295916691) (lf 9371972933313251541088) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 846777894948012052) (lf 16443416757) (lf 16443416757))) (node (node (lf 10403094675) (lf 1035941170838618119) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276699) (lf 1144037459110920236) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622493385) (lf 124805307940896) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260685) (lf 7674566195271317061658) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236565) (lf 126450682658844) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840311491) (lf 954865381624414266) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 15571116136) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 10738188320) (lf 3211591) (lf 3211591))) (node (node (lf 10847144904496058220550) (lf 1135032458745249820) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124496039062568972) (lf 8486457150283939741774) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389500973) (lf 9396011020) (lf 8389500973) (lf 8389500973)) (node (lf 3506545) (lf 972886383511928902) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 155653) (lf 3473779) (lf 114361558089808) (lf 155653)) (node (lf 2751782949) (lf 98966650126380) (lf 2751782949) (lf 2751782949)) (node (lf 114912724033677) (lf 8412679181188222074958) (lf 114912724033677) (lf 114912724033677)) (node (lf 138554371768524) (lf 8559955861018387841038) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 11476770955) (lf 138549069406332) (lf 17181638744) (lf 11476770955)) (node (lf 483379) (lf 1144039660281905252) (lf 483379) (lf 483379)) (node (lf 48933972369477) (lf 9372081021903331885156) (lf 48933972369477) (lf 48933972369477)) (node (lf 206715971502168) (lf 140749837598740) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 14161207443) (lf 1144027563506122759) (lf 14161207443) (lf 14161207443)) (node (lf 9224218816401005428890) (lf 1144040757645852716) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 977398781112287384) (lf 1022420480512458788) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3326223) (lf 1153009475872096282) (lf 3326223) (lf 3326223))) (node (node (lf 33537051025421) (lf 927840484519739420) (lf 33537051025421) (lf 33537051025421)) (node (lf 7822338331541218279556) (lf 9371900854828492554298) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208364209366475784230) (lf 140753059471464) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3440973) (lf 828759099465662500) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1335443) (lf 3441021) (lf 7969930291925018607676) (lf 1335443)) (node (lf 1400875) (lf 1144013272002838580) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 9298194954321929224270) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7047094321) (lf 936849887092932622) (lf 7047094321) (lf 7047094321))) (node (node (lf 918813498284261508) (lf 139646432804869) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11363716799950764670996) (lf 954865381221548076) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1098997070630109332) (lf 1022398488803180558) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 14020088513050675347516) (lf 17181081620) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 954862087049461892) (lf 1144031962157006934) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 33538661785629) (lf 7822347327737772490804) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364451407) (lf 1022431476434206768) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473693) (lf 114359544709146) (lf 3473693) (lf 3473693))) (node (node (lf 105014031999119) (lf 1035930175722176540) (lf 105014031999119) (lf 105014031999119)) (node (lf 127008023109831) (lf 8486529196882861523002) (lf 127008023109831) (lf 127008023109831)) (node (lf 860233) (lf 6493947545257412608012) (lf 860233) (lf 860233)) (node (lf 3424599) (lf 11140841510) (lf 3424599) (lf 3424599)))) (node (node (node (lf 319495) (lf 117656804573212) (lf 140750239809598) (lf 319495)) (node (lf 90673421238059478307651620) (lf 1026932875830526028) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1712209) (lf 9298185950421209350228) (lf 1712209) (lf 1712209)) (node (lf 2056439) (lf 828744804740546580) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 102263507599418) (lf 1187857) (lf 1187857)) (node (lf 9002857884217955877012) (lf 1144026463994478636) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 15234924564) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304358953151) (lf 1153012774138593302) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 5972893717) (lf 1135033558256893957) (lf 5972893717) (lf 5972893717)) (node (lf 17114325179) (lf 1026919677798596660) (lf 17114325179) (lf 17114325179)) (node (lf 141302345375905) (lf 1507451) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522861) (lf 1153018272367902752) (lf 3522861) (lf 3522861))) (node (node (lf 123705863954577) (lf 1026933971449659420) (lf 123705863954577) (lf 123705863954577)) (node (lf 7047159881) (lf 8412670172889455689804) (lf 7047159881) (lf 7047159881)) (node (lf 811083) (lf 91268860657676) (lf 811083) (lf 811083)) (node (lf 3408225) (lf 114361021104176) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1253509) (lf 98966650789940) (lf 1153040265150922822) (lf 1253509)) (node (lf 16040583311) (lf 1144030864188883028) (lf 16040583311) (lf 16040583311)) (node (lf 1008921229322190992) (lf 9372081014206750490710) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8389566565) (lf 1153009475469443092) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879456909) (lf 1026932874152804428) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124558541550665770) (lf 1035945568885194796) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973401625) (lf 15234973722) (lf 5973401625) (lf 5973401625)) (node (lf 3449251) (lf 891795195900248086) (lf 3449251) (lf 3449251))) (node (node (lf 50031738707979) (lf 138549069316124) (lf 50031738707979) (lf 50031738707979)) (node (lf 14161584323) (lf 9298077849736501100602) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 1022435876628267088) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 108862389141536) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414891845003001860) (lf 1144031961552699420) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980291) (lf 9298167931624653324364) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 846753702068322316) (lf 1663147) (lf 1663147)) (node (lf 3539303) (lf 140750106329148) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 548875) (lf 3375481) (lf 118759604600920) (lf 548875)) (node (lf 7046766629) (lf 116558836432940) (lf 7046766629) (lf 7046766629)) (node (lf 936861435992506508) (lf 1008919572671840334) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 909391) (lf 8559982882616152113166) (lf 909391) (lf 909391))) (node (node (lf 13624270987) (lf 102258474057733) (lf 2097246) (lf 13624270987)) (node (lf 12148170899) (lf 837768490630152236) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623812) (lf 1022401787203895308) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1024123) (lf 8560136008302017871892) (lf 1024123) (lf 1024123))) (node (node (lf 1220629) (lf 1135023663256404052) (lf 1220629) (lf 1220629)) (node (lf 4094124077) (lf 7896044232040197341236) (lf 4094124077) (lf 4094124077)) (node (lf 12765696389844703002650) (lf 1022413883576811558) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277077) (lf 792718203121172506) (lf 3277077) (lf 3277077))) (node (node (lf 33537050976269) (lf 1008905279020367900) (lf 33537050976269) (lf 33537050976269)) (node (lf 8412670172896167501956) (lf 8486466146488078221370) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805324288167) (lf 5682263784414951669772) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359055) (lf 12349374500) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1089541) (lf 3359103) (lf 972880879913992252) (lf 1089541)) (node (lf 1400995) (lf 963872585442574394) (lf 1400995) (lf 1400995)) (node (lf 114912858300559) (lf 8486466160781729382484) (lf 114912858300559) (lf 114912858300559)) (node (lf 1657385142991847472) (lf 8560136005003482988558) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1215980696489771014) (lf 963869285229969460) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 103915996995733) (lf 1026922976333217836) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761367) (lf 1022413881966198798) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345131196) (lf 84672461881366) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118207768879251) (lf 138547391594586) (lf 118207768879251) (lf 118207768879251)) (node (lf 139100906021045) (lf 8412643138097551884340) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 1044959919931719728) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 10335535130) (lf 3244321) (lf 3244321))) (node (node (lf 855771900802187406) (lf 954875276826345500) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8486466157489772093574) (lf 9371981919621785370682) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108541542568) (lf 1153006176397639692) (lf 128108541542568) (lf 128108541542568)) (node (lf 3277145) (lf 936849889374634032) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1368199) (lf 123154362794012) (lf 1153035866970128452) (lf 1368199)) (node (lf 12819243179) (lf 954876381304094798) (lf 12819243179) (lf 12819243179)) (node (lf 5436465169) (lf 1008923970718351446) (lf 5436465169) (lf 5436465169)) (node (lf 2056419) (lf 5903651739295679725588) (lf 2056419) (lf 2056419))) (node (node (lf 5435957263) (lf 1026922978548154426) (lf 5435957263) (lf 5435957263)) (node (lf 4228177943) (lf 1008919572671741996) (lf 4228177943) (lf 4228177943)) (node (lf 135804116066455) (lf 124806919012374) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061709118619838) (lf 891813891356016662) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 12416393367) (lf 1144052852877934716) (lf 12416393367) (lf 12416393367)) (node (lf 4228358193) (lf 9298167918430513791028) (lf 4228358193) (lf 4228358193)) (node (lf 140752589553824) (lf 1022424880169648188) (lf 140752589553824) (lf 140752589553824)) (node (lf 3473717) (lf 12349341728) (lf 3473717) (lf 3473717))) (node (node (lf 123156108132496) (lf 963886874261880860) (lf 123156108132496) (lf 123156108132496)) (node (lf 15638012103) (lf 963882476483821644) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 96766418878476) (lf 1958125) (lf 1958125)) (node (lf 3514795) (lf 1153040263674527792) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384593) (lf 113260301967438) (lf 1153049061244076102) (lf 1384593)) (node (lf 1071961176731369614) (lf 1035945572643422294) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 5839167571) (lf 1144037459110920282) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 8560027921910960783380) (lf 7852564533) (lf 7852564533))) (node (node (lf 14027202705) (lf 963883578881130574) (lf 14027202705) (lf 14027202705)) (node (lf 94905178124557991190806554) (lf 125351037190188) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288921) (lf 1022413883174158368) (lf 6510288921) (lf 6510288921)) (node (lf 3178761) (lf 1153035863883120662) (lf 3178761) (lf 3178761))) (node (node (lf 102815008776331) (lf 112155286667292) (lf 102815008776331) (lf 102815008776331)) (node (lf 8338874188302428700867) (lf 927843783860142138) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644037) (lf 140751447810128) (lf 134705812644037) (lf 134705812644037)) (node (lf 3473729) (lf 114359947362336) (lf 3473729) (lf 3473729))) (node (node (lf 810740302977712260) (lf 138546787336220) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 927853687049044106) (lf 9371972922318135263308) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1024109) (lf 107761535320076) (lf 1024109) (lf 1024109)) (node (lf 3539307) (lf 12752191550) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 15570763880) (lf 1335429)) (node (lf 12416524455) (lf 125354929586220) (lf 12416524455) (lf 12416524455)) (node (lf 1062963875027648652) (lf 1144027563506221134) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114718439) (lf 720654012013346830) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 112159112134700) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 963869282075574316) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 1022420478901846028) (lf 119311307530389) (lf 119311307530389)) (node (lf 2072827) (lf 108861583835156) (lf 2072827) (lf 2072827))) (node (node (lf 83417800140907063963435012) (lf 1026938371710943318) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33539064438813) (lf 9371783757939645825076) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690034775) (lf 1022435873809694758) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 936849887898239002) (lf 3227927) (lf 3227927))) (node (node (lf 88521357615247) (lf 1144013269854748700) (lf 88521357615247) (lf 88521357615247)) (node (lf 56630687948871) (lf 1026922976333479994) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076843046387410583718) (lf 6936642381429482881036) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178833) (lf 17181212708) (lf 3178833) (lf 3178833)))) (node (node (node (lf 565253) (lf 3473791) (lf 140750105591868) (lf 565253)) (node (lf 12550758539) (lf 1035930179480633402) (lf 12550758539) (lf 12550758539)) (node (lf 113813078204559) (lf 1026937269984641108) (lf 113813078204559) (lf 113813078204559)) (node (lf 811091) (lf 1153035863346249742) (lf 811091) (lf 811091))) (node (node (lf 10671497359) (lf 1135006071070359604) (lf 10671497359) (lf 10671497359)) (node (lf 134702859493557) (lf 927853678659469356) (lf 134702859493557) (lf 134702859493557)) (node (lf 52232775720983) (lf 15234875406) (lf 52232775720983) (lf 52232775720983)) (node (lf 2089087) (lf 7674566193072293806102) (lf 2089087) (lf 2089087))) (node (node (lf 7895918115861830975622) (lf 1135030260326170720) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16912982202) (lf 8265096207105371308084) (lf 16912982202) (lf 16912982202)) (node (lf 53332287299617) (lf 104465953480766) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195173) (lf 6494001599448057430048) (lf 3195173) (lf 3195173))) (node (node (lf 2214830105) (lf 1026932871938015260) (lf 2214830105) (lf 2214830105)) (node (lf 5436416071) (lf 8265069198701746569292) (lf 5436416071) (lf 5436416071)) (node (lf 128108407095464) (lf 7674566187574735667212) (lf 128108407095464) (lf 128108407095464)) (node (lf 3440987) (lf 1044936280431722544) (lf 3440987) (lf 3440987)))) (node (node (node (lf 598033) (lf 125353386082332) (lf 17181474884) (lf 598033)) (node (lf 16040468647) (lf 1026933975342153806) (lf 16040468647) (lf 16040468647)) (node (lf 101553310987325458780586000) (lf 1144031961552732246) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 6493974571253223391252) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 1135009369605242938) (lf 3288604689) (lf 3288604689)) (node (lf 1396149972701069334) (lf 963886874261880876) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 9076770979996205891734) (lf 15234940950) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304291885280) (lf 101165136855062) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 14563877013) (lf 112160789856284) (lf 14563877013) (lf 14563877013)) (node (lf 175926021685296) (lf 9372080995515052818484) (lf 175926021685296) (lf 175926021685296)) (node (lf 843875) (lf 1044959920737026108) (lf 843875) (lf 843875)) (node (lf 3424567) (lf 7674692299359418548256) (lf 3424567) (lf 3424567))) (node (node (lf 11208532131) (lf 1035944469373550620) (lf 11208532131) (lf 11208532131)) (node (lf 14564335817) (lf 9298122895628379537484) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 846777894411141132) (lf 1941675) (lf 1941675)) (node (lf 3424613) (lf 140749300285488) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1646761) (lf 10604290138) (lf 1153040265822011472) (lf 1646761)) (node (lf 3288702993) (lf 138549069316186) (lf 3288702993) (lf 3288702993)) (node (lf 6107586579) (lf 1135033558256894042) (lf 6107586579) (lf 6107586579)) (node (lf 16980549813) (lf 96766955749396) (lf 16980549813) (lf 16980549813))) (node (node (lf 1812127763) (lf 1008919575154917454) (lf 1812127763) (lf 1812127763)) (node (lf 103916399648939) (lf 1026943867054456876) (lf 103916399648939) (lf 103916399648939)) (node (lf 119311441764505) (lf 1022425977802244128) (lf 119311441764505) (lf 119311441764505)) (node (lf 3326217) (lf 6493974574551758274586) (lf 3326217) (lf 3326217))) (node (node (lf 102265185853578) (lf 6040158236) (lf 102265185853578) (lf 102265185853578)) (node (lf 97926681115941660810297348) (lf 9298086856935755857978) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041039229124) (lf 1044959922616074328) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227973) (lf 118757993938976) (lf 3227973) (lf 3227973))) (node (node (lf 1026919682362613892) (lf 1135030259721961500) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 44535388872717) (lf 954876376740692046) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 1153035863212032012) (lf 7315693645) (lf 7315693645)) (node (lf 3441009) (lf 13154844740) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 107764756545596) (lf 1335431)) (node (lf 15637749925) (lf 918833290633904180) (lf 15637749925) (lf 15637749925)) (node (lf 52232238784527) (lf 9371954909019137376334) (lf 52232238784527) (lf 52232238784527)) (node (lf 2089199) (lf 96766553096206) (lf 2089199) (lf 2089199))) (node (node (lf 80999653353768227677749252) (lf 125353251864620) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11363716799950764785700) (lf 1135006070465789996) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 134704738771093) (lf 1022435872064864268) (lf 134704738771093) (lf 134704738771093)) (node (lf 1711436586065756268) (lf 1153035863748902932) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 117110136283283) (lf 1135024762163740677) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107765) (lf 918833286070501428) (lf 8389107765) (lf 8389107765)) (node (lf 69825498701911) (lf 124806919225392) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195163) (lf 104463939911706) (lf 3195163) (lf 3195163))) (node (node (lf 105014166282383) (lf 963872580610506780) (lf 105014166282383) (lf 105014166282383)) (node (lf 98531217821735768226848774) (lf 8412724206189379584058) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7047274597) (lf 1153002877862707212) (lf 7047274597) (lf 7047274597)) (node (lf 3424597) (lf 12349390886) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1613957) (lf 10604290076) (lf 8560262132181328658494) (lf 1613957)) (node (lf 33538393350181) (lf 954875281792467020) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781587041621250719886) (lf 8412724220483030745172) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023669) (lf 17181032462) (lf 2023669) (lf 2023669))) (node (node (lf 113810124955787) (lf 954865384510095418) (lf 113810124955787) (lf 113810124955787)) (node (lf 6936804533563976614036) (lf 1008918473160097836) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12617996333166656897046) (lf 124806918995988) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1720444884831944766) (lf 8560009908611962896406) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 1677910037) (lf 1035953267681312868) (lf 1677910037) (lf 1677910037)) (node (lf 8523341883) (lf 8265105214304626065460) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401054597152) (lf 124809066774616) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309863) (lf 7674638256163890004000) (lf 3309863) (lf 3309863))) (node (node (lf 6509830173) (lf 954876376337989660) (lf 6509830173) (lf 6509830173)) (node (lf 5973286981) (lf 9371873843126332932172) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 8560009903114404757516) (lf 892971) (lf 892971)) (node (lf 3244383) (lf 104465416306736) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1253511) (lf 138547391594524) (lf 936857580453101638) (lf 1253511)) (node (lf 12819194023) (lf 116558836482132) (lf 12819194023) (lf 12819194023)) (node (lf 123709085573265) (lf 8486529212276024311894) (lf 123709085573265) (lf 123709085573265)) (node (lf 1024117) (lf 7969714097152671875092) (lf 1024117) (lf 1024117))) (node (node (lf 10805715087) (lf 927853682350473292) (lf 10805715087) (lf 10805715087)) (node (lf 101716906541208) (lf 1144030862041055276) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287348821) (lf 1022413882771505178) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249059040) (lf 7969840199041750106134) (lf 17249059040) (lf 17249059040))) (node (node (lf 1269787) (lf 10603937820) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 918836584605384762) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 1022435875957178438) (lf 1892579) (lf 1892579)) (node (lf 3440955) (lf 8560136014899087638560) (lf 3440955) (lf 3440955))) (node (node (lf 1351717) (lf 1008923970718318620) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 1035940071327088716) (lf 5302231115) (lf 5302231115)) (node (lf 1958059) (lf 12349177868) (lf 1958059) (lf 1958059)) (node (lf 3408231) (lf 936852088934760508) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1812045835) (lf 126454441230341) (lf 140751447769168) (lf 1812045835)) (node (lf 11879645328) (lf 1135030262003892320) (lf 11879645328) (lf 11879645328)) (node (lf 14430134467) (lf 9298194964217533874272) (lf 14430134467) (lf 14430134467)) (node (lf 17114783975) (lf 855785094202769428) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013707411) (lf 1135020364721520718) (lf 12013707411) (lf 12013707411)) (node (lf 105015911211163) (lf 1035953265466703916) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622493337) (lf 1044959918857977888) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162383) (lf 7969714100451206758426) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 138546786959388) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182403) (lf 8265096210403906191418) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 2097251) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 127554087092256) (lf 3227975) (lf 3227975))) (node (node (lf 15503532199) (lf 1144039658134208540) (lf 15503532199) (lf 15503532199)) (node (lf 114912724082885) (lf 9298113889528636407886) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 127552744914956) (lf 7315497005) (lf 7315497005)) (node (lf 3539313) (lf 13289062470) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 286725) (lf 3506547) (lf 1044949475108126800) (lf 286725)) (node (lf 3288670247) (lf 102265185058860) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323533) (lf 8486466157483194499150) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 6124994650483552600078) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 139648581017726) (lf 140751984640088) (lf 13624254603)) (node (lf 417827) (lf 1135033560538775654) (lf 417827) (lf 417827)) (node (lf 48933972369429) (lf 1022395190134030348) (lf 48933972369429) (lf 48933972369429)) (node (lf 25233883240) (lf 7674692292762348781588) (lf 25233883240) (lf 25233883240))) (node (node (lf 12013756563) (lf 1144027564110495822) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 1144052852273938476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008925627905540248) (lf 1022435873675477028) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3178773) (lf 91269800181786) (lf 3178773) (lf 3178773))) (node (node (lf 18143888187405) (lf 954862082686615580) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412634141899923931268) (lf 963872580879171642) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726957799) (lf 5903597691702104670220) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457357) (lf 96768029491236) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 3473789) (lf 114361826410556) (lf 1597587)) (node (lf 3959791659) (lf 918836589168787514) (lf 3959791659) (lf 3959791659)) (node (lf 100949364644900102929432590) (lf 9372081009808703979598) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657385143260479568) (lf 12349194254) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 112159649513604) (lf 139646903238700) (lf 112159649513604) (lf 112159649513604)) (node (lf 103916265447603) (lf 963872580610506796) (lf 103916265447603) (lf 103916265447603)) (node (lf 9002984002601856041108) (lf 1022399588314824718) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304224719037) (lf 1044916484390502420) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 954862087250813060) (lf 123154228576346) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 68723570810925) (lf 7896134304032744914996) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364418639) (lf 1022435874480783408) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490077) (lf 8560226083593100328986) (lf 3490077) (lf 3490077))) (node (node (lf 7010483411371519295630) (lf 1135009369000722460) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7896134315035445444742) (lf 9298185936127558189114) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 860201) (lf 828747003226963980) (lf 860201) (lf 860201)) (node (lf 3490135) (lf 17181229094) (lf 3490135) (lf 3490135)))) (node (node (node (lf 581639) (lf 8926216220) (lf 8560181070686570725444) (lf 581639)) (node (lf 90673421238059478307651596) (lf 1035940075085283404) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750412365) (lf 9371972926716181774420) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023651) (lf 7969669061156398088212) (lf 2023651) (lf 2023651))) (node (node (lf 1140973581) (lf 102263641817146) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424645268) (lf 954876376337989676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 1022405086409916438) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358887615) (lf 96767089967126) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 5972959257) (lf 1135033558861054054) (lf 5972959257) (lf 5972959257)) (node (lf 140200551866527) (lf 1135006070466101300) (lf 140200551866527) (lf 140200551866527)) (node (lf 140752589619408) (lf 127558584041576) (lf 140752589619408) (lf 140752589619408)) (node (lf 3375413) (lf 846777895753318432) (lf 3375413) (lf 3375413))) (node (node (lf 88521290481808) (lf 1035941170838618140) (lf 88521290481808) (lf 88521290481808)) (node (lf 13490512069) (lf 8486457149184428113996) (lf 13490512069) (lf 13490512069)) (node (lf 811051) (lf 6936768482219049484300) (lf 811051) (lf 811051)) (node (lf 3440993) (lf 1153035865627951152) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1384581) (lf 102265185673274) (lf 13288325190) (lf 1384581)) (node (lf 855780697633505422) (lf 117658348109910) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1008921229322158224) (lf 1026943867054456922) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8389566549) (lf 828752501322055700) (lf 8389566549) (lf 8389566549))) (node (node (lf 14026940557) (lf 1035940071326973957) (lf 14026940557) (lf 14026940557)) (node (lf 94905178124558541550665754) (lf 1135024762163740716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288981) (lf 1044959918455324698) (lf 6510288981) (lf 6510288981)) (node (lf 3514795) (lf 1153030366324899862) (lf 3514795) (lf 3514795))) (node (node (lf 10404224881745549475850) (lf 139648580960284) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 13624729795) (lf 9371864826031473524794) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 15235416144) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375425) (lf 891800693458386976) (lf 3375425) (lf 3375425))) (node (node (lf 125905424130211) (lf 123151745499164) (lf 125905424130211) (lf 125905424130211)) (node (lf 13758980235) (lf 9371954907919625748556) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023323630321834) (lf 1153024868095590412) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3359083) (lf 882809992917844030) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 1044953873154637912) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 117658348077100) (lf 7046832169) (lf 7046832169)) (node (lf 8707800064226900869260) (lf 1026933971449757774) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 6493974567954688507918) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476885643) (lf 102263507337260) (lf 17181769832) (lf 11476885643)) (node (lf 12550824099) (lf 918833285130780716) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486623764) (lf 1022407284762116108) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1040507) (lf 104463537258516) (lf 1040507) (lf 1040507))) (node (node (lf 46731190509587) (lf 1144030862511161428) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094124061) (lf 837768492777685044) (lf 4094124061) (lf 4094124061)) (node (lf 12765696389844702937114) (lf 124806919143462) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293461) (lf 1153018271965249562) (lf 3293461) (lf 3293461))) (node (node (lf 10478020867438799962132) (lf 1026919677798285340) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1630279) (lf 9298122885732774887482) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 5903624713299868942348) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440975) (lf 1044936279626416164) (lf 3440975) (lf 3440975)))) (node (node (node (lf 106501) (lf 3383707) (lf 12617236540) (lf 106501)) (node (lf 1532075) (lf 102265185321018) (lf 1532075) (lf 1532075)) (node (lf 131405666967751) (lf 9298122900026426048596) (lf 131405666967751) (lf 131405666967751)) (node (lf 1657384043480219696) (lf 108861181181966) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 9961593089371192508422) (lf 98964972716084) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 99517816152213) (lf 1035930175722176556) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721043) (lf 124806918946830) (lf 52232775721043) (lf 52232775721043)) (node (lf 1153060609606975676) (lf 6493974572352735019030) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 118208171548823) (lf 138547525812314) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685099188) (lf 9371873829932193398836) (lf 12685099188) (lf 12685099188)) (node (lf 53332690018385) (lf 103366441852988) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277089) (lf 127553684439066) (lf 3277089) (lf 3277089))) (node (node (lf 855771900802154638) (lf 963882476215304220) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8486466157489704943750) (lf 9372080998813587701818) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1049465172316979368) (lf 6493974566855176880140) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3293529) (lf 972878686393663536) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1630343) (lf 125351036682245) (lf 8560262135479863541828) (lf 1630343)) (node (lf 11879669903) (lf 963883580558852174) (lf 11879669903) (lf 11879669903)) (node (lf 6510223437) (lf 1026938369496268886) (lf 6510223437) (lf 6510223437)) (node (lf 2056403) (lf 6936669407425293664276) (lf 2056403) (lf 2056403))) (node (node (lf 2214731789) (lf 1026922978682372154) (lf 2214731789) (lf 2214731789)) (node (lf 170428463464486) (lf 1035941170838618156) (lf 170428463464486) (lf 170428463464486)) (node (lf 1108004270019068102) (lf 1022425977131155478) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153061709118554302) (lf 936849887629803542) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 14563877015) (lf 10603560988) (lf 14563877015) (lf 14563877015)) (node (lf 4228358177) (lf 9371954894725486215220) (lf 4228358177) (lf 4228358177)) (node (lf 1153045214162190496) (lf 1022431477239513148) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3522869) (lf 101165807943712) (lf 3522869) (lf 3522869))) (node (node (lf 1008894837821472912) (lf 116554273030172) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14027399365) (lf 8265105227498765598796) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 792710506539778060) (lf 1941731) (lf 1941731)) (node (lf 3539297) (lf 11811930160) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1646737) (lf 116558836834388) (lf 118761215164496) (lf 1646737)) (node (lf 1071961176731336846) (lf 1135024764445753430) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 6107603027) (lf 1035953265466703962) (lf 6107603027) (lf 6107603027)) (node (lf 7852433461) (lf 1153011674492731412) (lf 7852433461) (lf 7852433461))) (node (node (lf 1204243) (lf 963883579015348302) (lf 1204243) (lf 1204243)) (node (lf 105016045559987) (lf 126450683035692) (lf 105016045559987) (lf 105016045559987)) (node (lf 103971162662587912732344344) (lf 124806919094304) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211529) (lf 1153040261929697302) (lf 3211529) (lf 3211529))) (node (node (lf 837756402512576650) (lf 113254932512796) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1613893) (lf 8265069188806141919290) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 140752723771472) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522881) (lf 936836689732173856) (lf 3522881) (lf 3522881))) (node (node (lf 1026913085091496068) (lf 139646433181724) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1679437) (lf 9298194953222417596492) (lf 1679437) (lf 1679437)) (node (lf 893005) (lf 108861046964236) (lf 893005) (lf 893005)) (node (lf 3285391) (lf 104465953439806) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 2097336) (lf 1597573)) (node (lf 15637749927) (lf 126454441230380) (lf 15637749927) (lf 15637749927)) (node (lf 1695823) (lf 8412724217184495861838) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1153009475066789902) (lf 16040911055) (lf 16040911055))) (node (node (lf 24740957921293) (lf 113258757996588) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538661834773) (lf 98962086723628) (lf 33538661834773) (lf 33538661834773)) (node (lf 117112149942421) (lf 1022421578413490188) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089211) (lf 8560181044298291658772) (lf 2089211) (lf 2089211))) (node (node (lf 83418980732527781374738436) (lf 1035945568885194757) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 68723570860061) (lf 7600977391653600460852) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690034767) (lf 15235072038) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277079) (lf 12349292570) (lf 3277079) (lf 3277079))) (node (node (lf 105014166282395) (lf 918836583665713180) (lf 105014166282395) (lf 105014166282395)) (node (lf 98530627489893313900199942) (lf 1035930175722438714) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 7674512144379207122956) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342673) (lf 140748494979108) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1155205) (lf 3506559) (lf 7969930293024530235454) (lf 1155205)) (node (lf 26941055131685) (lf 1135009371282964538) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405532684431) (lf 1035944469373599828) (lf 131405532684431) (lf 131405532684431)) (node (lf 811059) (lf 972855591146553358) (lf 811059) (lf 811059))) (node (node (lf 113810124972175) (lf 1144013270325116980) (lf 113810124972175) (lf 113810124972175)) (node (lf 101716973625493) (lf 954875276826345516) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 1044959917650018318) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826438225983) (lf 7969714098252183502870) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 963853893275631750) (lf 1144037459715145824) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16912982196) (lf 8412670159695316156468) (lf 16912982196) (lf 16912982196)) (node (lf 1585320401457315920) (lf 124807321944126) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309861) (lf 1153012774809681952) (lf 3309861) (lf 3309861))) (node (node (lf 53328528777241) (lf 1035940071326973980) (lf 53328528777241) (lf 53328528777241)) (node (lf 5973286983) (lf 8412643151291691417676) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 7969714092754625363980) (lf 909421) (lf 909421)) (node (lf 3473755) (lf 140749837828144) (lf 3473755) (lf 3473755)))) (node (node (node (lf 598041) (lf 126450682527749) (lf 140750642462788) (lf 598041)) (node (lf 12819243151) (lf 1135020366399242318) (lf 12819243151) (lf 12819243151)) (node (lf 123709085573325) (lf 8486511197877514797142) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 828750302298767380) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 1135009369739460666) (lf 5436088337) (lf 5436088337)) (node (lf 101716906541208) (lf 116554273030188) (lf 101716906541208) (lf 101716906541208)) (node (lf 1108004270018969750) (lf 124804636852246) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17249059068) (lf 1044936278686892054) (lf 17249059068) (lf 17249059068))) (node (node (lf 12416458905) (lf 113260301500444) (lf 12416458905) (lf 12416458905)) (node (lf 175926021685280) (lf 7600977394952135344186) (lf 175926021685280) (lf 175926021685280)) (node (lf 811075) (lf 1022431477373730878) (lf 811075) (lf 811075)) (node (lf 3522871) (lf 7969840204539308245024) (lf 3522871) (lf 3522871))) (node (node (lf 11476967587) (lf 1135023662652096540) (lf 11476967587) (lf 11476967587)) (node (lf 15638077641) (lf 9371909871923351961676) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 855785093665898508) (lf 1958115) (lf 1958115)) (node (lf 3457381) (lf 855787295641944124) (lf 3457381) (lf 3457381)))) (node (node (node (lf 7379454317793767374980) (lf 10604306522) (lf 13959413840) (lf 7379454317793767374980)) (node (lf 401453) (lf 139648580960346) (lf 401453) (lf 401453)) (node (lf 14430150867) (lf 1144052852273938522) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 8560081965106489327636) (lf 16443547861) (lf 16443547861))) (node (node (lf 5570224147) (lf 1026933973664432206) (lf 5570224147) (lf 5570224147)) (node (lf 103916399648923) (lf 1035951066443415596) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709622509769) (lf 1022431475360464928) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195149) (lf 828750302701420570) (lf 3195149) (lf 3195149))) (node (node (lf 102264984453258) (lf 123151745122332) (lf 102264984453258) (lf 102264984453258)) (node (lf 97926681115943860034904068) (lf 9371873833230728282170) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003074085041039229092) (lf 140751984681048) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342661) (lf 972865486751203360) (lf 3342661) (lf 3342661))) (node (node (lf 1368103) (lf 1144037459110920220) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386436) (lf 8265096221399022469198) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315693613) (lf 118756651761676) (lf 7315693613) (lf 7315693613)) (node (lf 3457393) (lf 140750643200068) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 7969885255928744820796) (lf 1204363)) (node (lf 12416589993) (lf 954862087652933684) (lf 12416589993) (lf 12416589993)) (node (lf 52232104501263) (lf 8486529207877977800782) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958095) (lf 1153018271159943182) (lf 1958095) (lf 1958095))) (node (node (lf 81000833945388945089052676) (lf 125353386082348) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11363716799950764785684) (lf 1144013269854748716) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 134704470204565) (lf 15234859020) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020088513050675347516) (lf 118757188632596) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 117110136316053) (lf 1135024762768031830) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094009373) (lf 8265060178308352278580) (lf 4094009373) (lf 4094009373)) (node (lf 69825498701903) (lf 1022420481317765168) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244315) (lf 107762474844186) (lf 3244315) (lf 3244315))) (node (node (lf 87421577519247) (lf 102260621656092) (lf 87421577519247) (lf 87421577519247)) (node (lf 118211393167559) (lf 8486511182484352008250) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273498665) (lf 6493929530858903093260) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473749) (lf 1044936279760633894) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1105927) (lf 10604306460) (lf 12751454270) (lf 1105927)) (node (lf 26941055082509) (lf 963882481047224396) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071971074416656526) (lf 8486511196778003169364) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2007267) (lf 140747018584078) (lf 2007267) (lf 2007267))) (node (node (lf 13892706443) (lf 954865384644313146) (lf 13892706443) (lf 13892706443)) (node (lf 9002857885867424759972) (lf 1026932871938015276) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12617969311018801217558) (lf 1022425976996937748) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 14093884496544365527102) (lf 1153009475603660822) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2214797335) (lf 1135032459349426276) (lf 2214797335) (lf 2214797335)) (node (lf 1040447) (lf 9298122882434240004148) (lf 1040447) (lf 1040447)) (node (lf 141302345441489) (lf 118759604838488) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375405) (lf 7969786161343779700768) (lf 3375405) (lf 3375405))) (node (node (lf 6509830161) (lf 963883575726948380) (lf 6509830161) (lf 6509830161)) (node (lf 7047028805) (lf 7896161338824648720460) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 1153009474932572172) (lf 909411) (lf 909411)) (node (lf 3318163) (lf 107763951239216) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1384583) (lf 139647037456412) (lf 8560226107782356140102) (lf 1384583)) (node (lf 11476983951) (lf 1008922875367522388) (lf 11476983951) (lf 11476983951)) (node (lf 123709085556881) (lf 9298185951520720978006) (lf 123709085556881) (lf 123709085556881)) (node (lf 958565) (lf 87970862596116) (lf 958565) (lf 958565))) (node (node (lf 11879456911) (lf 963882479369502796) (lf 11879456911) (lf 11879456911)) (node (lf 12416516248) (lf 117653784674348) (lf 12416516248) (lf 12416516248)) (node (lf 5973401685) (lf 124806919045146) (lf 5973401685) (lf 5973401685)) (node (lf 17249042656) (lf 103364159832086) (lf 17249042656) (lf 17249042656))) (node (node (lf 32437539397651) (lf 123155906297884) (lf 32437539397651) (lf 32437539397651)) (node (lf 4765294659) (lf 8265060181606887161914) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 15235334214) (lf 1859779) (lf 1859779)) (node (lf 3473723) (lf 7969849211738563002400) (lf 3473723) (lf 3473723))) (node (node (lf 55528894341157) (lf 1026938369496236060) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107537483) (lf 1135019264605634636) (lf 6107537483) (lf 6107537483)) (node (lf 1859787) (lf 140749837533196) (lf 1859787) (lf 1859787)) (node (lf 3424615) (lf 972880885953790012) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1812062219) (lf 126454441484390) (lf 1153049061915164752) (lf 1812062219)) (node (lf 1466419) (lf 1144037461258649696) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 9372081019704308629600) (lf 14430134419) (lf 14430134419)) (node (lf 17114783959) (lf 936849887495585812) (lf 17114783959) (lf 17114783959))) (node (node (lf 14161191059) (lf 1135020364855738446) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029098) (lf 1135032458745249836) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008925627905638600) (lf 140752723378208) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3211535) (lf 87971265249306) (lf 3211535) (lf 3211535))) (node (node (lf 33537319477275) (lf 139646432804892) (lf 33537319477275) (lf 33537319477275)) (node (lf 117111747322053) (lf 8412670162993851039802) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273252903) (lf 2097379) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 17181179936) (lf 3260743) (lf 3260743))) (node (node (lf 15503515811) (lf 1135033558256893980) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082829) (lf 9371900865823608832078) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484325) (lf 17181016076) (lf 16980484325) (lf 16980484325)) (node (lf 3359091) (lf 108863999950918) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 155659) (lf 3539315) (lf 140751448506448) (lf 155659)) (node (lf 7046766631) (lf 112160789856300) (lf 7046766631) (lf 7046766631)) (node (lf 130305886822541) (lf 9298122896727891165262) (lf 130305886822541) (lf 130305886822541)) (node (lf 909415) (lf 675618015739559950) (lf 909415) (lf 909415))) (node (node (lf 10403045515) (lf 139648581034110) (lf 1153049062452035672) (lf 10403045515)) (node (lf 12550840499) (lf 1144040759793533030) (lf 12550840499) (lf 12550840499)) (node (lf 46734814781461) (lf 1022398488668962828) (lf 46734814781461) (lf 46734814781461)) (node (lf 25233883224) (lf 103364025614356) (lf 25233883224) (lf 25233883224))) (node (node (lf 14161240211) (lf 1026937272199315540) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 7527109350565335220276) (lf 1548349) (lf 1548349)) (node (lf 1008925627771322520) (lf 15235055652) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3195157) (lf 6936768489915630878746) (lf 3195157) (lf 3195157))) (node (node (lf 33537319477269) (lf 963869282075574300) (lf 33537319477269) (lf 33537319477269)) (node (lf 8412670170696942895236) (lf 8265105217603160948794) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407277777063) (lf 6493893502061884063756) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490125) (lf 846777896021753892) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597603) (lf 3506557) (lf 8560226102284798001212) (lf 1597603)) (node (lf 3959775267) (lf 927843788423544890) (lf 3959775267) (lf 3959775267)) (node (lf 100949364644899552838074382) (lf 963886874530332756) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657385143260479536) (lf 101164599984142) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 112159850864772) (lf 139647037456428) (lf 112159850864772) (lf 112159850864772)) (node (lf 101716973740181) (lf 102260621656108) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098995421161226388) (lf 1022405085873045518) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304224653501) (lf 140747421237268) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1237015) (lf 125353251864666) (lf 1237015) (lf 1237015)) (node (lf 68723570810909) (lf 927840485325258804) (lf 68723570810909) (lf 68723570810909)) (node (lf 12913288357932669026382) (lf 15235153968) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3178785) (lf 1153035864151556122) (lf 3178785) (lf 3178785))) (node (node (lf 720663361889681550) (lf 1144016568389681180) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8486430125394151096454) (lf 9371972912422530613306) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659625) (lf 6936669403027247153164) (lf 128108608659625) (lf 128108608659625)) (node (lf 3178841) (lf 846777896827060272) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1171591) (lf 9060433948) (lf 7969930296323065118788) (lf 1171591)) (node (lf 90673421238057828838834188) (lf 1135019266887614540) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436465229) (lf 9298194957620464107604) (lf 5436465229) (lf 5436465229)) (node (lf 2023635) (lf 82473304375316) (lf 2023635) (lf 2023635))) (node (node (lf 2214731791) (lf 1008908580038639674) (lf 2214731791) (lf 2214731791)) (node (lf 4228276263) (lf 963883575726948396) (lf 4228276263) (lf 4228276263)) (node (lf 135804250415255) (lf 1022408384944848918) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153061709118619886) (lf 1153018271696814102) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10268893333) (lf 1144040757645852677) (lf 10268893333) (lf 10268893333)) (node (lf 17114325151) (lf 1144013269855060020) (lf 17114325151) (lf 17114325151)) (node (lf 123709555343520) (lf 17181376611) (lf 123709555343520) (lf 123709555343520)) (node (lf 3391797) (lf 855785095008075808) (lf 3391797) (lf 3391797))) (node (node (lf 1008894837821472912) (lf 1135020364117164060) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14027399367) (lf 9298113888429124780108) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 7305703363693911605260) (lf 614443) (lf 614443)) (node (lf 3473761) (lf 118759067680816) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1646725) (lf 102265185689658) (lf 17181491270) (lf 1646725)) (node (lf 1071961176731369638) (lf 1008923974879150166) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1008921229187940496) (lf 1035951066443415642) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389566517) (lf 6936714443421567451156) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879587985) (lf 1135019265209892940) (lf 11879587985) (lf 11879587985)) (node (lf 94905178124558541550600218) (lf 1144031961552699436) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385241) (lf 1022407286104293408) (lf 5973385241) (lf 5973385241)) (node (lf 3547567) (lf 114359276273686) (lf 3547567) (lf 3547567))) (node (node (lf 10404368996933625331722) (lf 98959536521244) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 14161600707) (lf 7822347331036307374138) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280612) (lf 124808529166416) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408193) (lf 8560181050895361425440) (lf 3408193) (lf 3408193))) (node (node (lf 125906229436579) (lf 125351037190172) (lf 125906229436579) (lf 125906229436579)) (node (lf 13893198019) (lf 8486529206778466173004) (lf 13893198019) (lf 13893198019)) (node (lf 1941613) (lf 104463000387596) (lf 1941613) (lf 1941613)) (node (lf 3391851) (lf 936853188446388286) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 140751985377368) (lf 1138821)) (node (lf 11342766245) (lf 10603937836) (lf 11342766245) (lf 11342766245)) (node (lf 1062963875027697804) (lf 1035941170838716494) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449927759) (lf 828750301896114190) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624369291) (lf 102258474057735) (lf 140753058463838) (lf 13624369291)) (node (lf 12550824083) (lf 927840484519739436) (lf 12550824083) (lf 12550824083)) (node (lf 12544308434414017740820) (lf 1022408384273760268) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007707) (lf 107762072190996) (lf 1007707) (lf 1007707))) (node (node (lf 46731190542357) (lf 117656670388310) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107771) (lf 8264979113515059462196) (lf 8389107771) (lf 8389107771)) (node (lf 12765696388194831515674) (lf 1022425978204897318) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162391) (lf 846777895350665242) (lf 3162391) (lf 3162391))) (node (node (lf 10478020865789331144716) (lf 1035926877187244060) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 56630151028807) (lf 9371909862027747311674) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266394310) (lf 6051198665889813790732) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457359) (lf 140749837729828) (lf 3457359) (lf 3457359)))) (node (node (node (lf 172037) (lf 3408255) (lf 127555966140476) (lf 172037)) (node (lf 1400971) (lf 1008908581716361274) (lf 1400971) (lf 1400971)) (node (lf 114912858267791) (lf 9371909876321398472788) (lf 114912858267791) (lf 114912858267791)) (node (lf 958563) (lf 1153030365788028942) (lf 958563) (lf 958563))) (node (node (lf 1216014781417381894) (lf 1026919680013271092) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 103916265447589) (lf 1135009369000722476) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106587159) (lf 1022431474152505358) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153060609606910140) (lf 828750302432985110) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 118208171532435) (lf 1026943869269082208) (lf 118208171532435) (lf 118208171532435)) (node (lf 138551150198964) (lf 7896161325630509187124) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332690018337) (lf 124807187726396) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326241) (lf 17181130778) (lf 3326241) (lf 3326241))) (node (node (lf 855771350710796430) (lf 112156226453532) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1646665) (lf 7822347340931912024140) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 828750301761896460) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3359067) (lf 12349472816) (lf 3359067) (lf 3359067)))) (node (node (node (lf 139269) (lf 125353251864604) (lf 13154107460) (lf 139269)) (node (lf 12819243175) (lf 113260301598798) (lf 12819243175) (lf 12819243175)) (node (lf 6510223433) (lf 1035945568885227606) (lf 6510223433) (lf 6510223433)) (node (lf 2056371) (lf 84672327663636) (lf 2056371) (lf 2056371))) (node (node (lf 3288473613) (lf 1035930175722176517) (lf 3288473613) (lf 3288473613)) (node (lf 170428463464470) (lf 1135020364117164076) (lf 170428463464470) (lf 170428463464470)) (node (lf 972895731106496662) (lf 1022431474689376278) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1148555360443678910) (lf 972878684648833046) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10805780629) (lf 98966650126364) (lf 10805780629) (lf 10805780629)) (node (lf 4228259873) (lf 9371972909123995729972) (lf 4228259873) (lf 4228259873)) (node (lf 1153045214162190496) (lf 1022435875286089788) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3359031) (lf 1044936279357980704) (lf 3359031) (lf 3359031))) (node (node (lf 123156108083344) (lf 1008922871206674460) (lf 123156108083344) (lf 123156108083344)) (node (lf 14564270277) (lf 8412679180088710447180) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 8560081960708442816524) (lf 2056429) (lf 2056429)) (node (lf 3375461) (lf 127555160834096) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1384601) (lf 117658348462166) (lf 972891875030270032) (lf 1384601)) (node (lf 1071961176328683662) (lf 1144031963700510806) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 6107619411) (lf 1135032458745249882) (lf 6107619411) (lf 6107619411)) (node (lf 16980549861) (lf 91269397528596) (lf 16980549861) (lf 16980549861))) (node (node (lf 1543675923) (lf 113258623877198) (lf 1543675923) (lf 1543675923)) (node (lf 105016045559979) (lf 138546787336236) (lf 105016045559979) (lf 105016045559979)) (node (lf 123709622509781) (lf 1022421579755667488) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227913) (lf 17181098006) (lf 3227913) (lf 3227913))) (node (node (lf 86871821664394) (lf 116553870049308) (lf 86871821664394) (lf 86871821664394)) (node (lf 55531042086981) (lf 8412643141396086767674) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497435301) (lf 15235481688) (lf 130307497435301) (lf 130307497435301)) (node (lf 3547567) (lf 8560226086891635212320) (lf 3547567) (lf 3547567))) (node (node (lf 8412526037914533249156) (lf 1026943867054456860) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388921869) (lf 9372081008709192351820) (lf 44535388921869) (lf 44535388921869)) (node (lf 892973) (lf 114358605185036) (lf 892973) (lf 892973)) (node (lf 3375473) (lf 1044939579503476798) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 17181376606) (lf 1138823)) (node (lf 11879653541) (lf 138549069316140) (lf 11879653541) (lf 11879653541)) (node (lf 52232238784583) (lf 8486511193479468286030) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958119) (lf 1153012773601722382) (lf 1958119) (lf 1958119))) (node (node (lf 42333143965709) (lf 8926216236) (lf 42333143965709) (lf 42333143965709)) (node (lf 29140480991253) (lf 1008905279020367916) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771141) (lf 1022425976460066828) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056379) (lf 114359142055956) (lf 2056379) (lf 2056379))) (node (node (lf 83418980840614172431630340) (lf 1035945568885194759) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4094074925) (lf 7822338320538517733428) (lf 4094074925) (lf 4094074925)) (node (lf 69825498701915) (lf 1044959919260631078) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 140749837647898) (lf 3326231) (lf 3326231))) (node (node (lf 88521357582479) (lf 927843783054671900) (lf 88521357582479) (lf 88521357582479)) (node (lf 98531217785703672605851654) (lf 1135009369000984634) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 81373255860236) (lf 1908841) (lf 1908841)) (node (lf 3375445) (lf 828759099599880230) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1220741) (lf 3539327) (lf 114361960628286) (lf 1220741)) (node (lf 24741897609229) (lf 1144016570537721914) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071971074416656582) (lf 1135023662652145748) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 679987) (lf 1153040261392826382) (lf 679987) (lf 679987))) (node (node (lf 13892722831) (lf 918836587625283642) (lf 13892722831) (lf 13892722831)) (node (lf 134702591025301) (lf 963882476215304236) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232641372183) (lf 1022401787740766228) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884832075870) (lf 87970996813846) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 963857191877664902) (lf 1035953265466703877) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1564735) (lf 9371900851529957670964) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315872) (lf 124808529903696) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162407) (lf 828759099197227040) (lf 3162407) (lf 3162407))) (node (node (lf 2214830097) (lf 1135019264605519900) (lf 2214830097) (lf 2214830097)) (node (lf 7047028807) (lf 8486430127586663841868) (lf 7047028807) (lf 7047028807)) (node (lf 893027) (lf 87970325725196) (lf 893027) (lf 893027)) (node (lf 3490139) (lf 103365904662576) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79791760605869320014184452) (lf 126450682527751) (lf 1153049061109858372) (lf 79791760605869320014184452)) (node (lf 16040583345) (lf 1144027565653999694) (lf 16040583345) (lf 16040583345)) (node (lf 114912858316945) (lf 9298167937122211463254) (lf 114912858316945) (lf 114912858316945)) (node (lf 9224480056518695862450) (lf 6936696429023057936404) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436219409) (lf 1144016568860000314) (lf 5436219409) (lf 5436219409)) (node (lf 12416614568) (lf 1008922871206674476) (lf 12416614568) (lf 12416614568)) (node (lf 1108003719927611542) (lf 1044959918186889238) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304291885280) (lf 140749837615126) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 14563942553) (lf 116558836432924) (lf 14563942553) (lf 14563942553)) (node (lf 1441185969645944864) (lf 7822338323837052616762) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 811043) (lf 15235317828) (lf 811043) (lf 811043)) (node (lf 3359035) (lf 103364830920736) (lf 3359035) (lf 3359035))) (node (node (lf 12013854883) (lf 1144030862041055260) (lf 12013854883) (lf 12013854883)) (node (lf 15638143177) (lf 1008918473160212556) (lf 15638143177) (lf 15638143177)) (node (lf 2056431) (lf 882806691430170636) (lf 2056431) (lf 2056431)) (node (lf 3539301) (lf 882808893406216252) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1138699) (lf 123155906601056) (lf 127557308317776) (lf 1138699)) (node (lf 401449) (lf 1026943870946803808) (lf 401449) (lf 401449)) (node (lf 14295916739) (lf 8486529217773582450784) (lf 14295916739) (lf 14295916739)) (node (lf 16443547829) (lf 1153018271562596372) (lf 16443547829) (lf 16443547829))) (node (node (lf 10134659219) (lf 1035941170838618117) (lf 10134659219) (lf 10134659219)) (node (lf 103916399583387) (lf 1135030259721961516) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622509721) (lf 15235022880) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244301) (lf 6936696432321592819738) (lf 3244301) (lf 3244301))) (node (node (lf 837756402512576650) (lf 125351036813340) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 117111747289283) (lf 7896161328929044070458) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003056068993060733092) (lf 1859678) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162439) (lf 1153040262600785952) (lf 3162439) (lf 3162439))) (node (node (lf 6912548903) (lf 1035953265466703900) (lf 6912548903) (lf 6912548903)) (node (lf 12249124497688531386380) (lf 8412670173988967317582) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389501005) (lf 1153040261258608652) (lf 8389501005) (lf 8389501005)) (node (lf 3482023) (lf 936857586492899398) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335435) (lf 3391869) (lf 891816086621175868) (lf 1335435)) (node (lf 15637815465) (lf 963869286907691060) (lf 15637815465) (lf 15637815465)) (node (lf 100949364644900102929465414) (lf 9298185947122674466894) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449747505) (lf 846777894545358862) (lf 7449747505) (lf 7449747505))) (node (node (lf 81000834017453136398098436) (lf 126450682658821) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11363716796102272647188) (lf 918836583665713196) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1098997070630109380) (lf 124803965763596) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1711436586065756220) (lf 9932881940) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 810731505810817156) (lf 1135024762163740679) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8389107757) (lf 8412634130898297126964) (lf 8389107757) (lf 8389107757)) (node (lf 52232909938767) (lf 1022424879364341808) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375389) (lf 108861986488346) (lf 3375389) (lf 3375389))) (node (node (lf 105014032031895) (lf 1008908577555300380) (lf 105014032031895) (lf 105014032031895)) (node (lf 118211393151171) (lf 9298167921729048674362) (lf 118211393151171) (lf 118211393151171)) (node (lf 860263) (lf 82472767504396) (lf 860263) (lf 860263)) (node (lf 3490133) (lf 140749837746214) (lf 3490133) (lf 3490133)))) (node (node (node (lf 122887) (lf 2953019397) (lf 127556100358206) (lf 122887)) (node (lf 33538124849165) (lf 112160789971020) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071971074416623758) (lf 9371954912317672259668) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2007251) (lf 1153049057485979662) (lf 2007251) (lf 2007251))) (node (node (lf 13892837519) (lf 963872583764852794) (lf 13892837519) (lf 13892837519)) (node (lf 9002857885867424759956) (lf 1035940071326973996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12617996332616565440534) (lf 1022431474555158548) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 14093884496544365527102) (lf 828752501456273430) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5972893719) (lf 1144039658604183652) (lf 5972893719) (lf 5972893719)) (node (lf 8523341883) (lf 9371909858729212428340) (lf 8523341883) (lf 8523341883)) (node (lf 123709622460577) (lf 1507427) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440941) (lf 96767761055776) (lf 3440941) (lf 3440941))) (node (node (lf 10625756950164750401552) (lf 113255738097692) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5973352521) (lf 954875277229064268) (lf 5973352521) (lf 5973352521)) (node (lf 909387) (lf 828752500785184780) (lf 909387) (lf 909387)) (node (lf 3342687) (lf 1153030368069730352) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1646727) (lf 10603560965) (lf 1153035867104346182) (lf 1646727)) (node (lf 12819193999) (lf 1026937273877037140) (lf 12819193999) (lf 12819193999)) (node (lf 1008921229322191048) (lf 9371972927815693402198) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958549) (lf 720657310548230164) (lf 958549) (lf 958549))) (node (node (lf 14026940559) (lf 112159112249420) (lf 14026940559) (lf 14026940559)) (node (lf 101716906541208) (lf 1008923970718318636) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510288983) (lf 1022431474957811738) (lf 6510288983) (lf 6510288983)) (node (lf 3195139) (lf 846759199626461206) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 125354929586204) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 8412634134196832010298) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 124807858077766) (lf 1859747) (lf 1859747)) (node (lf 3506491) (lf 104464342564896) (lf 3506491) (lf 3506491))) (node (node (lf 88253503491431971867082756) (lf 1035945568885194780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107553867) (lf 1144026463994593356) (lf 6107553867) (lf 6107553867)) (node (lf 1859755) (lf 7674692288364302270476) (lf 1859755) (lf 1859755)) (node (lf 3457383) (lf 12617973820) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9597722763) (lf 126454441500774) (lf 14496284760) (lf 9597722763)) (node (lf 434227) (lf 1035953269224816740) (lf 434227) (lf 434227)) (node (lf 963886882651390098) (lf 9298194966416557129828) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16577781975) (lf 12349243412) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403111059) (lf 1144027563506122757) (lf 10403111059) (lf 10403111059)) (node (lf 9224227824150620029082) (lf 1144039658134208556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265118743802991411352) (lf 1022408385884373028) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3244303) (lf 720660609083113498) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 837768490630152220) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840344261) (lf 8486457139288823463994) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208364209916567371846) (lf 2097403) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3342663) (lf 140748226543648) (lf 3342663) (lf 3342663))) (node (node (lf 1035920284480454790) (lf 1144040757645852700) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 112713566560397) (lf 963883575995449422) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 140746884366348) (lf 15906676941) (lf 15906676941)) (node (lf 3391859) (lf 972891881070067792) (lf 3391859) (lf 3391859)))))))
set_option maxRecDepth 524288 in
private def p36471 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x206437d80aca3e700fc05651f18c1a15fa377c8090dde015a397c795037e1d8c39751ef8fa6204441151ed898a06b28f5c7a70e1f206438751e98fbe1ed23ffc8210ffe18e28f3c4b511d9473e0df91cf0e251c1e40d8706a3cb473437651e381de04a2600cc010a26145428b8c089803300460d851f18b1300629085231801478660585251895477e62985191825477628d851d17fd43fe0a681308deb43fc37a51db875211028ecc2cf10621d4e4088752a3af0c6454dc31d1535475633588019022200431c474790421d1a8e9c72723a3206437d47a98f52473e404872aa383473c8e08c50a39f14842928c10a39b206c37a51cb82ae039c03a51c980821c4409446f180ae1bc43d551c7808e09ba4a0c93f128201d28e2c0df00e9470e84b83528f6f056403a41738a4211bc28587b70f961d7c41a82e70b821afa0b8c173003a05c28e0c523180d12a684c86650b721a6a250c4a10c7e12a28dfc36706be127a8dec07108c946ee2fc831f0d4146e6147828d2299456e34a861b22b51d863b0876f0f7146de34a867b0c261b2235dc691067e1aea8dac539219b43343d751158d26445235ec68f0a2e0cec35e51b381ce07328c1d1830d911e8e40887a2a3631f2c3c84f95a0aa158c7ca47e78c1214843f351af81d601d2371c69102be1b8a8d6c76f0ec11f7e3fb87dea2331a4419f9118a3570cf4897482b905644b28d4d0d11039469e34883392231469629586dca34711bc2898508a34303ac233919f80e609ea8cec7c10a71466e2f7912aa33320843e1478b903a20b43c545838aa6160a8cbc60d0d6d465606e80c0a18f0e4c2bf47c98f92431a8c9c5ab2323087416f518f87c2102238cc8190e314636396918b8de2015a8c4c21b0b6112ee23784baa2ef13bc8bb51878d2e0d0c36646e98dd21cf28c2c7b10d6d460e32482fc8fd31fa42e451818cfa1b1a370c6e1103d446e22386288f631a3c415882f0dd21b8440e87b1223616e4350517f845a17928bec697045a0d0c30d86cf0c920c128bdc0bf087945e61c08408a2ef11d426851758c82195425151738d2e08b41a1861b05fa19243675171905a1eba863c68f218d45be2df86b6a2db1a3435e516b8f8614e28b4c81f10421d9a3e4c68b105620bc37486e1103a1ec48b446e58dca1f228b4c50d0a1616e4318869a827303fc09c51678c121ada280c671094513f627e80710a01459623b84790051458e34b83450d9d13561388628899f135432384cea2c30fa41f38028a2bf1a3434d911f0d731a3430686b8a2bb156c30a83a30cfe16528adc3430d91456610a820f0ae91f9e3f386b68fcb1ba43f285c8a2af1b943db51558bee454e291868d22a21a6c40e86e91056399a8a8c52307be184434686310d6e118c284514f90421ec28a6c3e507c600a28a5c6b708c7118c3d85149804a05ba8a3c65706d3023c1b481070051451613a8626a28716642c05141a23a20c289fc55d0abe00a289ec5250d6d1e163fb8784a277180435751398bde111c1ed809907ed44de221843ca26b189c899c81f10421fc2898d0950fdd44be304912d8d1a1ae2895c2750c5144a62ff85e4a24f156433785fd0ae94496346833d0d71448e05f822d068209aa890c22d04d5447e885882aa23b20443ee42d985b217222c1c3930b05446e34785090c621a7a88cc28305c5444e2ea85cb22251ade34686b6a22f110c31251158ce21aa2889c66f0ae9443e28483f7221e1eba888c82b221f20b43c0510d8f5e442e416881ca213185c0ff51078c2e437a378c7ed0de144161af83a6858b00e410781d303dd0aee15d86410589440e07381cea2031c1c87fc81b0e5143f607e80fb0cad43ee14382fca1f3192432a84cca1ef3cdc1068f4ea1eb074c0f650f3809a0d941f083a4a1e315642ae8384a1df0f141e38408847705641eb90ec83bf1854004c3e10bc9000600480010476077a876c04b042601d2875c0f9023d43a630d8348a1cf03e40a8811ea1cb05540e250e38ab61a5433d8656814300d4050473390361cca009c04b0025437e10790dea1c305540e650df8096074c0ff401383fe004c03a477790321dda351c6e9103a1a8a371c2e90c6e143a191c1dd06461b8a86ec6930bfa19bc35550db87aa01d286cd0d90d46207437487570ffa0b8c2e28638a1b316dc2dd863905c62004408875a8dc70dbc33480990aa215a43e986e321af1cfc3c190b30b8e0fe286ac46b09b612e2869c61d088143464168756a19f42fc29a50cd905a1f02231c6e1105d117e22f806d08c5432e1cf8028a193111429c50c78d6e16fc28650b38bf642ca858c5510cd617d485850c5850e0b0a861c1a904aa069a2b9c5590ae5430638988090dfd399e34686110d6d1db60888e668dcf1b9c3b650bfa12a1f0285ec379005142ee2ac83810af142e633385f9064a1a7285bc68d0d7542d6417875990421d62859c099048d42c60ee8568a15f0b5c7a850ad888a14d2855c3d10b6142a634687af0f621ba4370881d105e1a6c2da86b6a14f1bec40c8792a14b139434350a38d721f9e2e4882f05b320843f342d785b201bc16b50a18cb617dc34e509f85060ba284ec4df2137198434350998d1e11b428450978eca4256416882aa12719c435841cb8dca20d20e4c1c900d2072a848c365075916ae034806f04f516a62d480730b55) (ReplayFast.packedGroup 6 0xdbc24583f50f3b1e143ce5299a516203294bc6130cf60f241eb858ea52b184c33d85950b1e4a4e10a85b2a52311d424f40b1845e02c4135528f870a127a946c2a7023d4a2e8a78508a51307142a65287864e1a72942c37125071dd402b52818bfa19bc354527f8cba159293ed0c70d0649ee3d0880a86ff17fc1bf8572a4f308b4137524f8bfa493a93bc6e1101949d622d854ca4e7426401283a6a4e30564283526f82621342936c65d0b361a12935c2210b6149a634392678f7e1eca932c65b09ca12a44068686a4c709ac136822b03fd49860a8811ea4bf08b417e525da1fa047a92dd10d0d3949662fc869ca4af0dbc82952558702127a254d14f0dc212a2929c70f0dbd494633a8572a49f19bc2b9524d870211d42778675093d492e22a924987c245e62ff9178a48f021c8ca5245810e0302921c45507c210da920c3dd0fe948fe30d9180a47b186c366523ba19a14da91cc5f70d3548de2ff8675070215ca91ac5fd222948ce32d92318bee478c886869aa45f1804355522d8c324602915c4df210948a630086a8a44f139429a522581d2071a8f8c7c3229e142a8f1c46f23b70f7428451bb842e07ca8d1c3df0a11460e3cd87b2a21f0094098510b81fe04c284fc65f09ca1a0a84cc4cf099a11f40984fa1843e16c2416c6190d8d10e62ec843890433e842be906290370d7c1d4481989ba1a0a408c3dd2131027e016809e8fcf1a343f3480f8d1e443a404c01723b51b8e1ee86e282e71a440b944a98d1612a2403c695230520162918e668d7f154c35f47d5830e1f52401c04123c51ff62a991f08fef1a3488547f58d1e468a3f6c68b2375000610480008fb3038c13d42e78d220b9a2b2c5510ac9044e01781128aff154c2bf41e1806207820f1c03103c50dc6019837086e700cc1b9409b805a026a04ec02d013904a60208128822f00bc08b40ab807e02aa057c03f015d07e602181f8823300bc08c437580660dd208ac02f02291f46348909e872f01141cb4399808a0e621cac04507290e6e022839a8b03154c2c0479990421e623e5c8210fa11bb641686ec8f4320b43ec477d905a1e823a7c82d0e9d1ce63f687388df31fb437c47018fda1c023bdc7ed0ef91dce40487728e272024389470990121c223b7c8090ef51d563b787548e9b1dbc3a647438ede1d0a3d2c7cb0f491e7e3e5879e8f0f1f2c3c347258f961c923f4c7f70fd11f4e3fb87f48f7f2044407474990221d223cdc8110f351ef640887d28ec71d8c3df47758ec61dd23cac7630f291dfe3b1877e8e771ef439d47358f7a1cd2006c81b00191dc640d87708e37206c38d473790321cda31cc8070c711fae40286388de7200c31c46ed8ffa18e22e4c7eb0b91015e37980568dd71bb402b46df8dd6015a006c6df0019450e303855322850b8e34882e285d71a4417542e58d220b92174c69105d11a6e345869a8d431a2c35050a18d164282286c68f0a19144634785108a131a3c284450b8d1e142a287c68f0a1d159e2a885668ad315442b443238bf60c8a214c04d085143fe02490fea32b011c8ca51878c36461a8c0c695230144260259108a447038c05050938d26424a8acc55922b144160269104a24718748914139809204e289dc693227544f6308913ca1f71a5c87d50f5841e43d2873c03721cd43ae01b90eaa443020405041ff809607fa1d4c04d07510eb602683ac874f01341d343a5809a0e921d5c04d0755424602690908d971a5436546c98d2a1b22366c6950d991b1e34a86c68d9f1a5436741ed807207b2182c69706091ab634986ac814b00d405241d98abe07621b5c55d06d5048e01b8122824300dc090411f806e047a2cac55b0b2904ce0248132826b012409a4137809204da060c0470181028e01a80a2814f00d40534131809204c2092c037024915d62ac85748aef15642bb45938ab6164a2c8c55b0b21163e2ad858e83d700e40f541f3807207ca0f7c03903dd07c601c81f0870b00ec1c2438380760e0a1c4c03b07110e1e01d8386871700ec1c542fd8d2e0bf217fc69705fd0c0634b830086071a5c18150b98d1642e22bcc5590af11ac634986b08d5f1a4c35746ab8d261aaa354c6930d5110ae023842aa1e300ec878408b8116179290fc6570212485a90ec5df046608c490dc657243311ec23e8028a42f177c2ee8091227d1e46012801d07d51afe306858083971a3430884230d7e072c3c8442b81be10ac90b442988520d941d352178116030290ac047009609a2909c5f503ba090a908ca7b0a2e29ca907c04d099d48361ed84450845476e01083e923b5482e23a84a4a413379c74681851ebd481e0ab81cea40b05e40c28da8a4070f8421e52019d3e06146fc51ff802e00640b7519994f606ec4b146a38d161a8a415d0950f9d207e8cc881e8eaf1a2c41546e98dd21d5a8fec6630be21a76345869c8e831fdc3a0509787be4262781d09706a91a7e345869e9cc7398c6de817f1e05442e23785210a1520ae34e910b10551e3e3fb878e9b63148435b4da78faa36c40bf8ef68fab05e40c28da68d471a8c3ab474b83ba17d42a8866b062e09fc2b3829b0faa1fdc3a551fb844a0c2c8d351f984fe0b328fbc2031a2d47968f28056813f015c8f2809ea3eb3e3c2b18ff48fbb43443b247af8f5e20b43e085348f1b1f74408878c8df71fdc3ea40ad807e)) (q (ReplayFast.packedGroup 6 0x10fa6dec6130d9d06f60de908a8e634f5c3984a6b9e6a16c20dec1bd28023df20dec1bd037609d49ff894c90434ffc53241bda47e4acc0de851908922084038807327fe0b74535859f200e0f5480c4821837a105491f92b30a560eac410846501d6037c7df841d1c3920860de84491f8a417c20e940b1c6506f60de844d280248fc9ff8dbd00e201cc16e81371eee0f4c1ea83c710423f2c2978f429043186c36693ff2566093c410852f1ea120868438eed20c6208471b4f779ee214bc7bb90729b7b06f422683ed280248fc2958dbd20f2385607584669b7b14ac7a18fc50a5e119c38e8fca837b500491f86950a5606f470a85310a5e186c36386cd0c8a503c6de85050b563f426decfcb20e6038c1258dbca81f186c36386450d9a4ffc95986951eee3f2c839824f04960ff41ea83c7148a20848434f77a7fe01c409b861b07a60f247e2905f1dd6502c25b843f14993af607284649c2b14ac7a18e151ee214b475e8f769ed301cc79ac06f0a093af6959861b27fe1b341278f351d7a14140ac8f509d7b01c41eb83c9026e3e047b48ebd0afa38de25b8a6a9c2b038c67e92b30d2a186c9ff86cd049e092c79a83fd08ce0f541e383d31f023da47bb857d096229aa6dec3fd08cd06f6a008e37037a3d0c6de80c52816385271bd4011fa238dc7a8940d843a16ac16e4e37a81648fc29581bb0a6214bca0793c31c66503471b540f9be637dca06c3d30b561412a05c61b04aa1b32a04c155039d480e30c9202a80f18ec32384a2a80b055c9fc940380da073aa00c52b03924ffe30d83470d994ff62e585d9081d4fee27284df15a54fe60ab8504a7ef43443b28354a7eb188c84753f387ae16c29f8c15905b94fbe3878802a7db01cc0358464815b01f405653eb81fe43fa9f4c06f039d4f9e0709206a26b17ac89a53e5876e1bba9f1c5eb0cce0c6c34e53e186b2189c3e9876a87fb0ff420285e4a7bf088499b53dd8922125c32b53db8806039401080a2a7b3041404082f502e94f5e39b81f8a7ab1c2437f53d3820a195a9e8c0ef02294f3e156811e8adb15b42d953cd893204829e5c0f902414f262c685b0a78f03c40bf8114a78b020405153c380f247cc04e86fda39a1bf29e0c11326be04a29dfc4650e3b01a4282471381e6059c09487130e394ef603f80d901814eee84a912ca1471a4485193b98c6a4ede89690b505c5432e90c9389099a04bc8655135a26a1a6a9dad16126b94ece10c81eca76309fc14d53af827a4e7407986ff0e2604a29d6c7bf0d0942a629090a8a75711bc2358c36a7532aa418f8b9e8973137c28984b8a74f0c344c95023a056408c2988f54a74b16d489653a38dda202a8f7d1ef0ac94e8606480c71e754e7e0a882b105bd4e7603e91f2a73703540658e0c9cd300bc01980311cd14e661df8d68a72f054416153959ab6344c2be8d72a72701c403982dca70701ac9c1539180d601a416f538f88de11ac61c538d82960b729c5c65f0cc22cda9c4d21909a14a9633392a4a70f1ae48a087fca70b192432a84d0a70701a416e538180e20b7240dc3c510354dfe3df8830a6fb0c2418b831912d14dee338866f070e10229bcc57306fe206a9bbc02101414dd618f830f06362a2a9b9d0bf0a714dc623587fea6df0a1c9b6c22d06054dae2fc86a0a6d3054c0925367a23e1a829b2c4db022211ac246536381c2029a9b0c149026d4d7e3838710a6bb18542f2535b810205ba9acc08702dd4d5e06c80a6a6ab19cc19582870d56174c18153538cda4d4613f934f82220a729a6c343045a456c3248304a697196c34f52598652199492c53498be64c9237cc6f90e154d1e1168304a68b0f741fc471fa2e21c7a9a1c343100d4d063e28536826703fc099533f84fe0b3a99ec5db06094cee33c8656a673185433f83a30b1d4cde1eb85b2a66b07743358566a66709fc40053318cca1a7a997c6730d554cb62dd869ca657077414d532988da142a993c61b06861b3a992c36f0ad14876143921d21f54c8e17a8656a6431a6c88f90b6a63f4874181531d88aa4ade1f08615256d4c6e2ff93198cee15ca98bc07f005105ce0af8172a62b196c34d52878cce4a1a989c4dd09154c462fc832904854c3e2fb925aa61b051c098530b850e0bfa984c23306014c1e19386670d3d4c163df8686a6071bb440e53018dde1bfa97fc07300de141a97ec65b24714bee14182e4a5f3053409b52f78e9a18e297ac5970ae9201e30d822d100d4bce33a83c507094bc625184a10cea0e12977c47509454bb60aa82dca5d70ddc24f52e986421a82973c06908cd4b9614382bea5c70bc40b852e18cfa1b3a96fc14902614b760348506a5b717fc1c352d98b721a6a96bc32b0d614b5614082e8a5a70c2c11282e6a5a318742f252cf8f7e1d6a966c4db216e42fc29b52cb85e20d22964c2870cad4b1e34c86dca58b455c961c835216d4b0641786e10d354afe2f886630d354af6118823322c94aee04180a0a57311b425452b7874610da95ac36307054ace33d86130d8d42a632d90a8a2df17e418f869ca15342a428485b90b7e1a6c88f86b68953199425490a90a1220bc8b752b189be14da957d09522de1422956c597071a163a955c6170b1d4aa62cb92a789b21a0a952c111064e123c34e879f104d4a8e30185e4a5430d7c1d2529f8d3a4a768d482e4a537) (q (ReplayFast.packedGroup 6 0x558e1d98394a39f04f48e78128aac3088403a555f81b60732aaec5d10881556e03c80c523e555661e483a4aaaf03fc09a555587720fcc0c289af0e5e147c4d6555381ee04d2442c887110a01d2aa8c6190d99553e1e9853f0a094f9602293e4aa9b004400c8074aa97003c00b8074aa9343f409055478766105c229554588ea141aaa1c36107095506022835d250954fe30a8590aa7b0ac49304e37828238daa9dc10702e954e615890e6aa6f020c04285e4aa6b106c8f94e0f81aa032c70754af841e52baa99c41923e51c2e017870aa79b03e49e655318ce21ab2a97c47509ad54b601a80e100e91dc61e9853d08cd0dc61d8835d072a0dc43b88778aa571864367552987c2549e30e8436a7770cec9dd5525867a470c8964435886610d42f24259849a09642f253c9896a04a28dec0692379092603780712791090612085bb049115b61e8856c8f5306fc3d484ecaa47009c0f75521844208642ba551f80d201b4281551d837e440408a42b7856e0b7a86dc0eb21b5362e03e80aa8fab1f546c5817d1b25546e25a8cd6aa330d040b75517810e44fa9d7c0c7275d545619c8a36aa27188c67a4c418b3e31028fbc3d31c2934263e987b499ff33fc8fb8d088e17462c3858114a7df4fbc36f4d2f819a01ec04d4d1b9a5e0d4468d551180e2500aa87c0d7019232ba0a3c14701ee0482a86c3470d9d542e0a780e1039d54262ad855904424e042d7539785ae4e5c16e4cff8416081c67f5507a6fe1ae264cc0cd01aa3262a82c9b50b3626caa81c48929c95406a7c8ce4a3c30ad48f04d17843a0b72685cd0b1a56081468b4d0b841a081c68554ff8e2a04a2a7bc07129ed53f66b286231a4d53ee2ac855b0b42316aa1bc5e9286d53e62ac855b29d9330609e814119a252e466054f780e60b7aa7ac14903320712a79c14f02492f0e5e2859b178553c609f84b323d704a48f584eca9df03e409154ed8b3e16844fb46f582f61bd2a5cc14729711bd6066807b01361bd40df51e18ab2157c8f04c778b3e168463b54eb803a028a678c56319e153a609e8128a9cf01140208ccca9cb15642ad8c2b0b3630a2a71c6450ca2134205ac0b5087953862ac855b0b51537e1eb85af29bb08846a054db9aca14cc6b754d98a2611bc28554d7879a0e12a64c03729914efe1e993be8eeb0544092437580ae1dd41ba54d5879a03942018466a9a720bc3ac82e4a9a332740c28cc2a99f33dc64e818502f6330ca528ce2a99b07fc13354cb8e6e1b7a8f0c21903dd3efe0a082071f7d35c63598c0123c133566af8d71096a335216ac22105a9532607c8081227d16b62ac855b00e201bc2d654c780d6073aa62c3df0a19530e1ea94c181d61192a5fc66f0d611f7619c91fb0fba0d5aa5ec5210a2e2e1a70bcb850a362e42704c0411c2e3822378c6f109d952ee2e585d304d50a460eb8290a97303dc08f54b788f204d29c6c14d098a4e32a5ac35f070d4e361e48502899704d4264c4c90996195a70bc0431c2e52d49c68e28a96b084c71441138e521c1c08954b3842607faa58c0f7028e04d2a57c1d303d552b63389228a957084410f8592897311bc25c54a9851a08c417e54a78af2086c2b954a582a643aaa11c65d2845528e0248047035d52860739206a93f0cf485b93051061527617e83070d3d12a6236852309515076a0e880aa93708640f954998ab619fc99d532f86564cba99dc4752675525e4058686a61f4c3c8f1549583ba4bda863c553218d524e34d9491a21a143aa47c69b221a468aa46c7d32289489e8669226a9171b749165489a2de44cc8a254878d36521693b8682a907515c31254818fa644aa93ec60b0aa6167c93e547fa4ee1a1aa3ec7a1103951ee41287d30c4951e61d1867f099951de2d08682a8eb168434241df8ab6077aa39d095232d51c68d68837225942ee33a90baa8df50842b3546d8b32181c8a2546b8d3a51a641194678f7e51962cf8684a8c7508434154618d0649ec2bf545f8e8e2032a2ed12d0b820b8a242c7490f7e200414e84850d0d516e8a294598d0a515e3df87f2848709d412151458bde45122a6c1c109ee1532a2ad37f225949d60e19274a5ef4ec413f92f6a8a7086c0f9545184fe1bb2a27c6090676428aa26c36d07e9512e8d19449a2ae209c3505447a21a142a3fcc33923f61f741a947878f0e1fe2a22c27506a5510e30485ed089a1892a20c22505c550fe2849157106a459aa1ec6d1222950ee26f8686a873088416e54378c121684a0b912ca86b11548c754338c920af2a0fd41f106550c61c085ff0af20ae4253542f85721282a16c287218a0af40a881208f971f2c3f8542ba75a20c2a14c5eb2629509e2d08567284b508434254238b421592a10c7cb101948960ab9224a83f1f4c313541da12a1adaa0dd1310d6d50661c084a6a43b1a5c90e5417a2621892a0ac6650d354e2622f846701be1102095c023003a04ac9c4535d87520e94879935ca82704d4a08c1030202195a06cc07f01b20282a07c77f0e05502e11581fd2803185c13353d781b6064c0e2441381de045a205c4130ba2102a397c0d50e5e114a831c28d04620c0a7e5c14f024100261c383830bfe00227dfc0cd005a010407786eb0e0e3bb27bbc5d30bc6103a79ac023003e05d2776c185022938de07881790229387633b8578887f1dfc38b44398872) (ReplayFast.packedGroup 6 0x56547e450998cde17f4b288fa12bb6444a7e4c6170c3a0cdc24082651f92036429e850327fa01a4b2b8021018111fe2fe866f045a597cb14803b2ca2156434b83050cae47fc9e9836906c64ad423f816f0bca0204043861d0c2e161c9fe8265220a14f42d59098acbf0a34afe8304acbb00ec11686970bca0d841c191b92cb7012c8e356598b6215d2b2bc3832cab529c2d885728b0f52bc2c39112aca358a403983d12ca13f2650c8a6f04ea13747e45653a7fa0e0ab28c1eb0ae958feb1f964fa2e61b52b26c4dd2011592e303859f0b0249ec342563fac7e1b5419b865f142e36f4b168a84ac9317bc12256478816103c01d914cac8b1a3c23687fea2b34564b21c575215615e2b20c5750af20f447d0563f8daa0cd41439625066e056c0b482f72bad58f62cf95faac77515c34155d7850e19dc6de85590902186c26593270cfa58bcb1996372bae49a66398c610cbe11b41ef84dd24d2143aaebc60b2bae418462855d7890211b41ef95d6ac6f099c13785ab01ba048413d821d0581575e33b81f52c6a07fc01396372156575c03881212c730b7416056378cee15dc2cb858123d2143ab1ac06f04260484160563383d2437c133826f2c63037413d50618cbe4182b17cacf1846197cb16c6070b3e516ab15c0bf035542f60f390bc899758940b4822d0d2e448c05f95ef0b56084413d80eb01ce06b42658438ac5315e4a5381eaac4f3f1c73984891f7945ee30e917aac4b08b41a083048b930f742e487e9235a1ed437156239b6211bc290928b105d5886afe93b2ac3f020405247e58fca1fbab0ec5a10bd21bec3a087d3284609141f9862ca7670a1c9d9542d8ce652a414382ff276750b407c90c527660afaa16c287285a07b4037821902420afaa19c63b2865586e11690faac33515ca3a5617a12a434489685c1234d0d5e0bd8356ac2b196c3b387650dc242549d2869cac2700e4032803700c60b7415d5611a72e0af2b07c1b10a8d418eafe9062ac1b1684b05d42b225d5826a7b9607844216caa0fc6090bd244bc2d0941eac0b182418b82752a49580e18c831712dd1d5e187869d103a434419d91a70b821d5ab00c3cb074957fe3359474abfb007c011816eabf7516431355c38bea19ac2d0868528424cd2a20d37f225d0c461408311288131062d08c40a76f0c349db53b58ab64ed298fc697263d4b062f592c0ab3717ac3ab52f388ea4bcaa8ec1412a3955061d89540aa2b0cf4a8a544b8a2a512a9bdc60126f54b3628d92cc901f0f7440754c3877e570aa5ec3c7298550c62f5959aa39f03cc8e7416781e6059a70bd4bd1c2d04ae031812aa61b03dc98653f38cee50c29dcc22127e529ae1eb8a6aa6f317fc9bc45bd8b7a4ee2af6c2832bd91c660658718aa6b032ca9a4587842a161a9e4c13f27910ade0a882b69983051466046f5827a1bd2776c1411dd94f0e06293c2abf3038caee55d9829a5762ac8c32b2b21553e0ab954ea79b054c9e6456d843615b2afbc67d264d508e2f49422a18f183c86355f5842e07b29d0c0cb27414e6e06b939a900704ec40155f3829e4f2a704c03f1c1152d61e294b49b7b19ec6de55f18c02424a950c3c5254110a61e38428a20b0f1488250f5807243d2af7c61d017e09baa38c33f28e24462af6c225067e0b8a960d2c1225956b614595acabd717bc56b55e9a2ae143aaf3c6b30db557960af850cabc7148c28655e18b7214329dbc33b02be51c417345bb8b6a16ec9db55df87ae141a3dbc21d0f6d577610b827aabb7085c0f555d9898e04d2aebc3832aee0e1aaeac3bf01ae1b7aae9c0e5014d574633a8576ab9f0f4c281449d8c021ac224ac495093a195aae6c61d2779572e0ce92448b2719fc2c9531983d64c640f655c980e601b413d55c7801647ca057c41b015d57162e8843cab8714b420d8452ab83038c91055bf8bb6178c22054c3a9860e8c7d055bd81d2073aaddd2950b5156e612f85e4ab6f03a490350db843e436aadac08f011a1792ad9c0e908cd56c604783eaaaf30394abc55afa2b207faad6c289005156ae10f85b2ab5303ac23052f3a80e128c25092f309a5569e2fb95a587ba0fd2964c6972591568e30d83470d91568693b926c8ff30c2c3fc559f85120a2c8b0559d87b60fd2acdc27522de44cc3145303a50e09fc98155998aba156c3288645099a565e1e383a6ab2b29bc52b851f14e9564e0a781c48e3b128424f867921d509b6036871c84cb09b42ed8264a97f17f4a5f5591a1f619ccac7c5d30d615636417875925f54b6e96d840eab1715742ac8386a4fb0384910506189ba49f271ace3520de106483055898142102aac3d09522794f4609d93d0ab0b0484a4c811ea1e710e440d956921e6185421e5583870655a41b08436ab031bfc6c553d3820e4f4aabec0792af955fe2d490bb8bfe42eaa63c06f298d55f6062809caaef17fc2ba5563882e558aa99c06f00d60712697c3c900e91c6603e953282cf05ec03d802d01aa04f402086df0dd655dc3878719239a04a40b381651a5e027423791fb0ec2476aabdc729037d55e620180a2a6034c049ce557781aa14c40209575a3161cb40df42d582b20b52ab9c43f0731161e2c385b0aae300740504113822606faab7c3cb075155b60ac83d70a0555ae07080a0aad30d7c1e2838289ff0f3c27f556780f60272ab2c67d2a55)))) (q (q (ReplayFast.packedGroup 6 0xdbc7de456595fe2b0c33485a106de159437d88132c9d582624094ef2c12555413a8fb6aaab5934aaa560995fe2a744be85a10222593474596091cf15666b259599050e19ccac7d58f06055666b1b95992c9b0c7418c8a9cac970c1c195964d2c960bc42d591911fd5592e138848127160d4c3b587690df61efcb27964b090216ac09291912ca61174887565386823faab27d47515fd59361839636ac9717bc4fd89930b424cd2b1bd63709024e2c57f8a9d12fa0444a3a827f101a1d1c14e563784ea0b5c7d7436386c652fc36a50bd8bfe15cc85e85749e0f3c1c79c544da89a15cab17d6292ca20e0a8a4c021229158661a0961a9de73bcc0c18dac9e0f37140bd8f06ab33264c18b897caaab0c5c4c9436386c60cac36a476d80ae1e54229436380121db41b1546d8aea15dc1e2835f0bfe0e0aa16c06d00e207129c7c4dd0d0d49a62cb81db0ae92c0e79f8e7302f23c221b1c36305e20b5c2408b030b5611740928965221f3c547a581791cfd2c0e16b858b14311db6004834106c70b5c7f541399cfe3c540bf8dda801304e400486d12c9d002619b813929520024240836319062c14116961b06022d4c0f881dd062e2804a77876c86c70cdc240942d05ae49a42408337285a0d8c92f822d06020a3c16b8617066e05bc043826b08ba3f7c1a68f4a86c70cdc92f822d06020a3c240942d295205ac13e82d709024e2c19b83631606598c88792698b52404c2d0966aa21f185c32a864905ae12049c5910f2286163cb2994ab266d450e02683a10051443e30b826b242a067401483a109ad2c0e240938f09ba443a542c0730a0504e60048139150a2c0a62ec0e524412a1619a833709962a0450b865f066e36f4542961928d9132e116861b21fe0a1c182815b090205a46de93270c76191433e84cb2c5e49a4b1b81f518ba19a48a187df102651d287fd0f504ce383e1378d3d842e58c262ed06118b92c0e09c86d48f431e843f748a584ce099430e924488bb16ac1f1c0e703890d8eb3388a482730cac16b86d109024e2c35386a500120cdc09c822d0a7a15049b4845d060a0d8c1f184f51606023c0b78025070e43fa581ce0f1cfe3d2c0408ddb030a25921f1c33705ae08b4b2f81f109024e2c9b484d92b3239fc7c5829714450d8e16b822d066e12049c5845d060a4da429592b502d634f427a8e0f21fe08b419b830502d605a434b848100760e1c89f836307c6195c207867f24462c0a707c481014a0e2c73f90011e963fcc6ed83f3030a26e269ec16b09024da426c822d05ae4e2c343880d0f3234f470790ff8816102406c92230bb209aa707c3cf070e140c1f180692442103a69ec4812cc64e3c0528e7f202240047a5848b1bb60504aaa445d89024da426c83370a5609f4324865505ea0a3c69e90ff2b3212ac27a84d7009a52d422e840b081200d48dc445d88ba39fc8008f4b1e2a3b4406c8e0f02f2473aaccc48114de4e3c887c6871d9f202c6a1cd431a7e1bb269ec28f05ea194c2409369035606a406c814d026a13d422e840b27fa597222ec481071639fc8008f4b1bb63fcc90283f3137104e619582d70da212049c586a700120cdc34b822d2c9a5994182813929de3b3c22e808f02de03fcb2584ce88bb1204a77845d08aa34f2767c4812c7e52d41c58389099e01c48874d3da442491409c959908860cdcb348b0304e209ec108826f0bb259b209cc13914de137469e82c91d9d593600486d106560b5c116848127161a9c19b964d29e658fca5a9653060a0644267966309ba3fe68058ecf096e3fe2b29c27d21f234f4b31564d845a0cdc34b84810a8e4ad4b29844308ba1154b32830502d205ac09180a12c9a5664b348b0304e209ec10b8065042207648a685e52cdb1044302836d2cd959be2cd874aacdb59b43f9862b0c5216842f78afeacdb1ef43df94230d0a59ae2cf8c80acd3185c2f283fb2c7d599e49f95c311695936b269662accb120413e828f1a7a048cb31964b21f1598e62f8b3f2b862b9ab30c07303fd023e0478081081d594e2408f4b069e3ebc2d581252c7e57241c5564ba96a58fe8048e7f09123fca69ec481271e13743438d3d1a724e8a004d63f001252fab20c46d0a1d4ad6024804703594656ab4857321330f2cb2a447f8916094e3cf88150d0d002600486d1065608b419b8481271617f43378697256a58940b4816b0246161c58185fd0cde488c1299641295e576c0f2826f016609ea129c5fd0cde426412995c9004e0764b2a838303ca11fa8a3c0eb04f52c0e58191470c0e46528a3c2c72c95161e2ac86170bca594cb2b827b00c20164059826f0b0e07f48a356578b4e085c2ba56538ab2185c2f2921504ce52bc2c381fd0af2195c01d8368a56b12049c585fd0cde156413e828d051e58a4b2881232cba181430b9099160646562a9859f0d0a204c40687d32c8a45145784fc98f32122a581c9ff16062d4408882751ce5162e13a8fae80130024a5f447f84f603ac9fe4009845a0cac2fe866f0ab20cdc34b84812cbe58a4b28847f0c920c142c580090c3a185c84c826501b2021c922816f01be0094b2940098bca099c137808f06c200248ca458bab5e161ea57858b0ae911fe33785fd06560cdc368822d2cbe5944b1484810ab211fc32a828f2cba187430b8587220a42647e49113a1f243fc26b4fc98c3a) (ReplayFast.packedGroup 6 0x5b0a0aec2832da2469c34296f32d820d54a3282cf059a089c2d2815d036604a439c81f8adef012c02685948e731ce438a56f584ea59963039664ade70a0c19c96d12d820d541a982cf04f2473ab78c1db03b15bbe13f8484addb19dc96456eb82b6143aa0ac15b04460c122c0c6070b3e1602970c6fb2d7544a68948009282a4b82b71cdbd1729532e8b791692dc550562f5866529960cdc6de96eb282a208c3df96c12bee313aa65c5eb0cca5baca0a882310521efc37396c129955bae2f59465101a1b84a0ac6a1060e45ca970c5eb0cca505441188290f7e1b9cb6094652dd60cdc6de8b8b0c364b82b75d6e3154d5ba62f59414a9975b8c1a193271b7a19f45714285859e0b441428043299607e2b73c4430a8d5b9683a85431ef1474e8e981beadc319ec993411381e205040895101a20206fab07c02f0066123a894d60f001219942f5869b10521b9c41187bf08da51d434296c10b3e5b842f5869b10521b9c40e91710a1e0f64b72861b0d2a0d0c11693271b7a191433e912918b5583e004960f0cca17ac34d88230f7e1a14b60859f0cca17ac34d88290dce5b86b72815b22f95b7e1a28dbcac1f19942f5869b103a45c4236964d0a1e16fc1ef88290dce208c3df86650a561a14b7096c10d0e165c2cf832109b25b7c13a943106b2110cb0756e58c365b94b7183371b7a1b3c33e8b8aadcb2ab46de834714095b8e18f9444adc320a437388230f7e199434296c10d0e165c2d1859f09ce5b7c18f827528621cbc1ac56df95662adc99c8abeadbb0cdc6de56db82be5b6618696d0adaf0b5cb52d6a51cfe056ca7981250246509c03494eaadab111cace56d3a3f64b3c34256d186724beab65c283067247ec3ad875f21a21d4c3df91570eca0b3cb6096cb2c995b3e04c8de0ad9b057cb5b876105cd5b2e8e78354ad93009c1bc96289033197c40c563bac764512b63c5ab02495b168a787592d87143c2e382e6ad83197c9c7531388d64c4ab4cc65f2d315afe30596a0ad7b0a049a756bb86de508a767cecf0d095ae60408174ad6f057cb2656b5803a0482b59c19503895ac606a91ce9f93197c15786871c3a20341b68fc8ad5f4f4c0ba56ad80e25aae03785b2ad53170431356a783ba3f5238fd64d0e3e063ab51c5e90b421892b50c4470c495a4630585a10bd20dbc2239371a8461f2e3e5862486ff45c4287400980120dfc196837f05ae4dc436a80092d4219bcb4896872d462a72b48cab11626570c5d3437fa6e21b5432f80090ce65a84183837f06725a1c4be82830d222bc4236815f2bf34becb48875b0a1e4e062e1880086ff4dc436a80090ce65a84353865f11ae236455889a704ea4e04b538faf0b5628dcb55945b0b2e16842cf8ba7175615d41bf96572bf20ae403a96a91bb55aae302860b16ea02fcb3156a99cfe06140738f4aad4f269c5588b652c0f02646ed96211f5d4e069b88009156209d436a86732d42269c35393830562503473993812a424bb45818f3f244206146e55381974e16847e7960704424e02b50c65f093a5a9c14183392d0e2b0c4be96a115e15a9e24e8ab116ca09d4b418ba70bfa269c18e80992d4e3e9cb108dd2ad4f4e0ca9080a704f63712b52cf1529de39fab51c3091fbd4e9e18493a6ad4311b4b4ec15f2d395a7e0af8a74ad3b5a44b26568d82fe123a9b8c0090da24dc4b46569b868e36f29b8c65f2d36186c1a38dbd0d9e19f49b88b0104ea5a729b8c59f0c0e154c348865f0506516c3428ae526e22032b4ec7f916015a6e55783471b7a58b45d456998aa65912b4bc6130cf61642b4ac4dd09195a4e30c9662ad231a443d987b9100246b42e282ea890b197c242568f879e0e0ab46c0090da2575c51a568b861a27aab44c46d07be143ab31c3e12cc55a1e13a87f8abaf575c3fc8a16a7ef4fdc97d5685845607f40ec56838cbe0dbca10d4752842508ab40cdbd0b51592e2a886910506592ab3fc6d114690fbe1f78628acfb0c34185897aacef0084b3b567b88aa59e61f0840ea26f44dc3145677804a05dab3aca350616285ab39c6350fd1350e6a18744ace34e44872566d81b206aa265c0990bf609121b1ce871bc206147ab40098012132c1b143eb83163d5a1b0c36107d559a60a893caaccf0f7c288511b8c16446ab32c59f0c4d598e22a843c8997132c8b9565d863a285a85ec677217958ce32486ceabaf09d450b44cbacba0bdc17886d1066a0a1c30d963304e209ac13380871b7a4c9c31d90df099657f40b781ff01f2084c16044cb82b605a4aeb84caac67186cb2e82f705e21b4419a8287090236f4993863b1f7616ac9e58d17058258cc87f565d8da20cd4b27c287268d101e7398f0902fe372a1ffc3ff080e17929a3c343268d59362368fa89e273c4c6ec817b1e91509e78a8f4b02f6376a7eac5e9284d3ea61ee850e9e8f3f547d483511e8d592e9d1947486c70d8c36a563787c245eab10c0e3014d55562e585d908111596b10830286c700241b1964d0aca592caaa86732c321204b10555584e258dc2d59554ac9b0d8c004856504e2592cb1b822d0b560c0c1439555a32255547ef563795fe19a42f485a128ea204c37d87d32846189c1b6836f0c162b0c56895998c0250d22b2d5992c961592b04c6e7102d159624096090ce64ecc24e86b1004e179c1c4856504ea3edc18e89fb1372)) (q (ReplayFast.packedGroup 6 0x211442386952d0e26741a1822d0bca46e44ad8587268d077e36e860103be0b5c236868f09ca197cb4141dfa44e139434a865f1306259c13a963b131e077c11687f912fd113e0868009089e2ba413a89e5168204442409606889f11b4004865f2e22113a425c65f08da5b72227c10d0aaa00242274849869e39ca227c4810cbe1b7422784dd10920b5c42582712476044459d972b1441212e16b846d0d1e2a5a424c99f13b619f44c5884b1092180434a89752d4e27bc2ac866f0c360d0c116972b0bca597c1f291b92435113e227848105ae40249b484fd1cfe5cac0888a20952f34fc7d78275152d1ebe16b84812d79113e236868f0cbe12044ba82752c7627c416b93291a72346494b85ab0a0d043600487af021a113c79ec65f09ca3cf418681bb021f0ce408786869e7b5a1c4b9444f821a139432f86dd089e06ecb8b8aa70d0e09d418e96088f3309d4b97444f8dba5c5c4ce410f902e1b9c1aa410d801a5c8436e86730c365c5c0dd84e50cbe1a1c40a86e50a6e144c40b86e7021a0c1c1aa8359066e09d4367867d1549043623684e503761a3c32f8687101a205440b914f0f321b94373960f091a14ec29b810b021a043c22784510a263cf413e86490ffe1b3c2e183370a1e06041aa4f3d857e0b0ca06821925da0b740ac814b1e7a3ad413b80412e63494c094572f863a0d62b90d22709ca1b7432f9717132e25a4b1d89a30cf62544b8dc3472a555c5e195971c8f5f00243d79715ad565c4e236865f2e234724b6ec30d02be57e63488339050657e2866d0cd2da15a76ada96aea3935a1c4ba4da1831636823d7c0090f5e1552767d3832811094e129848c8f5f1b7430084810dba15943398aa90d620c1c3d784dd170e5cac51747af84ea197cb1d8b9d0cbe1a1c40b86e72dba0d4a2aac0090902155476784e50f5e4724b4e82e109ca12044c48309065a5cba8e4c4e509024724b4ec1bb2d3a5c4c58d569d83765c528e4c4e50cbe26744b9963b2dc227a23d7c7af09ca11b432f82d723911ebe27284810f5e5a740dd9710ae270444b5e877524e23a72b88c2d72d7b40247a596a5a40e055c0368506ad3b11b434784e50cbe5a944c047afa44e11b4272865f089a0f742f687af0a265a740dd853b0f8e1f143e187850f36453c1fb848d02fe5932b4ec46d0d1e197cb4e96a585ae5a0ab4ec97f129e261cb8d8982ad0734fc0b1564b8cbe27945a0830d2d7a1d3440b96c118965cac5384ecf89023b3c4d88b1d02222aec13a9607a4761dd48c98e72a4773ebcb638e7e9d9f1b7424082d71d9e27945a081112d493b3e16b865f0d1e11b469f8ecf152e09d4b034a978cbe48ec54b4ecf85ae34fc4ba898b062e5a9c13f8fdf13de4bdc76786a50d4e49a2994c16313154b3e32f8b0f133e48eea28827f06321d149a750cda59e1a1a7e4c339044a0c2cb664555801215523c1d23b2651155636e969d0aaa5a1c272800d12e62ae40dd97128aab12042b28555297e0c1c2fe84e50cbe433413a964b1f921e0ab25c4e5132a06ecb8b876906b13f26236865f09ca433413a844d1f92400480491f71f5d43364b48a9f03765c422aad7212d0e5cc42aa8aeb2d062ae22aac1bb09ca197c23690cd2c961552866c44d2d6e433429d573192d65c8c4bb572189ca197cb9082752e620c740dd86872c1358241ac573193425a0c4ca5721953e5c8c5554565865652fc2b2569d8dba5c3ca5f832b2e425aacb43846d0cbe2aec4ba833905065a72b90d72115515c3e24085652e1e5a1c55d968315e55c3eb878b5c8acb19cc1959591050e1ac41a285d30ac95cbe81492711fbd5cb6b958adc82c7058c34356abad0e2ba2913c4490a2a489ca2651c99a7e2af2175d5df07ae5aaa0b1d451101505861a1925e801b1394236865f06720a0c55e97170b8a170c3ad87b305d61fd40b0816300192af6348828327461a1a2abc6130b1d1556b438abc801b11b432f833905061a1c406880b0f3259143a7960f091a15542ab82cd059e010c006813b23915cae33e950cae531f4c3e3563b8c0e167cb1d57278cde5c962fe8578ae471394b71c65f2d761684a314783889a17b4272865f2d061a1c5c98813102e1efc33785fd0fa61b9c3c1862906a6181c19b96e28f5f1ebc40857218cbe28bc1a38dbd2c5a2e72b8fc03b007215e2b8ec3432c355c6e1a29564ae3319f4266544d8a2a425a3c1c44d0bda1e0c3e287f30a760d44314862d0b7e165ca26550d8c365432b8bc65f26095c5627297138cbe5c46226853b260a1f12b87d683173549c6a7b9270ad2b11acb4a411382f2044ab6bc1112dad5c363df96c0ae07137440c970309154c96992836f268a08f41a9568d86360c844c944c9809a48642648108a31b54dc05244e7903a45c4b26846d10461e6c41287852d1a4d12168c0d32d821a1434391cf0786083427382d1037e010c8c650d9861e1a2c19c828321b159ceb3982e8ae17171431a82e286030c14180828706695c260bf8db6ae0f0dbcace57058c3a10f2b81c59706da15cab80c4552c6d5bfe1168341060144a614396248013002434c91290da95bf628f9096a35346a48b756fb882e15fab7cc61b0d9d44a6894833900125be48944357844a09d496983572c915be62958665061e17ac34e88230ea61efc40e90d110521b9c0ae56f3a1a245c4236873982be) (q (ReplayFast.packedGroup 6 0x59340ef87b522ae20343c28827108e27cc04c8687268a122438f44c9ac9e09ca1abc27305c231a430d8782858f132441582c7169a04341ab92ce89930b1c33984c91c3b1b6c35644c989920b1e1638e1d089f0b5c22790149c3b1b5c63e8b4d1a7f0c6c81847839a7e1e0a163c2c70dae31f4818831f15f12f8e57b832112e9231e463810d17ca12045f18b1d089e5c2c4d84be3821a09cc170865f06562aec5f1916f10461efcb60921b1799231e0868be5105709cc22793428993113c177c6730d590b1eb8e8273858e0cf4415832d10560bbc1398b91058e28bc304810d16ba2aa42fd899f013219cc183869307ba231c464865f225a588c6328833105e20dc5c385230df61e148a786e716da0fe41fb964d264a0db4221815b173645ec05f85590bfa0fa4acf84391c3a0ae40f384c922c120ae1398aa9058e0cf44154c65a2962042415c2ef04e60b1c35986db21ba09d4a0f8b9a85df09cc0868b5d058e197c5cf85f72e7a1a6a139c2ef060e0b1c9db833b04e62ba44ba846d02be5b34b6285c12e6d09ce13995e885df0b1c17793b706763194af390dd15e644bc41596ba98cb0b1c1778c6504e64edaaf3d5e7058d3f2605f826498cb0cecaf390dd18ca3f2457455e985060cec32f822506165b4ca3896830b2e1834308846b18ce302c99c8c4aa76f0cec0868bd708da26c455d815f044a4b4c9db875f0b7e57a27e4c275283d0b1e08682c717ca31ac5d089f51f922be2168c2830672197c69c87510ece20341684273909609ca967cbe5090252fc7ef8c7929ee0dbc1c5901a858f113cb048b910d1e11b416382d71a8e4b3ab04d64b058f0b1c227810d2c1217f4b8756098ce61aa23d7d15710210b1e086865f058e0c1c3d78be518d62e8463e869f103a45c4b5b89f48f5f0bbc90d87ae85df5824634884b05dd0b1e5a482c6aca7087497653a986420c345cf4d499d46420c244905296935b2c9d442ef93e6267c68c89e4858f1b74818410dae5e0b1c086865f05de0c1c6a4833d16920c6436d90dd2c1a27ba5a4c10d058e5cbc1778d49067a0c1c32f86db21ba58345a4535188c6425a6a4cb4d06af0c644fa42efae5e180434982c705ae04341ab93510d1a0cf4b9c96532e7635246a38ff12dde0bbc41890b7225a18142f283e106825c52b9dc10d0db5594eb298a20ae730b1c16b810d2e714d460868c6b08da04341638b4d04fe0b5c32f89f51a864d42b9cc6db1fc55cbe16382d7021a59a636b90148d570c7c18e89f2858f1aac086972f058d425e2919096858f0b1c19e86ab021a120436b973b2e7240549c194091efa5cfc818818702fa3a8cb348f2eae7f0bc41588f2f02f23a8ab9dc10d058e0cf4355973906822572b97c6012e5d0b1e08682c70c021aacb97c6db265d0b1e0868c6b13ea11b434786ab0cbe1b5c63e9735202a35ec41187bf10025b0462c972f058e0b2453e8fa51dde084c09682dcae5f5ce41a08a7c8eaf42d4b6846abae761d5c3398601021a0d5c18386db0d550d5e1ab973b067a4d1c5544357ae760d5c3ab56838d1a5cba3abc65f0eae2e7c4cf83212e7d1d5e32f875708da3464b41475785060cec4f28c69061a16ee2dd8756ae7f1a7cb9ec81d212a46aab9dc10d174227d44258c6a961f11ac5874d198cbe3462587cb0f1a731a443ac8d38ae731b5c8205737905e44b2acdc6092b355cd6190869e9093212472e534784ea1ce68e1912e86af0cecb99912f106620bc41b8741229e1d643738357168211b44c593470e710d5e3ac914f021a1b6c30086730d560c1c1ab846d2d86057ca22897486af27941ab8ae8ae670cec3468281061216f4242945d8eb65172b97c5bd0c7220048d6945d906251722dec5c50b795c863b08510ae2b29f4538852314a15c4e1e78506ae231344267847b074d5b2e187830b15ed5b1e34a861b22fd2c3e40696c08f5f1ebc5cf410d8d66043458796cb2d8e1a3c23682d71a8e461c9674ff589123fd2b85c1112dbb40543ba8ea2ad8f1acc0868481168227940888ae904ea0b5c74196c71f695b2e587964bae26592a587cb0f0d660434b8a96cb0c024cbc5548a2f0c360d1c32f86c9236e19f45ce8b8709ba58eab65d187173d5af67be8ea3030a37f2b41d6dd13e52c3eb418b0f0d321acc08682e1268e0cc481856838d66043432f9609230e17ac34d88230f7e267c19094750d0a40c480a8b9b0b2e0acc1579576ac130c3cb03d3311046207441487530f7e4344373815d8cbe0ce40ae4b0f85ae1acc086865f0d16351c2f5960708da1a6c41187bf2d822c3cb0493331675582632f85eb05ae351cb03869b104611b4345867d2c12597e1a286caac134ccc5104b0fa6662c3ab03c68b168209fc9f1831b090a208a9a3c309061a262a994c2d720291ebe34c865f170e13743d7831f1551094e23584dd04a51e0e32f89e518960c8426e8782a4770bdc2f2521b8cfa5cac9938a2e9a7f29c454b8b909a735c2c3ff4d1988da436254bc67d22c5211e8b7869b0bee2aea139c7f9061609ccb65447f8cbe11fa422c3cd07150b461aa82d106a51ebe5cf8783a8fe1a7a0efc46d229e1b84b26850f25b22f8a086c0090aaa043422781df09ca06ec3d742538cbe0444129458782be1e0a0efc4e50dba180432f81df131225ccb5389e70cde25ccb1d89e90c262624b5389e70ab2) (ReplayFast.packedGroup 6 0x43436e84e5214a0034087880d061e34e491684fd1aea1ffc2358c509a730b44086810f045200141714713861e4a7434f42e3861a0c3c50042d185a214ac11483390cbe0a0c171815d861e5b2c34f87510ece203440e90d102b90b8e00280090cbe120463a922d2566314463993ab09ba154c55e42d19a320014004822905060b4491692b305c620343ac969923f62c02171c65f2d821a142cf8c6085a3212c68c8005140208a6168810d214a20343ac91fb001a043c1868972821f00341418339214a202c3a782cf101a1d64272865f161e043c86682e3027a06ec1148712961f197c58742d1aede001400483390cbe0a0c16883072d0e2bc49168b0f10410b46356867305ae5d0c7f1404f9a7257e43a88767101a0b4416783552d82013c8e7576f88da001400483390cbe0a0cbb783071a721d9c40683550d0e06c4ba9576f8d5a19cc99457498cfe5d22002c00503f30cfc8974005905e1d648fd81f9000a0cfca5f976f0cba25dc39d8aeaaedf07e400294bf067e20c4417875923f61efcbb6873b28ea2baabb6d47512ed5dae36d90dcaed330c426f8c26ae870c34184898883f35d0c18781f8ae8720bc3ac91fb2cfa5d0c4bd473b861a1cea07ac0f5095e47aabb3c6d51fc55d96186830913215d8e1af8384a14b197c8525761889218a2bafc44322f15d763048624aeb717b456050c98a3a43229a1c80d10161b8484a9342a54f19d491b83810b2e4a9c24f53218a2e4c828f5c13f23d50b4e021804105a551c633c849f09460df4a385759830e391ababc4a3094e13e41c257558bb21042ba9c4d90a915d4633086848fd31a4411285ef0fd1508ea11947706da136424f54778cba51daa2ec7bf28b95d36224844d1769585e1e784a6a8e3047403a526d86da129a0f0c4ef0a8907460e881e0a233137c29a4005800a0b84199473189a21bd633f91048b7711d427784cf09a218ec33f9105094912b6277854883f3196c2dd4005860e0cfc35980050c621cc40fc852b0db612b4a5696170eca0d540dd896b225e20bc8a78973044f145c8ed41f9867e0c1cb0b876506a60d54069828328ba1d4c167813d03620b34093926d0e62001433087bf223a44bc417875925f644640ad80f30dea044c11381f9037e057c50794712d0703640d355ed8b3e431aa38cd970e6f0ac4a1341f9840a1c9c387873703f2167c3fe93c90d1149b6170832c895b1cc4183833f2e9a25bc897882f0eb212b497d4731860e0894304947083c7074439881e2907f11d493647ad88ea13bcb9b473b82be4bea256c15f15a90016183833f05065a0ca2e87bf0ea65d3425696170d0e1a1416782cd0eca0f0c103804101ea12bc09f835306aa034c00281bb025220fc929400589da1bc43d680050e7651940fc526d89de51e2256c3072bda46b486888370eca12b239ac4d928f112b635d8307067e0a0ca2e87bf0e6a1aec183833f05065a0ca2e87bf0ea65d34343868506aa0b3c1e184ad027a03d48f547358d0e14bc1aa41e18e761cd40fc926d03c15d3e0af8fa8ae9b197c183833f0506585cb41945d101611b423587530d0a0b342cb81f52d0e2b74a32974115d95d2e272810ca15b147485657498746135aba3c51d2e8b112429a5743867e4becaf6815f15dd16ee141833f0b75374e6e98f4502f63c3aba0c67f0c2e1642b9fc5492b9e152ab9dcb6116e259340ad962aadcf1a0c31284d92dcd0de62ff914d06f200a2b9cc14709a15cde33f84d086f30de420455e98cbe57a2955c67f25555cbe18390dcae3b167c53c53718b424dc2b87c7490535450e8a18594ad2b197cb4a57038b964ff420883cd08c95bbe1cf836aadaf141c26956d3ad322034a3252ab8ae655a495552ad87b61894956841ead9b01ac0599262ad971d64370932d05c55b16132821524c5052e0a58134a583182496056b7a1be099aa31c5a128c6508ab39c32b21f6174c99756598b3e15fa3fbc7f708c7118c6d8521d8ce60cac90e56518c1236c2b25d5b502e958ce18982250bde59cab04d0b5225d360e2ad85a91b0557a62359702a307168432f942a891b12348c18508abcf02fc30e917b0bc609aa9dbc0a904dd1f3e86887cea7034e0428853a5817e06b29a1d3a50d354aa699c92a928f14c962908a66a5b3453c37092d92c814b3e36e91b6a4370c5434f4be383d65944b2c48c78bd61a6a423c1b1035120ae33e86568f074eec39e471f8552195a273c6dd0d9509ce167812709a104360ef86b3021a1b6c994410d821a077c3598273089f0cac3398e1c821b1c7c19a844f03be1acc36b810d09ce2bdc26489f289cf09cc38f8287089e139c0ef86b30dae197c91c881d22e259340ad96250392257419e8f7d20825cfc80a471f83be1acc36b90310d571aac5f144e7889e04340ef86b30dae279457484c9813237f4053806b00d20b7480a444f83be04341398a410d661b5c163c33d068241020efc273021a120416381df089e0cac4fa96d71699113e46381df18d61a3c163830704e6197c36b8c7d1af648e4411881d22e2593422796ef1699113e0ad82872c4a29f20efc2c704e6077c195844e83bf0b1c46381df089d0d5eb19830483bf09cc32f835703be2bdc4ba85f72472139c411836d06de1efc57986852d8219dc2cb8adf0ae619f450885cb22c5077e183810d06ae197c2fd84c902b6))))) (q (q (q (ReplayFast.packedGroup 6 0x77e8d586090cbe11b4240868d106620c441788370df61e143a987bf03be453c37384d909ba139484b8b8b173a2dc4bb98b610bda0f74b5d8ba30bfa19bc8ca84cf024e0cf434282cf0b2e18d492782d906da2ab49a2827504720d4abb9d70114655a3623681df0f6620c484b912f066e5a3451941df8cbe1e6c3df848b28ee1a0c1b681df17455d9e2f59766aee32e8cbb394bf060e5cac5d59771106e1b9c19e835304ea2ab2bb8d72b17564d24892576797525ceeb958bab13465c7e8d5970f86424d9ab86c6e10d415a36b9d9637ae022dc2ad2c6d12451531618395f0a69f18c434d53498c124b16b958baaa4d3145c962850ca1af06ec4d14f0f90324dfc6d840ab80f202aa6ebc3cf0076011c06e87b69a6319843a487bf276249a4ba84b51829e43aa3a3c34f1fe11bce05280a72c3e58849b1801d00d2047c581447f85ae0b4432f86f3060e1d1c589899308fe165c342880d102e453c3739349021a06ec1ac8a2304e2448c6eb447f8e8e3c3c37982d720262a74183934f1a6217f4337857306da167c5a8847f0ae60db44c9848116424aac86b970d167d435e04c85fb21ad11fe337942f021a139423f846d168d50be0049228a74f0024086534f83b6449c698c5a1169d1d1e78786f3060e197c16b827f0e8e165c9a78d31276225f40ed81dd224e27ea9a7c74d102e42940869349801240523a3c65f0d0a20343a3827f1a624d246a39636a693002436d5277a4ee5cd2787cf0f26511bce3798f0f05ae3f8c9a4831b063228029a4c6f32d1a2d4a787c0090dad375e5a3944d16591bce379899305ae3f7c18e8a9c8de7197c13f86f3021a429440687471a6252fc4fd85512c6d34c618c934e8de709fc9d383ed0cbe120416b800921ba1bcc18c81111a6234b49a78e790e8a4da4a798125024653bca288fdd1e8a01c4034801d1e1e120c0bd838b0146375a379c27f001227b486e865f13f61544236868f0de61bec9a481dd12f94e9e16b942f298a569408693a71371525618b9494ab4b4294406827f2b4958deb2289ecab4b14ac32f89ed2c8a1b6c6a354c5932650be16b938116424e9c08681bb09ca42944068815229e1b9429d8443168e5134596963714454e9e004913aa7030c647ef52d1814a587c1198302a19b0074451c069023d0c9685c832503ba5c3c4114767845a4b42310c46f0a3e468a270c15f095f1454a6242d3a1760e04a1742d185a65df400282d1067212bc0dd83550ece1d648fd873b15e112be002968715f10b4e00282e105a60b5c9d384af06625d9a257c00505a64e9c1708699065a5df4bb8865d27010b4eb8f800509c2228c310800505c614ac25782d318e9228e29588a30cb65dca69cc4b3096a14442df857e9147001417190cd095f25f48d48a0085a70ce4141800d265a469c3a88767101a0b4c16782cd06aa0d4c342813d040a06dc1e184af2efd188632d8c7489c30014168977d1a721a649c0865d2ee218c42958339000a0a0c39d815f0eba1d6c3af90d10f0a1f4c3a987bf22ae1d9416982cf059a0d541a9813d036206dc10297812d0e228c57f86210d12138425980570a221e542dc85bf07ba0f7c22986248c43165c3108623249e48dc1b695a515855e0619c873b0eba1e1400296870cf22b9c57f847509de4fcc24f854715860db422185ed2b494e0629590cd1a73001469c50cd86720a0c00686910e76057c3ad875f21a243343a987bf22ae1d9416982cf059a1a141aa813d0786081c0db977f08de12cc9c0577fa3d6000c378577d800a5a1c4be42d1861a0b42257c4af21b14c3e28f930eaef7128423b83848e1703bc38551a7861e469abbcc4af059d46a68d491faaeef11bc86c5775a24e52bc2c85773800a5a1c5825771800a5a1c58294bf15fd4cb632d8687101a469e3ac86e1265a469a0f1c20303c5360e2ac8d82a437199490d43eb830a0faab64c5ff2d9159f6187967ca987032ca6140af819602ba095c05b02555bb62ac96eca69319a49a4576f8cfa1b2a99ac665247117d62fa9334aedb1504a5053038cce4c0aba1c06b0b655c7e00680052d0e2b6a92ac47509de4952900d2011ef15b4e2e591808aaf19ec2ab56cb8f661ee440091ad0b8a0ba2b51c3cf0a055a66221840ead1719cc914559d8f0a5672b03c46d08d6314aafcc5fd2e3d520e2d0911a9bcb02646f252dd80da4b729e0c0bf21a54e8e2f485a128ee515c88d415d8c0e167c0ae529d8f8614d288dc60b0892189279ec6070c4935d634a867d0cae135c87c8d19829a212ea08813084530db40efc597249d0576a41909e821f15449d19476809f03bc9e0400d83be013c086800d021e0c3cb45404f9096013c00280090a5605740ef82292c0e3462425c30f061a0014004815d03be08a41418d1910964acc4fe4d1998224acc6399061247e3142425c65f2da520862f6911a82bb077c002815d021a0034087830f18e905760ef83390cbe0014141852b1042057463a482183be001468c884b1401077e0ef88211e7a0432587c60b08925a8a410c2830672077c00280091aea4a74587923f10414a76186830b12e535d600281df1a735a1c57841df8cbe0014141884b001a077c004804f060e0c2c16890dd2eda2034b2296990aa24acc4fb404f801a11b442583390cbe0a0c02742d1861625f2114c65f09020a0c348822905a2) (ReplayFast.packedGroup 6 0x2eac32c86410c7e5894343873514d1294e33b89f902c2135440e909522e219045c584a914a658945d5c15b067a59042df912c9717058440e909517162e763089124971719dc60644d582c227e433b84d5188612a45d544d593f219dc26a8b8b212e208c99a8b9d2e022fa284bc4dd0cb24c1226ac9f90d9219dc32c863f263a51e499c8b9d09b2165ca42933482c31b2426a8161021a00249594c818796086c2d94bab801a2e4a5c5c00d171105860b084d496df1b749594b11ac9a443499a44d58cee2a0c33b8b8b13f219dc32c864115fe17e48b78825103a1f4c8b8962502b631c4b20968907b216fc610917b2246110c26a49f780121b72364cb1113ee19dc32c86c9190258b457f46c993ee2eac086863b0c3600243644b118cee27dc5888b8b068e19dc5f44b1186860d0454149f796de0cdc4fc86770cb227dc8548b1100fa486c18a881d212a5bcc84b50a9801a26824fbc33713f219dc32c8341215227dc35c9467106142a632c8a7f16232c4435c4b6f93f22eac08686770cb2190419e8b6f21522e4c92f83070d3e207484a9096a15327e433b8b6f212e20bc370921b13cd425e35c8c6c96df00344fc86770cb22dbc53f915f0bf2284a5b7c9f92572148c33b86590c82425c35c915f105e17dc96c815b2c4a2d7cb808b6ea12f19dc3208c1d00fa5c0492f962517ce2becb0f82b313ee02646ea4c43801a2dba5f4c00d14612eae0b0865913f219dc5d490a5101a1b84b9a89fa975327e432c90a5067a4d0a0b0c1612ee6208a0b0c67713f2196434f830f060e19040b0973513412e962f5859f290d2a062f5858128fa1a6a4fcc6770ce62a0433b8673174a320c33c8c4313f218ec273834517512e9633b8673150219dc3398679188627e4359800d174a0d04b0c86d705660cf47f849f98cee19cc33c8c43175219dc3398bab190627e433c8c430c822a04b12961902b605ac1598c6f15fa425c8ab8835100a307c891970124462fa404c8ddaa12f5a24b268c1f2e022fa25d5c6730cee19e4621863b0d6600245d58ba52cbe2a025d5c6730cee19e40068c42975300345d24ba3ab0e202a5cec00d16bd2e56a159166971700345d34b7f8d6600225b8c00d13392d868c191669623447cb9a4aad886e28ce1e483a89347039c13d48118df24f423bcc1711e5d08e61ea956080fb28cc03e8b8b172a08e45d586091b6220cc3e9877916c216e61ee9622847308e42dc88d117391de63bc914515591de62458b7f0b2e16843bc448b972a08e42dc8b9d09162d8403e8b8b10222eac3689229211618ec28f882d16e1204603e8b8b047216e45ce84dd0a42422c83f85412d191e7e3049622891701f45c5846b0b722e7411c84dd0cbe1e7c5ca848b06de2e8c2fe866f2bd220348a788110a422eac468c6d127fd1e7e3cf88150cbe01f49c78b8a8f7717ec04c880e8b7301f45c584df0b722e54289924122e21eea467c2751041207e28d91668b7316e440f8b71172a01f45c591710c41207e5b085b90efa01f45c583e1172a12e41c693c08b7301f45c584df04722d842dc95f1101614ac03e947721362e8c588923714d60b4a3ddc7c123291de691b8ba28b7301f45c58b7f09b61f0486b807d171614dc2898b948a4f11242f58535103e1a6a11ccba90cb608e45ce807d1716137c343880d0dc21a6c32d8239173a01f45c584df0d0e20348a785b90fea2e5211cc77913460c840d88239175614ac03e8b8b11a2233c84b8b610bee1a84412882310521e143df86e727fe15040048b7f0cb60d1c30d86cf0c76191c3428687093e168c2d2835909c60db413c86232daa1bbcb7295a70f76149a84bc9a306424d2cb808b7100fa2e2c40e91710c422e523bcc07d171617ac32d877916c25c045ca871b16e11de65ca823917560d1c32d807d171611bc1ee847324722dc440e962b22e25baa38dc46f0a3e523a239c51f246111c605f917b21a611641d442738dc24afa11cc07d17162e54113c46f215105961ef86112c4501f60b28ba3044e19d403e8b9d09de11d411c972b17562e542919255093e2d841b691670bda111cace8832844f2e545bf82392e562eac29193492296425a0b2cb9502ca2ea42f8972b1756454c11c416580fa2e740b284ef08ea19c424f81df86da1974a10416582ca2ea42f8973a82cb2dfcb958bab03be2e5203ed72b175609cc5d482390a3a4d2435b882f229e2e54a268b7f095611d403e8b6110621efc33888330df645449539423174501f628e86b7105e453c1ef88350dca20cc3c78445241a089c85690c90a1a107c238847309d201f41cc87790e3606ec0b2427384e62eac9a482390a3a1adc41786e1258909ce34c852b047219f4273865b066e2e5428a926516fe11d413992c58fda2ab2139c823103a1d4c3df91710d0e468c26c863704e508e611c8b7129020f845b085ed2e562eac962867108ea4d2419e912d106620c437d87bf28465dc2a40cb712e562eac9a48b95155a17bc8bd84432ece2e7428b86b7290220cabb3cb7126924b14b958bab172a2ab48bd8443017e18742f7867108ea13bcb31849f16c20db41ee833d07ea444489652c5a58a2e52b1bc27f0cda1ffa962cb7f26925d9cb1b92c5173a0cf489688312ee71efc8525767a58a2dfc5b09349067a44b441786e1266a077c5d45195a1ae14da11cd7671751)) (q (ReplayFast.packedGroup 6 0x41967be90830a6641e246cc8d91fa139b608881dd1cd93e8e7e28f91047a37ca46cc8d920812c4619a82fe91b30d3c7be48d58b965712466c2751e7d23261e89582918b145c32f974b189a525a460d74b0d0d22f623a8500917317dc32d859f28f648e245bcf7d030a05ec75193cb1e5d224646a8fa31192016c026804700be22dc2818671112222e421c853d0d5222a62e5955c9123235402d805f116e140c4608059009a011c20a8891295a1184462851f1c7922467d188c911aa016c02f88b70a06182c33888c100b2005c26c85410da22364292913d17d220cc41888cd0fa61efca5f909b1152224405088410bde09d490082b925e922de46a8fa3119213bc45e88b711722c4446248b791aa3e8c464804d008e136421c905f0a7a22dc94096e311992c4658888d9174b4d444024b11809a011c02e805f0da25a8403e85b10b3e423c71f841d20d523567d188c9009a011c26c88d51622417c45c906509de22f4462865b09522364b508ba500f9419694e8047009a3e8c4648b1120be22e446088c50a3e38e683a8e390832419294ec047009a3e8c4648b1120be22e494e92c11182147c46252c19f46232429f8049008e2c44026905f1172219c0d3815b11aa17ac27788bd118a196c23683df29254a767d188c90a7a422a82fc45508712c4646a8fa31192013402388b7253a236482f88b9087214f48458fa31192011c02688b9087214fc29e8049118a148471d8eef1efa23049d784ef162222f282fc8b700b2017c20a844708c24b0482f907aa5833e8c464854110ce4ad419b865b25814a7694e88d4a0bf01340238e339c66107482f529dad4201f426c91978cb62e9271ed07b20d2106471e4fa38a563e8caa288d89f4714ac02d805f0a0a231494e88d50d2614ac02c8017008e012428b8fa32c6a18fc32896af10ce481c0d34fa3809a012c26c867f00fa465c41890651f461efc2be8688a53b23140268047253a22dca3985170a2a236445c96eb8c320f842205473a53a22dc026804709b25bac45c843907c2110c22085350c3218543e0947311b15bae26c96eb2e89551602d805f2a8a1412b75c3df009a01243e187c1229e42548d187f5100a11a446088d90cfa135a94ec04d008e1364b7584391172111628a844525395bae295805b00be1364221929d0a26145c46088d92a8b19f4aa29634a53b4a748a786e123b618c491c5473a8e601f2b73d4ad0a0d5b9602d805f0a095a86309867b2ded5a361e483d3086d599e8bd95612781582e32d85eb0c12599cb05834b2bf5582e32d960aaccf17ac32d921b0d415936920881f173158e619e91f8ac6b012402684d6ac5707d4b785615a61a1342889c649222534be0268d2eabc70f841bb96eeab8f14ac20a8519088a117c83753b783ea4edaad3d3912811568e28b91668eff0cec188439788aa151202bc0570dde1dfc37f95c7072d56762379666ab0f0f84b825561878e0ea2148c55b0cfe0e8c30a97490cae1654a088290aa0f0fa405d8440a5ab057c96a51fb8fda207486891fa8d471a8c174549d8ab615642d746bba2ae20d435d43658b2a16441b29600a91f0a341188304a90f54dc911548182c20b0c15f821925d9183e30c860ea8ff0dec25354618db652b2307c6dd0d99160e3078582a5eb1a9c97a8626a4630f7caf151df8db61aba84bc081005132060d4808703590b8e17189a706422eb205ac45701691cd660091de8cf305840328039006e018cb1c4673801a28aa159c1e721ea1654640859084e7083cb1a41618cb20584918867909ba09cca3f92be84e719e413982b3212e19cc31d89f722b6003451a448b8b02308a139c1610cf248c4245865904e64e3a245c63b0ce6425c159867928c2043439a923102c21964004965f2566003426e848b24aa2dcaa30c52b056619cc31d86dd2b4551064fb92b2a8570d142735231a46219e415990970ce618ec4fb923f22b6508e0068b8ca843184c95c5349861e4cb29a1d13322354c1636e81bc8cf348c433c4a53a566294a33cc6730cf218ec159950d14c14b1631b8510a4ab0e4c30792a885670acc33c909713ae19cc624930502c21964190921b23f9452e305914a85670acc84b867324622a2211ac567046a189a159c16105664c1492a42b3a12e19cc96286732c321b54159901484e709cc406531d8bc61022982c5a102c14b6631f863b09ee04b426852c5801a2eb295cc0090d8d445e88b917aa55f5104a3b52a98b365182949c33d2a0e1a12932c33d1fd5495695f88230f7e196434252318cb205842d092bf24374eb4411520d90265b9a8cac0ff2c95460e0028b7aa2971684b50511fa526165286bc5a1172942a6854853d0a7e3dfa854d07b0a823db284bc1610cb2310a626d171255d310e19e960c97d3459c9bf94769757178c219826e975309c41354b8b8c7e18ec26b4a538b52423a4fcc33d25811cd64fb882c8d935bec31246778be2523a26ad10d2e69058633c867702c230cc33b81610cf2297c0b089f90cee19e431d84d52a1a311226ac00516fa5864183833d2c2a2b641a985f904e2454c8918bf682c3058426a8ba9021913564fc867709aa08b4364873506821964b9a895e8e6b27e432c864129391b2633b89f90d92058426a88230f7e20748b8909514a61cd45c58659271e31325c5c6590c7e4aa239ad2b90a42) (q (ReplayFast.packedGroup 6 0x473c27687ab2986035464e802d1aba01148c5820b1a82478468354c39aae15642ae85cd0bba103c1c283d11af1473e6ab85590aba173449d85dd081e0e141e28d5d096235da49dc0af1aae55e449d8d0d81aa359249dd4dd1af253e46ab86510c7a24ec251958b00da02bc9108cd799c605e4661493ba9ba355cabc85d50bba335cbca909729920134269843b127632d466594c311d924ee2ac855b0b42167c49d4cd79a820b5c6a080af0562335c671817d1aa1335ea6e95011aae55e4a6e80af29b653e466b4ce580925e9a66bcd572af202bc01d855f0aba35cc66b8145009203dc686802900fe32d266bc0af1aae156c66b8ce5239e12ac40d54dd9aae0f44a6e949caa370174a4e539981a603346484cd199a21bac8e6809d1939474ebc68d5b07863582668c145027a3342687c0450086343a6afc1451a7534d6018802d1919343605791d31b151cbe20c872e987730f42cd8c3a99cb33946b48cd72d62332e6b9951b1ac116b66868ccb1a6902be6ab8d7d19ee16b40578d5f01b61914328855b038a073c0cb81930a56150c2a084d1103633549cc57af800a266a9ccd3990bba15642e6855d01b2103c1c484812f5e53ee2cf94faaf5f35cc672959319ad02be0578cb2ab2703cc8f545ad9aae02bc2d68d4b195916b66ab85ad2b255d16328863d0945564e1e885590aba0e142ee85cd01b2103a2d6ccf701b635f42a185ad039d551e2179104a6e317a49b854c39ad210646b04841800a2102a01c33f2a11013e09d804ea43f105428e97149ae3105428e8d70a42f17542ee843c8e1704ec385448f88d6123a776c6510ab2157431e8389070a0f3c2514d5981c2564a3c9c0e102ae0712057c0af19ed02b6065855b220a105422980ad0f2502be0578d571ab23bb2853c05b039d3bb6054803b0bba15642e6855b0aba429c8828d5f243e017c1d783cd079e3bb490b840f01da03dc1c48481280614ac66a8d6f23d6334a90fc5dd0ab217342ae8385081e03a490f853f240d487e328958b0c7a128c2e685dd0ab215741c297b5081d357e01d86510ab21574038806f00b601a40ab958b1abe0e12853c5dd0baa02a422085df0bba024401d86450ca2194c32585590b9a156c2af855d0c7a01341e2881b242e0e14207845508ae429c0e3812f21965cd490f50a782ae04aa6acc0a91aae17542ee855b2af2356421e91049ab302bc6ac4d5fa8e2194431e837d0946053caa6811e9ab317746ab95790baa02a421d8d5f0c8a19446bb95472e6a13346718d5907da35746ab85590aba0e141e88d6f0ab2156c2588c03180a166c6bc4d59af5e35646ad9745214e530abd7cd650e321c0c3ca94c31add551e6ab8d772af203842ac855d2f5e0f3c1c283ed19c635746b280cb0e321c0c3ca95470a56481abd7c63d0ca215642ae84a307120fb46b78ce31aba3594a6190a70e315d16065939c9abf55e42ad8415220a357aabcc5590aba0f34ba240afaf6233dcbd790970ab6355c2ea85dd01520204abc843d220a02bc6bb8d5d096e334a057ccc31aee359466988030e2a1c0405757af9aae177432885590b9a157431e8eed2b160e14251840f2b6f14fcadb51dda3ba35c26afd7af1ace10646af4cd599aa5edc25884b319995ede6ad84b719a1425e02480ff212d5ec66bb8d5719ee5ec4bdad7a52f67150c6be57b18bba02a42ea855b087a4414bd797350ca219142ad9105099a03e401d85590b9a157c2ae8d6f1aba12c460288ed227e023c1c2807307a235e42be81ff1a295ebe20d841d1ab11bf637e809aaf5b0f24b9d44d38c8a1944024804d09a54c5e0239316af57054c1e98504af5315642ad8c76af4f03dc89f55058ab2156ca8256b5ad6a0282bd2c14f2b795e560239794aac3156c2ae9560aabf065caaf50978abe157401a9096af4708349f257a18086081c375579f833646cabcec07f244544ce31391330d3d332e1658ccaaf37066c0e257998ab6157c8e3c21103fd4386870804b0baa177c1a091c721c3194c870555daaba29f2bcbc0db2b255e5601b855f0aba021c07c8028ad3f0bc4198566bad3e2592a84d50929c259ac6a24cc7998e335c2be8cccaf2701740f6579185a2269abc5d78b19e55e3e20a9104a7334e641e183c11ac54e669cc8d72af1b0edc1da8d72af1733a42be8cfaaf13156c2af94b2af0f056416e80730a0d43868709624af0b0b445c15783843a451aa84d66b2a115e0615882d6aa1354246bc477585621dd2bbec52b0db543860b4816b227d347e68f8d248f9f066c87043118bea1f3c1885545844255126a6c21f2939352e2ac855b04425df2649cc931a960fcc6a6577d87a216babb9ccd919b608f4645577187ae5272bb3cd271a0e08f464e574588060e12b9dc55b0aba13141d4573589325bca678c1490389339e6788ce69a3f32e42448d1eae0b181ca4456fb842209eab79c3cf2b1559ae2d085590ab659aab78cc2f17fa147c61c4d1b9a3633b2afac5590abe57d2a7ed4fd1af1544e67d951319d55bbe07096e38a82481ab57cd070ac6355a776c5dd0ca215642e6855d0c7a0f341e7840f09460e22003c0071dd9545e07f9516ab8b4b74ac1c3d308c955760dd8964aa8b0f54a4e549788ea13bc28054938b3e27faa39c10d187d47161e991c4a6a317ac8a952c1a0f242343118fd0a53b3df483c85312115) (ReplayFast.packedGroup 6 0x334a276c05506da014e2ee85cd0821014629580cf018a01dc028805300aa15642ad97b3194e33ac67980af04a20d7425a978b07322f4462d877706de1e9c276440d8dee14ac64e80cf018a034403b805506da17542ee85cd081a33d46678caf1a46358c12886f91ace10dc2ce46f99a22066c1d7459d80a6030c2ce924519bd1bde2958c9d018a0344029805506da177432885cd0ab6157431e95612ade0eb42068ccf195e358c6b48d6709661bdc2ce8cdf2f2a1294a818cbe8def17742ad855d2ccd167625980550ab203cc8f58a6906de28f207bc6cf1ae2542203bc05300aa0334063807701ee326464280af04a2328464781ef192e0d742be859d19121bdc64580f30df20e6421f94e88df307bc64b84b7193d1bde02a81ef192e0d74bca8c87193e12dcab988028b3b033407b8077193202bc65080c7190a094464781ef192e15f437b80472a2e167237bc0550ab2156c01c89390ac632322cec0cd01ee01dc0638c8504a2323c64c80af194207bc64b857d0c8a17542ef86530ab6095464a830500fa1b3ca0143af8596355204ec05100a6027207bc0c701ee32ca0f7c42f0ab61574acb40f7af3a01da057c3d51a99027604e8128813f0d741ca409d8e2a1dec1ca407781a6349a02acd57015e015403b93992af2027a03bc09d0a5602bc0f78141005e355c03b9735079e03dca6883af0e2253846bc8d4102b25e242828d1509565e8440183b719a65cec6ae40f79aae55e407b43af9aae01dcb79848103de02bc3838e372e6a3bb41f6800727a23274671909719a5027605781ef028200bc02a8d5700ee5cd477683ed2de6120407b95792732534404e83af0b3a1ca4395800719225e8c64b459d815e355c03b973501ee55e4a688055273207bc0a081be875f027407b8d5700ee5cd4776855b220a1154bd4409d8ab2156c2d48d4501ee55146bc4007a39a1c1c003809c81ef0154a7094fc813f015405780d501a6348a02ac0551aae01dcb9a8eed07da5bcc24080af03de327406680f71aba0ebc04f8ce281ef355c03b8055193a1734b9a8eed0bba103c07b83ed0ab64414aa38415278632ca1d7c0af1aae01dc02a8c9d019a0f3cb9a8eed1a9a35e40f78141005e03dc1f683b7075e32ccabe91cd2f423454bc48d40875f355c03b83cf00aa35346bc8c9d03de5bcc24080af0076011c12895171a2a3efc66940ad819a027e71b86f9013d015602a83af015d01566ab9579015e3434ae08d572af203dc03b97351dda0fb4057859d197e32dc37b8ca30e5e1c0c8e887950e4e06fc02a8453015a106465e472f9aae01dcb9a855b0e324e74bc78cbc8def355c03b97350b3a375c65d459d9aae03dc03b96f3090202bc01d859d008e01fc89f80ed2a3916766ab957901ee01dcb798481015e16743758d5700ee038c01d83cf0f6e570466e46eb81e254722cec0af0282355c03b96f3090201240268d650b3a03bca8e459d9aae01dcb9a8eed07da02bc6668ca507661cba1d7c3af0a6235da2ccc3b323150ebe6ab95791ac907be6ab80772e6a330a07bcd5700ee5cd405794d12b82355c03b973519ae02ba04fc17b2acd01de03b86510c7a355c1d783cd2b16128c057809f02f606246718d512a72350204fc93b193901dea70807680f70ed43784077875e24ec2ad855f00ee01ac07581ff00f501de05787ab028a15642ae8d57075e0f341c283ed0ca218f4ac584a31276156c2af81ef2732027c0ff8201193a349c03b94e31036474ca7386f72f2a32a203bc0af12760ebc2ac855d1aae0f341c287ab0c7a027c64e855b21be34d42af81ff040201bc0f79399028a0fb4328958b094600ec07b8ce5026201dc05c809d0b32215a04fc1ef127601ee64e8d0b015e24ec9cc87ab028a15642ae8d57075e0f341c283ed0ca218f4ac584a30076156c2af802d1936538c40d91d31a1e1bac04f91cd013a55f403b807b0b3a44fc08d80f903e25dca2cec047196507be3d5893b0ab2156cbcc81ef00920134269885910a6210c6638ccb096a16746588c9683df5e646ab83af079a562c2ac855d070a24ec01d81ef193a32c6bcc80af0f5605142ac855d1aae0ebc1e6838507da194431e958b0946156c01680cd1936538c40d91d31a1e1bac8e6809d2afa01ec659979519c5326e05780cd005a05146ab803b19ca01dc04e91cd1af234541e197a090af326c8f241ef8ca215642af820119fe51c40f746f7805a156404f86ef047a1bdc87a956719b116662ac855b007e214442b85991969326e1e18c9b196932a601685590dde027c37b823d2afa43d46544c9b8ab215746ab83cd070a0fb42ad91d3220a10549e147ab8f56355c6a58d3a8f57194431e8d57075e0f34ac584a30ab215741c283ed1276326c05780cd196247343d5802d1ae633448e993951a263304bd04cb1813a55f403d8cb12f2a3382660cc9b0ab633046af82b123c2353c682823f12f133461d7893b19361eac8e98d731ab6011405780cd005a15642ae8d57079a0e141f686510c7a562c251803b0096473c65880df2f2a09446708d2500f6083404e8cd10dee52e46839470a39f0334016855b0abe55f437b81ff1a0f08041098d5f27c91eae2ac855d1aae0f341c283ed0ab64414aa38415278632c21d7cd6f015e35946ab85590aba173449d85dd081e0e141e283af0712120477694db028a)))) (q (q (ReplayFast.packedGroup 6 0x42ec2d987a3002605dc4998097125505deb058013802605dc29388e90f4600e485d893f0cba252433b921b118d1e8e0318037006a00ec0338671295a1284253840b08ea14f42824527802605dc03280670f461c442d986770a4e0a4c031806505b6404a293c01302ee149a3d1c01302ee252432d86770d37486c91c467780c6018401c803b00ca019c2cb85a12ba22502293c901116912e64368410839b15448ea41778a4e12e433b971b10ee018c0308011001e1e8c34d847510e621bc26f8c5b039a05dc41d81bb11963bea34dc03700761e8c29384b90cee5c6c43b84a50cb2058433a867110c621e444085f10d36208c3df8865213a21ba432d71b00c6004493747a38972149c33b971b00c6004403384d90a0a11d4afb886502624d24ba484d7110221f41c6871110f2197430392a88cef018c01b803b00ce18ec64445278972018c008852718b604c4432893b10e620b48bb86d110de220432d9776897312e4293886918b61cbc437887307be147c237883b119614443dc91ad11ad149e49d950c89731e8c25c852708ea191c01c867711e623ac47785132466236c85d890e8cef149c32386772a1a243443b46778f4612e432d852708ea00e455e8911124a19dc91990bb11c12af63d184b9157a149c01d865b0c8e00e448795d10af2165c2f393430d35149e55e87a30972018c01b803b00ce129426c85052e5621a443b865b121a149a647c3332c252af63d184b90c7619d4487467792222494479892f08de19da487d50d10d221dc43c85f1257e20943e994828f471c443d18873124a23bc493972b121e23ee26f93a28f4719c4388803700761e8c43c8c5b0aa2197443288fb128b11d425348fb90ee21bc26f846f15791e8e3388063006e00ec033972b0a0a1294323950c897300540338881126623ecb9583a5123a137c49586210f661e8c3df84b9072625142ab85970d1132368da9240991706ec8da86209913191c33e85050949321e32a84a6990b0c3cbb24c5ba64e24ee01b803b124318ec32384a6921b145443948d7adb22192465c15f10c922ee72e97091df921b61f0846483a30cdca6540138026074446b470d9b26395c0bd8e4c840702fcadf95ee83a3004c0e88011001e05d20e8c01303a2080c9ff886c84074ffc006886483a3004c0e893a70026074403280670406208cb74870d0b661584166470d8026074410188232dd2018c033852b0a0e139416685a100c6019416e900c840707443df909f0b42080c166c00d11961c4446942038a564b1a0e8c1d1068e21b20e8c8bb00c600dc01a803900ca0a0c19c82dd1baa3e2473d8f11121a242c187932d0cb6469c0a191a90ea220349e382cd0e1a080c0e8490d80ca019c38889070b6616847f74013921a186c1a1822d00c6018403280671b7a004c133806100ca09ea486c90d120211fa46bc90d001a235a37ec079018a1bf405549018cf20b4414388d690b3237429088de90a7214c492851d11dd215e470851711bd214e28b852311e5210e4a0852511e91f3e487852511dd1eae3d585210a3e24023d5c9210a4623aa3d3c36f21611cbe01b803b09de1282388c66f2bf11be602580470bc6176413746f790e2149443545ad878a5d8a2cec169051e58922b8c16105ad13b69b481612a9112a6349869706611216249849b0cad103608689ce875f165c0f7d33900f903de07b816112fe07bc4d0866f0662269436e8d3e83df05844bf86592d4e25a207bc0f702c225fc32c83af134a0c6c20689a10cea266499888230f7e1a142cb80f7075e269420689a10cea26640b0897f06360cc40f7899b0d1a196431f863b0d0e136426894b9095201f42a982d71cf212249988fd7104615c424282971f0d12a64cc9339132e12a44ce440d8b42582a1d7c0f702c225fc32c86710cde26644d094750aa22674406868d08da58da0f7c0f70d1a05844bf865903de2694338866f1332268423584dd0aa2058a0f7c0f702c21a64198897f06361acc36a82d71fc503de0b0897f134e196431d80f7134219bc33a89a513324f8c41187bf28ca508403e40f782c225fc2d085e901ee266433889a506361a840e3c8230f7e5d4207bc9a7001218ec30d86c6815f136404ec4430a89025e28b908e80a3350404e80512f66030ca04405180a2030cab8805506da17742e68097015e1024b1040afaa1e32ac0658d22813b01dc67b4097806a157c2ae931680a33274067805103de0ebca719561015e348466480cf1a4a12d402a835d018a32ac03b8ceb018619142ea80972f2a053c66d81c701e6066c04e80f71a51025e06780c5195601dc67580c300aa0db4328863d094a32e468f89cb02fe025c66d83710326105492240af993a031403b80af2f32594c6628ca719d20b2c12a8cee815f0ebc0f78051193a031403b8ced015e5e64656979f0b5902be057814f29c65584328805506da18f42528d3b2e96351466a94e4875f014464e80cf018a034403b80c319ea32bc6918d3704a2344466787cf075d07be64e80d103de35b4068807719ea033cbb68d2283df030c0289207193a033c0628077194e33ac0f78077015e0944bc58cfb19e6331402a836d0c8a19442ac855b19f2135c25b8c5b2bea339a028cc9d00ee0144206853f19ed1036068807719ea15046b640518c8a19442688c9d0dee10342768d6f00a2) (q (ReplayFast.packedGroup 6 0x3bc25b800b29fd224eb3a830f063e28121cac3210729223633693649113016c026804900be18ec31f86712dad220604c8db290fb0caca5f4879828a1a1a43bc4b51c6921ce77184191dd121be02680471eda384c20c8f648b5f0f441c085ae90db28545048393141921a622a9243087257349fe486586660cd417a82c182c20b02431c411081e0f3406f84648ef7105490f97150a2a29d211cc00f047112160a9848509d90e5618d831f12cd002e380877b23e6002c1ca485b86ba0ec41b9415182a24a3242cc02d018a1b7a42bc42f0181214e24c81532e25213e34b82872931210e036806b0b611e3630583930b3e15fc3c6841e907f02fc30e834124f104be007861d0cfe0e8c2ca93c12a0e07f48b09219025e135a3fec52514c91f961dc83c120891f3e2928be88f57182c3e9878f088e4ab23d1c3db0c16107a3bfc461079a12823a5c47902dd1d1e22692410a2645c43e091188e77003c32791b922fd1cbe13f81768e23008401281748e171d1c7a846bf827e402205ec13f0251024611780bd01211a6e226844716d919e619590c48b933f44b108dfc894b1cec3b08fa8890f199492d964087e300cc1f983b925090b36b8687f085931d0441286a0847b11bc2874237866e46da0e6c5cb0d5105de335932a812f3f8414c8e8080cf1a3c2e4406582c24312031c27f039900ee19e93468073182431340378c12451201ac2712245004e020870a8023196cb9e916e801f003c32d89f90025003e0078011006e2224388889b0cc200d201bc011001e004cb09832b000a2232008c8a1001f004c008800f121600dc4699733191e22ca01bc011006e1afc45940378022003c485806300ca0a4c18b82df066a197c009868d006e00ec6968fd71cf212242438162802300e400840618cba310a01cc65d006b310c0094015a12a149a008c711001e241c00888af2c260cac16640118e22003c483806300ca0a4c16f871100c200dc01a803900ca213c0888d911cca08f413d8e70801f019c0bb800f0fca19d411b893d03ba058400a885b0132018c01a803900ca0b6c6df400f801e004c0bb81610cb2005403385fb012e4dd434e881d21a2004439783f08023230c3bf88ac801f05dc0b08641046e0cd41168011001e497ca8c830282ef00540bb82c90cb61a6a1f8c013044e1e8a164c097059208dc00a801312562474290846f07e2234c35d974f10b50fc60098237012e24ac164891d0a4205dc35f833d116642dc9bf975082ef025c11b801502ee004a164c037007611d427784a482ef00ec01c85972ba20b240bb4067846e005404b80130d660194033889707e21b542d9908d05930b248aa82270b4223d4489859f107e24e21f8c039007657442cb960b114105de0bb960b12550b262d0893c846f08dc44b80370076025c25084d90ce2129c32a84690e22525c00a82c9002508de01b803b012e128426c8671094e19542348711292e004c00a823705930f74164879f12250b2632e855100261a345f494770a42202c33c9451115508de009892702ee1d2a015c6090b71005604b8013007200ec0328067046e005447187112ba2239c2d885eb11be089c8a988dd107e236a00ac4810d66018c0308037006a00ac00a80390076019403390bb0942102c39784430a7a11542d98913074a210c6ff90a9211e3a9c82a9069028203342d29540846f025c0098037006a00e401d806500ce158411b84a108161cbc29e84550b660b247ca908e85931acc3d587ce846f19742a8823709b213bc164880b28ed0b2646e80130d1a42543be88df10b211bc25d90b705921bb211bc0370076128204bc3f1012e004c11b865d10ae435a1f8c2370ac20fc40bb82370ac2025c00986b300c2019403385b308ce1b6c01a803b1c02415c1f9907c8e97001446186bf0e9622b235fc2870cf10fc611b801307e2218c26c86bf10a62fa235fc06300ce08dc1f888630a0a136432e856100ca2194341881310161f7c84a86bf126216cc99c46bf80261ae43fe86bf066e0e340fa820310ed21962cb859b267224c2431c65d0026218c47988652472089c488847528f256844984865802600dc01d83dd126619c4252846908ea2444290943e90c700dc01d83dd0c224554b118933122219c4905483ba15a42fc73347e582c219c445947a3800a22fa1f8c013046e145c2f986090b421134a0b9166846f1e8c04b80130d66018401a80390076019c11b892f11c21c4433a85790da624cc2e884670cb62264304913504e23e8c22388f322f621da11bc0130f46025c3598061006a00e401d806710761c4433a85790da6179c233823711ce224c32d916f0c1244d4411881d04e21efc84a8fa30d0614b48b342378d1a00d401c803b10c618242268df31f22412c6b5862507e208dc3f2486391424bf4304844d28f520ee3d180970026238c30485ed089a18943f790952b46249a3d1c09700261acc03080390076019c2cb95d111c624bc233844d00c6019436d82dd200d19de19e83528a4f1474733409780261acc3d186d70f4600e485d80630076019404b8527127a0b748fa4527812e00e485d85270b4224ba293c013012e00e485d85270cee00e485d81768cef196c00986770be20cf4990467780264d4447a45278b2e00e485d8177044e168448993390b3e24e20bbc5a1124d025e01c806500ce) (ReplayFast.packedGroup 6 0x1d262dc5d10b96011c02684409803300428b851b167130065a0852116752bfe5a68b470a262cfa57ec6690cda2d3a538d32514e12bee290852313791f464d8844713811ba637487d095e7111c5654aeb9bc63a240c28f5895c308fc2b180f48d371a6c5ae844916a92b6605f94ba80cf0c4c0334a6594ca29d42898a6e94cb146c28b8a649557174c2e5965a953300cc018802d1b8125de60089769523261404c8a9091c7238c28b8a4e9427552caa6817492ef477439a8c6a80cf08942fd8066913b097c21585e485431d648a7815f2bca142c2e382a0900f0584143832b2b1d164e18c952481eb284c2c98aab068203d23ffc8350dca4322346c44d26e5164e403800515fd120e14481ec81eb201c57f833d000a2aac24180f50db63fc4b3982d68907201c57f8005155625dc19e912f105e1b8457e93e32b362a64183961a81eb201c57f833d225e20c43df8005155625dc34285970d0e2bac57d8753105e1a3444e80f515b25b04570867f18b62a6416b963904fe34cc0fa87ff0b26120ca5a8fe481eb14ac4038aff067a44bc41887bf000a2aac4bb86850b461a1c3a9882f0d1a1204ac88a9905ae09fc99f8d3301ea1ffa4bbc65b0cc225da575c80715fe44bc41887bf0b3e582cba8897795fa564454c4807996225dc5798aeb100e2bea575cdbd19621b0ca868a1292ef2bac65b8aab22fa4c9c0ad867d15c2144c4bb81bb196932de19c8a13196e2bac289972b15c132de5098347207932d623791f1256132c69ff8a12900f1b4457e865b0bd6201ca3547578eae46aa403c80719622aaa403c307196a2bf43688807142532d6190897699630c344bb4caf8cae127c1b68054995b1b44a564c8b8a3e112464541f9ab1a07e217fc28f02d20bfa655c0f902dd230632f88c0995319749d64ca78bda11343164ca58f364d02651c6011bc2574c81243ef8c12089413a833b06164eec3c190a30fde0fba483c3dd120d328603892e6993f086c11082c0993717b42268f3c993317ec89545f78bee51249204947ac2e128a4a1c403070524de01680cf231524a619e8f0322cd20ee28e883a8fd313743e745358c16112429a42e7844a1fa43ae82e68f5f22c428b87ae922b1a842da91849213145c85b44ff82a6126427f4807868a201a472c217057922c628b92c285cb18dc1724783844a182413a87832c91228eacc94b510d11b1e368943d0b961b1a44fc3dd292248e243dc1bb1df92156860955a8a6b14d4b9486248f13047c01181ea8f0317ac9b3881e87f317dc1fc4723879a1182390c1c1038601d22b4d0c7228244f21fcc02d00664d12123c92910aa091c18e889e854318dc1744247848e17bc44f42478542091c32f8908848f0a84318802d006615a447283dd07f21e043c491710e86143cba7815b00fa091c33088b0848f091c4a1803106560a1c44f8303044642ca2b4c659048e250c30095f10ad2197449b4569805a00cc0178381217637ac74782b92c52007c01188a301410a861238943005a00c4019802f0542063c39187210df61e143cd8569268a24dc472887b121257c41c090bb1bd63a3c78e82b921d601a4910487b88da583a150c15b02be21ec03e89150542251a48ac15f00fa091c4a1802d006200cc8d5883310621bec3c287490ad24d149d8893711ca22c433788f786561272150c247128600c401796252e2e5cac13e88b1122a0a8416b846f1a85091e12388f7113e17e432d89290e36454c48a89472e5621ea164c6a1221a1882123c24711ca0b2449442479932091c03e4c99913e327c4128c9b19321a7a64dc3e10066015464d4c9f87c200cc02a8c9f1937198c64d4c9f8df60f842f5803300aa00c42b48c9b926e17fc3b342c9848e01f42f5802d00660f741fc87810f0a45c441286a124720c1c31886670a1e22c40ad936e848f091c18a8854848f17ac0168031113e0894164824699330ca442a400f801e339264bc00f2389325600790e0991f003c6974c89801e450a1bcc00f06f1316e007921c9887003c85e4bab801e567a55ec00f2b591ede00787b69503003c86d4949801e4af24a0c00f276924fe00790ca927b003c98f493b801e48621b4c00f06d124e600791ca9267003c8dc4931801e4582497c00f229924ae0079164924f003c89f4925801e43b211dc00f047500a6007802880eb003c03a491d8d2e05c2489cdcb1f860fcc7de49118ca249b402a48afaea222bc405482b8d2a20aa3b8c26d0ee1243e00783d3235d231629588c4921b0fb4ae3490b8cfa50aa483c33d24d1155635985548b3301142cc4007819a001a276c15309d9240632a911291eb17ccb8348f38bd2452a39ac52b0e6923be32e925491d71acc95c48e9821a460a473c6091e1d0c96333832484e7058413947a3888e1e8a3b3c6970ecd238e359921e86cb17641b248e18cbe4c4a05ac3e10169237e30e8baa91bb196c540485781be215a04fc3b1013d02461f480908cf3058433c447b88f6578a055c0c50155236e0b092e491af058496442bd82c20af2161c16105850afe0b082be91a71a44b1941638cc2058a465c1612765230e3459302917f1764b8148b5ae965da2459c65d28c5090e2f78242915f1984a2848ad8cc24cca455c65d1fa9228632e960c91371974a3a4899806655023eec30b0fb9225e2f696d48b3303542cc400b8276))) (q (ReplayFast.packedGroup 6 0x4f47684dbf81a636fa6c7cdbf01ae033c6d94451805e00c40168d8e802716a487b8013074a033c2288db29d0309b48cf85049a3b347483b4d2b8816244c6c48a4080f309d403c42f985f2195a68ec531211112e61e984b89a0310e41e4872c992301546488d1d1a562b84680434b810e10f2197c32f1d023a241a7834a9d130cbc79b834d1f4d3a061978f469b5b09dc1a783a48ac73eec81f8623206d004e87b85631e76004c6d64e7d922629126a1cd431ce929fe2d0859f14fd1f961d987e49cf718f44884e659fce3b341658f989cbf0b2c7cd4c878c82321a72bc5d32639394e2d485a51e9d393613a8a109c9354349de4e459e7e188c7bd4e439b26543208cd3d1023138160208e049c6f3f6c1a88faa8b17162c5044a45948a167c68748cd9e92111c4668a089a1f281c5238a1b0bde343a71ac5b10b52086cb92472d8c3210f421c83e70751166606a81bf0e561cb437785990fc9010e02080429c5f10747fb4d7181a635c26f1cdbd0c36498a228c0d708a1158e2b18e589aaf355c6b84dcd874a373208ccde3023136460a08d909c53362473986eb1e11349634a86c305da195a1d2cd251ec23acc72c83a51edd34963118d249aaf035c6ab4e1984ea1bf2692cd2507663d9a009c44301a2004a2b1ce530c4639821bac0310ac60ef41ba485990b24744aad4e138b5a0d7c9ae4043808a010c7604e05808600fc7024e0d9f16082c80941678782059a6f5c04b042201d26f1cebf05323b226eac5d304564c626e6ce531e663d04103801288a3114406a8c771e8135b66b68c769b93050409d8eae9b8f056410982dc997f011c65f4dc1a1d256e26cec0c501a23862670c217043a0aea382c14102321c143878ce1019a34ea670cd9d1b9a371c25b8ce09b7f36fc06680d51b9136fe6d680d11e75369e49890d28c5b18b470680c51b5928e622684491471364e36a86c30351042649584a7021233ea009cf3b1e823ab41e080129b2304f47214d8d868e06b26c4cfcd0a623f0a6c2c4b706e135ce0f682c09ae34e849cd8e189adb1684ba64d4b834e352c0d54d6b842e0874160462d819a031c6c3462b87ae14122dac62d0b6a18aa6b4c5eb0cb644ca25cc4b908cd359e2e785e1081d198e8fe866323dd358e0b08c9f21c616c21bdc56d0582358c2d4837b2155358e30b8d3680f339f46ec8e2300f23b326afce831dae377403c8e289ab73f8c1a88f508567191cb5082b312550dee02e837b157934de32483d12dee2af41af837b223d08be0a08d36811708bc04582689aaf03247084d558b625a8403a4d4f809a0f1403a4d4d81e653c26a5c695026a1b0ca0841139e4a044c74c42c3a7e208641614d4381a639247358e911d2a04f410488989a7f03240678d849a7705048808118874b0edc0094367a5420e9404dc367094d01e603c809a9a6f050c09d8eb49a6b04f40a28e449a673aa46918ef086970d2c7a24d2f8192033c6c44d2d89221c7a694c0e508cd349e0a681349a4b39840098eba9803146c28989ec95ff300457f4d238a0a141c25584811a43200c9af93d09a3f0f24262814d0a091c6606d81ce813f106438c940f013d081668f820d040a3e7268fcf97040e3eca21fc0a10bfe54da02bc03f08320ecc02b439b896a4f2421f839a9a274c240144d118cde17f484c924e918b11b446247d58e1a06243ea43118b420c42687c65b063652143504d0da6fa25fc18589669a1706040c18d8c8e1b369c386481182f605e46cd400b883a002a04dc8110135341e83c8dfd07e6414a682ce3d0836105c7174cf9801a26ea676c51713b10ebeb43896e85530a1c154899f19da33e44ca899d0e8e266c4b483af0fde425489789a72e5625421d7c2750bda233c6539665075e265a67cc2870552267c67c89a519da195432086010d6225a4183827506a61da43df90a5113626649f989a085530a1c67c89a519da192432082a9134e56943688995105a25a44cb860b088e326413a87f30ff61efc373889b06a65cbc4d042a9850e33e44d28ced0c8244bc41887bf113626842fe8d051332197cb60868528ca266c2cb807d224e4aac154849c9a0b424c4b48cff860e00ea67dc377005133e61438ced0cb6532c4b44cf58f7e226a676c287067233b4324833d2a1a269a3c5c4490c160f7c20f878b118d33ce1bd857699df04d40d24ced86720a1c4a847ff8ffe149a675cc950ecd0fd605f861d068e498a114c5ed0fa61e141fa82290c491cee329873a8e3f058438f4ce981f24d6a64bc047192d07560ea81ea811b021c046826a99cf0f0c0a2852f0de11ea60a287a899cb0e1c1c2848107da02b211cc0df008e056411c4ce181de53a266fc16125ad24561908c4d103a24523ddc4470f7533760ec802899b7317c1918bd499b3136c40f851b219d075e0eb81fe99af26e419f899499a317343544ccfacd628da65ac6b3198a32d2666d26319975b340398466999301c408f8946996b32d45744cc793b614844f24cc5998a145c28d8adc998b2bc42898ae695e711345794cc1971e144c5cc4cbf81ba01d2538cc8102e929965328a7114f932f66fc8f2b02fe3a7a469d4a3035e06a406d80748a6f1f0429b461f8f6a1ee43c28741235a0fdc265861f11a532ee025821500e932e686790b691c714ac4714cb78316062472f4cb58a422b7a658c45b08b2) (q (ReplayFast.packedGroup 6 0x6a22b7c32f0da20ccc1a28dbd02ce0a1c1608eaf0a824ad40b084f91cf613ec6e6869503d2079c38f86470d82248479b856f2152352c65f8f3c8e3f0ccc14382c116221c7c0b5892a865f3da49f8832f2d3629aa197c347065d177e77c8fd50e650cbea028dcd1d023cf216dc1611d5a34b489341678d2a0cbc0a990eb023e009407d95591f7e3e8c16d84f90da20cd42ef84850d860b5c0b345df8ab2177ca6794f92b760c0c6868d5282cf0cbc24c82db09f23efc249849b02a6047c07d90e3003a059c2d88fa1108616a4a5380c10b965b120b3c2db0da20cd41978153023e03ec24c8fe108163efc7d184930936438c0b38e8b1dc5059e19a840b02a6047c01194b921d6136472981670aee52bcaed8e651cf9059e2d2816685b70cbc0a98f6905b60cbca5c84930936054c08f80fb21c618ac24c8fe108163efc00e826d01823e8c7b487892ba243ac74c8a3920093f8629e97aa9f7f0cbc0a994b921d63efc7b7c5411edd3efe19794b902a643aca028f6f868e06a21b2d4af06c93c3e78780c09dc301047704f11a5420e0494a432f865e3e9c78886710da257c4300826d1d023efc73d832d0972560c24883cf25420e046928f6e9f3b102c9508381252a1c1a7b7d5bb1e793c467d3832f066a1b7429e84f908160d8c95083812b764a54a7682d722e634347f0432f865e3dbc2a086d1066a0d8c26c9173068e39e64b1934912a10cbe16b8f6f0da2150419a83631b7a13e46e68ee3065e3e848b98d0d1cf23a2e4aa844712a539e630d86cf124219246de8f9b06c613e427d852b09021a54745813501da3d5c06a951d1cf13a2e95a8363090236440d68c812c6209441268201042e010c7a28e8f03b2114406a8f112aea03b41e0951d1d15001e003957a865f3dbc2a086d1066a45cc1974f6f9f7e50147b78dcd1d020d8c7ce50ad947241dc7328fc29edf3efc19683431d0209b49038dcd1b7a29ac79e4d8998ee3dbc6c450ab9b96061473950a985ee56c42f24f5b8b9a1774204448389060afa7a9cf531eb53ba613a894c9a272c0c3118dc899f724bc67d8ee8922324447cc42ffa9520bfc689448389060aea852cf6b204a06246f750a385e20cca588c3331622177c1804b1186660cd4143948f0602235c9ee8b110ba6252492897929cd71a549e98e6b2d39427e0c08efca1332af415f4a51a96206a2520c6d10d6600244dd89cb13aa26ac32d8473139928e651c8a41088e294284bc1850fa141f674a8eb2a0d3054c9e5505d801229849a48a289cb301cc72c505580be016c281504b87ae16c472cc06f0a05392e0048c409b6700244ab4a8582b22a149f84da1869e3faa25cc4b90815365e9028e4f02f6365a685c5eb05911f5672c818b1b651c363ea870d1a1636847255045837628ba6cac1870312365281fc31b1349059e2d48e531d760c840b38f569fef3fdc24250278d2a156c33d90e31fef0aac7cb4e719ce20d4473c4fe7903624827b0cf611c6d3f960c48da882cf40946f08f1902ce3b727edcf571b6e060c77e4fd79b3e06147234fd5960636ec3118f129f7f0564a7b85049f77254c226895c9f4f1504a024fa38a8207227cec7d11c6f38dc7a44ded830a37b27b0cf61012d2c461608b109ecf02043a540799ece363c78980791f553d9e3e88b030c4636ea588cb1106612f8622f8d791aca5abc5f04f41a7a60bc4b254c15812e1c1a5f0d74d182a5d342238be09d4b3f841a88fb29ceb054c87e93cf090939ae1a2816e94ef0204533c0f902e923be53c8a7714ce23bc5284e618e0e29fc729ce611ef5380e0d38f4714fe372468e895c9be357c436e47338fa241da394c59f12c11c1e4b0895f12b223bc4aa43a5819a37c208cc9210d9d025e7bd902f030e3a82000d4ed1b220e940df90770e4e1ca48e887070e6604647458ea51cd6380c73a8097000254d21d2cf411ca60e927a9cf390c463d4a788c92b1e210fae1a3914886c70fac1b18189030e365a1f5ce5d07d636da780c3450359398681781891bf52f9e2d0859f17cd37267bd8f2d02f23a826c8cd911b911f463e8844d089226a26ddcf671cc236ec0bf8f009df331dc6b694ed03763be472c4e658c4639927cdc3c907553e669ee840a9df33be40bf8db29f2f054c92e4f95829a1414a5b89469f2336f430d96b69a8b29fc6a24e459c8a29fc74ace951f6539162d48e449f174f742044f899f5e3a547b7c6231edb0d3c7f34f67a40a3a8269dcd3b1d410b3616686289c532c0c7144f618c462c0a7acd55703593d3e53f90129e8f29fc7bd4f3d8ac63cf4722ce451e913cf61a78fae91bf02fc46f4f3b8bd23cea46fc61d087210f402683e71262237c0fe83a89e771974a3794769e6f19d4a3f4f338c3609aa788c67528fe00a2787c01f0112533277dca7f204d3bb633884a69dd300a4495836a9dc70d347a44ed5ae5218a21a6cfe7069a3f6a766cfaf0c463a52764c14d2aad38467b68e11083a3d8204bcec9012e3e32764c31b1d753b063118fa69d7f17ac2f7975a9d77167c2d08c7e9d6b168407a4eb39c8a3daa757c3d723113ab692783d71c693a9e2fe96289b9b14f43b84dbf9b9a363e6df8d8e8fcb168c3f2905d0762412272ac13d1da937266e48e54948328e45204e99834e29fa74ac34f1fdd3a469f691469d0316ac7404e8f86da0154aa192a29d13) (ReplayFast.packedGroup 6 0xa2e0eb86d122fa0cca144c1d70da20ccc03c961f22f9075e03c808b04da0284010955904da029c05083e5003a488406c9207031a09b49038f6922f24cdc2ab8f69266e4be4701418d9a4e069a0b3c6070c16271203cc079011714f49df407980f20a2c0458921070219ec0c684d90e0e01e47bb828b01161b0c324864702ce05844a38d630cf61b040c68fa32412075ca0682ba83af0b0486f8e0f1e79022e03c818d1f46059c26c808b06c637c429e84f91f39022e0b08695011614f43688911050e0cca045ce7b02c21a541368f69117e560c2058f7712220f3c1bb82890dba3a0478881ff0c0248540458abc80f3075c0c6807902ce12642498fa302c213641b382b5054e438c9dc85771cc10d9e03c81d70ade1b440c6816709263e8c26c83670ab619ec46b8171092339e41d2cfdb06d712446f0817b1e310d9e03c81d70ade13e424c818d1f46059c1b58fa10c360d9c361943321be085c6ea8e0e86cf13e47d0836686d73e6c03c81d70ade1b440c6816709260dac75785a928665bb41d2449182fa3f921d2c8931f6e09d44368fd886d701e40eb856f0da213e40c684991b9a3e8c0b3836b0d8650cc1d281612caa174c7c8436b80f2075c0c68fa302ce0d9e0b0869509b21c7c73041d780f2124c0b38161204e126415c82b1031a37347d181d709f20d9c36086c306d63e842bb8f4e86d70dac2d885a9042a529c1f8c5d304cd0dae2bb8e4486cf075c368832fa64e0cca0ebc0790926059c0b090270572063424c869504da3da45358e810aee186c5f08ff70d863c3c6f1407983ae01e40b3823b8c2619ec94b816106ce155c2ca823b065d075e03c86130cf64a5c0b3816103ae0d9c2ab859504774e0c11d41d780f236f40eb86d106d30d0c19941d780f219ec309929702ce05841b385950aae06347d18dcd1b7a5a8434a86dd0d4e0cac2ad81fd04b617940eb82bf92a25a1c4a641d7857e0da40eb42bf8ab6058425386571a6e56d40ebca391e2501e60c68fa302ce136403c86d103ae0afc368836309b24fc410c80651cf10afe1b188db1cf1075e03c84fb03ae345c03c86d106660afc3239326857f06347d18dcd1b1e075c9dc80790da20ccc0b381611cf64be42958f9b0526120469293f11b8e158c10082bb1b7e36b43828e7285771ccc1a78eb283af01e4368833303ae248499341d782ce01e43688333050e0b047578161031a39ec6e68fa30d2a12449ee8d250d82437c79e822d1c1d01e603c8f6902ce321c0eb93f1057d075e7b493f1031a01e40b38c8714d609b46e68fa3058257740b086dd1d5a0cac0b885de831f437c0eb82c080f30f3c28281591ed2059c36e8079297e120a03cce810dba0f3c282815902ce063497c8a6b04da37347d184810656063c1c280212cee030403c418f8dba0f3c878869505b6449c36190df215906360c6818f051712647f0840a831f06340c792971e220a2c29e840a851706340c792971e2209b4ac1840a831f06340b3829309023e6c0c7852b09f614f427c85410da2102c1c095bb06d60d8ca76828b281a363c69d8f7a85170d8c24182bb057e0804670820f051604d47528dbe86d73e6c20583812b763ddc1998287068a0c0495a816902d6555c67d8f0106d60abc6e381d886d70b0469e8f3c831f06340b38a6b246e063a161cea1030a37ea0c7c26d2b063da40b086950dba180420588bf1eee103c1e7837707ca14149f8805b157a244416086c321fd0636b4d818d0ada1b440b382c30926054caa9854109f2046c24c81611f364ee42d88eaf0b52017410a96550ba2174c1b5818f0e490dd61868321063a2aba0c7c2ab066607641a28c81005106360b382c3092615b40a995530da2150427c811b093237340b084810d2a5a6c7cd818d05620ad415393f11b8e50340c7820100860fc4361865719220dd4a89835129da354a1bac0551b1e394c75d83211ea606cc64983751a050fc6b0d8602831b06340b383f10e4b50cca864603990205d40d443f1858615b42a086d1031a059c27c81530926554c0c78dcd02c21a5415683f10d862c4468d865687e306b469e83a599ba394c75d83211d823b8a0c7c11b0932058434a96550e3e174c3618d9321f629c20c6c56d0da23afc0b382c30926054caa985410a56046c24c810b1b9a05842408695060e0ae48138333153215dc7cd83451e021f9430192b5190206a4493815b1fee1b04854835b1e7a58c4128820100860634a768f7b1caa16641d29574831b404c75d86a1104e1c940c6818f036e06cc80083f11fe53376a76907c8adb0b0c2b6856e962357d473a471f8932156473a95d08adf054c1368f69191e18ac2ab8167093237340b08fa70dba3a0475693f11c6e1f446b68e528adb059c0b082c302a618ac24c82b90aee0aac24986950ade1b0c2b6456f9d02059c0b082c302a618ac24c82b90aee0ac413692071ed2323c2ab8dcd20fa35b46c48f488adb2f8432b432f85760afc2b68c8685870cbc0b3856f2a1a1924161456f857e1924a86432f865e1b442a084f902ce058434a8333050e0d146de92b50ade0abc9dc871f16221b044908e8f05ee45f2588c32f0da20ccc30d91628e6742ac79f471f868a15d467985d30602371c0b4816b19b915be19786d106660d140b3816109f2150434a856f2a1a191c36089212eae3a3c01282f72bb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e47d186951a02097c13093f11faa004ca5f848305a9004e6c88205008e39ec6c784810d4e0cb46e0843505262eac16d801300864f74a768d1d022620e42cc434d800206343688e811b7a0c4653586190d9e191c6de86711242251c40d84372a52178caa18f91224d0b564a8894d129e0c444af418d89b2000403c8fa30dba14f48be810306661c3473c40c382321b7203cc07902a60d5c9e580c280f30d5c1a683eb000206341ab8079018604648518363068a068430c843d0ba217741b28a8502c20b521f5c357023201e46de86dd20963964a8f8a850a7a09ec79e435786ae3f841ab853d07a600040c680c30c321a5473d83eb0ee214147b483e12be2180402d815908221794ada837707020bdc1968175157a008c6b943eb86ae0da629e86dc86af00040618fa71d920d5c0a980f921d60fac64083692b2205d21f5c61903420d1421e83e902e90da600080c306ae1b7427c80f911bd0d9630c86952b6a3b2468081ad0cf639aa1abc00101860d5c30c8437087a06846de8fe70d9d0d5e00080c31f4e3b241ab84331b190d5e05f8438831b036408195b701ca0632081c0d90c3210f490183e90149030e061811902060d3629e84fc82331b4427e41038002030c7d38119029a04d4012810302020d5c72c951f150a4e34281827b08720f5c75981a31d9a0d3216ac3331a1a3f7a061cfa700020b5427d83652aa6030a1b2c3650c7654321b2c2d51f4e000427d8e7b017e352a1abc619066a0ccc0b0834506ae438c2f18aac85ab3e9c00086190d2a1b7433882d502a6554c28281a92d1a1b0c2e885dd1fee1ac216ac6dd0ce23e5408c42b387c218042074289894e0acc2bc411980023e9c061c0bf034d01e62a084fc80030004061854120aa3964a8f807902a601d494b83d7079e04649e596b50da21acc092816105aa0d9472583a5057215da08cc07902a6000406186d10a824f2c0a38e4280f301e414480d9023101e697c807885130004061951f0a8204640c6d221014200740c6411980f20534aab80c30a7a000472c90552a3e01e40a68075079e102c3688541148245f4199836280f3046400080c32a3e396413d85410a7a01e4144924503422a1479e42df866621941168f9080f30004061951f2442396413d86d10a8214f435983d72ada412c2d9949d1b7a184c33d90a306c60da420580790bfe15ac735428982320b7c8a495590aae0b7c08c80010186547c9108e5904f61504359836505121cca1b4c0091c6e26ec22389aa85bf030c2a08d8c85ab00245258a0b14c2182c32d948882330004061951f1cb209ec2a0853d02320b5433d86c320962a141b28f891a263d2216ac0012a3e396434a82d507ae412c2d9949d0c260b7c21f80a685bf000406186d105aa412c1b481190a821acc16f436986d236f216fc70d1b650b5608c80010186547c72c827b0a8214f416a83eb01420084aac855706ca0b7c6e443eba7fa102c950858f06ca36ec16fc2df16050d964b0895912ae41844aa42d58002030ca8f8e5904f615043598a4116060a2600481d784ea282a08ccf6f0187000427e408bade63d6a03cc40b00420f9496d40579e923db47d5400180f2036400081532aa6015c93e808101f205bc780817480af00040a984932aa6126c03c80d901161a540eb96ef034e04642ad92970cf6438c2828e751f2e0a9c368828700ae42ec94a955900420284911806b266e224c8178e370c463eda02bc00102a6126c249811921c6554c03c80d92dde069c34a855b0cf63e5c14392970a0a1b44153857b03ae126404584d9014e0294b1080c30042556414488931cf206cc71b901b1f6e00cc13b8fd900ae387a144c893119a3ce411dc275140d046600081532aa601e406c96ef034e075c26c811906ce48dc7a38a7f0e0e40bc0be8f2c82333e6c0eb800102a6554c03c80d90116029c05293632c4209b4421801d034e1b4408f82bb112608ec77d8a7f1f6e046413a8a088477210c7a9849909361a5438f95d127061b0c86f8e951cca3eda0ebc00102a6124caa98499093601e406c808b0d2a136481381d71cae3d6c1b38ff7246e19243618305035e3e8c7a38e991a3a23bc368833283af0004249849b204e054caa9849900f2036405380a526c609b4421801d0106069c368953d023e0ccc15c83012ba2351469241199c56106481040018116075c27c811905120b54000867b1b7a08ec1b2929507d65562000c2d503ae13ec03c81190a82555c91080c300d6570414486d10a56036404584811f360d9c91b85632bfa4e0c0f6800114fe025a2b1c2d503ae13ec03c85412aae03646c642d5851204640eb84f900f2022c2b1867b04760b541b29337252a01ac9bb955886cb42ec1b2917885ab158c0eb811905aa150403c808b0902155caac80210142488c9c180c31ec23acc7748e288ac70b54144811903ae150426c8367246e29fc60a43679d5e55fa16ac1d70a8201e406c828b868e06aa144c11903ae1b442a084fb00f20364045848109b2587c052962100420074aac818d0516155c11d859705aa0a24687428b814e030c03596212c3e210c14582bb11263d4c8178e2905bf09d42cf8a1485770a1c968428b948a0b7c144c58b088e38da08cc1d71cf61b4403c808b0d2a0ccc19a828705120a2c85182f705760ffc08c42bb8d2a172c2ec86c11f15) (ReplayFast.packedGroup 6 0x374473b80ad1e1933ee002896899e710e426281a699db3a5c6918ee699cb0f9455e832c99c303a42324cdda0ea3f343119088809f3a5c0278ee6998f5af41db908a998b300480a4cb5876e405a175c2eb258123a647494729927577c96048559b963b1473988551c3532466fe8ea31c763bbc42ac855100532063858fb4982b037cac14c01ae561b6a5f0c67d0db52f5e26381ac97571a9436e4b118db61b7434a867d0d8a1a943538f4095f71a5c9914aaf955e376a001c00329d10ede1db8afb1392145c4df4afb8a2a14744f643b793ea270429189e480173b447128e7f20263fec80883b700152b861f09555086d2abe13a86fd1c490d961b282751abd2ab646b83328f9741ec9fa8fd28c9f193c3298ff68aef10e42bb45678f96159a545ccb5198a2be2542c675283129c683a8df907e6413a42ecded1d252106420885c94d70b445584a4b814201ac0f64a459f623fb41a78f4c948319c40ac85fd2a420b724d4c9a915f626fc29289d89353278c4f6851f1391251e490896517d2257a01cd12f226200e2493cbe517ae14845e6492181b21c1a315c62b1e450fc62e583f0922352c40d348ef91de27d460089e291df331c6008cec91bf40b4795817d1ef12336002899c917f22fc4668e5d02fa393a466c8bf030e427a45fce871eae05e478c474b9e563a7c0bc8f788e4b3d6c7fb85cf0bc21022383cdf91e5605ec7bc462b9e12188c79645dfab820d8a201ce7b080a100c05084a70c9a54da2c7c7330586188c7598e97030a37ba241cd1302310faea0d8628857f17a42f780f483e7120c0f9400180020fac15f81530b1e140c1e792b3209620b431d86192d1a17442b984fd2aa25cfc2ef82ae8c073df46fe817b1e5d163e000858f0c064acc94085a9055d180e2c783eb057e126400092b30c06204439282af0e965742301c0012566180c9dc90148c07163c31583eb057e126400081532566180cbd582af24a2574462d8cb103d2086438348bb9cb209ea1f5c001057e0fac0a988999a2e4052449cd0710db41e4777908b20ce414c20b8d848ee353ac7e543eb857e054c1f580012566412cae792c08c07000496045779a0e1f944d443eb8b1e0004959857707d648dc436457780024acc301857707ae29ac42187708aef000415f86030b1e126c24c815325664b041e9846127060abc960846100d615dc3c482b905bd21b695982ae8c070afc2c7815300024accaa78603038920e61eb96550b5115be2b790588ad73f3c2b58dca90230f5c7d04725a5661c94aa847e59a0a38cc71e42c385863dea3b8c4610a951d2e10b91468e4b0954680471f87a656a215fc62b0b1e00043868113230e0afa130c3d304c11c368c381708e0f0cd416f4705819e03447e2462d819e3672315d54f02ae163c00092b3038a0f8c301c8432581177eaa7819b1a010d5e731881106ae39422ccc3450659163e00093fe8b170d14b2f86cd0c924cf21b2c3650c5915be20e8e308adb3cbc751817f1bf915ae7db8f8515c23ef20eac1d50bc9035e06880d70196361a2b1c3f31131124e0b5828d005105b604082f502d912466f981851d3510fe7be8dfd20f2425c751443b89325a8a21acf251c1610647904433a46e0aba1f5c3d7209616c410d957e86f7255c006895086d759f44b4831f13490da67008f811d523394798436581a634fa1abc1851b550d367008ea91f0202b4798434b9de23b1c3118eea8623172cbaa42fd9ae2355a179d37d063a2a2a16fcd5b1f690b6e1b58f7c85ab3df4818817d1e5d0abe53f908c8513126c7fb42619942141212fcfbb20f1096e1e984668467456c199418d9b2e22ea08ccf231d2e05e47b541139d463df40bc8f2e82130c0419940c383b233ea03cc5e3086d004e73d8f988003000400981532796000400981530232547c03c84d91f465ad48be818c8003004c7f080010026042406181030da201e47d184d90226063619984908227004c8be81098002124c24d815300f2186407c90eb02e247fcafe914902de0a1c498808721c628cc21d40c38026054c315849b093201e400086190d2a040c36e8f691d02141492792972d1a17442ee90931fee4e7c36180c31b1234ac68e8e4c8187004c0a985050dba01e431592970932493c7d18f46802701e40098171018614f427e80c30a7a004c00086190d2a39ec084877107c257c4300923a82130da4061c01300f205c4061951f0026396413d8119150a0d0c16f9172818701e400981710686004c000807901860424043816f020a1d2c30c81712bfa452436884f91f4636f43678a330c76490c21b97570ba2178cad782fd066a358c2ba8e0f055e3cf2084c001002601e40b896e11a01030e36e8e810ce2030c33d86c30621030e30c86951cf64f4cafe91ff011305bc498834a802745f40098089023201e435984d920b9022606180138002186434a818d0da219c41368f6900260f4c3b8850507c257c4300805b029a39ec2f292bb08220e041bb933700860cb404496eb146636f412d9696811302241158abd0211010e179823304620422009c18d0da23da403c800125f2004c1eb8a6b0c5616cc0ac85fd020619c430c94bf22fa0cb4048837b0511004e8be8001020606343688e811ed209b403c8fa30026155c64781591faa0afa009d17d069a1b0c19b8001020606343688e811ed2)) (q (ReplayFast.packedGroup 6 0x113423d44338ef636021ccc10d1781096e06f825a86cb1ddc1cc434d94fe0d32162c0d9244206ba102c20b040a0b147c142eb81e653a211cd1ed087104665168515144d04169088a88804f120c01340ad89e23af469493390865009e08c8239004e053468f80ad020a0bac3c993570872442c83c930d02261f42175c027029a08e4885823903920414056811904bf180c12f4105804e05340568105098e046411c82eb09da0d9424b857086cb49241b245718f2605349de857102c235fc42545719a3e1f94a5c811312a913b608c92c0892f03fc9ad42eb829a131c2058d67092e212a082c119192502b60138d1f029a131c11c83d30a0e041422f825b01be1784056893b0cea212a056c0271a3e041422f811907a634a40a68507015a08e491284c709824ce4689908d2d7a1ca2082c119004e347c0a683d30a0e08e4024810501ca535475e8075055e24ec10d90ba855f10541f68481095648dc99c8a7f1a4504161f68119004e347c0a683d30a0e02b426384c10472344c9f58a8512761204912834d14fe4ce495988a8815b52b4338845f09da096a013c119047202b401381051a36120424c849b055e24747fb84c32c3e224a157c2390232072405681050956097c30193571efa3bbc83c8f2f1c7628e420a93ae820b009c056811907da346c240849909361c94261886c804f02b411c81c9023215cc01382af09e211d496082eb02265af448e93c5020a01ac42194990b6619fc198867515f50bae11c811904bd009e2b980ad02324a0417584f108ea19c435484a70b960e140108025004e4b0499b85a9042a15c22b9c57308ea2a1408c80ad0c9e4b041b2d33706ca16a2327c57308ea2a1427984f1023208e4056864f02e20bc496093df2d021dec80b464f823208e40e48113155e4f7c80a4573823202b4157d2c10c9e577a056c119015a0abc12d806b09734e7c80a42af815a0f4c0a98507093208e415795fd22924b8c8ff8ce901f200a4188808c855f02b41e981530a0e126c24c82390232072442a84570972101441c857326720aba41cc839197645722e7d3af1c7d12e61f0922d0932136425c83110b9e180c2ff828909861104218894690ab02b41e981530a0e126411c811903923af49f685cf0c064e7c144867d196902b642a8475023208e40e48a41150a24ec27983d3015a2abc5d5cc5d2d792abe4af85a11a6529061e98d2904b65af406f8d2a927716a499b93ed06cb08548ae40ad8392044c23a8a8509e60f4c0568ebd26723412056c1c9022611d454283ed09020f4c056834d29da4ce42328c1527060d92454c1c907a634ec681485582320f4c283864f82b24052276c6a901be22a208cc119090708e42ad85590b520da653f8d7886cf19f434a8d18823308e432784830db613b442a84750cfa1a540e48bab0dba3fdc1b486a7031a04641b3810314710d9e34a8367150a184c99b806b0549215627684f308ea1b6c33e869509060f5c11c864f17563fdc42a895510965d241b3889d9f7633b242ac95d12b611242c7c51520e913b636d848307ae08e432795df00de016c2d886130d2a19f427692dd03922eac36e86a70b1e0a940c695fd2b6a24ea2c7c95b12ba255c2aa9227256e2552241c6db0cfa1a542c78475047207243278bab1fee0da4241895d10aa255499c889c90ab257442a895a91c7259400289508b1f08e40e4864f0db61a5433e84ed0b1e559430c933917561b743538f410906257444ec7291a3a3aca2c7c2390c9e1b6c34a867d09da4b740e48bab0dba1a9c44e8dbd11c6163c910848291c725744aa8729089241da44ec69503921b147a0848312b625744aa88558a2a3372327c64f0472215447184750db62eac34a867d1fee22741d18d7491c70f4c421836708cd22769f6845f150a4cda327c23910aa11d40e484d90db62eac36e86950cfa20ac1b48ff7190e22741b6864f26721ca4459895f1482404a327c44308be255491b860b26e2257a242c64f0909227625394d503191dee3bd971511c6295a42ac3d30a0e4b74ae28153194205640a684150472072425586db17561b7434a86190cfa559430082a51e8222740c68aaf10a924ee49d83689a6b196c89a464f8c82193a249c1690925198e2f8866287df17b41f7415181f60542475c5eb22351ff629187fc8ee30c649a944138cfa23aa09dc13b082505b60708770820b04140b64141828234d24a1c3cd128534de29e91f69a5b19bc97a4cc588de34e2644c13f2efd043e32e810e9173181c45c45718cfe322223dcc1b088e2f92218c95b12ca145c4ae440382f632721b4cafb02e10a96a9b80a084733314bc08cc50ae208e406d9408847333142b88d2d054a34dc60a847501be096c5428239267211ec21884f102b20b5c0b084a708065af4a768d33033a0da269bce7b08ea34da2b8ccc51d9e15c46628d2d054b11d473d8d3709e2331416b82a5258249ac6bf94988ae3331469684751a7a53542b884a69a7b331469684751cf634dcb5e8d2a9a774e0c2324d3797561b6c41582a505ad34b6bc38cc49a5737f47e88e191c75349e3498cd11fed349626381a69a4741ac1b89056808b01147704d1b82a6324a668c63d19a117862eb85e10881344e55694b88b9f173c2f084109a1f19c494086a9094e550c2e585ad086d3416a768d329a07063465a40ad9e86) (q (ReplayFast.packedGroup 6 0x25267ac81aa8cab19544a44859807e2162104d109016108161028f8d04123eca540c5eb26cd026e519881b013529fe25984b11d6129062728bf0879705041178e5a84930f2c1248cba840b0834102494992920c1251cd77b0a0118f631e86530ca232ba4d8c4df17e1251e26f84e5177924ee27284df165d24e625083cd25e124ae0379146923b0f4465d490987860efc83b48b793b626c401589e4915324ac9758028913b43bc87948938da640ca436caf315750e261c5838900e6548a42ac4df139520e607288392ba5212e26f897090734aec1fe48118c8e127a3f3cf7d031237f23eccf7d030e3a8a3dbc5eb0bde25ea3d8c06d2e851e762cf807c8f272cdc26d8b3e8ce719cc52c4777a83a1a12394cae915be00ac55d44638c12118c2884725ac0a262a327c96f2c0a26122e7d603130915de30487f68ae7139441d4571945628f41f78a0c891f5d2c26f8c2e86eb1e74247436b86ea0daa279d0291eae14cc81244ed89e213b4297853120d913c67b98f790a5a3daa276d0750a6641fa261c533201113062a885e90fcd126e7be90830a5e422a24bce17174110ce2198b9e892314c481e408581b20294ae98085087912367eb8eb689070b445d0447b9d1a3c6c0bf8de6887f31e40028b9a8867001463e443197ca026457c436993ea0d9e002899e84bf097c7a5432f93ae0bb600689a6855f0cec140945d21350a267728ef10afa3b0a12fcda11f5d033e12f8f3f019e36da12fc0d3019a372a12ac055077a0ec46b0424d85a22eb2125c047009a10e2119c46d091906b60d682f1034d03768a8869f103a02e684a8804809f0a8419d804e815b1ec48b3404f905e2422013d3631bf9004e01380130ab65284408804f2e5615642ad8368809f15642ad86db1b0633f463b81bb092d004e0568013009e08cc05c804f004e528400982330ce213cc2788693015a1a9c36d867d0c3255947fb9487162259e40c6972b06ce227205cd4ad0ce211d427886a91a1e172c2e88d27098610da027c0b90cfa5be406e80272c42004c3498233017219f414494a10ce2092c588818d0fa211d441582ed015a12ac196972b05260d9c027424bada61aa206ec0130d2608cc05c867d051219c423a882b190e58d401380ad06ee180430d94870d9e103c1768ce48173009ca508013046602b418386db295a4a74b1080b90932341c55d803b17c902e6b5e87d11ee241ec24883b68027009c11984f309e2004c65f8217008e03743db86dd08ea120405c80ad049657049f5843e8497009c009824b049a0422009c0130dba48b401380b9086602b413884390746204427682551f0234d48cc425588720e8c94e971c8497009c12a801304661b749168027017210cc20a80ad0956097c21c84c5074620448458571086258843014239873e00a205cc013015a009ca5080b9017e08e205cc013017e009ca508013015a428c6794013804e004c05c8255049a491c08440b980261b7405c824b04bf0bc48749181069102e600986dd0172092ebb7824a8173004c01394a10dba02b405c962104bd02e60098027294202e436e84f309e202b425582af01c6488c3ec8deb066a008410f923f2e8205841d3832f0fca15c2157d29d0c062572009c02701721b74279847509e212040568013008e037465f87b7042e0abcae095cb087f0cd4199886511ae12642618892855f009c009824d04aa0422009c0ad01721b7401394a1055e5704009847b02c210fc6bf929d09323fdc68384c30fca2eca23dc4f309520cc4875969f05ea47b45eb93dd2d7a15da009d5c1294211d4009816121462f5c57d8332802713cc254833121d65a7c17a8bd700250abe01394a1017211d46928aad004e52840d586dd015a09c41838331068a4a740d384c50fca0aba119c3cf004d02e636e80b908f619f4119447b8db2092a219c15723650f3e2d592dd233e141a197c4c70866212a05cc0ad004e02e4b10972b0db2528483c8dfd0fa240540ac88b6828f120c23d8449177502e60568027028e02e4b9592230816375cb3441478dba02b4013832f079e5dbc0a343cfab824f9c0d54147a7fa102c7bb965b04de0f3c1088939028e06b2197c34106650abe60d82578c125492127ce3b20ce41e420c8c9084971dec8454147828e331a056c02707a6530470a83e1015a180412595650b561b6c1e996e684971a4c082c24b04ae1792056c32f004e0f4ca60824f2aca1b640568e1507c20c1c082842f098220442d585072a5e190c12c8401055d04161e994c12aca38541f0849b01d6110c08244c184a24572082c4ed0db209c41668883020a1edc80b449b87461854220432f804e0f4ca60824f015a02fcadb81ac849f093c36c86c3065d093e01383d32982093c8ae844304e21364260849a8ae348dc53f92e31de23e042e78f30893748b419b83070935130601395b7015a428c861449b89da0b340828a89197229ea166c5eb059902b601383d31c2a530426084c7029a13140568693069a195ca08890107c213149e0434d8ce2141a056c027029a01244878217098e1314a558a8107a638541f694c10ae2559436c95b70ae6126c2838481015a42ec9f5834c8ae7009c1e994c1098a38541f093c08ae3131401383d31c2a53041f0825521a5126e2638147093635fc7fb44ed8c12181c54344978ab2156ca768d828907) (ReplayFast.packedGroup 6 0x2dcc5cb860b08de147c1ef83471b7a01f41c995ed0fb61f848a791b10f4a144421384bf02b602a409381ae8eb71f6c8a786208eab0d1c6de87552d0e2b923aac789061a1eacaf687db0fc61d643aa86e705060ce43ad47ab8b8a31ca3c4d687159d1d6e97d82cf06aa056c09388468b930cfc3ad87890cb6231c41187bf068e17223c4c5eb062a0d1c6de865b0d42208c40e87bf21a251943afd6db189d1d76a328c048eb70cfc3948321068e36f4307807c8e53196c8d3934921b20a0c19c87512ef11c96a328c0e8e37167c8cb84b10afd183e32d94690d3d10c680f901d09663b6219fc60f067e2e3c6298c63062a10c4369d0d12db50cfe3698c512382301c3088b8d067e2b848b646d38bd600145c2915316d1183e30786d3184a2eb463a85c5924e1712369c2e305a22dd42f582c917310dfe32d837e8c1f183c0028b730a4a459c417914f0c422e5a307c60f0bd61824b8786a39b6244f45b5460f86760c54540912e8b8b147c5e045af8b2e168491b8c7089ab1efcaff4431903a4d2a113c22706c2276c8e4899f068a36f44f289f10d1e11bc2a984310b3e22bcb8b898a8863089c21883612392267c1a2860e88630d844ed82270862270430585af09aa27c4af6859f223a1fcc8a2897489ab182c1a286130cf656444ba898b04ea17bcae186612bf613544f745af938227cc35189f12bda196c3ed86e10d561a7a218c361133e0d848e443698f1212821b0c22708620d141b09123107e45f42d582112aae268c9d24361844e4ffc086822706d210c42e2971706c22b5c5fa8c3d2bd62ccc13a860b16510d86113843106d21714b8b836118aa2cec56f84ff8cc258b21b0c22706d210c4b8b85c50b3a45cc64a86a72d8e0d1433882d72122186c27f916322fa191ca03816b093e52c408f83611ff201bc2d5814f070216bc5228a7f18ee3a522e2c2272dbe10c226ac5972ee910c62e2822706d2135430c84310d2a1b4c03e86070b3e0d1cb8d80bf0c8a2aa42f78275063a58b49f0865d03622e6c9d281ab0bfa4652369c4310da6167cb55815f05060ce4b6d875d0eb61d7c3ef87530f7e455c1678cc50d111b4eb438af489ab13542e2cb872d0e2b7a26ac43109aa01f45b686070b3e57b488e87f3228a2aa226ac4310b8a057c18686d302be11bc26a968715951b4e2378c172da2147c1ef972089ab147c1ef84d48b8b319c5f886070b3e44743f9914515d1135628891e92bd910c611383471b7a089a1bfc4d506fd0b9617296c286ff057caf085c486d3089c21883450da60dfc63d871b050e2bdc2f7860f0c0e154c634868f18ae30641ef95ed0fb6453c16c941506d11c6e2cf855318d21a3c62b846f115e2d2a1bfc6d3044e10c41a2860f0bd6196c355837e8da7089c21886a3868a4b3a31bc5ff0f5510c61138431173e0d1c3078c6902be249c1b44431844e0d1c9d484308b9336f4a32807c8863183c96784308b8b1a7440e917102be143428585c70c6e1a8a218c5eb0cb60dfe34e88250fbe208ca3385eb0cb62fc462a871b182d0da662588b718ad089e1b4837f11d2089c4fa872512e90da6113836886ff1b4c113c729044e10c4a309472844f089c1bf91290e523164113843106fe05ac0b4815b18d631f457c83290bf224d49a58aad104a207401a87d322e208f42df86270b2e310c2d08c7886ff1ca463e8af90bf210c462c8227169a31ac2379287103a45c43108c1b06fe1714461437f87c231f457c85f9250e20943a08329006a59249099311012631e40ed85ff217630fc208836d25490c9e33383270d3a230c40e85c306fd10c639482270b9223a436d843115f209d416b8fb52c4237722e4c72915f210c436c82750b91321e46787872271312e62b8c692b3a30625a0c47725d51eae1c086752c511ca611387290f5623a619596188e531ca44744b298cc258f258ec3e119d51ca63d582270c121ca46258aff16662d046329623163a0f641ef860119d62ca2625c609189636c441887492c0a1dc456b47298c121eac3948aff16821adc237882f229e476ca308b1c8e531eaca3096050e51312eb028ae88beb16842fa4c15866a40c2588d73d269523a659d960515bd1eae36c82c7044f089c47444978bda1eaa113cc15044e2e8424b86090d6e20bc8a7946116213056002848298171a44b654bf19896319caf68c0a9783057cace4aeb88de5d3a570d0b52db518f6322863c844f089c2414aaf8b3e35a2556cc7d1a16306a27fc00109fd249e3dc91ad2db522de45b8c6890bb21747b148b78a3e30623fbc59d023d1f9e3f39030844f00145c38b9f044e2e4227fc4fd09fe1fdc4fa88b7124e0cac36d897513164a04ae189ee924f1fdc1b448b7abe222da3fbc4ff09fa09b4a0287f70db652b405386028fef13fca02826d09fa1b6ca5693c504c2422c575892689ff13fc369c9f513b627cc11389e489ff1aaca02826d0da63da43fb8aaf12ee180c08997ab09fe054c6478ae108711fde0ad87f704da1b4c7b48aad04f63f423fbcbc117e21fdc62b4bf1a69620745ebd09522cd2f0662c8c7d18d64d2c237944695c32b849ab4801850620025d9c331117d2c465c38b5d23c62e42579c33b29a645b23fbc6090fee1adc5408c6895d75af49e68d06830f061c5754aaf8db2422a3ecc7d920612ab613a8a8a830f32dc6dc81871b31)))) (q (q (ReplayFast.packedGroup 6 0x8ca06ec4250daa02ec113832501ba082c14396252c320c1c6048ae702b60f7c305934b04ea207416691710886143420d8e3b0326152a105c2872c4a056cb0c8307041618848ab88272c320c1c9a5420b91fe240c56880958bf211bc13a936b104a207441487410fa645c4373823d1f52171c2df8243048a4514314820b012a0f043b681b306b1037605d8633097e0a1cb12815b2c320c1c1a08ac726d620748b887c901ba1ad4820432581760d0411684250b5e0c0419a839502b6497ca54827d064e2cfc6048ae707be17e485c8487104a0c94617878518be18dc89c8bd4864f497c13e868f08de0c9c3109157104e160c2db432788de2cb456885f9064d16de9b58a9c8b5f109425f8633164a5cf49834583904e199c94385b70fd5109636a80bb0b0630446288425050e16741a0962502d62bbc2d78c75125a44f441987d3006e165c62185a118dd16be5778c7517ba029404c8818884b31d48e08c5118220d041168b45063231d419e84248b0722742c18af10b5e30e492c88230f7e19949c78c528b5f2bc43f688230f7e196c2d786848b070c846098bdf15e24d2c41287852271109e1c9878f0fbe109c9db8582913b22741908a81173922760088ac890330cf46f440dd864203743198ac70fda20743f4d095224915a61ef827f22ce24a4418882f0e92453c2848631053a05e49184425a27a20c43a988330f1e1844a9291f904e207d4a00826518e602a42b483930c4610923adc00917f908ce26e82328e27029405380d9003a01a467746778c2e09aa2f3c51f0f1912965d88099159102ee11380bb11a20df63f481650176089c1be875b0bce12945c745e78fd2179c33b44a58e262ac45b2809917062ac413a861d010a129426e8dd1117637da389cab1295a44545b285cb013202146fe45e782ca02ec1be87e90eb6179c05f861d10321824264871290332d6c54f846f0a42182413a85ef189a588c3f783d9226d179e3ad9115246a54c42e885e7060e45ec22188191011206e04c8dfc903318248d588330fa6326475a975c8f9f1684473437d8fd20df45c786778e7a2a921bec0bb044e05943f486771562002413a8b8306fa2d9404c861d010a372ca068dda8cef02ec11381650fd2206433b87ce8e272a9c3898aa2903302ec11387e902ca0df43e7c7cf0a4211bc8d5882f229e476c54f831d10111f3e553873d863a00ea068c0d10ed91b8e18c835289970894265873d22e24344371461f8bde08940af8aeb07ba026430f475bad161a8e196913a8cef18041f084552b3259ec06c889d20bd13061918c70894b547c93a446bad7a5294301437d8d26180492595992cf60db41be805501b2417cb3185db1c25059605d822711a2059219fc75b2bd905960b287e901760cfc5ba8b8f170611ac5cc851f23461ecc3cd87bf11c20db426e881928ee165c9278ba6867f1fa40b2833f094a2da45d28b76894b11bc29086091b6220bc8a791a30c1236c441887bf2d822d9a19fc7e9017605942528b8516d6180489e88310f361efc5bc84dd0f9e0cfc5c944a581761fa40b2860916d613045bb8b5907b65a445c484a5106646aa260c609227a20cc41886fb0f7e13041ed8b792d7612945c944c1ad822d5a0b2c0bb0fd219dc35183df0c16206c0b28b8f0a3e11bc2608ab1228a4a2c3f844c18b2e168491b8ba682cb182c3f485230d6e20cc3e98165098200dc55244c18b2e168491b8b88846b17bc32e85a1046a130240dc3df0c16206c5b28b8f088e18843da87d3045223cc5d3481b87be182c29186b71066588c3e983df0c162d6422388f304522e22351c6770c162e645c286a31066206c5ad95f1060e211e01d8aa690371f4c4678aa6901300ec54f467796ea2da43048b6b0d461484237882f106e453c37391db16aa57c41838aa104ea19da3f4c0bb044e234416847e3ade230e46178adb179211bc3dd47e18b423cea2e4c6110b910dd61b7837511e91eae3f48b428f132cfcae18c5e8ebf2d1c57895c318e11b4e5968ad12b863082317d27b28c917260af83df0a461722287d44f0c52024c1ec9698894b111c1144173861a0cec0b9433f8cde57a2126c62f0a1d02ee113833f0176093436986b327fe12940048b808da702ec126833f044e1b4c5d647138a423192369d70116c62e345cb846f0a42476c8ab8835171a59445cb424d81760cfc113824d0d664ffcb8084a50da600249d58c37178e0dde0af8376894b4ffc1a38dbd2e0202fc389845b08b214f42a184a48e275434323863b068e36f405f84391a02206c24f46e9866640c2252c6191012028c25287112a7605d407c89388da7508c61644a592220632126c0bb000a09321bbc339094902ee113833f0dd202ec1a38dbd00fa0c84101947d269502ee05d83150d664ffc394934b001220743698c2681770c5405d83471b7a1ca432d83772142209440e87df21a2080c3af437797960a0c19c815f0e2502ee30c869508aa5a4c05a9243049602ecac4836d06ee206c02a867b1b7a066c0d0854727ba126455e8bb28eab196c34146e98c6a0b441718227067e5c0430e8b650daa2ac419980851bc91aee11286e9099518d62f5971e8c67148423789148407181c2cf85810afe07d41c682028b930c3435d92c515e502b619080ac8a1f18cc31a8c0b0a1d12fe19080dc867f0cfc2e48755171a) (q (ReplayFast.packedGroup 6 0x1b44aa844b7800a2d62252d09522e259345b24463a6c6160c089444bac3e4d8c389439185020ba6112815f05d21d84a6c42c7858e2bc21c7d4f30ad9094e19a8892841712c425b8eda81d717a42b340ab8176018c0058247060e4a0410594ad015603ac129838f07be1e7c6438bcf2b862c621c7c3910c1259442dc8831176a135458a425384a6148c1c7423588de118a075c235089609d437984a50132111c6e88df3091603ac38f877e894b2c6cae18bd888973034ae18b26846b2a545648add01ea19ac2d08525172902ae3af80ab0da61e24237851f046a1eecae18b2081572b4457380f5158611bc28f80ab11e50e3e129838f0ad22a4a1c7c6110b7215a45464253958e00ac55942358f762faa105c06300164a0405d8307048e082c1298037871e08d45d2803707232c94ae18c02806f11b42908c4d0f2e1fbcb4a81111656168401b4235871e4a041c883df0c22148c4028833105e1bec3e9914f08962cd411a8b2e8897142423785f518510e4659195c317ed0e3e94080f5071e0e442918b6087231f3c563438f8cba2b1430885230b421dda129d28104a60e3c1c8844b0f562ce2225c27502223a8c2458fd086eb0dd4a7994ef0b06180a1c8c38f181a2c9c5ff81dd0cba0444b60945f05450e3e5988c2717e630cc2928e6710621d243974253952a2b2456a84a515b9082e031824700164a041c7820b04a61e241c886210f661d243df8771169e1374a3b4391966e570c622420b84162b421bac375089506961c881a518422cb45dd8ad106462ff2105c3df27162b9c56d8a9d0a3e082a129cb2d1812094c5fe44a589ba2e8c84d437586ea129413a8c8717b22c6c7368111237639da252cc27177e44e4888913c86eb2a5455c80f515aa2b74223866d02220dd2225cb27159212945f9811104ea39dcb108d9a834b1f8cb0381a50896188428f87b30f761d243b88b208897336c59f41a595fa2a745738ac301ea04442238374801702ec031800b2dfe06940c98195045a497c32086b10b96112ca5d41a585ae0d0492f8641093a587c31483628017018c11380bb001606942d781b1060e18241ac87e90ec916be2d781930d4e1a9413882f705e2099433b94af22b216a416b82751d6a0cf47f745af8d4e0c1c2a181c1038606c434b85af26c655ac00e83e5026a1024162836d066e0154a9b86051e0644b22d7c1c10fee0b5c09c41a581760d042db81a50b8e57042d745c7817616dc0d283410b8e54e4314c48b04bd171e3999193098106961a0859d0b8e03640d294b9026a16ac58145c7831a122c21245b781760d0416b827104bd16be910939104bd160e05290cd014d160616b94268aff007c00e86370245122e2d587f6884b3cfc784817b1b95002e11380bb048e018c00482d7084a0bc417b848b038607042a1927d03260644875800b27fa4484225c26f0422268a005c54108961284950800b13465774ae4821f224e28e2005c265123a002a06bc62d01ae3762005cfaf1a5e002a245c2270176018c123842505e20b5c24595c104bd122e16b848b098339fc7a581851bb5122e87584878b56097a225c7e30eb51096353859d0682523c212844b038607042a1813529460b14b23444b86820dceb368372884b58941a0859d05ae002421281c10a824d8c08f8cbd22ea5bc2212c713284d0eb6779817d0312368a1c8caf1168e2f7c2608c38871f11fc61c4373835252e40c64327a9de0d8a192c8a101e90b1e04c8bde80c7018c123c0bb04670d0405f9123107e16ac10889a3129106de05d81b705ae1b5411941b7836e030e5a9831905ae1b540614233867a07de1a08ff0836f1b541908c1481870cd47f1409595ba581459c40638176089c031809504664ffc1a28dbd0d66030c48f891b180e3184572860b0b3e002418e82750bde45143f9911d0f7e16042bf81f7071e4f8434481b703661bc206ecf9b048d030e1a28dbd058e11bc14386b300020c94303861b045a16748be815b02d603742cf860711fa2b3c004914517f61fcc3f8911d229e122c2bf8fa903ea0e345dc82671c1e030a192c2c708de1acc6118b010a3e182c00482750bde1eec6238bed22e60b4c63f8ebb0cba57ea163cc7318222bbc303859f2bda1e848a24247a37e0eb2119c063059a02ea06ec3df0a3e109c3da8510815734248ed409580c6089c05d83451b7a4ffc8b9917d060e056c0558095269620a4373881d22e2208c3df88250fa61f7c32d85eb0eba0f7c30596890a1a0374123891715c609d4a4494310d0e16942258ce706b1037630582c6812b11bc9a5881d22e208f42df850b0c4220943ef871b11f2091c04a8acc815736f40558c4f04662b72055cdbd060e1acc32d869f104a208c3ef87d30f7e0024392860b2bda2bb461a9489119e226c2cb80dd01550b3619a9172858f167c36442338cb6167cb8240dda46e31b2055d5ed17b5018e05d842501ba0b1c03182872c4a056c631846f184a147c1ef85110f661efc3da87d3160a182c3dd8bef11364514b6082331905018e5a98c63184a147c1ef846f12960d04116868f01562fbc19a830124be056c32084930a225b243d98063190502ae305851f07be11bc34791db088e17b43da87b3101e1e143c78749112e1e8c21183b1072202ac37f877300c61dc41b942c781761b5416342338b2e48dc624420b8222) (ReplayFast.packedGroup 6 0x37c1e3842f0daa551c21484610d4e104413182a4825704ac038c0370db6022c01b800b0a7a01c417994b929de43ac267847525b20bf636a849f297e12742d642f3811601c462e836280e3022c29e800b006e12a417994b929de43ac07c80ad29c6133c23a807125b219fc8df86d5093e551c1d386a7035a10b4b2542f385e60b5c26042f398ba022a0f2c1e52aed07c634d833b028d025e300961e8117086c005854709de022c16b93690981022e005854709de4da401b80972b8222fcb1092230daa12a4045860101b20f9408281aa812f002c2a384ef26d204ac16b825f03420bf40cf803506e60dd404b400380821c9c395870f00061bba04bc00b0a8e13bc9b482f3297e3644255961f244207c424e87b11716025c70694b51cd2010471b8e7107824fba1bac37504bd07ce0f9856e86eb0bc41964373806e1b52179d7591db907ce20b841b1c5902ae06f80aa83e307cc0f8806b003e0282117c22f079604fc720425385e6094c83883bd208d0926124858d10850bce1df82f2815b45dc05640ab885e02aa179c3b907824132163d1072241094e1dd83c32091061e0c382530a6214b46da818b1cb50b1619e91d92249094e2788533204508ce1ca91d6830b06146ca87d4843700dc36d41859d0a06147b541d5867a30fa0c2c1851bbd06de28a878a826b06ec7a5412b85ae443a070c3bf0de102b6092812326d204aa055c3c708c9025618682f2806f5cac005c0ab006e002c04a80ad017502ae0318095806e06f400540378156025407081d5006e0c3409a831d04660b1a09acb0b161a1d1c583409583aa14ac12980e1006e0c1caf88134806f02ac04a800b03aa14ac1298037280a1a9c35280e106e60b142cc821b036d0dce2958135a80a569c49d9008806f07540dd8037026a02560ea852b2b4e06ec04a413584a607540dd852b01c204d4af895a7280a24ec7ee4301a05612d476f42c795262a3c6458a94826b14acaf8893b0269038600593ff01c202ae05581d481c3075429580e1001606540c994c71346378a162cb51280e5432129d1a503a9038600580e1037a091e2c580ba81c30b5c18c800b03aa06ec0708f450b320dca0eac00b06c21b4403140e1801603841a2832d03a9038629582d7043604e407081cf02920b120dbc6952e8a501c0db952b0d9e06bc2ec8e4910c5075629581d4843752e40a78719035d0756ad39380839b053c92e41b78292504a0d2d453043617fc0ea40ad868a597c366863b039902ae0dd8034812b14ac7a5940505d24044804852d200100de16b8f44806b0b5c7a5400b806e00d404a8b13001606dc5a983210a562bfc1bf8b46812b002c0db8035006e2cfc5a98321168e4d2c40e917129b2056c1a0822d060100de00581b70a560c64129800b006a00dc6319307103a43446298319012a2e3c96a822515cd025601a800b0a6e06da01bc00b036e00d401b851318ea4c1c2848822806f002c0db803700160cd201bc3190a56224a01ac037006a002c0db852b15fe2cf40568b38806f002c0db803706421e0201bc00b036e00d42958aff03762a6c4944035801606dc01a85170a36025201ac00b0c6e06da005c035001602ac89d9531048e43740d28035001602aca98913b21ba091c01b837485430164853413589fa3d52027c30d009d00d60dd82a1006a04d459f8b47191612945968391164104d601a82a103760b1c2958341026a448c41f839104222f54573844b2342268c2268880826b0d042ce8c530e6a3024224860b07be14e43e387c30f1e453c21184af0152056c0d581af029204d2284c7bf21391296289844d19190b1e01a82a1037614ac16384a50a261424891883f042216ac4d191911e9514260a38508894b129429bc2330e6912965ef844d063206ec29585390f9a1b9c1ac827122461422163c035054214ac1c894610c5100d615081bb0a5600d457f84a51672182405c8b25224609c41c88b190bda0b1a252c81f106a1b94295803515fe06ec95843918c022c7201ac319054214ac304863712ee00d4a9242c7889a1992150c1bb058e0a8459f8b8f18a60c6431642a1858e14ac304839116162bfc59c830d054220bc35e4391837614ac18c83911c2e24a205cc4490a7202e43e04391863218241638281012a145c0af8af285d33284ade42c7837614ac29b82e9058e2c4c5908aff168e0c3422682a122d50b1e29b82e90376129429b82e906320cb41c885bf0e6a0b1a174c5372efa06ec29594ad05d22c4c59b879315fe161c5a342e9837618a41f082e90a7514debbe85370c82171a29bc51b295a190429b4667865a54c2252ccc116ca1294226919c8ccb3b5429c462d82be18b2314c1bb0e6a18a461c8c8b17f9190628d863783760c64494462d86724fda29bc1bb0c5a2c34584846f09b6313429b462d837605cc19d92cd1661171e0dd862d02e6171c583462d8b8e2c6a29dccc10c522e0a174c31903760a04174888d09b61e6c3e2853b088645ea174cc3905d22b6a314c88d09b632922dfd509063214ac349844d058e2a2c04c8275194618748c68dc52342377a163c44d0bda06ec29c87c70f861e143e982a1058e2bc41fb85bf19310e465b28ac307222f7a2e3c51b0d1a207a2dcc519089244622dbc44919b116be74e8f73030a37d22b3c4db1361142622f907489ab089c05d8063068a))) (q (ReplayFast.packedGroup 6 0x275a104d0df1c1e3e4200fc0a72c4201ac00f40a5ac420d5a00fd357014a029c132801f0411081e524844714ad076619d8950837f00244eb416d8012298a0acc45503b10396290823480ff0c4c30f40778a3648aa02ac52b091d014e18482ae80a30254686404386161e0a01ec2f7008500ce2ef88be801f0ed41cd40038066003ca708d791afa000cbb680030ab2157ca6393e703da100a019c00f000601541b680331eb65e942cc40338c9618f4007800300aa53846bc859902da327402883f32f4a3592007c05506da17742e6855b0aba53846bc8033001e50d41af85a68067000c2a08d7c801f0154001800f193a00f401980518c9618f400195f319c654140c18d510eea350201ecd6f0c9618f40018055198612242df803387e65ecc6b2400f8c9618f4001816d0b31000e67b800f0006192c029848b0c7a5b942558429009a09540248051009600f402a803319a634546ae8d79027a081c1ae857d06ca1b7a029c00f00b6017c0018e7b0a0e06fa007c39100060154019836d19ee01dc0ac84811cf6054c2e38d79077a0f241f68f5b00a60f4cbd580e5299212ac03a8ce30402003c6698041027a494c175400f89560154bd6800f1aee357403f8371083a32ca1e4c39107921254ae9842c892b34dc6be442d8722056473d85c71af2100c8f08d40880701541b696af0a750f261c885c7000614dcbd48d7882b30e4400192dd25fe056403a83d30006156c2ac92ff2ee235e429b849482b305646a043918006156c325863d0ab20e4424a8cf71ade14bc6bb4391a9c235e20dfc4d30852013402580490ab635e468a8d5d19aa10b2001c00319a206fc29e864b0c7a191432885bb0b3106fe02a836d1eb6156c2ac85a91aca35dc6bc81bf07e632749ab8cb3242e106c2d085590ab6167c60e40038b0e000c29e8d7c837f156c2ac8be6800701541b68f5b0b0e14ac2ad855d19ee359403b85c71af2152c2ea8a3307925eb41d384ab09de334c90b813d000606fc9ab840320d20e42001c13d00aa0ee403b85a5000517566bb85dd0baa357421b8d65082e35e402a836d1eb613642ac855b1d762f9c3118c4106de465c60e462389de000436a45c78ab2156ca6f45bf8ab2156c5e145bb8b4e5ce4ab045a79aee156c2ac85a91af235bc3228651099a357425894fa8b0f35f42ad85590b5235e4325863d0b0e2dfc36a45998ab615642d4864b0c7a01546b78d79198612242c3458d821a16261138a5c8b0f15642ad8c408adf35acb184567832e4c3229dc5592ece03d229bcd771aca14c467b453394960b02284c51b0a3a23b227ec489022d132e00581c4895f0c4c26544a980be016423344a5812e1ac224ac10d1875122e00c805b0241112e2c48680885b15f448c442980be546a201ccf70806338a207cf352c8d0f2e894833287773da49f883ba82774d7c09d426384c63b5a1e2c4952a910f062b38a408247160caf88122875b0eb4783408b8116374a1ddcf6904da0e7613d8c808723534467b437fa9de5af21bcc00b02e10dd6a56867125024a3a1b9c01300010d7e87783a685ff0bfc0b5802884a7515434341b984a641ca005c2d7001506d60dc81b52e610bf6300967a85e70cb4356400b80164052163c52d200d098e1658f9e82f73d4478b817b1bb9094e311908683033a8c797818120610926421846084730c4c35d422f8b0652b4091418788ea32bc24f86f5099d048e092812300d255c20c2ce5f1da105f609592ee82833f7c78a81831bb502b67bb840f12660c12045c0ad011636ba056c17d03123692045c1831de901c60a0822e806f061c0c2400b806e002c038808b297253cc05686db08ea150409582fd099d02b601b86db00e2022ca5c800b29e6150426780ad0cfe11d4095849f220a0cb4245912284370efc6a64205849608e421c408b806e022c36d41e5800a2de20ecc40b2aaa0364b31412b8c7618fc26840d78196106c9ce408b80e20b5c0458fdf1cfe06040c58f1524fa376a062cea121021224828408b80e2150400580c5099e0134045854305ae04ac1ce8721040204e420a80d901ad04ae03885430a82022c01b86d50d4a1a9c062800b095614ac0e081c3292e133c16b8ed120023c5473f900900821afc40180f3005e0efc8f5870f2c7e4414a5a8d4f2cae0804aea8fae818b01240388543032e031421c800b073a1c84100841505ae022c2a080d7a0023c5473f90091c4a00bc0a183bf007e032c98040c585ae022c09c80710016066401b86d50d4e022c25481c30a82150c19680a12576029c1f283050812194c87c83ff0c2e4412045c071006e1b542a0800b0322133c062839d073e150c0c988d5011659ec979838307461a9471a804d0e42070c0e0852b065a05a417b82f502d600a406b95dd1bd6076206bc20105ae094c00584ab01ad031603880370daa1a940c8800b0b76022c2a084cf032606540e181c10a8614ac255832d02d20bdc0b5812b03ca268c10f82110402094c70282d71bb658fc76890091c4a031464441e580e2150c00582d7006e1b542a084cf0a5612ac1328677058e0924688820504a60b5c06bd63f1da2035c8048041191104ae0269569078a0d7c6a79105070e0de42d381e4811749f4038c21b00e2022c1d288bf29725a0a045c08b0a7a002c0388037025652e405694e30352069c26786430cfe) (q (ReplayFast.packedGroup 6 0x6a6103894c811f59ac4d3408989de1b440158079080602240b88f2a80a727b4029899c81131364277853d0da200ac03c84f9011218041598cdf080606a404789ec835318244aa86b710621efc84d8989130e0f7c072408988060224403887d2b224524b0f8385066e29c44dc92af13650226201895b011e182435b88310f7e02241ee80e52136261a047c9e3132611bc126909b24ce1442044d09b130101e601586d109b2023c03c89ed00a62674403865080a71824029833b13124abc897808913ce20cc4b983070e821f4c2f78275044a090c0ed8d2c80f306a4277802b00f2023c103823d00760c1cb7f8050847b1364403899b0a422fa44d08cff297d081e13a860906764eec185876506a506a6277802b00f2023c26c89712ca220c43df909b12ce201c67d4079811e00ac36885410a7a13ec27784d9040e25f44f189932136205c373880b0efa198423786710d2609d418b95c32c760d4c4fd89ff066e52fc0d4832d024e12ec25e85cd13520e34324861500f20c12103c02b0da2201cbc8409ba8ee5874409408f80561b4429e84ef09b2056c04d868f040e08f44f1897d08de09d4047961f13720b9c2fe86a713f61f84459810f03b60db413e82bd281a244a173ccdf2f21023e3388601011e337c0ba953b0236129c542836d116627ea126c3d907ba09344dc89fb0c020df4204423d89b2056c11e897108020b9c4d683ef11d2266a173c9710c121804af88cdf060e266c19d85bd05cd10061ec83dd135a18048bc840913ba0df61b688b2847b056c2bb420789b213bc29e86d10056056c04d82071326136401586d109de278c84d880d229e14f40ad809b12fa570c4fd823d049b0f641ee91791371081e19e92af225e20c43df909b130e263407283d907ba45e44c0409b93da182404d807f1311026e4b980890656267419d960925a502264b995f1297e26bc4f383ef255e267419b959080571b44277852b0bae00ac3688a750056191203fc66100cf0cf4129402b8da2150429e869309de14ac1be80890d7e00ac30082b30d6a1c1c3a584992aaa169c0338401100e286466782751e15019e277853d0a821b441be80890a561afc015860105661ad43a5849908120f643cf402b89b2019c29087070e96237c24c8583057200acb938be91485019e52482070c3e019c2c08807143201fc51b406794920f7433880d90872235435883070136201c0338ccf049a28da04dc6710135081e338870711be248479590750d4e333c1038cdf013610e2200c4ef0a821b441be80890a561afc237853d09b2180415986b50e96126420483d90f3e288c94c909a81131b442a0867109de14ac2eb81710112570404b84a52c3e488466f92e305664e4435a8a44811314ac277853d0a821b441be85d702b611bc27c84fb09b20224200861f0a420acc5248a231f52499c84d4089a3fe45240b8887d19be0cacac885cb0c0242941b18337070a03e404486b5040e29c44508a4286fb1b4433884ef0a5617542b884a50b92002c195837c8b93025c0b88f6719d2337c776961f141a287c1c095c314d115c62ea86d10a8213ec277852b0d7e29bc2b88a4d0d6a17243a588df1456126435386c88ae3036436884ef14de14f433882b3087215c4403809a8bab1b442a0853d09f613bc29586050baa06341d284990d4e102c35f8a6f0ae21b263388807141a287c08f95c3004658a453446bf8016201c1be460589b248042008499081629c451e8bd517d20df443e8bce8bab1b44277852b0baa175e00588e906f9175636884fb09de05c430f82b3141a28f418e8275013237846e5832b2322376a200c70721d6480204dc0850b06185404d406799be021450c8a371492181403342b389de115415980d9080105f60a7814902f91006925845507c221a421e88d521de175c2ed85d52aa90fee20083fb092912d625a84b31ff9021e04382688d7b084c45246bb8672269a30fd5950c3e1ad6aca87fd0a422932346c1612c2107be2cb859f03dd1a0600289948cef0b7446d466d84ea12ba332c6d1230d195e8a495fd2c5d194e4b59605130119464b996051311192e2ad89408c8b1cf450746418f0e0fda31ed0dd11964d5231bc15f145110c6a3d9428860333e44cb420b8862082c180462f946a0034530462d86ba01f2314c4752e3109261ea82488c470b445d3461f8ffa293a1e2d43112f9000e00183c4834b000c0d241cd800607322f2c00324b9177e0018838890b000c242410580060412152c003054917760018afa8bab000c70945cd8006504a12cc00304b1171e001964a87ff000c1ff45bf80061d9a2ddc0031055169e00194868b33000c6ba4587800656d22bec0032d8d157e00188d68abb000ca9b455b80064f4a2acc0032a9114ee001933a8a6f000ca08450780064d721fec00307f9134e00190fc892b000c2f2448f8006195a244c83f2df6448a216c65b13f110a6143936d20c6232a201c40312c90be60b880030d2a1b0c17c441d85a228da201c9590a42256a17fd4a905fd0f2616795930d0d0ef6190965c811357f4044439bad0e25ea19fcbd317720cfc5f64391a72649aa1b8d19709620baa1b2cbb72dea2aca1afc62f05d50d7632d9469118d0c4e0b88313173259ac793431397be111c6094309800a2662175c6072cb10abe4fb8a2884ab00244ea423588fe) (ReplayFast.packedGroup 6 0x97699c84752bbe11d423e863f2672457433f86152dee097421b92b71192174449881d30af25ab212ec64d2672457430a96ad19420f842ff844104ba125216cd33907ae457410a867f0c2a5bdc27b8cb100ea02de05b843884b30d4c8b490a084475cac111422b92e25a1c4cd4223ad3602d41228619068e02fc468822323423332111c0bf068e579cae4872c816b0914b8d863b2b4a19f43008619016a0f8434a86a90d86088c2d5825904f6531c4a44223848a1864300869507c21254111971b0cfa19ec31d95a50002116c23f86a90d860b641f080bf21a608ac13296c526f252cc18942d9ae96137c9fd88b5185617bc34782d888ff18ec1f08b412ccd116e31d95a50cfa089a1cdc27508fd0c4e2d48fad06264032122c24507361acc9ff86dd13ee14ac1e4c339061f0a0c18785eb0cb61ca48d3929f0ea2203434285a307910e6e22d972b09aa0e6c122448982c22af4247447f83761f72122c24508b714ac9824245848a11fc2f5868b0c325a6c03e834708b511fe122972b09aa269222dc203223a1fcc05f82d92cca088c5d442d98aa6181c2cf82030fb6447416c87f307b2445a151c0f90b8d09161a295510dba0a8c12281c309110a8e30c8a97000109161a295510dba151c22d8488848317b4ba894572d7d089630583db088e108a0b6c46d07ba4a6a021c6090bde09d411293bb0616010c3f7850e81a30fcc0684111899e04ac23a87312521040e50c827502060724aae86db1e86464c7a841039432040c541866f04ea17bc5118661022250bc531924b246e295c2cb860b2bf5044650c8275144625945248099048205b45318fd1022216acb1081251b3509064b28a1914920264511866102062a0c2fe866f04ea17bc18c86930056424c379832d0482076c8938597054609142e0945a854734c439f424192ca026433082750632221c120873f0e821d0c3a487bf0ed61fec151946506b2233c0859205150e295ca0395fd05ee192a081d5c3144502463498619073e2af404885df02050d9e1688b648163117c1e68465298202c445441f7883210a4b95847f13ea0d9c0fb83412ce507de19e836705ae07da23fc4630db50bfe05f83410b3a52a417f839f1b4d118e11d842888b34b7c9b0867d0a6d10a650884292d0e28ba214c42914fa1cf44ae4429885229ec1a197171b7a288427f8a7888531a64213c6dd230d05ce19d817281cb0f740724419844e257220bc63b10211026155848e88070a4c00541498292557a07fc0ff03224b7a200c0f903264d621fac3f51c4e400c20c8ffc87eb0fd471084171c450fd620d8e2e86fb12d47fc436590e6381a1a7c47f166d091e01586d1105a15242a28647280e053c22c811f004a0dd20d4c24703510cfe2a197a4862709d475a42e78b0e05ba159d22d0002152213ec87906a904ee09d8802849b0124907424388ea19c42dd423d821a07560ea89cf001629720eac23d16f6075461f93270cfa16220eac23d16f6090c35986d714ba0d040ea9040848708f45bd9717089d08f611e8c3f235620bc3ac89cf2db630c211eca5d04775cac11341f9ad0e26520ecd72b22e60c1c75f81d9136e2f7426a833e83b31a84412881d0fa645c403c835d17b626d431084d506c906ae3038aae80e709d40ec8ac304765cac03c81f902b6090c54f807327fe1b443948ac080e707e40ad827503b22b0c11d834704e208f405f95e71b7a0fd40d580732b6508f613a823b03f2056c1218a9f067208f2121d129001625aa0fcc27503b22b0c11d972b00f20d1c30d827103f22a7c116912315722acc237860b0a3e0f7c28887b5084e5a6c55f41f984ea0764561823b068e186c13881f90672234411e95e71b7a332c1fa423d84ea2aec0ec8ac304765cac0008079068e2acc22f844909be40d20fcc27515820764561823b2e561ca403c41d984ea25ac13a81d9153e0cec18681f902be2ae20ecc27503b225ac31a8ac083b309d44b591ab03b220c43df889b10fa03d20ecc00b140d06a635f806281731474a26915701720d3c45841738616511204dd619085101e64d6807917aa1cf455b408f947a01e45ea84b7135a002c2278bd5179a1b5c84585171795013e28b804e80f328f40478bd300f22d641a289ad06424d2c4128ab70fa617e413a96651b7a2f42047c9ad0016023cb8b8b58811f5a1c55b407997a6196c8d48ab680a711342248bb08057014c338802b0d5a01e4195800b0d5252b427d808f08d607149c89014811f025c2314079805652b491a80792ba6588405387b1258101e602984ef0a5602ec0b8867100561aa4a56923509f601e4301853f07c6071406d87b111aa00043e586b5062501e602984ef0a5602ec01580790113283c0b88f2f02be281203cc05309de14ac05d802b295a206c51f8a3d02e62892029c4ef000219c401586ad060e52b491a84ef09b2014c03c832b0112023c29097ae811f25cc4ce83ef135d02265f480f513660fbc4d0407989b200ac91a94ad0ce21ab418384ef00a6182404480791b6214844188be90f7e426c4c6407992e2261c03c89dc811325cc4c489e700f307743f0405392fa26e44fd85a104ea51dc04d88130b825232015c4ef0da201e4015808902b6100c26c8053100e25948b388310f7e426c4a7405382b61364029808f03b244bc41887bf0352426c4bf823d1409))))) (q (q (q (ReplayFast.packedGroup 6 0x254c103809112ca09d41f78951065621f4048896512be0a0ca0f42078122259410382a885cf024447182e582c223da141c33724bd043e3f6894c8123043c0488963063e2532087c94d050602444b1894d0bf209d435088250fa65994b7089608123043c17285fd129a257c048867b12c21974b164091821e02443638956821f043c21442e5a87a02444ab428fa482499c84e410f929a043c141d68712a1043e0879717129d043e13a85ef021e1a5433083172b86257c33785fd2c5a34c44b087f321c60a44146828f12aa08b40d2410f92b61a3c3238469264e0dec4a8828308ea256400084df0e8e144c08789532016257caf882d305ad024635980090902461c1bd4017802e0242058c01701610b6600b82fe8543005c20740ad802e02b2144c0170e41093e00b8654849b005c84c403d802e00f2125c0170925082e00b873a840b005c487412f802e04ba0f9c0171885076600b952c834b005c4a04165802e24fa051c017127901d600b892e8053005c014405f802e01d202ec3fd09d9016e81b84911ebd016623e82e6809b0f8430c8695246e42ec16981a48097057c2f592e9103a45c486882e480375a6c00c86dd00165cac29580bb2252056cb0c83070002091435989f70036181c0258c0718222b3c5fd962d0b3e11bc2f782750cba189c60f87f1229e0b4c7d48bb88097002cb9580bb2c320c1c307401b82b614aca8686472e5609146118c05181e2fe42f5846f0cb61a8444f882303b21efc953889b18390066b4d86d10032006a023d4c72a2216c200cc019068e5cac000845b0376088c023839b06722b1c26f859f009340ec1c88fe8808f181c55085ef04ea0c742cf93e08037006403e82232d0e2b3200cd7170015005e02f805b07ae028c00b80190092006c36885050542116c0dd84f080370124023804d014610e400d93ff10d5006e024801701460f5c02d80590096116c00d80012511012e02480170096146400082048097012400b93ff10e1012600b8049008e013405184391246012c24483d7002e116c023804d014610e447682a1094d012e1eb801710e2002c023804d014610e4127801880930064023804d014610e400b83d70092012c435890500160174295816503e60cac105831d11290176023804d014610e400b848900ba0f5c00b845b008e013405184390495017600b96e480370f5c0058019008e01340518439002e006c2958165065654c431e404b87ae01740058019008e01340518439002e0124144804b0a5605940f9832b04160c74453404b87ae005c22d804b04990a26023804d014614941eb800b003210e400b824d049f14ac4748164849b005c1eb805b00be116c282820480bb011c02680a30872005c1eb805b00b2017402f88850dee44f4126883508b61b9410284d92e8d0936051805b00b207142a381f38032005c02d805f0056140a00cc047009a028c21c801707ae016c02c805d00be00640f9806310d6220c442935110e907ce0f983d7002e0064023804d014610e4435843702c907ce051804d008e07ca00cc0190a56011c02680a30872005c1eb824d11da1124150847e849b011c02680a308720934289851911e1093600b80010a56011c02680a308720f5c125c2a103761292102c0a3009a011c024844907ce0d92025c52b008e01340518439002e1224491851912090066023804d014610e400b83d7003223b448288fd0f020ca444a40198a56028c02680470db21f9200bc01701460134023824b03e621aa00bc019049a012c2a082d90916012402680a3008e12ac02c80170142093a025c047003201240d382d90916016c02c805d00be0b7450983d70016011c02481ad11b5006615080a307ae016c02c804d0032005c023804900ba017c02596a11aaa08140ba81a710fe21d4433859f02be10d41f44205886e012e36d804b00260932025c0a3008e01341b1843900961f9447e404b87ae012c1268891062a40c2025c363040a058402d8059009a012c00c804900ba017c34b828708ae0484ac284750b6216ecb0c888310fe22142f5865b05122374165915e88af081402d805d0ced081605183d7009a006400b801b008e002c10287e510d50d8e44486ac86271b6cb3940a380b20c4c02c804d00be028c23284a907c24f048ff84b4814712d48ff852b096e12d41eb805b00b2017402f800b02c2284c17880a308c2127403182d908ae122c3ec40a3802e0f5c02c804d008e417c0518c5b00160584295805b00321ac41b1806305b2048225bc4b500b60164b5944b587ae016c02c804d009212d425b852b0a7e150c26781a9038912de15084b5808e01240d383d700b2005c02e80a110c209ec13a8424894f06ec43744a5809a01247b28eb91eea21bc8f3448987ae142422d447f8376384222dc36108510fae30483ea88af14f412644418c02010a21bc343086d05b62f9816c886f1be4555857c87d3011c026843910d50f9e43b905a87af20f41eb8347107a21041a083d780b20c4e025804700ba09ec13242d989de0932148c60b2ec1097628a91a2842b501c97784a1099a19d42d641f383e638e20a6c6d1256502de16c933907ae457410a867f0c2a5bdc12e9749029a01d405b825d2e92053499c95df0cfe1854b7b83d722ba085403a8457192e4cdc9c485e10cea0f9c1f4848f0a6e1224014828d0521) (ReplayFast.packedGroup 6 0x82c08f81cd01621f442d58056834b1674116832b00160c1c056c9930ce21a4cae1866113f658b42fe8ea7070227fc69889b9034a1fcc41089c881530cac005897d0656002c338824f044625b4a47861b11a25cac2ce82d703ee0dcc4258449093e02c47ff409b900e002cb7f8307068233fc4b9896704ae0cf48d58271106620c4891878f0ea625b48fc852307be07d41f882650152036411281cb0ca6110c056404380861594021809b0cca075402480190e8e075e4e58091ae56024204dc00b0136297c0eb83ed0031075e2fe866f0016010c32b917c8087010c0eb822993ae002c53141d78086193c16b82290506075a114c00b0b560f8c09284c12b82443a0ebc0430136075c32785fd0cde094c00586570de61094a79840683af03d40eb89d08087026c024887d01ea311402183dd0f3e30a413a85ef2b220cdc89780391066165c62087d3267220845fb409b8452026c56d82f902c20cac24e832886f7168413a85e906a61dac3e996a92c390ca65e48adb13ae0aec18e96ce85f3570c59b409b813619940ea409b8452158417c8adb2b862cdc195809a85f3006402482f90e8e2b4cb958a0a85f317a413a83432e2e006417c83292b862a4217cc5611b7a3102142c3e10b7d08a630485e9009219742d095fb0cba09c413a90d70a46282c8918ac48407197486b41198cbe198432e8b34806b08a45324017850a0fa400b8119171a137c0008b8d121a00d208cc01707f100d651a824516e5005e1f4844d006a005c1f485ed068e36f403e86070b3e18943f987f1223a1efc8a782030d0a1a2431884df16d209745c2403587d2005c51687471455005e1eb82590c365cac33e86cf02320fb42aa8a290ce2090c23a859905f207244a88017208a00d208cd72b07d2046412c83ed08be1a6c33e972b07d2186c5168a2706f6489c3e38a29200614e412182d703760aa21fcd72b050a28d21f4c25908c50ebe1138428850b1a6412c86dd07ad096612c83ed07ae0fa410a86d1171a0f5c3688259134a14ac25580bb146909661eb86d107d214ac1f6865b042a0ff41d78245021e48e4190882510461e143a987bf145a196c919862d07f215ec6de86850d0e0cdc2d185a509c612cc12c827905090ebe29583e907da08541fe865b075e265c239899c875f14ac1fe865b01760ebc51643fd933602ec51543e987ae0fa433d86d10d6600243168b8087d31acc1eb86d12a1a0aba1ebd3ff07ad0f9e8438ef10966423a1ebc3ed021e132450243af88e6289a10ad72b08ea13bc33e961504290dee2f687d3092e1e74b5f4365889a05721b1c02b26d10d7e2c6974b10a90ca61ee844d0c82329a09acb5f2e662c7a00cc04303ca0064194800b14c60b5c005835f03aa072409a435f8da2569431d915b009205c431b8f168653275c4c2832903aa1b4494089d12b8625ba194c9850c0225bc2e785ef04ea570c4e8866f075e26642be83e113760a44184cd310fe5006602181e5003225bc3008cdf2d0e266217fccf50fe500660b088f7003102d62ed86c521f500660b0801917062a8cad285ef04ea075417f876b0fa60a445b380b514510bfe0ea81bb0f322a8a00cd68b00321b44bc2401983aa06ec02486db02be0bfc00c81c902e23bf217fc44909c214548da41d780162874ae18a5e8087079412981d705fe18040218b0902c233fc24e42ff800a2a8a0ebc2ff052644bc41b86e70612002c0eb86e285ff0a4c19d8a2900162662129c6090c02337c17f82530652002c2c98a1c8653180466f89850cc2182415f95fb0b422742129c2750c02337c4b7827504a50a0e13a828285ff180466f94bf060e00ec141c96f04a7002c50541e584a62f1c0f28bc905062ad4b028b170656586451d4283850620bc3ac8b5700925b6c4d5428383ca46ac5e4425383ca2f248d5882f0dc217ac97489aa83cb28ec14181e50da22f1c2958253177a09145d782e7178a19ec3098dbd22c60cdc1878b5683cb28ec1a38a3b05fe094c0ea894705061b740008fe906722d5cb8b81e485ff28ec9c1939308ce07541298947000201cc111940d175e11247e04283a7fe28ea129d72b147508a600588ee83cb002c4d5407787ba1134114404980ee30e402481d514b65cac46882ff186d012603b8c390a56296cb95804880ef079452d825318720a0cb958c3700ee309a129c9cd14b6002cb0c8cff15a901de52d832909561a641298c3900ee018c4e643298956296c17fc0490d3214ac613824517e60b9c61a86130cf636f48b18337061e2de2173c65b07260d7a024d69b116a0b9c141804916f10b9e45a8c370cb61a1c40686e122de2b52024d72b00020d1c61a859f06720122141d71704a501de61b865b0a561acc36b81e515aa27348b781bb103a3df484a81c92d4a149c894807724fa064c0c895f31921094e00589cc82e713bc0b989d709b2094c4cc923f0da24d244ea425389de05ccafb89d682e713bc26c833d02e60c24129880b212a44b435c89d30c2202dc4dd4253a1361d544c2828313a905ce277833d09b2165c173912d04a620c441b89d50f7e1b9c84d8985050626640b9896e850721f4141425389de196c2cb82e709b2094a173c60d0c22274c99c89ba85074abc4e840b7874602da087c20712c6043c40e9095012246ac4b24207840e253c04889652c0a2532103c94d05ce)) (q (ReplayFast.packedGroup 6 0x17ac1e28015072a1a7c41287d30c4a167c0f5943112f10056305865b002250c44b580150b2e167c2d0897901ea184c2ab931b246e0e34950896f036e104c08640158bd610c2008c1bf02ce182c00a801101a601dc8aa820681a7280401c897a80ef196c1e24011802a00445b780d3002a00440df816700ee0534056835d13e1053623a867d0d2a17b40ae84d903aa167c0a696bf071a1fcc26b87bf0d0619642dd85372a1a24020eac9fd088a27a20aec3db0c1618a41c6814d13fa4bf4412878f083e14544f440d387da004422f801502ce0f6c0df800116de034c0ea89da81a7034c28c841881a71e3483784df13e1004608781bf02ce005403b80d307b65cac008822b072605362f6859f05d61e84b5f4011ae56004417385e713d5034e069814d13fa196c08789e908e65cac4ef414d8cf6184c8b1810e81a714ac240825903d60f244fe4077802a059c0df85ed01a601dc206815d244e2dbc4f44077837e059c00a80d30d66510400a81bf02ce0fb40698077266a22e440e89e922e25bf42aa923f13bd01de00a83ed037e01dc4fe90790b3e092484640d393aa196c1ed860b0bda22e491c89d3104a1e143c787d307ee18942cb8557071a1084a1886fc80ef1acc12a401582ce1a64105801501a602b4127869901a602b4112814d0e8e01dc04889dc80ef1a64056851507b6182c03b87b50a1a056c0878057047f5cac11542258d3202b4913814da97e279a069c6d121ba54c411f89d1029a197c2f694592d7d00561058167002a034ca5f822481a7025c86e953104810056105976b0d3202b40b380d3002a27442b989fa802b5c8c58789d7002a1fba069c1bf02ce1a64056848101a6059c34c80ad049f0bfc58740d387b6182c2f689fb109a2144293851d10761ffc41983eb09d213ac06987850f1e1f4c44b841f2886216c2d29282829b0534a76420b84161a940b081bf07da405483c938329ee1182120c9fb2d22275a112c039235620cc3e988f301e9082e0b3860b037e0fb4002845f044a082c1b98699015a1a4c836974b109625bc33e92ef0486134c155926120010896305820b06e61a64056827509da531c4d18fc28417089436d928113f625f49b8827506da082a112c6b30db641e2002c167044a00141204247a50203d2120c09725025a1c07a823f85fe23ca112c167044a025c11f83d7134d08fe04b9281065608fc46787f30f7e226c8c389fa847f4a0407a89670b420902112c307007246ac41988310fa623cc07a85fd12d20cac6988966842b0cac875805684170fb468396211f89081e4b9803913d9059e0b380e51391059e087820b138e06fc0b3896d19321fcc3df82151136270c2fe8207138226fc3a3972b1379081e3598097265e081a0b3c6091392059c33d9327042b265cb43896c841703944e4820b03d6059a105c1bf0cb650c44b641fd8a2626fa0dfc20b088e26fc22388250fbe08544de81bf139220748b881fd089a0fb43e891e3021e4ffc08789c900120dc44e28dbd066e0d141878996842b111c0df89c907da1f4422182250a8a002410a89ba844b0fb43e88447037e27240fe84d902e6465c00492b31389082e97e81fd888e271c0fe80e5088e0fb43e880971392081e4c1896d2b86270c86e8665065907f622389c7089a06fc4e4896d04ea5c5c3fc83e8837f111c072c03912d902b60fb89f2807317bc13a80ad067a00e2056c03b060e03942d094bf0159039613a86b30daa3f44072833d281a3fc40d2c341021d03961b5803a815b02b44d083ef088226ca056c5ef04ea02b4b02898c815b182466f88072b2218040ad8337136600e4896859729da20cc3e9882113864ce44ee80e513cd025e36881bf001225f413a979105c202b4154897d19be201c195959110fa180404b833713f626e42d088ab06f6076c11f8679057a1a3408e8d170442373a056c9930cc219c44be81a504ea17bc18b89fb297e17f46988769040e0d4c19b810f045a185c02b859d05ea02b40fe96851c1e502a103d49313fe181cafd41cd839a27ea008c01113c225c436883432e2e46dc4c384ff13bd00464b882750bde1fb441287d32cca277c00889e303d719eca86810e83ab11242c789d8838f0c6c0e391fc839b030c4f641cb969e4a045a941a5ab8625f2061c2350016040c1a782290186158457e85f106361a74411846d0aa21a3c45640c381862802058c5a11ad1026e04d866b0162275c4dc897d03ba1e9c3eb874d062e4ec2058c00b01362924531800b06462862054c0b728f1026e4c9800b144500f601588070902015c33886932ce202a4a1680b12be218045a095a526c2069401e850710d202a404d41a58902015c4039671015202c433895a51ab20bf404d40b18902015ca1688070ce200ac34981a5039a053c08f86490c8e105c0e280250046563c0358375070a07ac35391272c8602c42c28791045a12520d2d3630902015c40396710272081a058c807048e120402b80a9005619c434981cd029e047c20b81c5004a008c036806b01d2036c0f583850872112c89340a98ce200ac23a9497252205f4a5c8d59023e04440e284cf2e92008c17e806b01d2036c2d688d517c5026e30f901080af010c04d96ff0682523c054805704ea069202bd6250c921674a47824f0656002c33886930446186c468934d05ae0dcc35384a3093e) (q (ReplayFast.packedGroup 6 0x3b4048898709be00040a4c2d7201503b604889870a26262205fd3ff021d02662ca96010b21024e04c86030132007c04940998c021abc00f82f10132570491093911901026600f837e80df007c0058043009218dc3bc402787da007c01381b10132009c0d896bd004e06c40378602811319c400f86930bca02241e6841680df007c875806900de439c1f68027036202fc00592e3073902fe00f9531017e0c9c1d240bf803e587c11788be8133587c049c22f0225009e01380931efa026400f800b03920e3c00f9531007a0cb204ccf7d004e03b400f800b01320fb405f9281285a0e2c07a9257008503b600f8378817f007c5a8800b250202be0e4942d005628e2013c3ed004e3df2044c01f023e0494012847906e9007e057801f000a0bbc1958088815f007c00282ef06565a2c13a80be803f0bbc195800501da007c29580bb02c21aa42e59181015e29acb4584c8815f007c076928102920cec1f780f5255e02bca1b4149803e0bbc195852b000a02ec07683072d164a04423908b0a46132407a8aa10b42423409785a881db0bbc183832b2d1603b41b382d1101103b600f968b00e60014177832b11a202fe0b88fd10b5658841f18602800b0bbc195968b000a07e44b5400582c2007c1778005017e48fc00080ec817f02fc177832b25020cbc8d58039106603d4970896e817f4a04177968b02c21aa42e585d10ba6007c002802b021e058405f93c122f615241e385ad237e0a24948841708e207eca9f95ab04d103b60b0801f05de0cac94082b311a248fc95980ed045616a4a7683e6803f007c177832b2d164a040a48349066e05440a98183044d054e0a980130935054e21f88a109050546a6382e92a22268c2d992c08293058435485cb2d1646041d78183298e4bb480a414192d600e44dc401f82c21aa42e882ef060e0cacb45815102a6007c13885ab2342588488190790c065af40ad81411efa341c4299065029208e40bcc75715f1052634d917b2089050600f85ab02a6440c177968b2c42180c0ad8151060e0cac0a08be50eae2d720a0c2ef02a20cac0be95152081007e0a981610d52174c2e582ef06565a2c00f826b02f205fc0e494c72a2205240a0822711a6039c11e417f8c065af40468a6682f35a2c0bc849b04b64a720a9c2ef2d160cac0b086a902a205e40a9801302fd05e60bc81c882ff126c0564153815a054c087817f077641948d08ad88307126c130929c82ff004466b904082fb5a2c0b086a90b9617440be852b09364a74130825b07a647b49c4417d8a5605e60b086a92d160544177832b298e268c174904120f22b640f84153a98e268ca0292ed1fa2403c13a884a82a3058435485cb0d9905060c981c8827b05e437541378d222002025c315009504c6093837c825318fc11241018da210a2079c6d108c503b634a845881cf055c0be40df828613f2068c6010541033629185688183098c7f8404180221a0200ec131026e11f408085ba801f036407380f3001e002c020801d0749010600780e701e6036c2b3819b00823c6a055c4ef02210106755814f05963c540fb8f04801f039cbcb80f301ce0e94007801d85623c52007c0f301ce003c00e8040801f03cc073800f0083498478a400f81ce03b40798da91dfa0334986802d1e56003c79780f301ce4da424c8f1d01da4c347558efd027a01046d4802d0182034429585311e4602acbd58f1f09560ec40da40d19e3a36a4016842909de14f4791840b07720fcc0688a3f0a3e28f2060c0e701e64da40a98efd0402325c7918531085213e402f9391284d003e7958eab1dfa04f40208f290a5e12cc05e84290e2a1c5c2a3876301be215c0608f1f099e105422a83b5143e28f400785292316167c330860d0bda09dcafd40f381ce03cc1d2978101e6509a085c153087503ce07980e701b6053cbcd40f38282042c0738129028252e415880f304a2097a0a0c12901e6039c0a08213273d050607981290306509c07380db029e5b8c0e281cf001614ac0b082ab04160504321864d09a105060a780db038a5b8c05f814f044a123c33f84cf030e3f2c01280232cc20e9a094c14101ce0e9406d80f30426054487282b700160ad49cb40f38306039c11b81610492036c0a7824f2616159c0bf804101e6094c15382b52812439419f852b0a8202ec0f584ab099e04fc09494390e2a1c3c484959309023f2ca3693971a2e4e4c0128387040215ac54c95d5126e37ba129c141049f039c12482370562042c0c2c1851fd5092607382370e6e0e9211bc581046e039a120ca0502be283a0c1c0e70c0637f40c19031046e0ac480a4237829e036c26542258c8e11d42ac41eb9bea060c814417f9b3e060c76e40e781ce063406d810b044a07ac0cd847b059604e40aa81f71b8605fc737420b8016082c98580ba844b391c0bf8d9e8417002c05d95910795039e72780e71b5107de9c989248217036c0cb8cf081cf042c04981390126042c0c6817f02aa039ca0481f71a2e3c220fbc15504e23cbc2a181f681cf024c0c6815501ce03a40fbd4390c5507ae0c680db21ca04e20ead391038906fe034811d0afe02820dbc67d22ed059e9ed894282bb35ac13d414d8cfa139a056c1f70dba25d4056865b007258b4a6589f5046e27c2086c4290376043a069d5f106e60b4a03bd4ad00561b6a00ac60b0cb6) (ReplayFast.packedGroup 6 0x1c6003967e808b1acc00386d1008a0abc02286b30012001c368852b079218ba022d69b0da209143598009000e5cac0228b8116ce01f41738b76808b001c295972b01761b44359800907920952003d17d00e2001c06283430da254cc22e92ed1bc6586c022840110c901c636882cd0686001c8be819300e2070c143815d0c364482038d17d000e1b4412283431b7a15042a1819103262d44af98161036e037403880b307ea006c4de4007800e031636882cc816704c47fc8ed309623b2a058d0eb0981001e1a1964f000e36f40588007068636f4022964f050e0af416082f701f24d64afe8f330c36471c13740b1a81a08b430d82672bfa02c40ff4071845a186ca06826a808b0d0c116861b21fe079c0f48dbd0c363e440ff8e0e800f0d0c6de822d0c3608248b995f70c3608b436883431b7a593c1228287000e151c7648f9b1b1a02cc02290691cb24fc4432404581b23b2424084f909f6017c100804510ca15bc6e38266808b54e408590011e96376c7f98ffb01aa3a242b14007a64e57dc30d822d2c9e05ac36883431b7a05a412282870d2a14f462e8007058252c46c680b3008a105c1fd8722808b593c1a184872795001e29e91732bee186c11683430d2a14ac9c193932f060ac41c8846102960eac038845107da07cc1fd80cf008a53b40628f7b1a86001c6fd4045819e011403885af0e66217416192012412123425983b5041a4fbc424408986c615142a4814f011253ca0acc16108110556b0c800a81d707240059591032a201a066c2912f46446a00ac01512dd02762d086090cc2077404e80ea808301040664153a1ba07b209dc517119904e628c81fc826706247bf412583da1a3208fc213041e0af207ec21d11c9001600282d681f7055416b92ed1a2e0a1ca9982132c4a0d049eb826481e70cf44be827505ae0cdc018897d2c3606c4183832b1402196c8b7916906b1033600889b880630cf435d402d805e3a8c016803101f63772018c0cd01f603cc0188f9302c2038cae082b9055a4aecb109031060648bc5a440fb8062033415a8f9281e703340188f9301e60ae4a8582de81e700b46ee40cd815a002c21440998132033400580f3065a52fcaf888a281e702643008285019b002c066873d1405033618c80cd00160c6401d8a088133002c35986d5066a0262077d42524fd039e1de810e807b00f40e440db8276100c69040d384ea090205ec0e70047034c808800b01a650b40e4953303b2071406d80e901e61504092802316a202f407f84ab1da239fc8008ddb10061c543808e250836556a05ec00b026639fc8008e251bb64024768841b2ab603bc25990c10179008e005802301fa10e409c811f01f600941d48615087a178c18295151fd503f6005861e804704e4a5c811f01fa008cb9b81ff0309049600580f3285a54cc0ec80d302a604e400580f3024a07241a4803d0da9054e0058b51259639fc6ed818b1fbd03ce00581c501d2036ca16953303b2034c07380f3001607242a0942d2a6614ac0808b51202239fc8008e251bb640240a9841b02860efcb4f8dbd0b62404c2d2885882a708cc7ef40f380160724073852b0a820714074942d2a6607640698139024a1204a5c90111e2a3b44800821b2011039e80a80d380160752058c06b0d79026e80782c7202d02660878233206101de250847729ad01d60068b06809b026c5f5401dad1e0e0c1e68544802b005405680b112da182c224801d01ea01341b69370809b25b40568077009a01d40be897a80eb02b403b897d0ce257c41b9929111f625c200ec0b112da005405680f300ee25f40268675070248dc2cb801d07ca026403a8069237a562204cc97b0f6e23ac29a87f109b2453c948862112e101d61c086750bfe529c85d95f101a60dcc1b4401da46e0e042ff917908220f5475e401580ee25f4656897b002a25b40ac924b06da03d42d08663060e45cc1b5401580ee25f4656897b003a25c4073801505ce25e200ac67500ee25f40008381093e11e420b8b412176105402686130132074c00a80752ebd039e03b897d01e600744b8894d01ea168452986d112f60b9cb4d8978803b013420a807712fa120433e81b7249a05cc36380f512f6168400a84430a8e039c0e380bf02c25cac00e40f380ee25f402680b112da147c087972b12e102c60a98077809a01dc2918517021e25b4b8080ac80ef01dc4bd87b7016248dc2cb90bb070218248b3865b106620c43e987bf0c4a1a0c953844309b211e48bc840b094201d40df81e7023d02c610180f480ef01dc07a865d00ee435c07a4077abe21acc0588661017e01dc16940b1a46e165c5ca404d92e6066c4f68695016227ac30094ad287a03cc0bf89d909be013406989e711f622cc4df836d07c218648c785df0821013605889eb295a066c4f680f312e605fc4ec84df0ce21804a1e95f106e62d0405f86612b8658ec4f389e92176013433d8613295e02620bfc601287a57c41b98671048622f494882ab070202fcae189e6816325cc0bf865b030e09d4a4480b1030505fe0cd89ed0c1605fa0cdc03912e5061e183831f2be227aa0c1c597246e279a0bfc151137d05f64b684490029054e4be81518446043a076c15b00ae043a05bc3a3016e133a05fc0bf132600e44b340bf821e02fc07680f3132202444c3824513060b9cb4d898e81db)))) (q (q (ReplayFast.packedGroup 6 0xb5c0568049076e1adc41887bf2136136470e8cc90a0208545a8803f00d21194800404d800a1b6a020c293007a002c00280490d264ce433f83b70d6e20c43df909b118213640208057008619c423a848f099a0e841254041a6720a4c01e800b000a266436d94ad00810126149803d001608d4149803d001600144f680ad090201344dc83dd051e278c23a80490b2e0b44ba889a71026203402b87d3229e056c28683b70152326c4ff404d800a5182024c67109020a4c01e800b13da1a3c002866105ae0b4413f89a700ae013489389fb0aa201444ff897d062e077402494951f0e278c234867f0bb90146149803d0016449c4fd80050b361b6c80c404d852600f4005800505a2269c240805702b609fc4f6866103b601344ff90df12fa0c5cb37829b13f61d1491b917113720f74286883f076d013601e82930016001405681db04fe1984149897d295e0c5c14d874d102e4274ba089e280931a3c330846f0c721bb43a6880b02ee427463c4045852600f40058026807f130c7a5403d85260b5c002810d03923d2a015c0050219009e00280ac80131b6c81840058012007c004800500430cb40289030800b00248c380bb004201340028027013202fc00492290c025ccc07b8285174a0392013c02b009a0114004806f0079001601f80bb0092009c03d802b004201140048077206202fc08c8073000901de05d82d6800b001474140739a8e0a5414c96451f1e20341c48ff50d0d012601380bb0012002c818831d0632280a01fc0270056013405d80450012010c049803d80c22742013c0bb065a0c1c02280bb00560464010868f008611b4013803d017e25ac4d981dd0aa24bda01ec027001200fc0398fd0804f0024013804d008a00f42f9802b0092010a026c021008a02ec01581cd0186002c541402b809a00240158544809b02ec010804500121a6403b8671009a010c04480c303965c2c0e64089817601dc338804d011202fc010804308da19643478045001235ecb6e901501f6526c7c982970dda202cba9909a811301dc338804d008602ec004970b0042002401380bb0016026450d404d8176002402280770ce21a8c422804d015e414a026c44301ba013409a82bf0112037c29f8b07013a2a7a057c44301ba0dbc07a82751fa2464c80a40898232013409a80df019d01de00480bb0112011405d8077023200249148443004202bc26c853f01de010cae9846b028207340b68039048d03be05d800905e5037e19d94370269033e58380cf153d03760f2822901ba2c245be95c31545037619d83ef286e03d2057c045001248a403b88450012352400480bb008a08a4037810280ef00249148045005601ec03b84a280f7002405d808880930dbc33485a101dd00f601c80f48043002400f807b01be011401e804900421d7a01ec009005652b401e854e8043066c06e800920620cb42408021015d037606e8a95063225ca06ec31d062e02fa01ec0092a620cb406e803c815f002408a810e81270254818407b840e011406f807b0012007c044802b295a02bc2a4407b801201ec00f80890092042c010c0210125042e00f95d300425af203dc009003e037c333810b00f604560138a3e80f701ec4f6410b80121a8a081c98512de02744e840df81be02ec00589ec81bf011405d800b00c2279a03dc07b131102ee004801e812f1ae450a407b80925ccc4ce4045a5020026004807b008a001c5354009808a025c03d8009000e14ac34982750206058406f85fd297e045405d810b292e047408d82b905560ac4ac291272c86087c7d74115a97e01ec0228009000e298c01582d3146e29243368a7481bf040c0b08045012e01ec00480070a56037c05d810b00564a440ef8622821709d400c8049095e2e0a06fc04500f6001c20e407b808a025c03d832b01bd01ee0228007020601ecb0c8a1880f7001c0228009012e52fc03d81032b220cdc15d831d02165b3c5f5410b84ea16841a98ca90ed1040e022809701bf002c003810281bb2d44057407b87da57c400c4045808a52fc06e810a808b037435380df19be011450280df01ba1a9c66f804512d2223c44583070a561a4c05d84ab154e04545518475292e05648d5833d0cfe1ce4418883700fa09e413b87bf0dce167c9c383550d1206cc03d41158a5602ec32f8ba5154207bc097929300f9037e06f800b0d4e1a9418380dd12ce46ac19e8831114234c407a40df8d4e1a9418380dd01be042e19e832481bf46ac4188d311405037601d80d5863a00e2067c6090b4217d43de86fb0fe64832010c0bd02ae1204a79800b285a4a046a4838700424524ab5856c818b120411e805f0376002c0e484e51ee649c47a5405f8aca113a01fc32b00161174b10832b0b565af48758602805f470c85b40238386070478481971f9a386c01f8fd10a8615047e18fc70196035c37f844309b20efc2a287091f8e39cc017814301e21bbc02f8fbd2c4e037c08a82930045017e100805f07a216947e740b38daa001c36e40718642043a025c36b0dd1011600382d0802f012c0874007802e1acc00480070da214ac1e495d70a565a1c038897a802f001c368852b002e011403889a4808b14ac1b5804512d201c6b9580ba808b09d40d5969b00f9005e02286d1000e01c432d836b0d3e208c67a8a310cb61a7c41187bf0d0a165c91b80171449) (q (ReplayFast.packedGroup 6 0xba015c711004229dc040922127060932014c029005600c430d804d01c60162026c02b074a0032018c02102c2003400286db245e588416d402b805200ac010800d000a118c11e86db295a588402680a4805700a4015800500420034349801f031a1a9c36d861b0b4d00ae014805b000a008415882ab2b9216ac028930d003e1a9c01583cf04861412015d5c9000a1a4c27691a1228e53041f08211020a0612014c0291fa200c4015805c8063003401481bb1e7d00ae002823b008100a6014802b0061017600281010db500c6002810d1df900ae13a802b006100a613a800d048200a406c828b00b700140138020806300145748aa9047600c2014c00d004200a41ab82db009b0ac40bd4029801a0634014804d00a35cac1a38a5080630014006815f061a05e2015c87b001900a6002810d001a034c77e4021801a0014005802b03920084014803100a202541968ef701a60eb2028c005005201448be86da80a30014006800b039200ac8574031800a00a4010800d001607248c980310db605ea018c005001a00a4010800b039245f4196808a80530084002800d0016072401485ab232602c2014c03100520014006800b08c657f40b881c9005608b430d9327068645cc89082670cfa19ec35381ff1ed215f421584f0806300a4006800b0e1900a6006800b00a1008600280210db60034018922100da002c040816f19d23174b0f9149004200140e4869308c600a402d85d90d824dec2ad405b80d201b4002869300ba0ffc1a6826d128a4b72014c22d005100c6010800500621b6a02cc693014e0284300855c806345f4014c005001a002c0e4832d02e2048c45f40218052461c0104029800a003406c800b039200ac3498f7f0ef618742ef95870109005634982a28023003479a800b000a587c62e808124424f64b5c8a7709da01ac08393f125ba4fcc299400d8052003400280ad12e6043c111801112da489c00a4029800a02b4014800d00620b8467d403180b200a40068969118a00c400a4059801a25ca014c97d001b003402c802913ae016c0eb405980de016416880590052016c4f189a7109e27fc43e962d0cba27ea02cc05b012208ac19595f100f205440084029805201ba018c0ed120d00a63598005004f1b6c00f400d801a180402d8059004e08ac14289bc804f043c02c8029017e197c002974b015a009c0068601090200c4997830104460cbc28b949e8063016401480bf001a1204026822300620c0202cc027000a489c0564027801a016c4ec8029017e009c5b880318cfa0584300869306560a1c8ad80b50abe028c54b8058804f001432f974b13da1824033400d801a00a402f8b70801b01d42fd8027006201dc1b2800d00f900c603a802700de00c403d82ed0aaa4aca018c6b30f5e00c403dc29300bd01d603b8029000a12041cc8075003e155446289b880ef00a402f4041800a010202fc481000a017c05f40738892108c20f80cd2b0100be01780f480b7016c00280ad095623bc0a8813880b7016c00280ad09be12ac000907e80b7016c19b80310052564405f406f805202fa02dc05b040e016c4b9806f000a02b4255800104ea137c03b8fb880b701bc00280ad095601cc03d940504da016c1e9815108c901ee002806f015a137c81c4077800a02b42d591031eba04341118e9109d901ce026806f000a02b4289904280df0014056807300de22c48ab92410f4a146c03b801509b616dc86a87f5197225b41c683d90886549a03bc03900dd005600a896a80e7066c037c06f00e627b2037c06f00e6056c01480bf00ee201c667407786825e42039c347021d01be2378005015a144c28587b9235a0694037897d25a6269a037c005015a144c1a38005039205c40868efe80af001445a4053800a03aa028c02b000a072416b86db1ea1013e002869b000a014c0a3804f0fa1012618e830d1561011634d830b10da11342248ab280831b6c7e8403f829a1b5a01ec12d066e5dbc01a80ff202a0b5c15882ef20624c2c1714035866e226446c402f81aa00143598cff001100a601e802904460a4c005802f137e5cac4de868f0052001401e823b213a137c237880d229e1fd42e18162805f00a4002803d04765cac017909d102a1b942dc402f882a00a4002803d047600bc149800b13b2182c2248011244e023c0218601002a19c418b95c323360c244ee402f808a0a4c01e800b006a08ac26f802f005200040a48513133900d601e972b005100be149803d00160014056828100520a4c01e8035213a202c3a7834705ae0ce401791f9024e07d40c2403585c200a4149803d001608fa017c339059d00a6149803d0016001405680490cc200a4ba8880b212a00d401f83b711de4a4c017403f809200a4ba88bd7101500d6018813b216d00a616880490c1200a2017c12f05b2448c4f4830704e20cf428b802e80530a4c01e800b000a02b4024866100fe5d2c01484df06be00d4bd789d90d6e015c13f883102b60b143a4890701b6023ca62829c80530014024807f2e96165c020879d007a012403f84d90d26015c021816b0ce211d401f8029091e0a340b24029807e00f402b816902d612ac149804900fe1364330864900a20e7c014823104fe4494162883101b61d243a9829f2c5658e2028c2d7099e067c932403f808611d4338803d00ae05a4149800b000a) (ReplayFast.packedGroup 6 0x2e845c8800108b60d749a8807d025e2db2014c05d007e00a44be801104ea3f44a068038805301740148023000e586c1838b108053017401f8037005d009e00887e6804700449944021802206f200dc1570179001e000801106820032000c001000e004400d4007804600840138a37000217ac32d93150022208c3df946500fa46dc0e88006804f10b400040218022001c13a80290526000403180271fa216ac9a588250fa615242a5802109b2110c10b82110b6a3e4c7d291970b42078a014c03f0db60182013c27508ba3f42011c00723f60006000802300aa00ea00dc3950035007e3268128802f010c00640158a560a2427a804e800300040184007804e008a000c03f00a2001c00f8015002e000422f8029088e016a00ac007003e0122003c00100520104015803308de00f2000c61b008a001c8c08001072e011400380150c3646040208017006600ac2e2810e808b043c01f802b08520e6c011403d86ee043a00bc03d007e005a01ec053007a0114463881d212a295c3bd916680a7196c01e4045808a005e5138339007a005c5274045808a005452b4045821e18d401e40398022405200fc059000e13bc00f402780c6014c50c8045004e283401c8a07002217ac000805f08520e5c1648a0880bf004402981bd143100e60298a1900c6009c50680450bee10a4003846f0cb642849878823141220b49598039142a28142a98136804f17ac0298a1900be009c214405f80be014c50c804510be018c350882510462074414878f0fa61efc8b886e700ca28241ef85152896182c148850d0c6209e413e807280cb014c50c80112459017e2f580531432011419b805908525594504851500be1f0c03284490a7101960298a19066e01640864053821e283c3198a0d097e2824031865b2696208c40e87bf212a0cf434280970b2e4ce200dc01b206101164b98a0f008a2a9c394972c808b196c1a2805915d201140298adc80c70c6c02e8321017e0c1cb0c807080c307240868f7c80bf453c370934f04b90176008800c80b707240868f6a80b3001c91e405784424bb200fc01f0a91014e93b943a807300e433e9187000e0eba01fc343002248f201cc52b00a500d608993630ad9007601c84ab210600748208199033e068c2a48f7d1e5e382471d802d018e5d2c09e8ea3006a0efc1e183b520f2423483394bd1fa20d4480a9781206100d67be81450f521bc416a82010971007601c8337006a002c0b08005047a11d400e84a2800b5dbc2a48191000a3cba01ac3372ede00e4096803503223cbc00280ac807304b429590830936422c29695bd20f100de01c80368007000c01f40558006039a029c003084d0146001862e809f000c031404d800610ca025c0030d550126001948a808b000c485404380061b62020c00314d900f60018a54806f000c4bd4033800629ca018c003151100be0018a008057000c51a40298006291a011c003142d00168208005003b0cf401e4005a116065c71d84ab0a56001401585450196106c06b84ef098a1bfc38190670ede1e541d99563013e114c1ad905307da0072002d041005e001429f8543032e070ca7a815b038214ac05e81a90526058497790831c763a8c2b680f1028600a40b380231a92032408b93d51b1500162a1815b0302070ca7a802f0b161b2c3249481000900be07990148057004483c40298006488c0418108803f00a400f8007256648b433e942d00565c44034927325bd00aea1694f52e2100a6001801f000e19f434a8199068a07040db812b270a156400283332901007e277815700520f8c00f4029800e0d1400640218a9208142a5401f800e48fc001801f14c2001c52c8729230e28a200fc01f0041009e003923e8043001c91f91870ce5007e0018007003e461c317401f800e4acc26e8fd1232e09d450a401b80060cd200cc13f01c1005600391868023000c059400d8006012a002c003001602fc1989031190a40fa001c0210006201c001800d000a004406280428023000c010832b001a00140aa801f002a299400f80210006003419580190576004400286db206204cc6ff401580060084195800d000a009c0aa906305f6007c14386930a76005443e91df003604942e58cab01fa047c0434027803e008400180050625007e00197170041006e01080030656236c032821902a5006601082e5000500560028be08023000c029800c8007008400f80050022000c60081c8802300140068003298e268c0e480110db6005430d83471bc636f4b6680d90326073c0a78cbc802b003400280030392089c00d85150a322b741cd8b848023001400181c927fe004400280032a224fe40e48227002a531c4d1804112ee41ec842804f295a006402b805501720f02008c0050006072400880208033001436d83ed295a006200ac005000654440e4802119c200461118026800700840028027000a00ac1b9802b005200340b8800508c6004411184ed27da46f400182dd0981000e0b88223000a46f422f8021003e1a9c0b086930556005418886c1000500ae006802902e20014015802f08c6088c01885ab2b923a44b9585050066429427980f901a2001402240318042058424e802902e200bcb958005001a00a40b8802f0446117c231802b0002186c018817501f200da018c347011900be00680050db640c486e804900c2))) (q (ReplayFast.packedGroup 4 0x70400492ed00ae4e4c68b89250432001c7e480030a56013c267800b02c202ac1d3910528da00940908d4918824232004c007000614fc0e181c100160584295804f270a133c1e38289001211541cf842f035e030410890df19760b04af9801f0e3a535c56c85748013000c29f852b009e133c1e38289270a002c05583a7004a09cc0604003800600fc010802a800700640048003002e064c0ca8191002603a400593e92f4a3b3ca8881cf19c202dc0c7892b04c9006636d80130006553c004801724fa064c0c8908b1dde420c4bb84b3082a5e9464840138026005e00b80092252002a009c0090016000c00b8019280a004cb0c40198006005c93e86db0012064c70481910016007411e802d06c21204255884f008e3b3ca638ddd13461c147e8834b04ee06e400c9006803b000c36d8ecf013500260e480038002007400183610476004c025800880070044001803118ba4a7200ec033000600040058161006208f41b0823b25de1b6c91095c1000e04740358fd105ba1c2a001c0010062009c0178037007200ac1b082f1035a000c00e4039806600be0138001002600bc11396bd2f564a7201bc031000206740d093a5006200040ce8033047a04441b040338022126a018c001006200443014031800e59b2017c3730db500ae231804d05a2) (q (ReplayFast.packedGroup 3 0x44a2004c001000a000c29581e1009d001e00180050a96151400d8001001a005400181c3000a0a1c0ae8c9f2581001600080030a56013c00180050a9212b4004800702260b546bf84848013000c0028549095a131c004800f034d002600180050a92001e8348baa800b000c29f800b0a56001c0278009000a065407f81930f5a4e1426795f3078e0a246b58264800b001c001852b009e19fc29f81c303820014326801f006a15b4202861705490016295804f000a1342004c007000614ac027853f0016001429f87ad2e6e4e14267847d078e09cc1444007800e000c29580ff035214fc002c1990009001e001853f0386) (ReplayFast.packedGroup 0 0x5200440118007000a000c295805d00120004027854d2796)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36471 : (runProg 6 (evenMask 217) (s36471,get4 s36471 0) p36471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h32 h46 h56 h60 h64 h78 h86 h87 h91 h96 h109 h110 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u28 := (R u60 (R u32 (R u27 Z1401 27) 32) 60)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s36471 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,(R (R (R Z7719 u28 28) u46 46) u110 110),(R u1 Z4 1)⟩,⟨Z970,(R Z4903 u78 78),Z970,Z970⟩,⟨Z1962,Z5718,Z1962,Z1962⟩,⟨(R u117 Z2787 117),(R Z6883 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4114 u15 15),(R (R Z7844 u46 46) u110 110),(R u65 Z206 65)⟩,⟨(R u57 Z1242 57),(R Z5045 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,Z5856,Z2136,Z2136⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7126 u28 28),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z427 65),Z4550,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1497,(R Z5185 u86 86),Z1497,Z1497⟩,⟨(R Z2291 u124 124),Z6354,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3386,Z7305,Z3386,Z3386⟩⟩,⟨⟨Z658,(R Z4787 u78 78),Z658,Z658⟩,⟨Z1755,Z5549,Z1755,Z1755⟩,⟨(R Z2635 u59 59),(R (R Z6708 u64 64) u111 111),(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3671,(R Z7488 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,Z7752,(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R Z4945 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2000,Z5742,Z2000,Z2000⟩,⟨(R u56 Z2872 56),(R Z6985 u28 28),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4182 u86 86),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1313,(R Z5104 u86 86),Z1313,Z1313⟩,⟨(R Z2184 u110 110),Z6022,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7168 u46 46) u110 110),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),Z4618,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 Z1516 32),Z5362,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2413,Z6466,Z2413,Z2413⟩,⟨Z3454,Z7381,Z3454,Z3454⟩⟩,⟨⟨Z745,(R Z4820 u78 78),Z745,Z745⟩,⟨Z1805,Z5571,Z1805,Z1805⟩,⟨(R u60 (R u56 Z2677 56) 60),Z6764,(R u60 (R u56 Z2677 56) 60),(R u60 (R u56 Z2677 56) 60)⟩,⟨Z3716,(R Z7626 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3996 u78 78),(R (R (R Z7793 u46 46) u64 64) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1097,(R Z4995 u15 15),Z1097,Z1097⟩,⟨(R Z2029 u111 111),Z5774,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2934 121),Z7038,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z329,Z4388,Z329,Z329⟩,⟨Z1338,(R Z5136 u86 86),Z1338,Z1338⟩,⟨Z2219,Z6150,Z2219,Z2219⟩,⟨Z3242,Z7220,Z3242,Z3242⟩⟩,⟨⟨(R u4 Z557 4),Z4692,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u87 Z1593 87),(R Z5390 u109 109),(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2499,(R (R (R Z6518 u28 28) u46 46) u110 110),Z2499,Z2499⟩,⟨Z3531,Z7432,Z3531,Z3531⟩⟩,⟨⟨Z791,(R Z4852 u78 78),Z791,Z791⟩,⟨(R u4 Z1837 4),Z5665,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2729 53),Z6798,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3758,Z7673,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4052 u15 15) u86 86),(R Z7824 u111 111),(R u68 Z164 68)⟩,⟨(R u87 Z1172 87),(R Z5019 u15 15),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R Z2079 u120 120),Z5809,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u60 (R u57 Z2950 57) 60),Z7080,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u68 Z371 68),Z4486,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1447,(R Z5159 u86 86),Z1447,Z1447⟩,⟨(R u60 Z2250 60),Z6274,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3331,(R (R Z7274 u46 46) u110 110),Z3331,Z3331⟩⟩,⟨⟨Z618,(R (R Z4746 u15 15) u78 78),Z618,Z618⟩,⟨(R u65 Z1692 65),Z5527,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6646,Z2560,Z2560⟩,⟨Z3596,Z7468,Z3596,Z3596⟩⟩,⟨⟨Z887,(R Z4874 u78 78),Z887,Z887⟩,⟨(R u117 Z1900 117),Z5687,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2749 117),(R (R Z6844 u46 46) u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3791,(R Z7695 u28 28),Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R (R (R Z7723 u28 28) u46 46) u110 110),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),(R (R Z4910 u15 15) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1971 u110 110),Z5724,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u56 (R u53 Z2808 53) 56),(R Z6916 u64 64),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4126 u86 86),(R (R (R Z7849 u46 46) u110 110) u111 111),(R u65 Z213 65)⟩,⟨(R u121 Z1270 121),(R Z5056 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,Z5962,Z2151,Z2151⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R Z7134 u111 111),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z436,Z4569,Z436,Z436⟩,⟨(R u32 Z1501 32),Z5330,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2316 u46 46),Z6394,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3415,(R (R Z7339 u46 46) u110 110),Z3415,Z3415⟩⟩,⟨⟨Z666,(R (R Z4791 u78 78) u109 109),Z666,Z666⟩,⟨Z1763,Z5553,Z1763,Z1763⟩,⟨Z2647,(R Z6720 u28 28),Z2647,Z2647⟩,⟨Z3679,(R Z7513 u28 28),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R (R Z7759 u46 46) u110 110),(R u65 Z34 65)⟩,⟨(R u53 Z1043 53),(R Z4969 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2004,Z5755,Z2004,Z2004⟩,⟨(R (R u56 Z2883 56) u64 64),(R (R Z6991 u28 28) u64 64),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨Z281,Z4260,Z281,Z281⟩,⟨Z1319,(R Z5108 u86 86),Z1319,Z1319⟩,⟨(R Z2188 u110 110),Z6046,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3205 u110 110),(R Z7172 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4629 u109 109),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1520,Z5366,Z1520,Z1520⟩,⟨(R Z2426 u15 15),(R Z6482 u111 111),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3470,(R (R Z7388 u46 46) u110 110),Z3470,Z3470⟩⟩,⟨⟨(R Z754 u111 111),(R Z4838 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1815,Z5579,Z1815,Z1815⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R Z6775 u46 46) u110 110),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3727,(R Z7634 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4022 u78 78),Z7806,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1102,(R Z5001 u15 15),Z1102,Z1102⟩,⟨(R u56 Z2038 56),Z5788,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2938 121),Z7051,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4396,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u27 Z1353 27),(R (R Z5140 u86 86) u109 109),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2230,Z6186,Z2230,Z2230⟩,⟨Z3259,(R Z7238 u28 28),Z3259,Z3259⟩⟩,⟨⟨(R u68 Z577 68),Z4730,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5397,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R Z2503 u110 110) u111 111),(R (R Z6530 u28 28) u64 64),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3566,(R Z7438 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z4858 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u68 Z1853 68),Z5671,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2736 53),Z6823,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3762,(R Z7679 u111 111),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4078 u15 15),(R (R Z7831 u64 64) u111 111),(R u68 Z168 68)⟩,⟨(R u87 Z1178 87),(R Z5023 u15 15),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2083,(R Z5821 u109 109),Z2083,Z2083⟩,⟨(R u57 Z2954 57),Z7087,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4510,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1472,(R (R Z5165 u86 86) u109 109),Z1472,Z1472⟩,⟨(R u60 Z2259 60),Z6298,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3341,(R Z7280 u111 111),Z3341,Z3341⟩⟩,⟨⟨Z637,(R (R Z4754 u78 78) u86 86),Z637,Z637⟩,⟨(R u65 Z1703 65),Z5533,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,Z6666,Z2585,Z2585⟩,⟨Z3616,(R Z7473 u64 64),Z3616,Z3616⟩⟩,⟨⟨Z905,(R (R Z4878 u78 78) u109 109),Z905,Z905⟩,⟨(R u117 Z1913 117),Z5696,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u56 (R u53 Z2754 53) 56),(R Z6855 u64 64),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩,⟨Z3806,(R Z7700 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R (R (R (R Z7727 u28 28) u46 46) u110 110) u111 111),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),(R (R Z4914 u15 15) u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1975 u110 110),(R Z5730 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2820 53),Z6940,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z225,(R Z4136 u86 86),Z225,Z225⟩,⟨(R Z1282 u91 91),(R Z5078 u86 86),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2164,Z5982,Z2164,Z2164⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7150,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z459,Z4594,Z459,Z459⟩,⟨Z1505,Z5335,Z1505,Z1505⟩,⟨Z2321,Z6426,Z2321,Z2321⟩,⟨Z3424,(R Z7344 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z732,(R Z4797 u78 78),Z732,Z732⟩,⟨Z1776,(R Z5559 u109 109),Z1776,Z1776⟩,⟨Z2661,(R Z6737 u28 28),Z2661,Z2661⟩,⟨Z3686,(R Z7556 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3883,(R (R (R Z7765 u46 46) u64 64) u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4973 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2013,(R Z5761 u109 109),Z2013,Z2013⟩,⟨(R u57 Z2917 57),(R (R Z7023 u46 46) u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u87 Z310 87),Z4293,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨Z1326,(R Z5114 u86 86),Z1326,Z1326⟩,⟨Z2194,Z6082,Z2194,Z2194⟩,⟨(R Z3209 u110 110),Z7195,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z540 u91 91),Z4654,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5374 u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2463,(R Z6495 u28 28),Z2463,Z2463⟩,⟨Z3488,(R Z7397 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z758,(R Z4842 u78 78),Z758,Z758⟩,⟨(R u4 Z1822 4),(R Z5655 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6783,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3735,(R (R Z7640 u28 28) u111 111),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4027 u78 78),(R (R Z7813 u46 46) u110 110),(R u4 Z152 4)⟩,⟨(R u87 Z1161 87),(R Z5005 u15 15),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u56 Z2050 56),(R Z5794 u109 109),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u121 Z2942 121),(R Z7067 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4403,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z5147 u86 86),(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,⟨(R Z2238 u111 111),Z6214,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3293,(R (R (R Z7244 u28 28) u46 46) u110 110),Z3293,Z3293⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4737 u15 15) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1620 32),Z5411,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6554 u46 46) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3574,(R (R Z7443 u28 28) u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z814 1),(R Z4862 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1860 68),Z5675,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),(R Z6828 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3776,(R (R (R Z7684 u46 46) u64 64) u110 110),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4088 u15 15),Z7835,(R u68 Z172 68)⟩,⟨Z1182,(R (R Z5029 u15 15) u109 109),Z1182,Z1182⟩,⟨(R u57 Z2100 57),(R Z5827 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2978 121),(R Z7107 u28 28),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4524 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1476,(R (R Z5171 u86 86) u109 109),Z1476,Z1476⟩,⟨Z2270,Z6318,Z2270,Z2270⟩,⟨Z3355,(R Z7292 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4759 u78 78) u86 86),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1734,Z5537,Z1734,Z1734⟩,⟨Z2606,(R Z6678 u111 111),Z2606,Z2606⟩,⟨Z3633,(R Z7478 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R Z915 u86 86),(R Z4884 u78 78),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1931,Z5708,Z1931,Z1931⟩,⟨(R u53 Z2758 53),Z6872,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3827,(R (R Z7704 u28 28) u64 64),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R (R Z7732 u28 28) u64 64),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),(R (R Z4920 u15 15) u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1984,Z5736,Z1984,Z1984⟩,⟨(R u117 Z2846 117),Z6976,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z248,(R Z4162 u86 86),Z248,Z248⟩,⟨Z1305,(R Z5082 u86 86),Z1305,Z1305⟩,⟨Z2177,Z6006,Z2177,Z2177⟩,⟨Z3158,Z7161,Z3158,Z3158⟩⟩,⟨⟨Z466,Z4604,Z466,Z466⟩,⟨(R u32 Z1512 32),Z5354,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2406,(R Z6449 u28 28),Z2406,Z2406⟩,⟨Z3441,(R (R Z7358 u46 46) u110 110),Z3441,Z3441⟩⟩,⟨⟨Z737,(R Z4816 u78 78),Z737,Z737⟩,⟨Z1789,(R Z5565 u109 109),Z1789,Z1789⟩,⟨(R u56 Z2667 56),(R Z6745 u111 111),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3708,(R Z7582 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z3973 u15 15) u78 78),(R (R Z7787 u46 46) u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1084,(R Z4991 u15 15),Z1084,Z1084⟩,⟨(R Z2025 u111 111),(R Z5767 u109 109),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R u57 Z2929 57) u59 59),(R (R (R Z7031 u46 46) u110 110) u111 111),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨(R u87 Z321 87),Z4380,(R u87 Z321 87),(R u87 Z321 87)⟩,⟨Z1331,(R (R Z5130 u86 86) u109 109),Z1331,Z1331⟩,⟨(R Z2210 u59 59),Z6122,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R (R Z3233 u59 59) u64 64),(R Z7199 u111 111),(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨(R Z545 u91 91),Z4674,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z5382 u109 109),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6513 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3503,Z7424,Z3503,Z3503⟩⟩,⟨⟨Z773,(R Z4848 u78 78),Z773,Z773⟩,⟨(R u4 Z1831 4),Z5661,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),(R Z6790 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3741,Z7655,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4032 u78 78),(R (R Z7819 u46 46) u110 110),(R u68 Z160 68)⟩,⟨(R u87 Z1165 87),(R Z5012 u15 15),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2061,Z5801,Z2061,Z2061⟩,⟨Z2946,Z7076,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z361 68),Z4420,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5151 u86 86),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2242,Z6238,Z2242,Z2242⟩,⟨(R (R Z3314 u96 96) u120 120),Z7250,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4742 u15 15) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z5523,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6630,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3591,(R Z7450 u111 111),Z3591,Z3591⟩⟩,⟨⟨Z859,(R (R Z4868 u78 78) u109 109),Z859,Z859⟩,⟨Z1871,(R Z5681 u109 109),Z1871,Z1871⟩,⟨(R u117 Z2744 117),(R Z6833 u28 28),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3784,(R Z7690 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4098 u15 15),(R (R (R Z7839 u46 46) u64 64) u110 110),(R u1 Z176 1)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R Z5037 u15 15),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R u121 Z2119 121),Z5842,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2982 121),(R Z7118 u28 28),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4535,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1485,(R Z5177 u86 86),Z1485,Z1485⟩,⟨Z2279,(R Z6338 u111 111),Z2279,Z2279⟩,⟨Z3376,Z7301,Z3376,Z3376⟩⟩,⟨⟨Z653,(R (R Z4763 u78 78) u86 86),Z653,Z653⟩,⟨Z1744,(R Z5543 u109 109),Z1744,Z1744⟩,⟨Z2611,(R (R Z6694 u46 46) u110 110),Z2611,Z2611⟩,⟨Z3644,(R (R (R Z7483 u46 46) u110 110) u111 111),Z3644,Z3644⟩⟩,⟨⟨(R Z940 u23 23),(R Z4892 u78 78),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1949 u46 46),Z5712,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2762 53),(R (R (R Z6878 u46 46) u110 110) u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3831,(R Z7713 u28 28),Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3839,(R (R Z7720 u28 28) u111 111),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),(R (R Z4905 u15 15) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1963,Z5719,Z1963,Z1963⟩,⟨(R (R Z2805 u86 86) u120 120),Z6899,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4116 u15 15),(R (R (R Z7845 u46 46) u64 64) u110 110),(R u65 Z207 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5046 u15 15),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2138,Z5862,Z2138,Z2138⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z7127 u28 28) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4551,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1498,(R Z5186 u86 86),Z1498,Z1498⟩,⟨(R Z2292 u124 124),Z6362,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3390,(R Z7306 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z660,(R Z4788 u78 78),Z660,Z660⟩,⟨Z1760,Z5550,Z1760,Z1760⟩,⟨(R Z2639 u59 59),(R Z6710 u64 64),(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3674,(R Z7501 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,Z7754,(R u65 Z31 65)⟩,⟨Z1023,(R Z4951 u15 15),Z1023,Z1023⟩,⟨Z2001,Z5745,Z2001,Z2001⟩,⟨(R u56 Z2878 56),(R Z6986 u28 28),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4185 u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R Z1314 u28 28),(R Z5105 u86 86),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R Z2185 u110 110),Z6030,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z3183 u46 46),(R (R (R Z7169 u46 46) u64 64) u110 110),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z491 u78 78),Z4620,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1517,Z5363,Z1517,Z1517⟩,⟨Z2415,Z6470,Z2415,Z2415⟩,⟨Z3455,(R (R Z7384 u46 46) u110 110),Z3455,Z3455⟩⟩,⟨⟨Z748,(R Z4821 u78 78),Z748,Z748⟩,⟨Z1808,Z5572,Z1808,Z1808⟩,⟨(R u60 (R u56 Z2683 56) 60),Z6767,(R u60 (R u56 Z2683 56) 60),(R u60 (R u56 Z2683 56) 60)⟩,⟨Z3719,(R (R (R Z7627 u46 46) u110 110) u111 111),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4016 u78 78),(R (R Z7795 u64 64) u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1098,(R Z4996 u15 15),Z1098,Z1098⟩,⟨Z2030,Z5777,Z2030,Z2030⟩,⟨(R u121 Z2935 121),(R Z7042 u28 28),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z334,(R Z4390 u109 109),Z334,Z334⟩,⟨Z1339,(R Z5137 u86 86),Z1339,Z1339⟩,⟨Z2223,(R (R Z6154 u46 46) u110 110),Z2223,Z2223⟩,⟨Z3244,(R Z7226 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u4 Z561 4),Z4701,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u87 Z1594 87),(R Z5391 u109 109),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2500,(R (R (R Z6519 u28 28) u46 46) u110 110),Z2500,Z2500⟩,⟨Z3534,(R Z7433 u64 64),Z3534,Z3534⟩⟩,⟨⟨Z793,(R Z4853 u78 78),Z793,Z793⟩,⟨(R u4 Z1838 4),Z5666,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2731 53),(R (R Z6814 u46 46) u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3759,(R (R Z7674 u46 46) u110 110),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4058 u15 15),(R Z7826 u64 64),(R u68 Z165 68)⟩,⟨(R u87 Z1175 87),(R Z5020 u15 15),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2080 u120 120),Z5816,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2951 57),(R Z7081 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4490,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1469,(R Z5160 u86 86),Z1469,Z1469⟩,⟨(R u60 Z2252 60),(R (R Z6278 u46 46) u110 110),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3333,(R Z7275 u111 111),Z3333,Z3333⟩⟩,⟨⟨Z619,(R (R Z4749 u15 15) u78 78),Z619,Z619⟩,⟨(R u65 Z1694 65),Z5530,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z6654,Z2576,Z2576⟩,⟨Z3613,(R (R Z7470 u46 46) u110 110),Z3613,Z3613⟩⟩,⟨⟨Z888,(R Z4875 u78 78),Z888,Z888⟩,⟨(R u117 Z1903 117),Z5691,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),(R Z6845 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3792,(R (R Z7696 u28 28) u64 64),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R (R Z7724 u28 28) u111 111),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R (R Z4911 u15 15) u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1972 u110 110),(R Z5725 u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u56 (R u53 Z2809 53) 56),Z6930,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4133 u86 86),(R (R (R (R Z7850 u46 46) u64 64) u110 110) u111 111),(R u65 Z214 65)⟩,⟨(R u121 Z1271 121),(R Z5074 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2157 u46 46),Z5966,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7135,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z440,Z4582,Z440,Z440⟩,⟨(R u32 Z1502 32),Z5331,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2318 u46 46),Z6402,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3417,(R Z7340 u111 111),Z3417,Z3417⟩⟩,⟨⟨Z669,(R Z4792 u78 78),Z669,Z669⟩,⟨Z1764,Z5554,Z1764,Z1764⟩,⟨Z2648,Z6732,Z2648,Z2648⟩,⟨Z3680,(R (R (R Z7518 u28 28) u46 46) u110 110),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z35,Z3880,(R Z7760 u111 111),Z35⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4970 u15 15),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2007,Z5756,Z2007,Z2007⟩,⟨(R (R u56 Z2884 56) u64 64),Z6999,(R (R u56 Z2884 56) u64 64),(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4278,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1320,(R Z5109 u86 86),Z1320,Z1320⟩,⟨Z2189,Z6054,Z2189,Z2189⟩,⟨Z3206,(R (R Z7184 u46 46) u110 110),Z3206,Z3206⟩⟩,⟨⟨Z523,(R Z4642 u109 109),Z523,Z523⟩,⟨Z1533,Z5367,Z1533,Z1533⟩,⟨Z2454,Z6486,Z2454,Z2454⟩,⟨Z3471,(R (R (R Z7392 u46 46) u110 110) u111 111),Z3471,Z3471⟩⟩,⟨⟨(R Z755 u111 111),(R Z4839 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1816,Z5580,Z1816,Z1816⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6778 u64 64),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3729,(R Z7637 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4024 u78 78),(R Z7807 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1157 87),(R Z5002 u15 15),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u56 Z2040 56),(R Z5789 u109 109),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u121 Z2939 121),Z7053,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4398,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u27 Z1358 27),(R Z5141 u86 86),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2235,(R Z6190 u28 28),Z2235,Z2235⟩,⟨(R Z3260 u111 111),(R Z7241 u28 28),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u68 Z580 68),Z4732,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1608 32),Z5401,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R (R Z2504 u110 110) u111 111),Z6538,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3568,(R (R (R Z7440 u28 28) u46 46) u110 110),Z3568,Z3568⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4859 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u68 Z1854 68),(R Z5672 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2737 117),(R (R Z6825 u46 46) u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3763,(R Z7681 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4080 u15 15),(R Z7832 u64 64),(R u68 Z169 68)⟩,⟨(R u87 Z1179 87),(R Z5024 u15 15),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u57 Z2086 57),(R Z5822 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2955 57),Z7093,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4518,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1473,(R (R Z5166 u86 86) u109 109),Z1473,Z1473⟩,⟨(R u60 Z2261 60),Z6302,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3351,(R Z7282 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z639,(R (R Z4756 u78 78) u86 86),Z639,Z639⟩,⟨Z1706,(R Z5534 u109 109),Z1706,Z1706⟩,⟨Z2600,(R Z6669 u64 64),Z2600,Z2600⟩,⟨Z3617,(R (R Z7475 u46 46) u110 110),Z3617,Z3617⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z4881 u78 78) u109 109),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z1919 u109 109),Z5697,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u56 (R u53 Z2755 53) 56),(R (R Z6859 u46 46) u110 110),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,⟨Z3809,(R (R (R Z7701 u28 28) u46 46) u110 110),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R (R (R Z7728 u28 28) u46 46) u110 110),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),(R (R Z4915 u15 15) u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1976 u110 110),(R Z5731 u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2843 117),(R Z6943 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z228,(R Z4142 u86 86),Z228,Z228⟩,⟨Z1288,(R Z5079 u86 86),Z1288,Z1288⟩,⟨Z2166,Z5990,Z2166,Z2166⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7154 u46 46) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z461,Z4598,Z461,Z461⟩,⟨Z1508,Z5339,Z1508,Z1508⟩,⟨Z2402,Z6430,Z2402,Z2402⟩,⟨Z3425,(R Z7347 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z733,(R Z4798 u78 78),Z733,Z733⟩,⟨Z1782,(R Z5560 u109 109),Z1782,Z1782⟩,⟨Z2663,Z6738,Z2663,Z2663⟩,⟨Z3689,(R (R (R Z7563 u46 46) u64 64) u110 110),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3884,(R (R Z7767 u64 64) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4974 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2016,(R Z5762 u109 109),Z2016,Z2016⟩,⟨(R u57 Z2926 57),(R Z7026 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u87 Z315 87),Z4306,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨Z1327,(R Z5127 u86 86),Z1327,Z1327⟩,⟨Z2196,(R (R Z6086 u46 46) u110 110),Z2196,Z2196⟩,⟨Z3211,Z7196,Z3211,Z3211⟩⟩,⟨⟨Z541,Z4666,Z541,Z541⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z5375,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2472,(R Z6497 u28 28),Z2472,Z2472⟩,⟨Z3489,Z7411,Z3489,Z3489⟩⟩,⟨⟨(R u32 Z770 32),(R Z4843 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u4 Z1825 4),Z5656,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6787,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3737,(R Z7641 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4028 u78 78),(R (R (R Z7814 u46 46) u64 64) u110 110),(R u4 Z154 4)⟩,⟨(R u87 Z1162 87),(R Z5006 u15 15),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2052,(R Z5795 u109 109),Z2052,Z2052⟩,⟨(R u121 Z2943 121),Z7070,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4414,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R u27 Z1367 27) u59 59),(R Z5148 u86 86),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2239,(R (R Z6218 u46 46) u110 110),Z2239,Z2239⟩,⟨(R (R Z3311 u120 120) u124 124),(R (R Z7245 u28 28) u111 111),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4739 u15 15) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z5417,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6562,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3575,Z7447,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z840 65),(R Z4863 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1862 68),Z5678,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),(R Z6829 u28 28),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3778,(R (R Z7686 u64 64) u111 111),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4090 u15 15) u109 109),(R Z7836 u64 64),(R u68 Z173 68)⟩,⟨(R u32 Z1196 32),(R (R Z5034 u15 15) u109 109),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2102 57),(R Z5830 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2979 121),(R (R Z7114 u46 46) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4526,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1478,(R Z5172 u86 86),Z1478,Z1478⟩,⟨Z2272,Z6322,Z2272,Z2272⟩,⟨Z3359,Z7295,Z3359,Z3359⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R (R Z4760 u78 78) u86 86) u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1736,Z5540,Z1736,Z1736⟩,⟨Z2607,Z6682,Z2607,Z2607⟩,⟨Z3635,(R (R Z7479 u46 46) u110 110),Z3635,Z3635⟩⟩,⟨⟨(R Z916 u86 86),(R Z4887 u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1937,(R Z5709 u109 109),Z1937,Z1937⟩,⟨(R u53 Z2759 53),(R Z6873 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3828,(R (R (R Z7708 u28 28) u46 46) u110 110),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R (R Z7744 u46 46) u110 110),(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),(R Z4940 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1986,Z5737,Z1986,Z1986⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R Z6978 u46 46) u110 110),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨Z249,(R Z4166 u86 86),Z249,Z249⟩,⟨(R Z1310 u28 28),(R Z5086 u86 86),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2178,Z6010,Z2178,Z2178⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7162 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z476,Z4613,Z476,Z476⟩,⟨(R u32 Z1513 32),(R Z5355 u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2407,(R Z6450 u28 28),Z2407,Z2407⟩,⟨Z3443,(R (R Z7366 u46 46) u110 110),Z3443,Z3443⟩⟩,⟨⟨Z739,(R Z4817 u78 78),Z739,Z739⟩,⟨Z1790,Z5566,Z1790,Z1790⟩,⟨(R u60 Z2668 60),(R Z6747 u64 64),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3710,(R (R (R Z7584 u28 28) u46 46) u110 110),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z3974 u15 15) u78 78),Z7789,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1087,(R Z4992 u15 15),Z1087,Z1087⟩,⟨Z2026,Z5768,Z2026,Z2026⟩,⟨(R u121 Z2930 121),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z322,Z4382,Z322,Z322⟩,⟨Z1335,(R Z5131 u86 86),Z1335,Z1335⟩,⟨(R Z2212 u59 59),(R Z6126 u28 28),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R (R Z3234 u59 59) u64 64),Z7200,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4676,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1557 32),Z5383,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6514 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3505,Z7428,Z3505,Z3505⟩⟩,⟨⟨(R u32 Z774 32),(R Z4849 u78 78),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u4 Z1833 4),Z5662,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),Z6791,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3753,(R (R Z7656 u46 46) u110 110),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4042 u78 78),(R Z7820 u111 111),(R u68 Z161 68)⟩,⟨(R u87 Z1166 87),(R (R Z5013 u15 15) u109 109),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2065,Z5802,Z2065,Z2065⟩,⟨(R u60 (R u57 Z2947 57) 60),Z7077,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u68 Z365 68),Z4470,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5156 u86 86),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2243,Z6246,Z2243,Z2243⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z7252,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z599,(R (R (R Z4743 u15 15) u78 78) u109 109),Z599,Z599⟩,⟨Z1659,(R Z5524 u109 109),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6634,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3593,Z7451,Z3593,Z3593⟩⟩,⟨⟨Z864,(R Z4869 u78 78),Z864,Z864⟩,⟨(R u53 Z1874 53),(R Z5682 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2745 117),(R (R (R Z6835 u28 28) u46 46) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3786,(R Z7691 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4101 u15 15),(R (R Z7841 u64 64) u111 111),(R u1 Z180 1)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5040 u15 15),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2123 121),Z5845,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3036 121),(R Z7119 u28 28),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4546,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1487,(R Z5178 u86 86),Z1487,Z1487⟩,⟨Z2281,Z6342,Z2281,Z2281⟩,⟨Z3382,Z7302,Z3382,Z3382⟩⟩,⟨⟨Z654,(R (R Z4766 u78 78) u86 86),Z654,Z654⟩,⟨Z1746,Z5544,Z1746,Z1746⟩,⟨Z2613,(R (R (R Z6697 u46 46) u64 64) u110 110),Z2613,Z2613⟩,⟨Z3645,(R (R Z7484 u46 46) u110 110),Z3645,Z3645⟩⟩,⟨⟨(R u87 Z950 87),(R Z4893 u78 78),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1951,Z5715,Z1951,Z1951⟩,⟨(R u53 Z2763 53),(R (R Z6879 u46 46) u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3832,(R (R (R Z7714 u28 28) u46 46) u110 110),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,(R Z7721 u28 28),(R u1 Z6 1)⟩,⟨(R u4 Z976 4),(R (R Z4907 u15 15) u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1966,Z5720,Z1966,Z1966⟩,⟨Z2806,Z6904,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z208 65),(R Z4118 u15 15),(R (R Z7847 u64 64) u111 111),(R u65 Z208 65)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5049 u15 15),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2140,Z5954,Z2140,Z2140⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),Z7131,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4552,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1499,(R Z5192 u86 86),Z1499,Z1499⟩,⟨(R Z2293 u124 124),Z6382,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3412,(R (R Z7328 u46 46) u110 110),Z3412,Z3412⟩⟩,⟨⟨Z663,(R Z4789 u78 78),Z663,Z663⟩,⟨Z1761,(R Z5551 u109 109),Z1761,Z1761⟩,⟨Z2644,Z6716,Z2644,Z2644⟩,⟨Z3675,(R (R Z7508 u46 46) u110 110),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R (R Z7755 u46 46) u110 110),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),(R Z4967 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2002,Z5752,Z2002,Z2002⟩,⟨(R (R u56 Z2880 56) u64 64),(R (R (R Z6988 u28 28) u46 46) u110 110),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4186 u86 86),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1315,(R Z5106 u86 86),Z1315,Z1315⟩,⟨Z2186,Z6034,Z2186,Z2186⟩,⟨Z3197,(R Z7170 u111 111),Z3197,Z3197⟩⟩,⟨⟨(R Z492 u78 78),(R Z4622 u109 109),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1518,Z5364,Z1518,Z1518⟩,⟨Z2418,Z6474,Z2418,Z2418⟩,⟨Z3456,Z7386,Z3456,Z3456⟩⟩,⟨⟨Z752,(R Z4824 u78 78),Z752,Z752⟩,⟨Z1813,Z5575,Z1813,Z1813⟩,⟨(R u60 (R u56 Z2684 56) 60),(R Z6768 u28 28),(R u60 (R u56 Z2684 56) 60),(R u60 (R u56 Z2684 56) 60)⟩,⟨Z3722,(R (R (R Z7629 u46 46) u64 64) u110 110),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4018 u78 78) u109 109),Z7801,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1100,(R Z4997 u15 15),Z1100,Z1100⟩,⟨Z2032,Z5778,Z2032,Z2032⟩,⟨(R u121 Z2936 121),Z7048,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4392 u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1340,(R Z5138 u86 86),Z1340,Z1340⟩,⟨Z2224,Z6174,Z2224,Z2224⟩,⟨Z3246,(R (R Z7234 u46 46) u110 110),Z3246,Z3246⟩⟩,⟨⟨(R u4 Z564 4),Z4702,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1595,(R Z5395 u109 109),Z1595,Z1595⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z6526 u28 28),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3563,(R Z7434 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4854 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u68 Z1848 68),Z5667,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2732 53),Z6819,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3760,(R Z7677 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4066 u15 15),(R (R (R Z7827 u46 46) u110 110) u111 111),(R u68 Z166 68)⟩,⟨(R u87 Z1176 87),(R (R Z5021 u15 15) u109 109),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z2081 u120 120),(R Z5817 u109 109),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2952 57),(R Z7084 u28 28),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4493,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1470,(R Z5163 u86 86),Z1470,Z1470⟩,⟨(R u60 Z2254 60),Z6286,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3337,(R Z7277 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4750 u15 15) u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1698 65),Z5531,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,(R (R Z6658 u46 46) u110 110),Z2581,Z2581⟩,⟨Z3614,(R Z7471 u111 111),Z3614,Z3614⟩⟩,⟨⟨Z894,(R (R Z4876 u78 78) u109 109),Z894,Z894⟩,⟨(R u117 Z1907 117),Z5692,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2752 117),(R Z6847 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3801,(R Z7697 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R Z7725 u28 28),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R (R Z4912 u15 15) u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1973,(R Z5726 u109 109),Z1973,Z1973⟩,⟨(R u53 Z2817 53),Z6934,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4134 u86 86),(R (R (R Z7851 u46 46) u64 64) u110 110),(R u65 Z218 65)⟩,⟨(R u121 Z1279 121),(R Z5076 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2159 u46 46),Z5974,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7141 u46 46) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z447,Z4586,Z447,Z447⟩,⟨(R u32 Z1503 32),(R Z5332 u109 109),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2319 u46 46),(R Z6406 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3418,(R Z7342 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R Z675 u46 46),(R Z4793 u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1765,Z5557,Z1765,Z1765⟩,⟨Z2649,Z6733,Z2649,Z2649⟩,⟨Z3683,(R Z7520 u28 28),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3881,(R (R (R Z7763 u46 46) u110 110) u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z4971 u15 15) u109 109),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2009,Z5759,Z2009,Z2009⟩,⟨(R (R u56 Z2885 56) u64 64),(R (R Z7018 u46 46) u110 110),(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4282 u109 109),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1322,(R Z5110 u86 86),Z1322,Z1322⟩,⟨Z2190,(R Z6058 u28 28),Z2190,Z2190⟩,⟨(R Z3207 u110 110),Z7190,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z526,(R Z4644 u109 109),Z526,Z526⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),Z5372,(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2459,(R Z6493 u28 28),Z2459,Z2459⟩,⟨Z3472,(R (R Z7393 u46 46) u110 110),Z3472,Z3472⟩⟩,⟨⟨(R Z756 u111 111),(R Z4840 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1817,Z5586,Z1817,Z1817⟩,⟨(R Z2715 u120 120),Z6781,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3730,(R Z7638 u28 28),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4025 u78 78),Z7810,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1158 87),(R Z5003 u15 15),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u56 Z2044 56),(R Z5790 u109 109),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2940 121),Z7058,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4400,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z5143 u86 86),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R Z2236 u111 111),Z6206,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3261 u111 111),(R Z7242 u28 28),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4733 u15 15) u78 78) u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1609 32),Z5402,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2505 u111 111),Z6546,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3570,(R (R Z7441 u28 28) u111 111),Z3570,Z3570⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z4860 u78 78) u109 109),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u68 Z1857 68),Z5673,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),(R Z6826 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3764,(R (R (R Z7682 u46 46) u110 110) u111 111),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4082 u15 15),(R (R Z7833 u46 46) u110 110),(R u68 Z170 68)⟩,⟨(R u87 Z1180 87),(R Z5027 u15 15),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u57 Z2089 57),(R Z5823 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2956 57),(R Z7094 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z387,Z4520,Z387,Z387⟩,⟨Z1474,(R (R Z5167 u86 86) u109 109),Z1474,Z1474⟩,⟨Z2264,(R Z6306 u28 28),Z2264,Z2264⟩,⟨Z3352,(R Z7286 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4757 u78 78) u86 86),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1712,Z5535,Z1712,Z1712⟩,⟨Z2602,(R Z6670 u64 64),Z2602,Z2602⟩,⟨Z3619,(R Z7476 u111 111),Z3619,Z3619⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z4882 u78 78) u109 109),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1924,Z5700,Z1924,Z1924⟩,⟨(R u56 (R u53 Z2756 53) 56),(R (R Z6865 u46 46) u110 110),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,⟨Z3823,(R (R Z7702 u28 28) u111 111),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R (R (R (R Z7729 u28 28) u46 46) u64 64) u110 110),(R u65 Z23 65)⟩,⟨(R u68 Z1006 68),(R (R Z4916 u15 15) u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1977,Z5732,Z1977,Z1977⟩,⟨(R u117 Z2844 117),(R Z6945 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z242,(R Z4148 u86 86),Z242,Z242⟩,⟨Z1294,(R (R Z5080 u86 86) u109 109),Z1294,Z1294⟩,⟨Z2171,Z5994,Z2171,Z2171⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7156,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z462,Z4601,Z462,Z462⟩,⟨Z1510,Z5352,Z1510,Z1510⟩,⟨Z2403,(R (R Z6434 u46 46) u110 110),Z2403,Z2403⟩,⟨Z3427,(R (R (R Z7349 u28 28) u46 46) u110 110),Z3427,Z3427⟩⟩,⟨⟨Z734,(R Z4814 u78 78),Z734,Z734⟩,⟨Z1787,(R Z5561 u109 109),Z1787,Z1787⟩,⟨Z2665,Z6742,Z2665,Z2665⟩,⟨Z3696,(R (R Z7565 u64 64) u111 111),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3885,Z7782,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1077,(R Z4977 u15 15),Z1077,Z1077⟩,⟨Z2022,(R Z5763 u109 109),Z2022,Z2022⟩,⟨(R u57 Z2927 57),(R Z7028 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z316,Z4310,Z316,Z316⟩,⟨Z1328,(R Z5128 u86 86),Z1328,Z1328⟩,⟨Z2198,Z6094,Z2198,Z2198⟩,⟨Z3231,Z7197,Z3231,Z3231⟩⟩,⟨⟨(R Z543 u91 91),Z4672,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z5376,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6498 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3495,(R Z7422 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z771,(R Z4844 u78 78),Z771,Z771⟩,⟨(R u4 Z1827 4),Z5657,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2721 53),Z6788,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3738,(R (R Z7642 u28 28) u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4029 u78 78),(R (R Z7816 u64 64) u111 111),(R u4 Z156 4)⟩,⟨(R u87 Z1163 87),(R Z5010 u15 15),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2058,Z5797,Z2058,Z2058⟩,⟨(R u121 Z2944 121),(R Z7071 u28 28),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4416,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5149 u86 86) u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2240 u111 111),(R Z6222 u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7246 u28 28),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4740 u15 15) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z5521,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6578,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3579,Z7448,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z843 65),(R Z4866 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1863 68),Z5679,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),(R Z6830 u28 28),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3780,(R Z7688 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4092 u15 15) u109 109),(R (R (R Z7837 u46 46) u110 110) u111 111),(R u68 Z174 68)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R Z5035 u15 15) u109 109),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨(R u121 Z2112 121),(R Z5837 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2980 121),Z7116,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4530,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1479,(R Z5173 u86 86),Z1479,Z1479⟩,⟨Z2273,Z6326,Z2273,Z2273⟩,⟨Z3373,(R Z7296 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4761 u78 78) u86 86),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1738,Z5541,Z1738,Z1738⟩,⟨Z2608,(R Z6685 u64 64),Z2608,Z2608⟩,⟨Z3641,(R Z7480 u111 111),Z3641,Z3641⟩⟩,⟨⟨Z917,(R Z4888 u78 78),Z917,Z917⟩,⟨(R Z1945 u46 46),Z5710,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2760 53),(R (R Z6874 u46 46) u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3829,(R (R Z7711 u28 28) u64 64),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,Z7749,(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),(R Z4942 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1995,Z5738,Z1995,Z1995⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z6981 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨Z250,(R Z4168 u86 86),Z250,Z250⟩,⟨(R Z1311 u28 28),(R Z5087 u86 86),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2182,(R (R Z6014 u46 46) u110 110),Z2182,Z2182⟩,⟨(R Z3180 u64 64),(R (R Z7163 u46 46) u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z482,Z4614,Z482,Z482⟩,⟨(R u32 Z1514 32),Z5356,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2409,Z6454,Z2409,Z2409⟩,⟨Z3445,(R (R Z7373 u46 46) u110 110),Z3445,Z3445⟩⟩,⟨⟨Z742,(R (R Z4818 u78 78) u109 109),Z742,Z742⟩,⟨Z1796,Z5567,Z1796,Z1796⟩,⟨Z2670,Z6752,Z2670,Z2670⟩,⟨Z3712,(R Z7586 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3976 u15 15) u78 78),(R (R (R Z7791 u46 46) u110 110) u111 111),Z88⟩,⟨Z1088,(R Z4993 u15 15),Z1088,Z1088⟩,⟨(R Z2027 u111 111),Z5769,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2932 121),(R (R Z7035 u64 64) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u87 Z323 87),Z4384,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1336,(R Z5132 u86 86),Z1336,Z1336⟩,⟨(R Z2213 u59 59),Z6142,(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨(R Z3235 u64 64),(R Z7201 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4686,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z5388,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2497,(R Z6515 u28 28),Z2497,Z2497⟩,⟨Z3527,Z7429,Z3527,Z3527⟩⟩,⟨⟨(R u32 Z778 32),(R Z4850 u78 78),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u4 Z1834 4),Z5663,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),(R Z6792 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3756,(R (R Z7663 u46 46) u110 110),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4048 u78 78),Z7821,(R u68 Z162 68)⟩,⟨(R u87 Z1167 87),(R Z5014 u15 15),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2071,Z5805,Z2071,Z2071⟩,⟨(R u60 (R u57 Z2948 57) 60),(R (R Z7078 u46 46) u110 110),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u68 Z366 68),Z4478,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5157 u86 86) u109 109),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u60 Z2245 60),(R Z6250 u28 28),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R Z7253 u46 46) u110 110),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z605,(R (R Z4744 u15 15) u78 78),Z605,Z605⟩,⟨(R u1 Z1663 1),Z5525,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6638 u46 46) u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3594,Z7456,Z3594,Z3594⟩⟩,⟨⟨Z882,(R Z4870 u78 78),Z882,Z882⟩,⟨(R u53 Z1879 53),(R Z5685 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2747 117),(R (R Z6838 u28 28) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3787,(R Z7692 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4102 u15 15),(R Z7842 u64 64),(R u1 Z186 1)⟩,⟨Z1235,(R Z5041 u15 15),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z5852,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3037 121),(R Z7122 u28 28),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4548,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1495,(R Z5181 u86 86),Z1495,Z1495⟩,⟨(R Z2289 u124 124),(R Z6346 u64 64),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3384,(R (R Z7303 u46 46) u110 110),Z3384,Z3384⟩⟩,⟨⟨Z655,(R (R Z4767 u78 78) u86 86),Z655,Z655⟩,⟨Z1749,Z5545,Z1749,Z1749⟩,⟨Z2623,(R (R (R Z6698 u46 46) u64 64) u110 110),Z2623,Z2623⟩,⟨Z3647,(R (R (R Z7485 u46 46) u64 64) u110 110),Z3647,Z3647⟩⟩,⟨⟨(R u87 Z956 87),(R Z4896 u78 78),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1954,Z5716,Z1954,Z1954⟩,⟨(R u117 Z2784 117),(R (R (R Z6880 u46 46) u64 64) u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3833,(R (R Z7715 u28 28) u111 111),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3841,(R (R Z7722 u28 28) u64 64),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),(R (R Z4909 u15 15) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1969,Z5723,Z1969,Z1969⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z6914 u111 111),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4120 u15 15),(R Z7848 u64 64),(R u65 Z212 65)⟩,⟨(R u121 Z1268 121),(R Z5050 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2145,Z5958,Z2145,Z2145⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R Z7133 u46 46) u110 110),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4566,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1500,Z5328,Z1500,Z1500⟩,⟨(R Z2294 u124 124),(R (R Z6386 u46 46) u110 110),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3413,Z7333,Z3413,Z3413⟩⟩,⟨⟨Z664,(R Z4790 u78 78),Z664,Z664⟩,⟨Z1762,Z5552,Z1762,Z1762⟩,⟨Z2646,Z6719,Z2646,Z2646⟩,⟨Z3677,(R Z7512 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,Z7757,(R u65 Z33 65)⟩,⟨(R u53 Z1041 53),(R Z4968 u15 15),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2003,(R Z5753 u109 109),Z2003,Z2003⟩,⟨(R (R u56 Z2881 56) u64 64),(R (R Z6989 u28 28) u111 111),(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4188 u86 86),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1317,(R (R Z5107 u86 86) u109 109),Z1317,Z1317⟩,⟨(R Z2187 u110 110),Z6042,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3199,(R (R Z7171 u64 64) u111 111),Z3199,Z3199⟩⟩,⟨⟨Z493,(R Z4626 u109 109),Z493,Z493⟩,⟨Z1519,(R Z5365 u109 109),Z1519,Z1519⟩,⟨(R Z2425 u15 15),(R (R Z6478 u46 46) u110 110),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3469,(R Z7387 u64 64),Z3469,Z3469⟩⟩,⟨⟨(R Z753 u111 111),(R Z4825 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1814,Z5576,Z1814,Z1814⟩,⟨Z2696,Z6769,Z2696,Z2696⟩,⟨Z3725,(R Z7633 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4020 u78 78) u109 109),Z7803,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1101,(R Z5000 u15 15),Z1101,Z1101⟩,⟨(R u56 Z2033 56),Z5781,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u121 Z2937 121),(R (R Z7049 u46 46) u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4394,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u27 Z1352 27),(R Z5139 u86 86),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2225,Z6182,Z2225,Z2225⟩,⟨(R Z3258 u111 111),(R Z7237 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u68 Z574 68),Z4705,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u87 Z1599 87),(R Z5396 u109 109),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R (R Z2502 u110 110) u111 111),(R (R Z6529 u28 28) u64 64),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3564,(R Z7435 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z806 u78 78),(R Z4857 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u68 Z1851 68),Z5670,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),Z6822,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3761,(R (R Z7678 u46 46) u110 110),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4068 u15 15),(R (R (R Z7829 u46 46) u64 64) u110 110),(R u68 Z167 68)⟩,⟨(R u87 Z1177 87),(R Z5022 u15 15),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2082 u120 120),(R Z5818 u109 109),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2953 57),Z7085,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4506,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1471,(R Z5164 u86 86),Z1471,Z1471⟩,⟨(R u60 Z2258 60),Z6294,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3339,(R (R Z7279 u46 46) u110 110),Z3339,Z3339⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4752 u78 78) u86 86),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1700 65),Z5532,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2582,(R Z6662 u111 111),Z2582,Z2582⟩,⟨Z3615,Z7472,Z3615,Z3615⟩⟩,⟨⟨Z899,(R (R Z4877 u78 78) u109 109),Z899,Z899⟩,⟨(R u117 Z1909 117),Z5693,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2753,(R (R Z6852 u46 46) u110 110),Z2753,Z2753⟩,⟨Z3803,(R Z7699 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R (R Z7726 u28 28) u64 64),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4913 u15 15) u86 86) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1974 u110 110),(R Z5727 u109 109),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2818 53),(R Z6935 u28 28),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4135 u86 86),(R (R Z7852 u64 64) u111 111),(R u65 Z219 65)⟩,⟨(R u121 Z1280 121),(R Z5077 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2161 u46 46),Z5978,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7148 u46 46) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z453,(R Z4590 u109 109),Z453,Z453⟩,⟨(R u32 Z1504 32),Z5333,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2320 u46 46),Z6422,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3422,(R Z7343 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z677 u46 46),(R Z4794 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1771,Z5558,Z1771,Z1771⟩,⟨Z2660,Z6734,Z2660,Z2660⟩,⟨Z3684,(R (R Z7521 u28 28) u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3882,(R (R Z7764 u46 46) u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z4972 u15 15),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2010,Z5760,Z2010,Z2010⟩,⟨(R u57 Z2916 57),(R Z7021 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z4290,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1325,(R Z5113 u86 86),Z1325,Z1325⟩,⟨Z2193,Z6078,Z2193,Z2193⟩,⟨(R Z3208 u110 110),(R Z7191 u28 28),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z532,Z4650,Z532,Z532⟩,⟨(R (R Z1548 u86 86) u96 96),Z5373,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2461,(R Z6494 u28 28),Z2461,Z2461⟩,⟨Z3475,(R (R (R Z7394 u46 46) u64 64) u110 110),Z3475,Z3475⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4841 u78 78) u109 109),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1818,Z5653,Z1818,Z1818⟩,⟨(R Z2716 u124 124),(R Z6782 u28 28),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3733,(R (R (R Z7639 u28 28) u46 46) u110 110),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4026 u78 78),(R (R (R Z7812 u46 46) u110 110) u111 111),(R u4 Z148 4)⟩,⟨(R u87 Z1160 87),(R (R Z5004 u15 15) u109 109),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u56 Z2047 56),(R Z5791 u109 109),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2941 121),(R (R Z7064 u46 46) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4401,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z5146 u86 86),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨(R Z2237 u111 111),Z6210,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3263 u111 111),(R Z7243 u28 28),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4735 u15 15) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1614 32),Z5407,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2506 u110 110),Z6550,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3572,(R Z7442 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4861 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u68 Z1859 68),Z5674,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),Z6827,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3775,(R (R Z7683 u46 46) u110 110),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4086 u15 15),(R Z7834 u111 111),(R u68 Z171 68)⟩,⟨(R u87 Z1181 87),(R Z5028 u15 15),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u57 Z2095 57),(R Z5826 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2977 121),(R (R Z7103 u46 46) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4522 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1475,(R (R Z5170 u86 86) u109 109),Z1475,Z1475⟩,⟨Z2269,Z6314,Z2269,Z2269⟩,⟨Z3353,(R (R (R Z7289 u46 46) u64 64) u110 110),Z3353,Z3353⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4758 u78 78) u86 86),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1729,Z5536,Z1729,Z1729⟩,⟨Z2605,(R (R Z6674 u46 46) u110 110),Z2605,Z2605⟩,⟨Z3620,Z7477,Z3620,Z3620⟩⟩,⟨⟨Z914,(R Z4883 u78 78),Z914,Z914⟩,⟨Z1928,Z5707,Z1928,Z1928⟩,⟨(R u56 (R u53 Z2757 53) 56),(R (R Z6870 u46 46) u110 110),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,⟨Z3826,(R Z7703 u28 28),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R (R (R Z7731 u28 28) u64 64) u111 111),(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),(R (R Z4919 u15 15) u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1982,Z5733,Z1982,Z1982⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z6970 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z243,(R (R Z4158 u86 86) u109 109),Z243,Z243⟩,⟨Z1296,(R Z5081 u86 86),Z1296,Z1296⟩,⟨Z2176,Z6002,Z2176,Z2176⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7159 u46 46) u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z464,Z4603,Z464,Z464⟩,⟨(R u32 Z1511 32),Z5353,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2404,Z6442,Z2404,Z2404⟩,⟨Z3430,(R (R Z7352 u28 28) u64 64),Z3430,Z3430⟩⟩,⟨⟨Z736,(R Z4815 u78 78),Z736,Z736⟩,⟨Z1788,(R Z5564 u109 109),Z1788,Z1788⟩,⟨Z2666,(R (R Z6744 u46 46) u110 110),Z2666,Z2666⟩,⟨Z3707,(R Z7567 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3886,(R (R Z7783 u46 46) u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1082,(R Z4978 u15 15),Z1082,Z1082⟩,⟨(R Z2024 u111 111),(R Z5766 u109 109),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2928 57),(R Z7030 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u87 Z317 87),Z4376,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1330,(R Z5129 u86 86),Z1330,Z1330⟩,⟨Z2207,Z6106,Z2207,Z2207⟩,⟨(R (R Z3232 u59 59) u64 64),(R (R Z7198 u46 46) u110 110),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R Z544 u91 91),Z4673,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1553,Z5381,Z1553,Z1553⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6510 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3498,(R Z7423 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u32 Z772 32),(R Z4847 u78 78),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u4 Z1828 4),Z5658,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2722 53),(R (R Z6789 u46 46) u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3739,(R (R Z7648 u46 46) u110 110),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4031 u78 78),(R Z7817 u64 64),(R u4 Z158 4)⟩,⟨(R u87 Z1164 87),(R Z5011 u15 15),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2060,Z5800,Z2060,Z2060⟩,⟨(R u121 Z2945 121),Z7072,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4418,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5150 u86 86),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R Z2241 u111 111),Z6226,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3313 u96 96) u124 124),(R (R Z7247 u28 28) u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4741 u15 15) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5522,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6614 u46 46) u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3589,(R (R Z7449 u46 46) u110 110),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z851 65),(R Z4867 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1864 68),(R Z5680 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2743 117),(R Z6831 u28 28),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3783,(R Z7689 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z175,(R Z4094 u15 15),(R (R Z7838 u46 46) u110 110),Z175⟩,⟨(R u56 (R u32 Z1200 32) 56),(R Z5036 u15 15),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨(R u121 Z2117 121),Z5838,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2981 121),(R Z7117 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4533,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1481,(R Z5176 u86 86),Z1481,Z1481⟩,⟨Z2275,(R (R Z6334 u46 46) u110 110),Z2275,Z2275⟩,⟨Z3375,Z7297,Z3375,Z3375⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4762 u78 78) u86 86),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1743,Z5542,Z1743,Z1743⟩,⟨Z2610,(R (R (R Z6690 u46 46) u110 110) u111 111),Z2610,Z2610⟩,⟨Z3642,(R Z7482 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u27 Z926 27),(R Z4889 u78 78),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R Z1948 u46 46),Z5711,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2761 53),(R Z6877 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3830,(R Z7712 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3874,(R Z7751 u111 111),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R Z4943 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1998,Z5741,Z1998,Z1998⟩,⟨(R u56 Z2869 56),(R Z6982 u28 28),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z254,(R Z4169 u86 86),Z254,Z254⟩,⟨(R Z1312 u28 28),(R Z5103 u86 86),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2183 u110 110),(R Z6018 u111 111),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R (R Z7167 u46 46) u110 110) u111 111),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z487 u78 78),Z4615,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1515 32),Z5357,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2412,Z6462,Z2412,Z2412⟩,⟨Z3451,(R (R Z7379 u46 46) u110 110),Z3451,Z3451⟩⟩,⟨⟨Z743,(R Z4819 u78 78),Z743,Z743⟩,⟨Z1802,Z5570,Z1802,Z1802⟩,⟨(R u60 (R u56 Z2671 56) 60),(R (R Z6760 u46 46) u110 110),(R u60 (R u56 Z2671 56) 60),(R u60 (R u56 Z2671 56) 60)⟩,⟨Z3713,(R (R Z7587 u28 28) u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z3977 u78 78) u86 86),(R (R Z7792 u46 46) u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1093,(R (R Z4994 u15 15) u109 109),Z1093,Z1093⟩,⟨(R Z2028 u111 111),Z5773,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2933 121),(R Z7036 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u87 Z327 87),Z4386,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨Z1337,(R Z5133 u86 86),Z1337,Z1337⟩,⟨(R Z2215 u59 59),Z6146,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R Z3237 u59 59),(R Z7204 u28 28),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨(R u4 Z555 4),Z4690,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u27 Z1566 27),Z5389,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2498,(R (R (R Z6517 u28 28) u46 46) u110 110),Z2498,Z2498⟩,⟨Z3530,(R (R Z7430 u46 46) u110 110),Z3530,Z3530⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4851 u78 78) u109 109),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1836 4),(R Z5664 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2728 53),(R Z6795 u28 28),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3757,(R Z7672 u64 64),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4049 u15 15) u86 86),(R Z7822 u64 64),(R u68 Z163 68)⟩,⟨(R u87 Z1169 87),(R Z5015 u15 15),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R Z2077 u120 120),Z5806,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z7079 u111 111),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4482 u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5158 u86 86),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u60 Z2248 60),Z6270,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3319,(R Z7254 u111 111),Z3319,Z3319⟩⟩,⟨⟨Z609,(R (R Z4745 u15 15) u78 78),Z609,Z609⟩,⟨(R u65 Z1689 65),Z5526,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6642 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3595,(R (R Z7457 u46 46) u110 110),Z3595,Z3595⟩⟩,⟨⟨Z885,(R Z4871 u78 78),Z885,Z885⟩,⟨(R u53 Z1885 53),(R Z5686 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2748 117),Z6842,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3789,(R (R (R Z7693 u28 28) u46 46) u110 110),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4104 u15 15),(R (R (R Z7843 u46 46) u110 110) u111 111),(R u65 Z202 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5042 u15 15),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2131 u109 109),Z5855,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3039 121),(R (R (R Z7124 u28 28) u46 46) u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4549,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1496,(R Z5182 u86 86),Z1496,Z1496⟩,⟨Z2290,Z6350,Z2290,Z2290⟩,⟨Z3385,(R Z7304 u111 111),Z3385,Z3385⟩⟩,⟨⟨Z657,(R Z4785 u78 78),Z657,Z657⟩,⟨Z1750,Z5546,Z1750,Z1750⟩,⟨(R Z2634 u59 59),(R (R (R Z6700 u46 46) u64 64) u110 110),(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3651,(R (R Z7487 u64 64) u111 111),Z3651,Z3651⟩⟩,⟨⟨(R Z967 u91 91),(R Z4897 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1957,(R Z5717 u109 109),Z1957,Z1957⟩,⟨(R u117 Z2785 117),(R (R Z6882 u64 64) u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3835,(R Z7718 u28 28),Z3835,Z3835⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36471 ok36471)
