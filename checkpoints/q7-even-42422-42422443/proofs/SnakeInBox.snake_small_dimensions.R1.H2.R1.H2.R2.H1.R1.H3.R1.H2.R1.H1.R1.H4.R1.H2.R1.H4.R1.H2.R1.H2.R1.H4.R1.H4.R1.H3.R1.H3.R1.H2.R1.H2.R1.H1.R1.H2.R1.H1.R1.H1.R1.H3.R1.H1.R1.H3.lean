import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s30841 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 102265185689658) (lf 140750642544708) (lf 90119)) (node (lf 15100813471) (lf 1135033560538775654) (lf 15100813471) (lf 15100813471)) (node (lf 121509793800333) (lf 1008923970718318676) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007219) (lf 1153009475066789902) (lf 2007219) (lf 2007219))) (node (node (lf 1138699) (lf 1026919677798285319) (lf 1138699) (lf 1138699)) (node (lf 90673421184014633310388236) (lf 1144052852273938476) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 53332287348809) (lf 138003608600588) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153061709118423230) (lf 846767999477399574) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 10403111059) (lf 139646903238740) (lf 10403111059) (lf 10403111059)) (node (lf 104465551376534) (lf 8412634130898297126964) (lf 104465551376534) (lf 104465551376534)) (node (lf 141302345490653) (lf 124805576458276) (lf 141302345490653) (lf 141302345490653)) (node (lf 3162407) (lf 140752387833888) (lf 3162407) (lf 3162407))) (node (node (lf 102815008776331) (lf 138549069316142) (lf 102815008776331) (lf 102815008776331)) (node (lf 125907840344261) (lf 8486484160886587736122) (lf 125907840344261) (lf 125907840344261)) (node (lf 109412288176133264657432618) (lf 140752723689542) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3391835) (lf 1153025970560024632) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597575) (lf 8925855788) (lf 140752254074968) (lf 1597575)) (node (lf 55528894308389) (lf 918836583665713196) (lf 55528894308389) (lf 55528894308389)) (node (lf 12396644407632368042000) (lf 1144052852273938516) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007269) (lf 999903580410855438) (lf 2007269) (lf 2007269))) (node (node (lf 1155085) (lf 102263641767994) (lf 1155085) (lf 1155085)) (node (lf 3557187619) (lf 1035930175722176558) (lf 3557187619) (lf 3557187619)) (node (lf 1558312547386998810) (lf 1022435872601735188) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3482023) (lf 1153030366324899862) (lf 3482023) (lf 3482023))) (node (node (lf 1237015) (lf 1144034161180262490) (lf 1237015) (lf 1237015)) (node (lf 105016045559987) (lf 1144013269855010868) (lf 105016045559987) (lf 105016045559987)) (node (lf 141302345375905) (lf 1022425978875985968) (lf 141302345375905) (lf 141302345375905)) (node (lf 3424565) (lf 990899681167441956) (lf 3424565) (lf 3424565))) (node (node (lf 10805747853) (lf 963872585442574394) (lf 10805747853) (lf 10805747853)) (node (lf 8486466154191170060422) (lf 1144026463994495052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501029) (lf 17181728988) (lf 8389501029) (lf 8389501029)) (node (lf 3539301) (lf 107764756840516) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1613957) (lf 126452897726508) (lf 1613957) (lf 1613957)) (node (lf 10847144907794660253702) (lf 1135019264605519916) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 981902380672499858) (lf 9298185953719744233562) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17181638840) (lf 990874391325884436) (lf 17181638840) (lf 17181638840))) (node (node (lf 86871016292486) (lf 1026932874152804428) (lf 86871016292486) (lf 86871016292486)) (node (lf 64325255864341) (lf 123151745450030) (lf 64325255864341) (lf 64325255864341)) (node (lf 139103053766861) (lf 1022405086678351898) (lf 139103053766861) (lf 139103053766861)) (node (lf 3162383) (lf 140752253567002) (lf 3162383) (lf 3162383))) (node (node (lf 5972893717) (lf 1144039658134208519) (lf 5972893717) (lf 5972893717)) (node (lf 8523341883) (lf 9372080995515052818484) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076771388835266596) (lf 138003474743352) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227973) (lf 1153025969352065062) (lf 3227973) (lf 3227973))) (node (node (lf 88521357615255) (lf 10603888718) (lf 88521357615255) (lf 88521357615255)) (node (lf 14564270279) (lf 8412724216084984234060) (lf 14564270279) (lf 14564270279)) (node (lf 8523735119) (lf 7674566187574735667212) (lf 8523735119) (lf 8523735119)) (node (lf 3473779) (lf 14765490280) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1106053) (lf 117656804573230) (lf 1106053) (lf 1106053)) (node (lf 11879653543) (lf 981902372551442476) (lf 11879653543) (lf 11879653543)) (node (lf 122610110882003) (lf 1022398488668962828) (lf 122610110882003) (lf 122610110882003)) (node (lf 141304224522429) (lf 855787293226024980) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10805715085) (lf 138547525812302) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759972) (lf 1144037459110920238) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202699612319) (lf 1022431475360464928) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326231) (lf 972880884343177248) (lf 3326231) (lf 3326231))) (node (node (lf 50031738707979) (lf 119857371365420) (lf 50031738707979) (lf 50031738707979)) (node (lf 4765294659) (lf 1135009369000886330) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 1022424880303865918) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244369) (lf 999903582692556848) (lf 3244369) (lf 3244369))) (node (node (lf 105014031999119) (lf 1026938373388664918) (lf 105014031999119) (lf 105014031999119)) (node (lf 14698504387) (lf 1144031961552699470) (lf 14698504387) (lf 14698504387)) (node (lf 140753461969072) (lf 999903580276637708) (lf 140753461969072) (lf 140753461969072)) (node (lf 3408255) (lf 140752253861950) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548875) (lf 10604306510) (lf 990910678565584966) (lf 548875)) (node (lf 1335331) (lf 5234868268) (lf 1335331) (lf 1335331)) (node (lf 8707800064226900869260) (lf 1008926169741606996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859795) (lf 846767998940528654) (lf 1859795) (lf 1859795))) (node (node (lf 2885804043) (lf 1135006071070359604) (lf 2885804043) (lf 2885804043)) (node (lf 26941189316623) (lf 981883680853491758) (lf 26941189316623) (lf 26941189316623)) (node (lf 12691760790363645214744) (lf 124807187382286) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2105599) (lf 1153018271696814102) (lf 2105599) (lf 2105599))) (node (node (lf 14161240211) (lf 1026938371845161046) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 98961684283444) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490641) (lf 1022424878693253158) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309863) (lf 7305703376888051138596) (lf 3309863) (lf 3309863))) (node (node (lf 120409073868939) (lf 98966650339380) (lf 120409073868939) (lf 120409073868939)) (node (lf 1026932878448541828) (lf 8486511182484352008250) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941707) (lf 138003609157712) (lf 1941707) (lf 1941707)) (node (lf 3539291) (lf 120958627938360) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335443) (lf 112159112134700) (lf 17181688028) (lf 1335443)) (node (lf 99517145063587) (lf 1008908577555300396) (lf 99517145063587) (lf 99517145063587)) (node (lf 15101206729) (lf 9298167937122211463254) (lf 15101206729) (lf 15101206729)) (node (lf 16443547829) (lf 1153030365788028942) (lf 16443547829) (lf 16443547829))) (node (node (lf 9887797121270329483268) (lf 1008908580172857402) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1482931) (lf 963882476215304238) (lf 1482931) (lf 1482931)) (node (lf 122610379350171) (lf 124804502716436) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178761) (lf 122055857864726) (lf 3178761) (lf 3178761))) (node (node (lf 10671562903) (lf 1135030259721961477) (lf 10671562903) (lf 10671562903)) (node (lf 105015911211163) (lf 9371909858729212428340) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 124809469362224) (lf 1859683) (lf 1859683)) (node (lf 3309881) (lf 972867686445547556) (lf 3309881) (lf 3309881))) (node (node (lf 14832377997) (lf 1035930179480633402) (lf 14832377997) (lf 14832377997)) (node (lf 4899528773) (lf 1026932871938080844) (lf 4899528773) (lf 4899528773)) (node (lf 8389500973) (lf 17181728872) (lf 8389500973) (lf 8389500973)) (node (lf 3309929) (lf 122059079778374) (lf 3309929) (lf 3309929)))) (node (node (node (lf 319495) (lf 139646903238700) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 119852807864364) (lf 1384489) (lf 1384489)) (node (lf 12544308436063486623812) (lf 9372081016405773746266) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007675) (lf 7674566191972782178324) (lf 1007675) (lf 1007675))) (node (node (lf 3288473615) (lf 1135019265344110668) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447603) (lf 981902372551442478) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101305037) (lf 124809334964250) (lf 15101305037) (lf 15101305037)) (node (lf 3293455) (lf 7674638256163890004000) (lf 3293455) (lf 3293455))) (node (node (lf 10268893333) (lf 1135033558995271782) (lf 10268893333) (lf 10268893333)) (node (lf 17114325179) (lf 8043699252721969889338) (lf 17114325179) (lf 17114325179)) (node (lf 1062975421309026468) (lf 140752723574840) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260743) (lf 140752253665318) (lf 3260743) (lf 3260743))) (node (node (lf 88521357582479) (lf 125354929586254) (lf 88521357582479) (lf 88521357582479)) (node (lf 972891882211819716) (lf 9298185946023162839116) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2089199) (lf 7305649320498383061004) (lf 2089199) (lf 2089199)) (node (lf 3449251) (lf 17181409384) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1646727) (lf 126452763508782) (lf 1646727) (lf 1646727)) (node (lf 12416589993) (lf 1144031961552699436) (lf 12416589993) (lf 12416589993)) (node (lf 122610110881943) (lf 1022407284762116108) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445872513900345000124) (lf 140750106034196) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14027071633) (lf 117656804573268) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424645268) (lf 1135033558256893998) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9371954918371161194654) (lf 138003608764448) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3277083) (lf 7969849211738563002400) (lf 3277083) (lf 3277083))) (node (node (lf 1270064576834265098) (lf 138549069316140) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 13624729795) (lf 1008908577555513402) (lf 13624729795) (lf 13624729795)) (node (lf 1621353596925313064) (lf 1022431477776384068) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3473749) (lf 1153030368069730352) (lf 3473749) (lf 3473749))) (node (node (lf 7010483411371519295630) (lf 1008926173902405722) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 42336231399437) (lf 1135026961187029070) (lf 42336231399437) (lf 42336231399437)) (node (lf 958547) (lf 122060555780108) (lf 958547) (lf 958547)) (node (lf 3539327) (lf 999907982081310788) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 123155906617440) (lf 140752388145222) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 123151745138732) (lf 3422871587) (lf 3422871587)) (node (lf 44535523106831) (lf 1144034160575987796) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007157) (lf 1153018271159943182) (lf 2007157) (lf 2007157))) (node (node (lf 11476770955) (lf 1144013269854748679) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 1144013269854748718) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564384969) (lf 138003608616974) (lf 14564384969) (lf 14564384969)) (node (lf 17249050849) (lf 120958896750614) (lf 17249050849) (lf 17249050849))) (node (node (lf 46732801155093) (lf 1008926172358901850) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622761) (lf 1135006070466002996) (lf 12416622761) (lf 12416622761)) (node (lf 141302345474265) (lf 124809335062566) (lf 141302345474265) (lf 141302345474265)) (node (lf 3457325) (lf 846777896021721124) (lf 3457325) (lf 3457325))) (node (node (lf 12684894363) (lf 1008905283181477940) (lf 12684894363) (lf 12684894363)) (node (lf 56630687948871) (lf 9298185936127558189114) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958091) (lf 124809335472216) (lf 1958091) (lf 1958091)) (node (lf 3440993) (lf 936853188714823742) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1089541) (lf 9060384812) (lf 1089541) (lf 1089541)) (node (lf 1026913085091496068) (lf 1144016568389681196) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5839167571) (lf 9371972927815693402198) (lf 5839167571) (lf 5839167571)) (node (lf 17248985305) (lf 1153040261392826382) (lf 17248985305) (lf 17248985305))) (node (node (lf 1171471) (lf 1135009369739460666) (lf 1171471) (lf 1171471)) (node (lf 1532083) (lf 1144026463994478638) (lf 1532083) (lf 1532083)) (node (lf 120410684874907) (lf 124807187447830) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293449) (lf 1153018271965249562) (lf 3293449) (lf 3293449))) (node (node (lf 14429708439) (lf 1144037459580928096) (lf 14429708439) (lf 14429708439)) (node (lf 9224218816401005428890) (lf 9298140896832749518900) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876195) (lf 140749300523056) (lf 1876195) (lf 1876195)) (node (lf 3473723) (lf 846773498109362214) (lf 3473723) (lf 3473723))) (node (node (lf 14832607381) (lf 112160789921868) (lf 14832607381) (lf 14832607381)) (node (lf 5436416069) (lf 8412679180088710447180) (lf 5436416069) (lf 5436416069)) (node (lf 1941709) (lf 1152999579327774732) (lf 1941709) (lf 1941709)) (node (lf 3457387) (lf 122059750867024) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1368199) (lf 102263507337262) (lf 1368199) (lf 1368199)) (node (lf 7046766631) (lf 139646433083436) (lf 7046766631) (lf 7046766631)) (node (lf 12544308436063486509076) (lf 9298194964217533874272) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056379) (lf 846766899831537684) (lf 2056379) (lf 2056379))) (node (node (lf 5435957261) (lf 1144026464598868044) (lf 5435957261) (lf 5435957261)) (node (lf 103915996995733) (lf 1135024762163740718) (lf 103915996995733) (lf 103915996995733)) (node (lf 123710025195735) (lf 1022407286104293408) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227925) (lf 1153018272367902752) (lf 3227925) (lf 3227925))) (node (node (lf 12416393365) (lf 1144052852743716988) (lf 12416393365) (lf 12416393365)) (node (lf 4228325425) (lf 9298077849736501100602) (lf 4228325425) (lf 4228325425)) (node (lf 57731273252903) (lf 124808529936464) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490125) (lf 1153022671488221232) (lf 3490125) (lf 3490125))) (node (node (lf 122606352326799) (lf 117658348077140) (lf 122606352326799) (lf 122606352326799)) (node (lf 6107537483) (lf 9372081008709192351820) (lf 6107537483) (lf 6107537483)) (node (lf 17248919761) (lf 990888684440387596) (lf 17248919761) (lf 17248919761)) (node (lf 3391869) (lf 999907981678657598) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1646725) (lf 139647037456430) (lf 1646725) (lf 1646725)) (node (lf 3959808043) (lf 1135026961187029036) (lf 3959808043) (lf 3959808043)) (node (lf 122609976533143) (lf 124807187365900) (lf 122609976533143) (lf 122609976533143)) (node (lf 1720444884832141422) (lf 999913476418306068) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1543675923) (lf 125353251864660) (lf 1543675923) (lf 1543675923)) (node (lf 12819308711) (lf 8264979113515059462196) (lf 12819308711) (lf 12819308711)) (node (lf 1843297) (lf 1022413883442593828) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 1153029267484344352) (lf 3244321) (lf 3244321))) (node (node (lf 14698143899) (lf 112160789856302) (lf 14698143899) (lf 14698143899)) (node (lf 1613893) (lf 1144016568389894202) (lf 1613893) (lf 1613893)) (node (lf 892971) (lf 138003609059396) (lf 892971) (lf 892971)) (node (lf 3473751) (lf 140752253747248) (lf 3473751) (lf 3473751))) (node (node (lf 8191210140627843072142) (lf 1144034162723766362) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12249124497688531386380) (lf 1135030259721961550) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974899) (lf 999880490666328078) (lf 974899) (lf 974899)) (node (lf 139646903238663) (lf 990906280384790596) (lf 139646903238663) (lf 139646903238663))))) (node (node (node (node (lf 1597573) (lf 138549069389948) (lf 140752254009424) (lf 1597573)) (node (lf 12013838499) (lf 963869282075574316) (lf 12013838499) (lf 12013838499)) (node (lf 53331750412361) (lf 1144037459110920276) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852564565) (lf 120958896685070) (lf 7852564565) (lf 7852564565))) (node (node (lf 13624270987) (lf 918836583665713159) (lf 13624270987) (lf 13624270987)) (node (lf 11215841098488869093392) (lf 963872580610506798) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1008925627905540248) (lf 1022408384810631188) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195139) (lf 1153025968278323222) (lf 3195139) (lf 3195139))) (node (node (lf 10182981059645284720644) (lf 1135026961791287386) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11585104751532957909034) (lf 1008905279020630068) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 141302345474209) (lf 1022418282294476848) (lf 141302345474209) (lf 141302345474209)) (node (lf 3440943) (lf 972880884611612708) (lf 3440943) (lf 3440943))) (node (node (lf 14832328853) (lf 1144013272002838580) (lf 14832328853) (lf 14832328853)) (node (lf 127008023060679) (lf 9372080998813587701818) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056395) (lf 140752723837016) (lf 2056395) (lf 2056395)) (node (lf 3375461) (lf 104466221957182) (lf 3375461) (lf 3375461)))) (node (node (node (lf 565253) (lf 125353251864620) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 981896874993221676) (lf 1368103) (lf 1368103)) (node (lf 14430134467) (lf 8486511200076538052698) (lf 14430134467) (lf 14430134467)) (node (lf 17181868248) (lf 140747018665998) (lf 17181868248) (lf 17181868248))) (node (node (lf 87420906365067) (lf 112159246417996) (lf 87420906365067) (lf 87420906365067)) (node (lf 12550824083) (lf 138546787237934) (lf 12550824083) (lf 12550824083)) (node (lf 9224362949183415074970) (lf 124809334931478) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244301) (lf 7969876230037792391194) (lf 3244301) (lf 3244301))) (node (node (lf 3825410071) (lf 1135032459349426276) (lf 3825410071) (lf 3825410071)) (node (lf 16980091061) (lf 9371954894725486215220) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 1022424879901212728) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 855787294433984550) (lf 3375425) (lf 3375425))) (node (node (lf 990895282853200020) (lf 1026932875830526028) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 7047094345) (lf 8265123241897275113548) (lf 7047094345) (lf 7047094345)) (node (lf 1957999) (lf 999881590043754508) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 122060287737944) (lf 3482023) (lf 3482023)))) (node (node (node (lf 598033) (lf 9060335662) (lf 598033) (lf 598033)) (node (lf 3825606697) (lf 125351037141036) (lf 3825606697) (lf 3825606697)) (node (lf 12618104419557713788998) (lf 9371981942711529554020) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 208915598884980) (lf 1153018271562596372) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 9731956877) (lf 123154362794062) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025317) (lf 1135026961187029038) (lf 134702591025317) (lf 134702591025317)) (node (lf 123710025162911) (lf 124807187529760) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162391) (lf 1153022670414479392) (lf 3162391) (lf 3162391))) (node (node (lf 14564139161) (lf 112160789856300) (lf 14564139161) (lf 14564139161)) (node (lf 175926021652528) (lf 981886979388588090) (lf 175926021652528) (lf 175926021652528)) (node (lf 130857387704518) (lf 16846143676) (lf 130857387704518) (lf 130857387704518)) (node (lf 3457359) (lf 120958896963632) (lf 3457359) (lf 3457359))) (node (node (lf 122606218076311) (lf 126454441230420) (lf 122606218076311) (lf 122606218076311)) (node (lf 6107521035) (lf 138546787287118) (lf 6107521035) (lf 6107521035)) (node (lf 140753462198480) (lf 972880883000999948) (lf 140753462198480) (lf 140753462198480)) (node (lf 3506557) (lf 1153035866567475262) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1384601) (lf 981883683873701940) (lf 1384601) (lf 1384601)) (node (lf 24741897609229) (lf 1144037459110920236) (lf 24741897609229) (lf 24741897609229)) (node (lf 999917878962077846) (lf 1022431474018287628) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 14093884496544902529086) (lf 6789122477532624715798) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3422773267) (lf 138546787287045) (lf 3422773267) (lf 3422773267)) (node (lf 104465954128038) (lf 918833285667848244) (lf 104465954128038) (lf 104465954128038)) (node (lf 193520556703776) (lf 1022425978070679588) (lf 193520556703776) (lf 193520556703776)) (node (lf 3178789) (lf 1153040262600785952) (lf 3178789) (lf 3178789))) (node (node (lf 14698111115) (lf 119857371365422) (lf 14698111115) (lf 14698111115)) (node (lf 97926090784102505085681668) (lf 9298122885732774887482) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909355) (lf 124809335324742) (lf 909355) (lf 909355)) (node (lf 3227993) (lf 122058408656952) (lf 3227993) (lf 3227993))) (node (node (lf 6509830161) (lf 1144037461258649696) (lf 6509830161) (lf 6509830161)) (node (lf 121509793849485) (lf 1144039658134208590) (lf 121509793849485) (lf 121509793849485)) (node (lf 111830139851395718072385586) (lf 1153003977508569102) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 10604306478) (lf 972885278631592004) (lf 10604306478) (lf 10604306478)))))) (node (node (node (node (node (lf 548871) (lf 112160789856261) (lf 990906280519008326) (lf 548871)) (node (lf 123705863954585) (lf 1144040759793533030) (lf 123705863954585) (lf 123705863954585)) (node (lf 130306960629901) (lf 1026938369496236116) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056419) (lf 6493992582353198022670) (lf 2056419) (lf 2056419))) (node (node (lf 1006739467) (lf 1026919680147488820) (lf 1006739467) (lf 1006739467)) (node (lf 11068532859376786292748) (lf 98961281417262) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 53332287348761) (lf 124803965845516) (lf 53332287348761) (lf 53332287348761)) (node (lf 1148555359906676926) (lf 999890386807996438) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12013723795) (lf 139647037456468) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 8486421107193269551156) (lf 1515577) (lf 1515577)) (node (lf 123710025212065) (lf 140752723410980) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211559) (lf 6494001601647080685604) (lf 3211559) (lf 3211559))) (node (node (lf 120407194820747) (lf 139648580960302) (lf 120407194820747) (lf 120407194820747)) (node (lf 918844288368394372) (lf 9298140900131284402234) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958125) (lf 1022435876628267088) (lf 1958125) (lf 1958125)) (node (lf 3440987) (lf 990899682509619256) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204363) (lf 98964972404780) (lf 122060287049816) (lf 1204363)) (node (lf 55528894341157) (lf 102260219002924) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027432137) (lf 8265123247394833252438) (lf 14027432137) (lf 14027432137)) (node (lf 2007221) (lf 999906878945787918) (lf 2007221) (lf 2007221))) (node (node (lf 42334217707533) (lf 963872583899070522) (lf 42334217707533) (lf 42334217707533)) (node (lf 3557187603) (lf 1135009369000722478) (lf 3557187603) (lf 3557187603)) (node (lf 12765696388194831515674) (lf 124809334915092) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3514795) (lf 999913476552523798) (lf 3514795) (lf 3514795))) (node (node (lf 1252013892092182534) (lf 1026943867054456839) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 105016045559979) (lf 8043744285419708792884) (lf 105016045559979) (lf 105016045559979)) (node (lf 9445746397716005126304) (lf 1022431476434206768) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3473717) (lf 882795693897973796) (lf 3473717) (lf 3473717))) (node (node (lf 12684894357) (lf 981886983952089146) (lf 12684894357) (lf 12684894357)) (node (lf 1035945575462789254) (lf 963882476215369804) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7315693645) (lf 17181925596) (lf 7315693645) (lf 7315693645)) (node (lf 3424615) (lf 140750643232836) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1105927) (lf 138547391594540) (lf 1105927) (lf 1105927)) (node (lf 15503532199) (lf 1144026463994478636) (lf 15503532199) (lf 15503532199)) (node (lf 48933972369429) (lf 9371972930014716657754) (lf 48933972369429) (lf 48933972369429)) (node (lf 1024123) (lf 6789095454835348815892) (lf 1024123) (lf 1024123))) (node (node (lf 1187857) (lf 1026932871938015239) (lf 1187857) (lf 1187857)) (node (lf 11363716797751741530148) (lf 125351037141038) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14832853197) (lf 1022407285701640218) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 140752387784730) (lf 3211535) (lf 3211535))) (node (node (lf 3825475609) (lf 1144039658738401380) (lf 3825475609) (lf 3825475609)) (node (lf 8523341871) (lf 918836583800078394) (lf 8523341871) (lf 8523341871)) (node (lf 134705543946405) (lf 124809469427768) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260741) (lf 990900780813303846) (lf 3260741) (lf 3260741))) (node (node (lf 88521357615247) (lf 117658348077134) (lf 88521357615247) (lf 88521357615247)) (node (lf 14027399365) (lf 8486511192379956658252) (lf 14027399365) (lf 14027399365)) (node (lf 8523735087) (lf 990879888347234316) (lf 8523735087) (lf 8523735087)) (node (lf 3506547) (lf 17181671612) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1187975) (lf 119855827861550) (lf 1187975) (lf 1187975)) (node (lf 12416524455) (lf 1008923970718318636) (lf 12416524455) (lf 12416524455)) (node (lf 119311441748167) (lf 1022399588180606988) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104127525053) (lf 972880883537870868) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11879456909) (lf 139646433083397) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 1035953265466703918) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 140202699579551) (lf 1022435873407041568) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162395) (lf 120958896832544) (lf 3162395) (lf 3162395))) (node (node (lf 1270046982567772170) (lf 123155906297900) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 13356277955) (lf 1144016568389845050) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498665) (lf 138003474792510) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342673) (lf 1153025970023153712) (lf 3342673) (lf 3342673))) (node (node (lf 122606218043535) (lf 1035945572643422294) (lf 122606218043535) (lf 122606218043535)) (node (lf 14698504331) (lf 1008926169741606990) (lf 14698504331) (lf 14698504331)) (node (lf 140753327751344) (lf 1153025967607234572) (lf 140753327751344) (lf 140753327751344)) (node (lf 3441023) (lf 122058542219326) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 286739) (lf 10604306516) (lf 999917877820325958) (lf 286739)) (node (lf 2617548835) (lf 5637521452) (lf 2617548835) (lf 2617548835)) (node (lf 8707854109071898132620) (lf 1026940568519524436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859763) (lf 7305658328797149446158) (lf 1859763) (lf 1859763))) (node (node (lf 5033385995) (lf 1135006071204577332) (lf 5033385995) (lf 5033385995)) (node (lf 34637904994319) (lf 1008905279020367918) (lf 34637904994319) (lf 34637904994319)) (node (lf 12691792317210438467608) (lf 1022424877082640398) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17249067233) (lf 999900282412793878) (lf 17249067233) (lf 17249067233))) (node (node (lf 7748434236364146507923) (lf 1035945571099918422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515701) (lf 981883680853704756) (lf 1515701) (lf 1515701)) (node (lf 123710025113761) (lf 1022425978204897318) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375405) (lf 990888686051000356) (lf 3375405) (lf 3375405))) (node (node (lf 8043618172539877081226) (lf 98966650388532) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1026932878649892996) (lf 9298167921729048674362) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941675) (lf 124808529248336) (lf 1941675) (lf 1941675)) (node (lf 3318163) (lf 140752253812792) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 112159246352428) (lf 17181671528) (lf 1597587)) (node (lf 125906229436579) (lf 1026922976333217836) (lf 125906229436579) (lf 125906229436579)) (node (lf 15101206673) (lf 9371954913417183887446) (lf 15101206673) (lf 15101206673)) (node (lf 8523800679) (lf 999913476015652878) (lf 8523800679) (lf 8523800679))) (node (node (lf 13758472331) (lf 1026922978548154426) (lf 13758472331) (lf 13758472331)) (node (lf 12550840499) (lf 981896874993221678) (lf 12550840499) (lf 12550840499)) (node (lf 121510733439179) (lf 1022405086409916438) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211529) (lf 140752387751958) (lf 3211529) (lf 3211529))) (node (node (lf 10671546515) (lf 1135030259721961479) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029098) (lf 8265123228703135580212) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827491) (lf 124806381764656) (lf 827491) (lf 827491)) (node (lf 3359035) (lf 122060555976740) (lf 3359035) (lf 3359035))) (node (node (lf 14832607393) (lf 1135009371282964538) (lf 14832607393) (lf 14832607393)) (node (lf 5436416071) (lf 1035940071327039564) (lf 5436416071) (lf 5436416071)) (node (lf 7315497005) (lf 6051171644292049518604) (lf 7315497005) (lf 7315497005)) (node (lf 3342697) (lf 140750777450566) (lf 3342697) (lf 3342697)))) (node (node (node (lf 581639) (lf 139646432804871) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 123151745400876) (lf 2751782949) (lf 2751782949)) (node (lf 12544182333624451366932) (lf 8486529217773582450784) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2072827) (lf 990879888884105236) (lf 2072827) (lf 2072827))) (node (node (lf 5435957263) (lf 1144026463994478597) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740197) (lf 1008923970718318638) (lf 101716973740197) (lf 101716973740197)) (node (lf 16980386013) (lf 124809469181978) (lf 16980386013) (lf 16980386013)) (node (lf 3326223) (lf 7969786161343779700768) (lf 3326223) (lf 3326223))) (node (node (lf 10805780631) (lf 1144040758115811430) (lf 10805780631) (lf 10805780631)) (node (lf 140200551866527) (lf 8265060181606887161914) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003074083391570215076) (lf 124807321976894) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342663) (lf 140752387883046) (lf 3342663) (lf 3342663))) (node (node (lf 105014166282391) (lf 126454441230414) (lf 105014166282391) (lf 105014166282391)) (node (lf 1663051) (lf 9371972922318135263308) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 738667311682322444) (lf 17114718439) (lf 17114718439)) (node (lf 3187075) (lf 999906882167013438) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1187973) (lf 138547391594542) (lf 1187973) (lf 1187973)) (node (lf 1400875) (lf 1008926169741606956) (lf 1400875) (lf 1400875)) (node (lf 119311441649815) (lf 1022408384273760268) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513899808129212) (lf 1153025968144105492) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14027202705) (lf 119852807913479) (lf 14027202705) (lf 14027202705)) (node (lf 12819308723) (lf 1144052852273938478) (lf 12819308723) (lf 12819308723)) (node (lf 1144037465621479582) (lf 124805308022816) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3293467) (lf 999903581618815008) (lf 3293467) (lf 3293467))) (node (node (lf 10671579283) (lf 139648580960300) (lf 10671579283) (lf 10671579283)) (node (lf 14161600707) (lf 1026922976333430842) (lf 14161600707) (lf 14161600707)) (node (lf 909421) (lf 1022435875822960708) (lf 909421) (lf 909421)) (node (lf 3490133) (lf 990906279042613296) (lf 3490133) (lf 3490133))) (node (node (lf 8191075032088930599054) (lf 1026940572411920474) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 59928820162629) (lf 1144034160575987790) (lf 59928820162629) (lf 59928820162629)) (node (lf 958515) (lf 140752253452300) (lf 958515) (lf 958515)) (node (lf 98965106622469) (lf 891820485338775620) (lf 98965106622469) (lf 98965106622469))))) (node (node (node (node (lf 1138821) (lf 125354929856612) (lf 999917878491414608) (lf 1138821)) (node (lf 87650737709102135901454371) (lf 138546786975788) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12322920481182758551622) (lf 1026943867054456916) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389566565) (lf 1153022669206519822) (lf 8389566565) (lf 8389566565))) (node (node (lf 13624254603) (lf 1144013270459334708) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122137102) (lf 918836583665713198) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14564384921) (lf 140752723230734) (lf 14564384921) (lf 14564384921)) (node (lf 17249050849) (lf 122058408378390) (lf 17249050849) (lf 17249050849))) (node (node (lf 10182836929063844724740) (lf 1026940570734198874) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622745) (lf 1144013269854961716) (lf 12416622745) (lf 12416622745)) (node (lf 123709890961569) (lf 138003608813606) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522861) (lf 990893084097576996) (lf 3522861) (lf 3522861))) (node (node (lf 14832378011) (lf 1026919681690992692) (lf 14832378011) (lf 14832378011)) (node (lf 98530627489893313900199942) (lf 9371972912422530613306) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958059) (lf 124809469689944) (lf 1958059) (lf 1958059)) (node (lf 3473761) (lf 972881985733853246) (lf 3473761) (lf 3473761)))) (node (node (node (lf 106501) (lf 119855693643820) (lf 106501) (lf 106501)) (node (lf 8412526037914533249156) (lf 112155421147180) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107603027) (lf 9298194958719975735382) (lf 6107603027) (lf 6107603027)) (node (lf 17248985273) (lf 122060555796494) (lf 17248985273) (lf 17248985273))) (node (node (lf 43433863536651) (lf 1144016568860000314) (lf 43433863536651) (lf 43433863536651)) (node (lf 1466531) (lf 117653516173358) (lf 1466531) (lf 1466531)) (node (lf 9224371956933029675210) (lf 1022424877619511318) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326217) (lf 122058408411162) (lf 3326217) (lf 3326217))) (node (node (lf 7895918115861830975622) (lf 1144037459715145824) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227823600260169882) (lf 9371927873127721943092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892579) (lf 140754334122032) (lf 1892579) (lf 1892579)) (node (lf 3506491) (lf 7969786164642314584102) (lf 3506491) (lf 3506491))) (node (node (lf 14832607373) (lf 963882481047224396) (lf 14832607373) (lf 14832607373)) (node (lf 5973286981) (lf 8486466156383682871372) (lf 5973286981) (lf 5973286981)) (node (lf 16980484325) (lf 5903624713299868942348) (lf 16980484325) (lf 16980484325)) (node (lf 3506539) (lf 114361826607184) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1630343) (lf 102263641554990) (lf 1630343) (lf 1630343)) (node (lf 3288670245) (lf 117653516222508) (lf 3288670245) (lf 3288670245)) (node (lf 1761367) (lf 9371981940512506298464) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 7231862348601457147924) (lf 2072701) (lf 2072701))) (node (node (lf 3288604689) (lf 9060384846) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447589) (lf 1144031961552699438) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202833862875) (lf 1022408385615937568) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277077) (lf 7969822190140798730272) (lf 3277077) (lf 3277077))) (node (node (lf 14563877013) (lf 1144052852877934716) (lf 14563877013) (lf 14563877013)) (node (lf 4228325409) (lf 9371864826031473524794) (lf 4228325409) (lf 4228325409)) (node (lf 65427854647335) (lf 124809066807384) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359055) (lf 855787295105073200) (lf 3359055) (lf 3359055))) (node (node (lf 122608365609119) (lf 119857371365460) (lf 122608365609119) (lf 122608365609119)) (node (lf 5167996939) (lf 119852807913550) (lf 5167996939) (lf 5167996939)) (node (lf 17248919729) (lf 1153018271025725452) (lf 17248919729) (lf 17248919729)) (node (lf 3416479) (lf 1153030369009254462) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253521) (lf 837768495663366196) (lf 1253521) (lf 1253521)) (node (lf 12550758563) (lf 1144034160575987756) (lf 12550758563) (lf 12550758563)) (node (lf 999917878962176198) (lf 1022421578413490188) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 14093884496544902529086) (lf 1153035863748902932) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1812111379) (lf 125351037140999) (lf 1812111379) (lf 1812111379)) (node (lf 12819308695) (lf 8486340042399976734772) (lf 12819308695) (lf 12819308695)) (node (lf 53332287299617) (lf 1022418281489170468) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277089) (lf 1153030366995988512) (lf 3277089) (lf 3277089))) (node (node (lf 12550627475) (lf 10603839534) (lf 12550627475) (lf 12550627475)) (node (lf 55531042021443) (lf 8265105217603160948794) (lf 55531042021443) (lf 55531042021443)) (node (lf 909411) (lf 124807723941956) (lf 909411) (lf 909411)) (node (lf 3490135) (lf 140752387964976) (lf 3490135) (lf 3490135))) (node (node (lf 8191210140077751713934) (lf 1026943870946803808) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12249124496039062568972) (lf 1144037459110920270) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811091) (lf 1153002877996924942) (lf 811091) (lf 811091)) (node (lf 10604290092) (lf 999913479639531588) (lf 10604290092) (lf 10604290092))))) (node (node (node (node (lf 1138823) (lf 138549069406332) (lf 140752388227152) (lf 1138823)) (node (lf 11476983971) (lf 1008905279020367916) (lf 11476983971) (lf 11476983971)) (node (lf 53331750395921) (lf 1135032458745249876) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852564533) (lf 122058408312846) (lf 7852564533) (lf 7852564533))) (node (node (lf 11476885643) (lf 918836587625283642) (lf 11476885643) (lf 11476885643)) (node (lf 11879645328) (lf 981886979388424238) (lf 11879645328) (lf 11879645328)) (node (lf 1794139) (lf 1022413882368851988) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 999906879482658838) (lf 3227907) (lf 3227907))) (node (node (lf 12147925139) (lf 1135026961925505114) (lf 12147925139) (lf 12147925139)) (node (lf 11585104751532957909018) (lf 1026919677798547508) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345441489) (lf 124807187660848) (lf 141302345441489) (lf 141302345441489)) (node (lf 3457327) (lf 122058408493092) (lf 3457327) (lf 3457327))) (node (node (lf 12684845197) (lf 918836589168787514) (lf 12684845197) (lf 12684845197)) (node (lf 127008023044291) (lf 981896874993238092) (lf 127008023044291) (lf 127008023044291)) (node (lf 1663147) (lf 15235530972) (lf 1663147) (lf 1663147)) (node (lf 3424613) (lf 140750240579646) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1155205) (lf 125351036813319) (lf 1155205) (lf 1155205)) (node (lf 56628003282983) (lf 1008918473160097836) (lf 56628003282983) (lf 56628003282983)) (node (lf 14430134419) (lf 9298167939321234718810) (lf 14430134419) (lf 14430134419)) (node (lf 17181868216) (lf 5903633724897170210836) (lf 17181868216) (lf 17181868216))) (node (node (lf 711647915559436422) (lf 963882479503720524) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1482805) (lf 139646433083438) (lf 1482805) (lf 1482805)) (node (lf 9224371956382669815962) (lf 124809469149206) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260685) (lf 1153029267081691162) (lf 3260685) (lf 3260685))) (node (node (lf 5972893719) (lf 1135032459483644004) (lf 5972893719) (lf 5972893719)) (node (lf 138551150198964) (lf 8486529193584326639668) (lf 138551150198964) (lf 138551150198964)) (node (lf 57731139018789) (lf 1022425979412856888) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 936852087726800934) (lf 3408193) (lf 3408193))) (node (node (lf 990895282853200012) (lf 1035940075085283404) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 7047159881) (lf 8412697194487219961932) (lf 7047159881) (lf 7047159881)) (node (lf 8523735143) (lf 6051252709085342334988) (lf 8523735143) (lf 8523735143)) (node (lf 3359091) (lf 118759873118296) (lf 3359091) (lf 3359091)))) (node (node (node (lf 598041) (lf 8926167086) (lf 598041) (lf 598041)) (node (lf 7046832169) (lf 126450682986540) (lf 7046832169) (lf 7046832169)) (node (lf 12618104419557713788950) (lf 9372081021903331885156) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 208915598884972) (lf 7231952420594004721684) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10805715087) (lf 125353386082382) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025301) (lf 1144034160575987758) (lf 134702591025301) (lf 134702591025301)) (node (lf 140202833862815) (lf 1022421579755667488) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211543) (lf 855787294031331360) (lf 3211543) (lf 3211543))) (node (node (lf 7969822190145161576596) (lf 10603839532) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 175926021586976) (lf 1008908577555464250) (lf 175926021586976) (lf 175926021586976)) (node (lf 130857387704486) (lf 15235252328) (lf 130857387704486) (lf 130857387704486)) (node (lf 3490127) (lf 122058408591408) (lf 3490127) (lf 3490127))) (node (node (lf 105014032031887) (lf 138549069316180) (lf 105014032031887) (lf 105014032031887)) (node (lf 13758980291) (lf 139646433132622) (lf 13758980291) (lf 13758980291)) (node (lf 140753462198448) (lf 122058408296460) (lf 140753462198448) (lf 140753462198448)) (node (lf 3539325) (lf 999917877283455038) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1646745) (lf 1008905279020367877) (lf 1646745) (lf 1646745)) (node (lf 26941055082509) (lf 1135032458745249836) (lf 26941055082509) (lf 26941055082509)) (node (lf 999917328870719638) (lf 1022435872064864268) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304358756543) (lf 999887088273063958) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10134659219) (lf 138547391594580) (lf 10134659219) (lf 10134659219)) (node (lf 104465954128022) (lf 7896125296833490157620) (lf 104465954128022) (lf 104465954128022)) (node (lf 1585320401054597152) (lf 1022431475628900388) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195173) (lf 122060555943968) (lf 3195173) (lf 3195173))) (node (node (lf 14698373275) (lf 123155906297902) (lf 14698373275) (lf 14698373275)) (node (lf 97926681079912863791333380) (lf 9371909862027747311674) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811083) (lf 124809469542470) (lf 811083) (lf 811083)) (node (lf 3277145) (lf 140750106329144) (lf 3277145) (lf 3277145))) (node (node (lf 1297089471455625232) (lf 1035953269224816740) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 121510062301381) (lf 1135033558256894030) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056437) (lf 6051225688587089690638) (lf 2056437) (lf 2056437)) (node (lf 98966650789940) (lf 122060556238916) (lf 98966650789940) (lf 98966650789940)))))) (node (node (node (node (node (lf 155659) (lf 112160789856263) (lf 999913479773749318) (lf 155659)) (node (lf 15100813457) (lf 1144052854421438588) (lf 15100813457) (lf 15100813457)) (node (lf 8707854109071898132676) (lf 1135024762163740756) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056403) (lf 846766899428884494) (lf 2056403) (lf 2056403))) (node (node (lf 1812045835) (lf 1035926879268028468) (lf 1812045835) (lf 1812045835)) (node (lf 11068532857727317475340) (lf 98961684070446) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53332287332425) (lf 1022405085873045518) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249067261) (lf 846773497035620374) (lf 17249067261) (lf 17249067261))) (node (node (lf 14161207443) (lf 981902375571374166) (lf 14161207443) (lf 14161207443)) (node (lf 3825639465) (lf 9298077846437966217268) (lf 3825639465) (lf 3825639465)) (node (lf 123710025179345) (lf 1022413883576811558) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227943) (lf 747687705076613156) (lf 3227943) (lf 3227943))) (node (node (lf 120409073901723) (lf 837768497341087796) (lf 120409073901723) (lf 120409073901723)) (node (lf 8412634141899923931268) (lf 9371927876426256826426) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941731) (lf 124809335406672) (lf 1941731) (lf 1941731)) (node (lf 3473755) (lf 990906279579484216) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335435) (lf 102263507337260) (lf 140752388292696) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 963872580610506796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15101206733) (lf 9298140915524447191126) (lf 15101206733) (lf 15101206733)) (node (lf 16980549861) (lf 1153029266276384782) (lf 16980549861) (lf 16980549861))) (node (node (lf 9887652990688889487364) (lf 981886982408585274) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959840803) (lf 1144016568389681198) (lf 3959840803) (lf 3959840803)) (node (lf 122610379350227) (lf 124809469132820) (lf 122610379350227) (lf 122610379350227)) (node (lf 3547567) (lf 122060555862038) (lf 3547567) (lf 3547567))) (node (node (lf 10256777027746147745798) (lf 1026943869403299936) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105016045559963) (lf 8412679166894570913844) (lf 105016045559963) (lf 105016045559963)) (node (lf 9445746397715736690848) (lf 1022435874480783408) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3178809) (lf 1153029267752779812) (lf 3178809) (lf 3178809))) (node (node (lf 14832378005) (lf 1008908581716361274) (lf 14832378005) (lf 14832378005)) (node (lf 1035945575395639430) (lf 981896874993287244) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693613) (lf 16846143592) (lf 7315693613) (lf 7315693613)) (node (lf 3457383) (lf 972886383780364358) (lf 3457383) (lf 3457383)))) (node (node (node (lf 122887) (lf 138546786959367) (lf 122887) (lf 122887)) (node (lf 15503515811) (lf 5637783596) (lf 15503515811) (lf 15503515811)) (node (lf 48933972254741) (lf 9298194960918998990938) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040507) (lf 6789122476433113088020) (lf 1040507) (lf 1040507))) (node (node (lf 1140973581) (lf 1026932874287022156) (lf 1140973581) (lf 1140973581)) (node (lf 11363716796102272647188) (lf 138546787287086) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16980353243) (lf 124807187480602) (lf 16980353243) (lf 16980353243)) (node (lf 3244303) (lf 990882088712699936) (lf 3244303) (lf 3244303))) (node (node (lf 5972959257) (lf 1135033558861054054) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705583) (lf 918836584202731578) (lf 69823216705583) (lf 69823216705583)) (node (lf 1099008066820260036) (lf 138003608961080) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342661) (lf 1153030367398641702) (lf 3342661) (lf 3342661))) (node (node (lf 105014166282395) (lf 119857371365454) (lf 105014166282395) (lf 105014166282395)) (node (lf 14564270277) (lf 9298167931624653324364) (lf 14564270277) (lf 14564270277)) (node (lf 7449731119) (lf 6125057699778824273932) (lf 7449731119) (lf 7449731119)) (node (lf 3539315) (lf 14899708008) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1253511) (lf 123154362794030) (lf 1253511) (lf 1253511)) (node (lf 11879653541) (lf 1026938369496236076) (lf 11879653541) (lf 11879653541)) (node (lf 119311441748119) (lf 1022401787203895308) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445872513900345131228) (lf 120958896734228) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14026940557) (lf 139646433083399) (lf 14026940557) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 1135032458745249838) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1144037465621479638) (lf 124809335013408) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3195163) (lf 122058408460320) (lf 3195163) (lf 3195163))) (node (node (lf 1270064574753816586) (lf 125354929586220) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 13624713411) (lf 963872580610719802) (lf 13624713411) (lf 13624713411)) (node (lf 13282128667113555558440) (lf 138003609010238) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375445) (lf 990899681972748336) (lf 3375445) (lf 3375445))) (node (node (lf 122608365592727) (lf 1135024764445753430) (lf 122608365592727) (lf 122608365592727)) (node (lf 1679437) (lf 1026940568519524430) (lf 1679437) (lf 1679437)) (node (lf 974965) (lf 1153030365653811212) (lf 974965) (lf 974965)) (node (lf 3473791) (lf 140752388079678) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 548883) (lf 117658348478550) (lf 122060556255302) (lf 548883)) (node (lf 2885984291) (lf 117653515911212) (lf 2885984291) (lf 2885984291)) (node (lf 8707854107422429315212) (lf 1035947767908483156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1728691) (lf 1153012773601722382) (lf 1728691) (lf 1728691))) (node (node (lf 9597722763) (lf 1144013269854748677) (lf 9597722763) (lf 9597722763)) (node (lf 34637770711055) (lf 1026919677798285358) (lf 34637770711055) (lf 34637770711055)) (node (lf 12691792317210304249880) (lf 1022431474152505358) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249067233) (lf 855787293360242710) (lf 17249067233) (lf 17249067233))) (node (node (lf 1220629) (lf 1135024762902249558) (lf 1220629) (lf 1220629)) (node (lf 1515689) (lf 1008905279020580916) (lf 1515689) (lf 1515689)) (node (lf 141302345490593) (lf 1022431475763118118) (lf 141302345490593) (lf 141302345490593)) (node (lf 3391789) (lf 792723701350400036) (lf 3391789) (lf 3391789))) (node (node (lf 10805797013) (lf 963869286907691060) (lf 10805797013) (lf 10805797013)) (node (lf 1630279) (lf 9371954898024021098554) (lf 1630279) (lf 1630279)) (node (lf 1958115) (lf 140751447810128) (lf 1958115) (lf 1958115)) (node (lf 3375457) (lf 882809993186279486) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597603) (lf 9060335660) (lf 17181687912) (lf 1597603)) (node (lf 125906229469349) (lf 1035930175722176556) (lf 125906229469349) (lf 125906229469349)) (node (lf 1008921229187940496) (lf 8486529212276024311894) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523800663) (lf 1153035863346249742) (lf 8523800663) (lf 8523800663))) (node (node (lf 13758505101) (lf 1026922978682372154) (lf 13758505101) (lf 13758505101)) (node (lf 12148170915) (lf 1026932871938015278) (lf 12148170915) (lf 12148170915)) (node (lf 121510733439131) (lf 1022408384944848918) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227913) (lf 846767999745835034) (lf 3227913) (lf 3227913))) (node (node (lf 118208171532435) (lf 1135030260460388448) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150620029082) (lf 8412697181293080428596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843875) (lf 140749300326448) (lf 843875) (lf 843875)) (node (lf 3391803) (lf 120957285761060) (lf 3391803) (lf 3391803))) (node (node (lf 12684796045) (lf 1144016570537721914) (lf 12684796045) (lf 12684796045)) (node (lf 5973286983) (lf 1135019264605585484) (lf 5973286983) (lf 5973286983)) (node (lf 1941733) (lf 846754804666581004) (lf 1941733) (lf 1941733)) (node (lf 3359083) (lf 972891881338503248) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1171591) (lf 139647037456428) (lf 1171591) (lf 1171591)) (node (lf 3288670247) (lf 125351037091884) (lf 3288670247) (lf 3288670247)) (node (lf 12544308436063486623764) (lf 9298185957018279116896) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2089211) (lf 1153009475469443092) (lf 2089211) (lf 2089211))) (node (node (lf 2214731789) (lf 1144026464464650316) (lf 2214731789) (lf 2214731789)) (node (lf 101716973740181) (lf 1026938369496236078) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980353229) (lf 138003608715290) (lf 16980353229) (lf 16980353229)) (node (lf 3178773) (lf 990888685782564896) (lf 3178773) (lf 3178773))) (node (node (lf 12416393367) (lf 1144040757645852679) (lf 12416393367) (lf 12416393367)) (node (lf 17114325151) (lf 8412634134196832010298) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 138001461510206) (lf 1892455) (lf 1892455)) (node (lf 3375437) (lf 7969822198936891752496) (lf 3375437) (lf 3375437))) (node (node (lf 122606352326807) (lf 138549069316174) (lf 122606352326807) (lf 122606352326807)) (node (lf 5302231115) (lf 9298194953222417596492) (lf 5302231115) (lf 5302231115)) (node (lf 17248936145) (lf 846773496364531724) (lf 17248936145) (lf 17248936145)) (node (lf 3219847) (lf 1153029269497610302) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1253509) (lf 138547525812270) (lf 1253509) (lf 1253509)) (node (lf 3154485291) (lf 1026940568519524396) (lf 3154485291) (lf 3154485291)) (node (lf 122609976631495) (lf 1022413881831981068) (lf 122609976631495) (lf 122609976631495)) (node (lf 9335178535360133824700) (lf 1153029266679037972) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7674638256168252850316) (lf 119855827861588) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416606375) (lf 7527109350565335220276) (lf 12416606375) (lf 12416606375)) (node (lf 1144037465621446814) (lf 140752723378208) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3178785) (lf 1153025968949411872) (lf 3178785) (lf 3178785))) (node (node (lf 10671579275) (lf 98966650126382) (lf 10671579275) (lf 10671579275)) (node (lf 14161633475) (lf 1035930175722389562) (lf 14161633475) (lf 14161633475)) (node (lf 893027) (lf 124809335308356) (lf 893027) (lf 893027)) (node (lf 3359063) (lf 1153035865627951152) (lf 3359063) (lf 3359063))) (node (node (lf 8191210140627843104918) (lf 1035947771666677850) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535388872717) (lf 1026943867054456910) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 140752387670028) (lf 974947) (lf 974947)) (node (lf 138547391594503) (lf 1153030369411907652) (lf 138547391594503) (lf 138547391594503))))) (node (node (node (node (lf 1204357) (lf 125354929872996) (lf 972891875701358672) (lf 1204357)) (node (lf 11208532131) (lf 139646432821292) (lf 11208532131) (lf 11208532131)) (node (lf 1712209) (lf 1035951066443415636) (lf 1712209) (lf 1712209)) (node (lf 8389566549) (lf 855787292823371790) (lf 8389566549) (lf 8389566549))) (node (node (lf 10403045515) (lf 918836583665713157) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 102259816349742) (lf 1450033) (lf 1450033)) (node (lf 15101272265) (lf 1022405086275698708) (lf 15101272265) (lf 15101272265)) (node (lf 2105569) (lf 140750106050582) (lf 2105569) (lf 2105569))) (node (node (lf 10182981044251920580612) (lf 1026940570868416602) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1531963) (lf 963869282075836468) (lf 1531963) (lf 1531963)) (node (lf 141302345474257) (lf 124805710676006) (lf 141302345474257) (lf 141302345474257)) (node (lf 3359023) (lf 828752498369429540) (lf 3359023) (lf 3359023))) (node (node (lf 10403094669) (lf 1035926880945750068) (lf 10403094669) (lf 10403094669)) (node (lf 98531217785703672605851654) (lf 9298194943326812946490) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859787) (lf 138003609223256) (lf 1859787) (lf 1859787)) (node (lf 3490145) (lf 120959031279678) (lf 3490145) (lf 3490145)))) (node (node (node (lf 172037) (lf 119855827861548) (lf 172037) (lf 172037)) (node (lf 1026919682161262724) (lf 112155823800364) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6107619411) (lf 9372081014206750490710) (lf 6107619411) (lf 6107619411)) (node (lf 16443449529) (lf 140752253468686) (lf 16443449529) (lf 16443449529))) (node (node (lf 9961448974183116652550) (lf 1144016568994218042) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1466515) (lf 123151745400878) (lf 1466515) (lf 1466515)) (node (lf 9224371956933029675162) (lf 1022425977131155478) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178765) (lf 140750106083354) (lf 3178765) (lf 3178765))) (node (node (lf 1677910037) (lf 1035953267547095140) (lf 1677910037) (lf 1677910037)) (node (lf 12685107381) (lf 8412724202890844700724) (lf 12685107381) (lf 12685107381)) (node (lf 1859779) (lf 124807187726392) (lf 1859779) (lf 1859779)) (node (lf 3522875) (lf 1153018272770555942) (lf 3522875) (lf 3522875))) (node (node (lf 846764701211852940) (lf 981896879556739148) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 7047028805) (lf 9298122895628379537484) (lf 7047028805) (lf 7047028805)) (node (lf 15906676941) (lf 846758103201513484) (lf 15906676941) (lf 15906676941)) (node (lf 3539307) (lf 140751448539216) (lf 3539307) (lf 3539307)))) (node (node (node (lf 335879) (lf 112159112134702) (lf 335879) (lf 335879)) (node (lf 3825541157) (lf 119852807913516) (lf 3825541157) (lf 3825541157)) (node (lf 65426915254343) (lf 9372081019704308629600) (lf 65426915254343) (lf 65426915254343)) (node (lf 1711436586065756268) (lf 7305649324896429572116) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5436088337) (lf 117656804573262) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447573) (lf 1008926169741606958) (lf 103916265447573) (lf 103916265447573)) (node (lf 123710025195679) (lf 1022413883174158368) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293461) (lf 990893083829141536) (lf 3293461) (lf 3293461))) (node (node (lf 12416458905) (lf 10603577388) (lf 12416458905) (lf 12416458905)) (node (lf 4228259873) (lf 102260219166778) (lf 4228259873) (lf 4228259873)) (node (lf 108203214782563297027211302) (lf 15235514556) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408207) (lf 936852088397889584) (lf 3408207) (lf 3408207))) (node (node (lf 87421577519247) (lf 123155906297940) (lf 87421577519247) (lf 87421577519247)) (node (lf 6107553867) (lf 123151745450062) (lf 6107553867) (lf 6107553867)) (node (lf 15906513073) (lf 990893082486964236) (lf 15906513073) (lf 15906513073)) (node (lf 3441021) (lf 990906279982137406) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1384593) (lf 918833289090400308) (lf 1384593) (lf 1384593)) (node (lf 12550758539) (lf 1035951066443415596) (lf 12550758539) (lf 12550758539)) (node (lf 999917878962176150) (lf 1022424876948422668) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1720444884832141374) (lf 122060555845652) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 3422724115) (lf 125353386082388) (lf 3422724115) (lf 3422724115)) (node (lf 12416508055) (lf 9371783757939645825076) (lf 12416508055) (lf 12416508055)) (node (lf 193520556769360) (lf 124807187562532) (lf 193520556769360) (lf 193520556769360)) (node (lf 3359011) (lf 990906277968871456) (lf 3359011) (lf 3359011))) (node (node (lf 14698111123) (lf 10603888686) (lf 14698111123) (lf 14698111123)) (node (lf 55531042054213) (lf 8412679170193105797178) (lf 55531042054213) (lf 55531042054213)) (node (lf 1007727) (lf 140752723673156) (lf 1007727) (lf 1007727)) (node (lf 3178841) (lf 140749300367408) (lf 3178841) (lf 3178841))) (node (node (lf 1318945) (lf 1035951070201561184) (lf 1318945) (lf 1318945)) (node (lf 121510062301387) (lf 1035953265466703950) (lf 121510062301387) (lf 121510062301387)) (node (lf 811059) (lf 846759202847375374) (lf 811059) (lf 811059)) (node (lf 10604306476) (lf 936856481612562500) (lf 10604306476) (lf 10604306476))))) (node (node (node (node (lf 1204359) (lf 139648581017726) (lf 140751447851088) (lf 1204359)) (node (lf 8338730055520019054755) (lf 1026919677798285356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12396576851988690042896) (lf 1144039658134208596) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852433461) (lf 140750105985038) (lf 7852433461) (lf 7852433461))) (node (node (lf 13624369291) (lf 102263641718842) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 1008908577555300398) (lf 1466419) (lf 1466419)) (node (lf 1558312547387064394) (lf 124807187431444) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3260675) (lf 990900779739562006) (lf 3260675) (lf 3260675))) (node (node (lf 12147957909) (lf 1144034160575987717) (lf 12147957909) (lf 12147957909)) (node (lf 11585104751532957843482) (lf 1035926877187506228) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123709622460577) (lf 1022421580829409328) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309873) (lf 140750106165284) (lf 3309873) (lf 3309873))) (node (node (lf 14832328845) (lf 102265185222714) (lf 14832328845) (lf 14832328845)) (node (lf 963880284776317062) (lf 1008918473160114252) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9224444023323630321834) (lf 16846143708) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3457381) (lf 120959433932868) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1220741) (lf 125353386082348) (lf 1220741) (lf 1220741)) (node (lf 10846892702916925472774) (lf 1026932871938015276) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14698569923) (lf 9371954915616207143002) (lf 14698569923) (lf 14698569923)) (node (lf 140753864687800) (lf 6789077440436839301140) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 79174434898054) (lf 981896878013235276) (lf 79174434898054) (lf 79174434898054)) (node (lf 29140480991253) (lf 117653516222510) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709890977997) (lf 138003608682518) (lf 123709890977997) (lf 123709890977997)) (node (lf 3293453) (lf 990900780007997466) (lf 3293453) (lf 3293453))) (node (node (lf 2214797333) (lf 1144039658134208517) (lf 2214797333) (lf 2214797333)) (node (lf 1564735) (lf 9298185932829023305780) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 1022431476971077688) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522881) (lf 972880884745830438) (lf 3522881) (lf 3522881))) (node (node (lf 990895282450497676) (lf 1135019266887614540) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 13490512069) (lf 9298140910026889052236) (lf 13490512069) (lf 13490512069)) (node (lf 7449927759) (lf 6493974566855176880140) (lf 7449927759) (lf 7449927759)) (node (lf 3391859) (lf 140751985410136) (lf 3391859) (lf 3391859)))) (node (node (node (lf 598057) (lf 9060384814) (lf 598057) (lf 598057)) (node (lf 7046897705) (lf 138546787287084) (lf 7046897705) (lf 7046897705)) (node (lf 12618104419557713690646) (lf 9372081023002843512934) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1711436586065756268) (lf 7305739396888977145876) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11879456911) (lf 126452897726542) (lf 11879456911) (lf 11879456911)) (node (lf 103915996881045) (lf 1026943867054456878) (lf 103915996881045) (lf 103915996881045)) (node (lf 140202699612375) (lf 1022424878290599968) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227927) (lf 882808891795603488) (lf 3227927) (lf 3227927))) (node (node (lf 1269787) (lf 10603888684) (lf 1269787) (lf 1269787)) (node (lf 175925618933792) (lf 1026922976333381690) (lf 175925618933792) (lf 175925618933792)) (node (lf 127008761233574) (lf 17181728956) (lf 127008761233574) (lf 127008761233574)) (node (lf 3178833) (lf 140750106263600) (lf 3178833) (lf 3178833))) (node (node (lf 122606218076303) (lf 139648580960340) (lf 122606218076303) (lf 122606218076303)) (node (lf 14698520779) (lf 1008923970718318670) (lf 14698520779) (lf 14698520779)) (node (lf 130857723101360) (lf 103363489103884) (lf 130857723101360) (lf 130857723101360)) (node (lf 3359103) (lf 1153040264614051902) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1646761) (lf 1008905279020367879) (lf 1646761) (lf 1646761)) (node (lf 59926403915789) (lf 1144039658134208556) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777753) (lf 124809334849548) (lf 1777753) (lf 1777753)) (node (lf 1153061709118554334) (lf 846766899965755414) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 12013707411) (lf 138546787287047) (lf 12013707411) (lf 12013707411)) (node (lf 101167016493206) (lf 8043699249423435006004) (lf 101167016493206) (lf 101167016493206)) (node (lf 123710025212121) (lf 1022435873675477028) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227941) (lf 120957017325600) (lf 3227941) (lf 3227941))) (node (node (lf 102815008776339) (lf 125354929586222) (lf 102815008776339) (lf 102815008776339)) (node (lf 97926681115943860034904068) (lf 8265123232001670463546) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 811051) (lf 138003609075782) (lf 811051) (lf 811051)) (node (lf 3342681) (lf 7969849224932702535736) (lf 3342681) (lf 3342681))) (node (node (lf 10805829785) (lf 1135032461027147876) (lf 10805829785) (lf 10805829785)) (node (lf 114912724033677) (lf 1144052852273938510) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007267) (lf 1153006176531857422) (lf 2007267) (lf 2007267)) (node (lf 98966650806324) (lf 140752253911108) (lf 98966650806324) (lf 98966650806324)))))) (node (node (node (node (node (lf 286731) (lf 112160790339660) (lf 1153035867104346182) (lf 286731)) (node (lf 1008894837821472912) (lf 102258474074156) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8117504253868195217548) (lf 1144031961552699476) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056371) (lf 1153011674090078222) (lf 2056371) (lf 2056371))) (node (node (lf 1812062219) (lf 1035926879402246196) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994343) (lf 963869282075574318) (lf 34637904994343) (lf 34637904994343)) (node (lf 103971162662587912732344344) (lf 1022413881966198798) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249067261) (lf 999895884366217238) (lf 17249067261) (lf 17249067261))) (node (node (lf 12013756563) (lf 1008923973335646294) (lf 12013756563) (lf 12013756563)) (node (lf 1405154423310975000) (lf 9371864822732938641460) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 123710025179297) (lf 1022418281623388198) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260711) (lf 846773497975144484) (lf 3260711) (lf 3260711))) (node (node (lf 120409073868947) (lf 918833290633904180) (lf 120409073868947) (lf 120409073868947)) (node (lf 1026930679425286276) (lf 8412724206189379584058) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056429) (lf 124809469624400) (lf 2056429) (lf 2056429)) (node (lf 3490139) (lf 122060556140600) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597579) (lf 102263641554988) (lf 14899970152) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 981886979388424236) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027432081) (lf 9371927891819419615318) (lf 14027432081) (lf 14027432081)) (node (lf 16980549813) (lf 990900779202691086) (lf 16980549813) (lf 16980549813))) (node (node (lf 9887797105876965343236) (lf 1008908577555300357) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959840787) (lf 112155823800366) (lf 3959840787) (lf 3959840787)) (node (lf 122610379350219) (lf 138003608666132) (lf 122610379350219) (lf 122610379350219)) (node (lf 3383707) (lf 140752253534230) (lf 3383707) (lf 3383707))) (node (node (lf 1252047977019793414) (lf 1035951068658057312) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 103916399648939) (lf 9298122882434240004148) (lf 103916399648939) (lf 103916399648939)) (node (lf 9445746396616225063072) (lf 124809335144496) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3277113) (lf 1153035864822644772) (lf 3277113) (lf 3277113))) (node (node (lf 12684894349) (lf 1026922980225876026) (lf 12684894349) (lf 12684894349)) (node (lf 1646665) (lf 1008918473160163404) (lf 1646665) (lf 1646665)) (node (lf 8389501005) (lf 17181925598) (lf 8389501005) (lf 8389501005)) (node (lf 3178857) (lf 120959568150598) (lf 3178857) (lf 3178857)))) (node (node (node (lf 188423) (lf 139646432804869) (lf 188423) (lf 188423)) (node (lf 1035920284480454790) (lf 117653516173356) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 64327403610133) (lf 9371981937213971415130) (lf 64327403610133) (lf 64327403610133)) (node (lf 1007707) (lf 846764700808249364) (lf 1007707) (lf 1007707))) (node (node (lf 2214731791) (lf 1035940073541779532) (lf 2214731791) (lf 2214731791)) (node (lf 11363716797751741415444) (lf 139646433132590) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 139103322218701) (lf 1022424877887946778) (lf 139103322218701) (lf 139103322218701)) (node (lf 3260687) (lf 1153011675298037792) (lf 3260687) (lf 3260687))) (node (node (lf 5973155865) (lf 1135033558256893959) (lf 5973155865) (lf 5973155865)) (node (lf 12819325087) (lf 7896125300132025040954) (lf 12819325087) (lf 12819325087)) (node (lf 1099008066820260004) (lf 124806918635576) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162439) (lf 1153035864956862502) (lf 3162439) (lf 3162439))) (node (node (lf 122606352326811) (lf 123155906297934) (lf 122606352326811) (lf 122606352326811)) (node (lf 14564335817) (lf 9371954907919625748556) (lf 14564335817) (lf 14564335817)) (node (lf 1958119) (lf 7231862344203410636812) (lf 1958119) (lf 1958119)) (node (lf 3252619) (lf 17181687996) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1384583) (lf 125353251864622) (lf 1384583) (lf 1384583)) (node (lf 12416524453) (lf 1035945568885194796) (lf 12416524453) (lf 12416524453)) (node (lf 122610110881991) (lf 1022405085738827788) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445872513900345131196) (lf 122058408362004) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11879587985) (lf 139647037456462) (lf 11879587985) (lf 11879587985)) (node (lf 9002857884217955877012) (lf 1144039658134208558) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008928926708973726) (lf 124809469231136) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3244315) (lf 140750106132512) (lf 3244315) (lf 3244315))) (node (node (lf 1270064576834265106) (lf 126454441230380) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 14161584323) (lf 981886979388637242) (lf 14161584323) (lf 14161584323)) (node (lf 1621353597059530792) (lf 1022425980218163268) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3424597) (lf 1153029268558086192) (lf 3424597) (lf 3424597))) (node (node (lf 122608365592719) (lf 1144031963700510806) (lf 122608365592719) (lf 122608365592719)) (node (lf 44535388921925) (lf 1035947767908483150) (lf 44535388921925) (lf 44535388921925)) (node (lf 958563) (lf 1153035863212032012) (lf 958563) (lf 958563)) (node (lf 3506559) (lf 140750239891518) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548899) (lf 119857371734106) (lf 140752253927494) (lf 548899)) (node (lf 2886000675) (lf 119852807602220) (lf 2886000675) (lf 2886000675)) (node (lf 8707854109071898083468) (lf 1135026961187029076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1126034062429536434) (lf 846773496498749454) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 10403029131) (lf 1144013270325116980) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 1135006070465789998) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101272279) (lf 124809334865934) (lf 15101272279) (lf 15101272279)) (node (lf 2105597) (lf 972880883672088598) (lf 2105597) (lf 2105597))) (node (node (lf 46732801122323) (lf 1144031962157006934) (lf 46732801122323) (lf 46732801122323)) (node (lf 1515673) (lf 1026919677798498356) (lf 1515673) (lf 1515673)) (node (lf 123709890961617) (lf 1022435873809694758) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440941) (lf 1153018272636338212) (lf 3440941) (lf 3440941))) (node (node (lf 10805797005) (lf 981883685417205812) (lf 10805797005) (lf 10805797005)) (node (lf 56630687883331) (lf 8486529196882861523002) (lf 56630687883331) (lf 56630687883331)) (node (lf 2056431) (lf 140752723771472) (lf 2056431) (lf 2056431)) (node (lf 3408225) (lf 891817192441036862) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7158066364012550996100) (lf 8926167084) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 810740302977712260) (lf 1135009369000722476) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1728595) (lf 9298185951520720978006) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 999917874062229518) (lf 7986798679) (lf 7986798679))) (node (node (lf 918813498284261508) (lf 1135009369605242938) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170899) (lf 1135019264605519918) (lf 12148170899) (lf 12148170899)) (node (lf 122610245066907) (lf 1022413882503069718) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 846773497304055834) (lf 3260681) (lf 3260681))) (node (node (lf 14429642899) (lf 1144037459110920197) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 8486484157588052852788) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 811043) (lf 140752723509296) (lf 811043) (lf 811043)) (node (lf 3440955) (lf 140752253648932) (lf 3440955) (lf 3440955))) (node (node (lf 14832279693) (lf 112160789872716) (lf 14832279693) (lf 14832279693)) (node (lf 7047028807) (lf 1144026463994544204) (lf 7047028807) (lf 7047028807)) (node (lf 2072813) (lf 999877191997177868) (lf 2072813) (lf 2072813)) (node (lf 3391851) (lf 120960239239248) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1237127) (lf 98964972404782) (lf 1237127) (lf 1237127)) (node (lf 3825541159) (lf 138546787237932) (lf 3825541159) (lf 3825541159)) (node (lf 12544308434414017740820) (lf 9371972933313251541088) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056411) (lf 6125057704176870785044) (lf 2056411) (lf 2056411))) (node (node (lf 3288473613) (lf 1144026463994478599) (lf 3288473613) (lf 3288473613)) (node (lf 103915996995749) (lf 1035945568885194798) (lf 103915996995749) (lf 103915996995749)) (node (lf 1135030266232520908) (lf 124804905369626) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3195157) (lf 999895885037305888) (lf 3195157) (lf 3195157))) (node (node (lf 14563877015) (lf 1144040758250029158) (lf 14563877015) (lf 14563877015)) (node (lf 139650796044446) (lf 8486421110491804434490) (lf 139650796044446) (lf 139650796044446)) (node (lf 65427989127207) (lf 124807724630084) (lf 65427989127207) (lf 65427989127207)) (node (lf 3457357) (lf 999900284157624368) (lf 3457357) (lf 3457357))) (node (node (lf 105014166282383) (lf 139648580960334) (lf 105014166282383) (lf 105014166282383)) (node (lf 5167996995) (lf 9371981929517390020684) (lf 5167996995) (lf 5167996995)) (node (lf 17248936113) (lf 7674638245168773726220) (lf 17248936113) (lf 17248936113)) (node (lf 3375485) (lf 990900782423916606) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1384581) (lf 139646903238702) (lf 1384581) (lf 1384581)) (node (lf 3959791659) (lf 1035947767908483116) (lf 3959791659) (lf 3959791659)) (node (lf 122609976631447) (lf 1022418279878557708) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089087) (lf 999907978860085268) (lf 2089087) (lf 2089087))) (node (node (lf 1204243) (lf 123154362794068) (lf 1204243) (lf 1204243)) (node (lf 12416606359) (lf 8043618184630142189620) (lf 12416606359) (lf 12416606359)) (node (lf 1144036915530088606) (lf 1022408385884373028) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3211553) (lf 990899680899006496) (lf 3211553) (lf 3211553))) (node (node (lf 12550660251) (lf 102265185058862) (lf 12550660251) (lf 12550660251)) (node (lf 8338874188302428700867) (lf 1135009369000935482) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893003) (lf 124809469526084) (lf 893003) (lf 893003)) (node (lf 3424599) (lf 1153040263674527792) (lf 3424599) (lf 3424599))) (node (node (lf 8191210140627843104910) (lf 1135026963469008986) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12249124497688531386436) (lf 1035951066443415630) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974931) (lf 6789068429939049660430) (lf 974931) (lf 974931)) (node (lf 139647037456389) (lf 7969930296323065118788) (lf 139647037456389) (lf 139647037456389))))) (node (node (node (node (lf 1335429) (lf 126454441500774) (lf 122060556337232) (lf 1335429)) (node (lf 11476967587) (lf 918833285130780716) (lf 11476967587) (lf 11476967587)) (node (lf 53331750412365) (lf 1135030259721961556) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566517) (lf 972880883135217678) (lf 8389566517) (lf 8389566517))) (node (node (lf 11476787339) (lf 918836587491065914) (lf 11476787339) (lf 11476787339)) (node (lf 3288719405) (lf 102260219002926) (lf 3288719405) (lf 3288719405)) (node (lf 15101272217) (lf 1022407285298987028) (lf 15101272217) (lf 15101272217)) (node (lf 3162371) (lf 999903580947726358) (lf 3162371) (lf 3162371))) (node (node (lf 83418980840614172431630340) (lf 1035947770123173978) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638576115739) (lf 981883680853753908) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709890896033) (lf 140752723427366) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408175) (lf 855787294299766820) (lf 3408175) (lf 3408175))) (node (node (lf 12684845205) (lf 1135006072748081204) (lf 12684845205) (lf 12684845205)) (node (lf 98531217821732469624815622) (lf 9371981919621785370682) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859755) (lf 124809066119256) (lf 1859755) (lf 1859755)) (node (lf 3514795) (lf 122058542907454) (lf 3514795) (lf 3514795)))) (node (node (node (lf 303109) (lf 123151745122309) (lf 303109) (lf 303109)) (node (lf 1026919682362613892) (lf 963882476215304236) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14698602707) (lf 8412724223781565628506) (lf 14698602707) (lf 14698602707)) (node (lf 17248755897) (lf 140752387686414) (lf 17248755897) (lf 17248755897))) (node (node (lf 9961593089371192508422) (lf 112159112200268) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12550824099) (lf 126450682937390) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029609626) (lf 1022435872735952918) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195149) (lf 1153025968546758682) (lf 3195149) (lf 3195149))) (node (node (lf 2214797335) (lf 1035953267681312868) (lf 2214797335) (lf 2214797335)) (node (lf 16980091067) (lf 9298167918430513791028) (lf 16980091067) (lf 16980091067)) (node (lf 1859747) (lf 1022421581366280248) (lf 1859747) (lf 1859747)) (node (lf 3350935) (lf 1153022670817132582) (lf 3350935) (lf 3350935))) (node (node (lf 990879889287708812) (lf 1008918477321011276) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 5973352521) (lf 9371909871923351961676) (lf 5973352521) (lf 5973352521)) (node (lf 16980484301) (lf 7674512144379207122956) (lf 16980484301) (lf 16980484301)) (node (lf 3285391) (lf 120960776110168) (lf 3285391) (lf 3285391)))) (node (node (node (lf 204817) (lf 8926117934) (lf 204817) (lf 204817)) (node (lf 7046766629) (lf 123151745450028) (lf 7046766629) (lf 7046766629)) (node (lf 48934106488855) (lf 9298194966416557129828) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436586065756268) (lf 738671709728833556) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5436219409) (lf 119855827861582) (lf 5436219409) (lf 5436219409)) (node (lf 101716973625493) (lf 1026940568519524398) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202833862871) (lf 1022418281220735008) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326229) (lf 999900283083882528) (lf 3326229) (lf 3326229))) (node (node (lf 14563942553) (lf 98966650126380) (lf 14563942553) (lf 14563942553)) (node (lf 3825606689) (lf 963872580610670650) (lf 3825606689) (lf 3825606689)) (node (lf 131407143297191) (lf 15235530940) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440975) (lf 972880885416919088) (lf 3440975) (lf 3440975))) (node (node (lf 105014032031895) (lf 125354929586260) (lf 105014032031895) (lf 105014032031895)) (node (lf 6107521091) (lf 126450682986574) (lf 6107521091) (lf 6107521091)) (node (lf 17248690353) (lf 855787292689154060) (lf 17248690353) (lf 17248690353)) (node (lf 3473789) (lf 999913479236878398) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1646737) (lf 98964972666932) (lf 1646737) (lf 1646737)) (node (lf 102266058326154) (lf 1135030259721961516) (lf 102266058326154) (lf 102266058326154)) (node (lf 972895731106496662) (lf 1022425976460066828) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1720444884832075838) (lf 140752387735572) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1812127763) (lf 126452897726548) (lf 1812127763) (lf 1812127763)) (node (lf 12819161239) (lf 918833285265195060) (lf 12819161239) (lf 12819161239)) (node (lf 193520556769312) (lf 1022424878559035428) (lf 193520556769312) (lf 193520556769312)) (node (lf 3424547) (lf 1153035864554209312) (lf 3424547) (lf 3424547))) (node (node (lf 12550627467) (lf 117658348077102) (lf 12550627467) (lf 12550627467)) (node (lf 55531042086981) (lf 8486466146488078221370) (lf 55531042086981) (lf 55531042086981)) (node (lf 909387) (lf 1022435875957178438) (lf 909387) (lf 909387)) (node (lf 3211609) (lf 855787295641944120) (lf 3211609) (lf 3211609))) (node (node (lf 6509830169) (lf 1135030262003892320) (lf 6509830169) (lf 6509830169)) (node (lf 114912724082829) (lf 1135032458745249870) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 999881590177972238) (lf 679987) (lf 679987)) (node (lf 10604290094) (lf 1153035866970128452) (lf 10604290094) (lf 10604290094))))) (node (node (node (node (lf 1335431) (lf 139648581034110) (lf 122060556402776) (lf 1335431)) (node (lf 1351717) (lf 1144013269854748716) (lf 1351717) (lf 1351717)) (node (lf 12396644407632502259728) (lf 1135033558256894036) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2072821) (lf 990896381156114446) (lf 2072821) (lf 2072821))) (node (node (lf 7453250302387237781643) (lf 102263507550266) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959857203) (lf 1026922976333217838) (lf 3959857203) (lf 3959857203)) (node (lf 1558312547387064346) (lf 1022424877485293588) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3416479) (lf 999907978994302998) (lf 3416479) (lf 3416479))) (node (node (lf 810731505810817156) (lf 1144034160575987719) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104749883086422042) (lf 1135006070466052148) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 141302345441441) (lf 1022424879364341808) (lf 141302345441441) (lf 141302345441441)) (node (lf 3375413) (lf 1153025969217847332) (lf 3375413) (lf 3375413))) (node (node (lf 14832607387) (lf 102265185271866) (lf 14832607387) (lf 14832607387)) (node (lf 1035937878814244998) (lf 1135019264605536332) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 15235514472) (lf 1941613) (lf 1941613)) (node (lf 3506533) (lf 122058945560644) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1351813) (lf 126452763508780) (lf 1351813) (lf 1351813)) (node (lf 10847144904496058220550) (lf 1035940071326973996) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14698569875) (lf 8486529214475047567450) (lf 14698569875) (lf 14698569875)) (node (lf 16376332472) (lf 846759203250028564) (lf 16376332472) (lf 16376332472))) (node (node (lf 86871083442310) (lf 1008918475777507404) (lf 86871083442310) (lf 86871083442310)) (node (lf 31339638464533) (lf 119852807913518) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101305051) (lf 124804636934166) (lf 15101305051) (lf 15101305051)) (node (lf 3326221) (lf 1153030366593335322) (lf 3326221) (lf 3326221))) (node (node (lf 3825410069) (lf 1144039658604183652) (lf 3825410069) (lf 3825410069)) (node (lf 4228341807) (lf 9371972909123995729972) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280612) (lf 124809335210040) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 140750106181670) (lf 3547567) (lf 3547567))) (node (node (lf 990895282853150860) (lf 1144026466142371916) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 14027399367) (lf 9371927886321861476428) (lf 14027399367) (lf 14027399367)) (node (lf 7449927727) (lf 846764700271378444) (lf 7449927727) (lf 7449927727)) (node (lf 3424627) (lf 14899970236) (lf 3424627) (lf 3424627)))) (node (node (node (lf 79791760605869320014184452) (lf 117656670355502) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11342766245) (lf 139646433132588) (lf 11342766245) (lf 11342766245)) (node (lf 12618104419007622332438) (lf 1022395190134030348) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 208915598835820) (lf 990893083023835156) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 14026940559) (lf 138547391594574) (lf 14026940559) (lf 14026940559)) (node (lf 6936804533563976614036) (lf 1135030259721961518) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610245099679) (lf 1022425977802244128) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277079) (lf 936852087324147744) (lf 3277079) (lf 3277079))) (node (node (lf 50031738707987) (lf 117658348077100) (lf 50031738707987) (lf 50031738707987)) (node (lf 1597507) (lf 1035930175722340410) (lf 1597507) (lf 1597507)) (node (lf 1071983720075411622) (lf 17181925564) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3211601) (lf 7969849220534656024624) (lf 3211601) (lf 3211601))) (node (node (lf 122608365592731) (lf 1008923974879150166) (lf 122608365592731) (lf 122608365592731)) (node (lf 13758980235) (lf 1135024762163740750) (lf 13758980235) (lf 13758980235)) (node (lf 1153052362329948336) (lf 140750105968652) (lf 1153052362329948336) (lf 1153052362329948336)) (node (lf 3383707) (lf 122060556189758) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7379454317793767374980) (lf 1026919680013271092) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11068532859376786292772) (lf 1144040757645852716) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53332287348821) (lf 124809469067276) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153061709118554302) (lf 999889287296352278) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 14161191059) (lf 138547525812308) (lf 14161191059) (lf 14161191059)) (node (lf 104465954029718) (lf 8265060178308352278580) (lf 104465954029718) (lf 104465954029718)) (node (lf 123710025212113) (lf 124809335046180) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309861) (lf 140752253616160) (lf 3309861) (lf 3309861))) (node (node (lf 120407194820755) (lf 126454441230382) (lf 120407194820755) (lf 120407194820755)) (node (lf 125907840311491) (lf 8412697184591615311930) (lf 125907840311491) (lf 125907840311491)) (node (lf 614443) (lf 124807858159686) (lf 614443) (lf 614443)) (node (lf 3359067) (lf 999903583229427768) (lf 3359067) (lf 3359067))) (node (node (lf 10805829777) (lf 1144039660281905252) (lf 10805829777) (lf 10805829777)) (node (lf 121510062301325) (lf 981902372551442516) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007251) (lf 6051252710184853962766) (lf 2007251) (lf 2007251)) (node (lf 102265185673274) (lf 140752388128836) (lf 102265185673274) (lf 102265185673274)))))))
set_option maxRecDepth 524288 in
private def p30841 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c489c839d103210b48bf867712a145fe87d912108ce0bc43204819891e190417a847509b220628bec5c70ab545ee27190fa9cab44e472a89510b9219fc1a68818a2f341b439c517784da0a3a3bfc77f0fbe1e3427a5175891e18e272ac06b00de210c72a894522e7171c8b8c29b0bb53956315886b0c8a18ec181903c9c9f00f401f8e571caa154472747818a6245ca33bc8df082a01043c083cb0b22165433b9171127245ce3108544a2e32514315852b10d60d0c42185a520852466035806f05351d6e14e91488cef17043228559071a104c3ad87970fce19da3c0c5c10c8a00ec020840d0f0219de33b834310d51e063f087d30f02130c47d891908660f5424e516f8f721e72356c7c70d5a017a20fc41f227744ec02f516d8f361f243ea516b829a01fa8a8d151091545a6187807e8db31f2c36c5167892e01fa8a2c15522891ef63e987bd0bf11abe357805ea29f07ec8a786dca2c7458c08a91658eee1b3e3e686cea2c70ecc246516180be02948afd14b0d5545760788124a2b70e44629508fa11e1ada8acc49722af10ac03f514d868245328aac61b0f7f1f243df85f88ef31f1c3bc51538dda1b063e586c0a2a31de48a7c7c70de1453619f8aeaa2971f3435b514982620bf28a3c157228b039c03f5143878e18e289cc5fb227218ea8a0c39111b544fe35b87cd0db544f61b88448922b2454489807e8d5f1abc08a87b70da544ee35687c70ec144e62c785db0bb244de075913584d20a6a37ec7c70df944ce49f894300fd44c606f807ea25f40ec1ac512d82b201fa895c26f0639195682086150ade1952894c43706d60e72893c30105f204040a68132a24b0ae415b90c0a2471cd439f8788a24319342e5867ea0d341a43bf51118c8e444288fc0e7040d1dbe3e4876ea23b11fc810511b8f2e1d6a88cc15904d2445e075807ea22b1cfc39a47a58f721e92350c5810d421cc2889c297052144461a086768fbb1f7439586738c8a19cc2f88318a21f41b43e7510d886a1272885c7d30f1d429629690a4a21318ac2dd8670a20f037405d51058b2a182425c5103852e0d6a862c65120660cc481a82b705724312371c7cb0dc544063799095a12a017a819c6510b3609cc13a90328e531e2c39450ff886a116a353c6a70e1543f62d885d88f631ec42c050fb8b9219f287cc6430c5a19d2861c6510c1a0adc15c90c3097543de32884b50c1a0cca34fc69f0fa143d615890aaa163191c1e885a7216143ce0b790e4a1e31f7c3bf50ef8c8a19da0c4c65104ea062419850ed8b8219da197c651065d43ae32185a9052e196c1ad90e98fa21f4c39d4753a0d21d4a3cac6430fba1f84353869f0f9e1e0487446a38d461e52874c4a1093e15bc2f48654a147194415890a2a1cf11fc22d50e58ca20ac41a3832ca1af16a486b8670a1c719440c290b8a1c304c418050df8e160a0a86ec6450caa42a486dc6450c5616ec33945558a5a155286cc5a70cbf185432f50d7a152196a86ac25f0a8d1eb635387ad0b01434e2c087cf0fbe1eb2868c5330a6e091a3c3c6a30f0d42ce32890b2a19f169c866c64521921954865c7cf0d4e1dfc3ee873ca1930f542e086450bca17a433890670939431e3e98780a18b0f8c861c3e1005d43061ef83db005d42fe3389067a0ce1e0285ec5ef0ce142ee29a8537005d42e621b84df097542de3168670a16b1f5c3a7c7b90e9d42ce19b866ca1631f8434f87810fba1a9c3e786550bd21272857c6450ce542b629886250b66151a855c13105f542a684d87dc8cf3191433c47a38f921e8a853c271051d42961c885548ee31e943dc87708cf309b41a186788e3716043c286a18f721ec233cc6790fca1a8438d8297051d428e1a3832aa14310c422c509f886e137c098847a8ce31914338474d8efe1f7c3a6509d8efe426e3ef87cea1331ee438d509781f6047a84ac7b70d5d424e1b1839e85d300fc12f821504650b7e16f860105d14246367908f8f9a1bba0b4c4370969059e0b4800502cd423607f80fd0c1d422e155832aa1130aa417d50878a1a142c2ef508588c2183a841c03d02a201fa2abc5330aae1672840c215046141fe31182e2a0fb0ef41df8404a0f70f742ce46fb8f9a1bea83cc155040d1d1e3e587468cbb1a9c3e7865ca0ef192c2d986250ccd41d603984988f671d442c086a30f6541ce218847f08b141c60bf8183005d41be21b864f09760f841cf506d8fbe1caa835d05b09e941a63ef878ca0cf1a7c3f043f1882e0f341f85031a06212ea832c41709f1412e295861b0b4a412a173c2ab05cd418e23f84f4a0c314c42a2432f865a0cbc300858b0cd9417e32783dd09711cf632285c107aa19c42f7849c8d4b1a9439e505d878a18e282dd0390f19416632d85710631415e1bf802ea0ab185c2d48656a09f191482a472d8c8a413c35387cf208e1cb434f87e120ab19d433b85e50ad6195a823c31b0bd6411a829c7e120a31f4c396504f8c8a1cac3ee831b0be219d2826c29f0631412e1118540a093105c27a5047863a15c432b50458c8a1dfc3c086a70d3e1f3c3f086550ad619c2821c6450b8609b433987af8b021f843e987aea083191c219849ca07f0d8c1de8621070d40f614b85c306860d64339903b8e7240e63ef87dca06f16a432d5035897218341985033897240c621e843f005d40be1e683910825) (ReplayFast.packedGroup 6 0x1c163e387048dbb1f1c36e46d18f8e1b42389c73f0e251dce3cb87728ed71e5c3b547518f2e1d423cdc7b90f61084e3e482128e431f2439047678f921d9a3a2c7c90f351cde39b87448f531cdc3d5477d8e6e1df23b1c7370ec51d2e39b874a8f171e2c3d4471d8f161c72384c78b0e111bfe3c586fe8d331f3434c46e58f9a1b9234bc7cb0d2d1c063e587008bf31f142fc46f78f8617e237ac7c10bf11ace3dd85f88b031ed42c042138dee084a358c6f50425017e359805e8d571ac402f46a98d56017a34ec6a900bd004634e80108d371a6c00846998d320042876c64521d90c6632483188637192418d431f8c920c7a32dc6430cb5128632384a0893b191c24e449f8c8e127a251c647094514fe295853e8a8314ac2a046b78c9a1ada883c04d220d44a60299128a1f7193487d50d58a62435284bc03d212d424e0299092a323170485b50b98c9e42e20b4c64f02d1422e328908aa103097c840424780a2091a1d0c05307410e9602983a4873f014c1cf439d80a60e721d1c05307451a0632686808cff193433f467d8c9a19f2341c64d0d0508c601f8230896f193c25b44b58c9e12d2199c651066512ee32784ba8967193c25944b98c9e12e2334c64b0cd1087629b821c86df14d41b740bd809a02f2060c04d0181157e299855e8267013c09940bf809a02fa05dc04d017502be01d80ae823f00f408f45478a62151a2aec5330ab9156e299855a8ab314cc2ac422f807e08ba11bc03f046d08ce01f8232846b00fc11a438580820e121c1c04107050e260208388870f01041c3438b80820e2a195c65106550cb6328832c8663194419850558c8641522a4c5310a91152e298854a8cdb192c336466b8c9619aa333c64b0ccd19963258664a2bf190c8af4e6f807e39ba8c7c5ad0f0144163279104a1a30144868503f808240fa34bc697002146362838498a31702642ce51898c1e042c8c051878b2e09d4139860f230b10e421d802ea3073b9c7da84f31f7946062cb91809b57050401c8daaa303165404f90baa2ff0be40f282fca2fb3b9c7bd83571eb945de0118440a2e706fc0dc808f015d45c62fe8638a2cf188431c51638b4a088c13f50e185620d1c870515f8c8e19146245087a10e442e02984789ff718ac3168c329fa30c3c7e84f2ba04e3cac29d8ffa8a8b188482e8544a1373bbc29d8ec4a10f11e423a836b073d413624a9166a003053c0a6863c9fa30c3403f4e71861a18ea737c067003e08ca6f8ce711be210447374f299c423f5c2088fd09e47013c02883009a2b0c3c09482fa8e6b1cd439f8d148cbb190c32e4f158c2609c46e5c3451b951f4688587d09b97170c395c6431b951a9e353872a9e1b1c7c16183030c753c2e30985a10caf190c32b4f098a6645f2781c7230e231ee43884ec79e3a39a415f8f7a802f005c2c6806b00de45c272bc3d52081393e2d086131cad02ce64e8cf5057e34d200bc0b32272005c72742e7866a00f401f862305cd393e035806f0cee393c8b988849c9f393c33b884f068601043c0887f1073184c41c4e4f8cee223c35b834d0ff521a637181629073168486e46598c861962350c2712099005e00b86a10166185c020878100d601bc14d8e5510d2219c41c89350686380e2d490dc90d316847818223007e3c740d58f2e802f44e4350886900821e0400b893e90d301b4035806f21f6172435b81d30536421c1034017857602cc035803f00de44e429585a110d20a6c19d8e55002d21a6035803f00de37fc437829b1c051a86059861700821e04035806f22721a844338869127e0d0c14d88391caa16a486e893490d31adc1a688128d4302cc30b82bb00d601bc89c85a105363954727833b10d21684295803f002f005c1118f1c802f005c00982770c8621244128821107e1724138829f067e16fc2ce831907961a82727c06b00de0a6c2d086171bfe393c434cf03044600fc7638f0f052e0d5486e88689e07185c410883f1caf0d0c86e4e558b8e176a727c06b00de0a6c01f886f1c07212414b82231e1d37fe1a486b69b97195c3eed09b0fb937166e28f988eb31ee43ac4dc986860d044284dc58a763e3232ec65d0e5536ee3ed86a506b136ae22291629113222433bc6230ced34563f490da9a070b0c3cec79d0f721c8a47dc79b0f921c3a46fc29722ed20662c985de8fdb0e447f44677807a00fc15486768e2b1f7c38a467786160b92059c0b3007e3714681456184963452182d15f00bd02ce02087811272395431180b30fda21ac035803f00de210c14d82971e0e06ac78540b3860a158443586770166237a33bc86b1b8a36ec42143058cee251472a8623111223ec0208781127200f401f85630442395c79184451e5218d41828f148ac31584035801300c2371405e8819007600fc6d580cd1bfd206601d803f1031371672a8623111201043c09001127136ee035801300c200fc0378297053602f470147eda00222222b0c56110d51ade2e4867e8ac336ec02087811272395433b85610c46222447d9001128a1fb401d803100c2006401f8071073e393c088805f0d561f3435b8f03014a372c6e485511b893c0e035806f053600fc14b8f0d1e12154478150018446210a2b0c94511f601042b08375200136ee33b8061002e01bc1234819818e03146dd46779caa45f42e385d90ab217fc03580610032)) (q (ReplayFast.packedGroup 6 0x196a8bcd17906b14bae32692e98552183a973c26f06314b960ab92e381d2081a970c2af02360b8a96fc30b21114b762a8902aa5b7054c24c52d982f64b5e21b91faa437194490d52d5851a08f2081c1050206183a969c00d000a104405b83930d971d2c36552d1a59a1a72207c14f08d604ca203c5830b221022201c40f0b12101a1fcc40307f21672967c2b704e60cc295fc3a906c2045495f8378a59b1b6409152cb85ae047a964c74b0dc11c7602580471d3d0a66355871d05314b1e27990248e6f0de439b86bea58b01f403c8498a587048c005823ca583160c2c8840aa57f1cdc36b52bd9ee24aee0d58f5ca5730ebc35652b78c2e195a95ac2a905f14ace313866ca563119c24c52af87f610b293fc0d924fd041e083860e8dff037c05e46d5843208ca35ec50f0931016e02d805900ba089437f86d50d7a4ab6089800501494aae3108546a5530bbc30752a787f60e0a952c0f302294a8e04b80bca54311c41ce529f8db64a763678114a53703c408a86cd0db21eda37cc7010df14a560419294a533452c3615259822649640925295816e4a54361529781ee059409286dd0dcd4a568a580a6a5271b8c35a5291811a036405d4673a07241b4339473b8e761ce482890390ce54a3e30582fca51b17b42fa928ba15e4a268298318a50f0994119528584ce08c2941c0e720f14a0609b927301ee1b1436e8124883f0edc27980d5083d49fe04680aea4fb10dc23a527b886a10c46075255a4aa0d6229ed16d0a7949e62f88318a4ef0bc4784527581ee048a939c087016d394e01a8039006e394a934c26924d149c60719134a4df1aac3c58568a4db09c4148526b870e1012934c0dd0535499e020803b08114996134926380ee0a6a930d05b09f148e63289238a4bf10c4226525d81b602fa92dc11324b31b3c36d52578b8642ba92ac70d0e75494e12b9094a4a318548dc523b85620d2491d923ca43b168c90e524f8d761b4a926c3d107e5492e84a877b0911492630f8638a48f169c32d5245820204ca921c5ef0aee1272920c30b246148fe3f387d9209d48f61a4867ea477164c19952398562183a91bc47d0c71489e3119226a46b088c30d853ea467170c8775231855241fa917c787245b1f64906c6150cb1482e905920d0ccd48ae30f863ca4530acc1235227861618f2912c5710cad488e154830b05c1488611182c2a43f10cc24f521d86ee1502908c3352421486e15591872115486632b90a90ce9485e8c38330a42b18a4830457b8af61272909c333033e0caa908c2ab065940c62e29030a41f185c32c456d8ada195a873c43121cd48362c1867ea417180433f8593065548262b98670a40f04340da52058d9e1aa2901c615233e427478652018ade195a8ffc17b218947f62188448a3f70f7426184b8a3f30aac30751f78c2a11fc32c87d109ed44ee89d841ca3eb133433651e1886647828f9c38d08e5479e30a862d08fe479c27b51f18c1e47be1b38382a3db172c33e5045a08a12742b7857723d7195c8548670a3d318743df51e18c2a1954822849d0fc247828f3c78f0f1a1a7c81c91e58cae15ac33851e3a07212748f0c5770ce1477e1bb8619086211243b2874908b20e342ac51dd8f0e127a8edd0a90cad476610c822ea3af1dac3ec51d586c60e728d6d19f082e45ee8bd87d88ed3168c23f861908620ddc22483ef0e9e1da2263c4c723593bde26586649de73bdc77984111c01474e863849ca3a30de439b805ea39f16cc3128664a39b16d41c09060a3971e1c37b51b18b6646c28e4c3772379471e30f915ca38b0cd419851c388b21dbc3c151c184a21ab28dfc2231bfd030604a80c0a06f168c81b51bda0de3c328ddc7e1218e3c328dcc5a90cad46de1bb8ffc8cab431c34f8654a36b0ddc23f84310c3211228d9c1250db21a728d8c62520c146be2658668a35b16dc33251ab812a02ea8d4c5890cc9401620b9004a0d341a427b51a78a7a469622491a38ed61e7a8d0c4c50cc9467e2d38656a33b16dc26086648f77105c3dd519b8b4e451484e8656a333037c05f51978eb21e128cac5b70ccd464e26685b70cd545ee35184f4a2bb16dc8acc4cd0cc9451621a912b87a21272893c265046d443630f863aa1af0f5424e506f889241663b38782a08f169c86e503d886e12ca81bc3770a791d5e3ab876f08b140d606e80bea06309b43cd502f8f0e1272786c3d1208137fe30d8f0c8fbf190c86b47d38c8641623e6c42922b11f2e79191268cab190c32a47c98c9e40c23e3c643208d1f16322903c8a8b14c42a246798b8619e23e1c05320dd1f0632890348f7716f481747b98c9a37fa350c6490d411ede023915c8f6b19348bd47b184d245123d5c64922551e5e323910c8edb190c81b431d8c920c7229ec52b0a79044e01a8112844f00dc1134225806e08921bdc03906f50de601c8378814b00cc05240a78066029a054c033015104960238124824f011c0934123808e048a08bc035022d02d602280b4816f011405b423f809208fa11ec0490479046601a811886fb00e41be42418092090208ac03502290e560258394872f012c1cb439380960e4a33ac6450ce91c363e9870c8d671f7c35946b18fbe1ac23a4c7df0ed900463db80108e871edc3a147078f6e1c1a35dc7b70d751b1e3db86c68e831edc3a4469b8f8e1a6a39fc7c70e81) (ReplayFast.packedGroup 6 0x22060228880a66b0ef499a536781b24d9aa0dc3c526a144e62c39138a1270ef48495081807e42023d7c52d0f5e436a157c2af283505ce860912502e60cc28b2c14122c945e619f9179274950f688a87db0cb150ee0ff81fd00fd50e68368318a86f0f7426184b6a86b463c2e39433a7a21562a18ca570b52305c3478a570b4a304c2d48c170b562e9c26691cea85f15ac2b8928aa25b09a4896542d84ca08ba9f8c38327e20e1aa15c3b701ae1a72a14c3bf07454a8e023813b0d59485611792150461498e03e9262a317037405e92a3231546ae06f81dd2355509e0a386aca84b420499786292399508e01c873f0d5a000c1bc542185124e22a0fc04101ca0ff403f80210709027604e809b0b3950761f293d0a1ab4354123541b855a00baa0cc0df0859061e0c3802ea82f169c1e883eea82b1a2487d51f98ca247e2a09c4cd256550460bb81732175503e1e683ee898f187c263540d877e0e7aa05c34724215026a0489c709c62f72a04c4db09ae270aa03c7e921dd501625b84b9086e13b2990c60105f5404e306930f264138be71790130822402aa01c5c70ab150062e385dca07b137c81e53ff82ca1b8c366529f81e24a7a9fec1c503a612da9fdc47102654fe68a593c8a7ef16b42a352cd860e4b3439253f381064fca9fac0c51b994f7614693dca7e7031405353f18b6a151a9f7c20b04794fb61e0807ea757021c9d553eb8066035409b804725a14fa631a908ca11f423c05353e783c64a429f2c1d125214f8e84a877b09154f8684a86f303f54f7e06f80baa7bb154412053db8c62040a8c6c3c102ae119c8c653d98d72029c1f28382a7af0214068830527954f562138384820f0424083529da5920e5a3bbc489253a1dda998d33103f54f4e1df839ca7a30d8c1de8382a79f0ff421653cd878a12629e5c0d107da029a9e4c085014d453e09b914f02494dde24d84e6a53f04d494f9376a78f071c10353c58106031405b53c38b5a176a9e0c10302654efe34486b6a77b0f041ce53bb81f6078409953b985d6183a40ec81f103a01fa95cc04b25714ede31182ab21094ed600a801d00fd0b66009801b00fd0b2e16c82cb0c1d4ec60ec93b0a6730f1c99c42db88020e0a166c11f059a0b6c30753b3827a4a92049c091012616729d8c46924894ebe1e3814f08d212629d6c28d01694cbe12f932ea757104405b46af806a1aba9d4c1db235549160a79244a74f1ba435d80a6a74b0cfc35053a386ce0e229d0c1d924894e7e22b812487ef03941fb8093015d4e7607982bf02254e6e0a7846902654e6602483af0aa21aac384823e846700b41195397806e04ec02383bb24a54e5609b80f7229e048a8b2c11522ca121a082c46f020a04ca83ac07720e9089e125820b044d4e4e1338546a53704d494d5391885a4e3e2d8840ca12307ec8488114a3ab0ef48ea538d848e009405e538b80720ecc84a52a787864a9a9c4c0870169352e1a98d4aa70f346c1ab8d34a70b025485d5281818e4a029c1c30b26754e060278051251d4c2e219930aa6ff031c646537da07219d29bdcc950282338a9bcc13526ef03c4091536f8c16073c0e48300a6d74dac6b983b11b1515869b785611a0132860a2813d19414dd60669373810a0292943c5310a6e4a1a9b8cd5109e6354a9b7c25704a233ba9b6c039006e33da9b5c3b9076a35a263cc0cd01aa31e2956c6ad0d521ae436792aca6d30b5c99d5367811a02f29b2cce71b0e13cc6c9536381e636aa9b0c0cd010a0294847d08f03f54cee298853726754d7e836871ea6bb14ec66e535b826e049265ac04b008e32d29acc6090a6614d41cf8476a6af33946c284f31b21469e2d18377234d4d5666e844519c54d4e21a849ea6a314c429a8386a69b4d34669534f8f161aaa9a6c55119bd36666cc8d8f09e633b29a5c1350531351e6808ca9057e351a9a4c3c3070d4d1e0e482faa68b351c1ab8d2aa68733cc29d8d38a683339469f83571a4d4cfe072842ca67b182c299853700f2056412382fca28717f48a141838e021a720bfc18302fe42ea99dc2670465352630d853b0585335e66b8cd1057e3252697cced1a920d5c697533384c2091a712c68721f505d60bc8175005d22060238df92666188c0248e0d05ea384c999804b1c52425c6f9903f0c42389417488811c714ce6074842ca66f188c84b533586c60e1a440ce07057e14ec44053338092383417a863aa6631bbc3678112a12f052484b532f842a08ba798c28d1e612a3630b861315194cb615b827306554cae6ed8f1b04f63d6a994c6330c1d43160bd84c321894c9e06d91aaa64b013c02681f2a64706148619320897b0f7425e84b6a643061498f8332a1871834861531f8b3609cc13a87c8a63b0f74259531b84ce08da98cc02904654bee7848e5525e6098497d531783be13aa98ac6c70dd1411631684352089178e21a930c8bc3178c2c185e0a62716c421285d8a623052c099530f8c1a1294257903306654c3632b909d21ad4c2e3bf90d6a18712ec1f190c2a61310dc2395307895e4312982c3cd08254c0e81c9108a6030f7485c52ff848e0be297ec26505354bee075829aa5f342bc2bc8318a5ef0ac419552f587de10542ec52f38b8e176237ac79b0de94bc68b787848ea31d443cf505da0ba0e2a269c4d30cf94bbe1a0826f25154bb686b87870fb2))) (q (q (ReplayFast.packedGroup 6 0x4722ab0d42f23b5557e1389558aabb09c42d09558aab714cca4e5557803a555aaacc65d0631555e032811ea3eb16dc8fa5555809e01340f45553886610c46115225a0a21a7c9128318aaa309c43d6554f84de49448878318865f0cdc197520b866e482aaa6c64904de520a260c3dd098240f2a41c3cd290515ee32386710fc615ec3f0554ba1020bf2aa4c8fb22c5551e11192350f3a0b12aa2c29f04de088c18f935f05894a2e1a285c304e24a2aaa1c43724714ace19c92b2aa831efca9fc783093941662269059093954f6322852d0b761bd2a9dd06d0f3154e631383390ccd1eb62e283cd0f5952e61ea94b8a63b130c98e55378b5a4182a9ac60d292e0f8425d55338faa1d9c2265531a8de54be1bf836eaa5b05e41f184baa93714b4a4d546d8b7615526e5c26f0b52372a900d0c70d3e4804a36552ba65a091aa94c38907914a561309294aa4f036c05d5525886e04c426f8474a8430324a1054978566525aa3fc17128fd0d961b293a30975548ea7287e28e5b0d043965521830a51faa8fc5af0d0e1992a3fc4df02d13df67658f7ca39351cc8e444b38966067c25d432f82f61314197947f0cf619a42ff860102f61314198859b097154768369442a8b70524a2d551b8686495a3d7c5bb0f5d54668dd8674a867171ca1950bfa17e3c32a19d43320c14bd62d1837707a217242d78f0d0f0a1d3c97a55178f0e3c32a8ad3a515c115ee3df90c70af517e632285f8aa230cdc87947bd8c9241443de52f98b86544292ad451052e4952946d06721ad17e694685f90f7e44543f192f8a51b15f49465509aa122e341a18a9caa270d0c4bd409583e207b404a80bcaa23170455a543da87a1a82a87cfbd1f461114734550d8b52476aa05c16f2815542e9b381eaaa130d0419f8ae0aa0f098414d55058a5a0f54a4d550382f64842a80c335218953fe2118386a9fb05ec81954fb89ba19f233fc34d0cfd53e61a686b68f7b17d43de54f7867e25eaa7ac171286d53ce1e1838aa9e30ddc5c354ef8b4e2f02834d0691cad496e078813524b545e614b9178a9db055c10343098552047418482e2a9d70f141c547b38f66503a3bfc4170efe3c32a39c041007e152a8e4d4730a8d3b7e1a594de9dbb10cc8e44dbf9b7e3b7c1f68edca9d30f7420554e78faa53963b38448a9c7054408f548f8b5246e414b826d291e1f5aa70c52d0b7a0f543cd443b825e10ec085417d85620d1ca2e81811e4605f485d54df82de4842880c1fb00924402a6eca43052e2ac2a6dc5950c1d51861a39460a9b3188c15591872389535e157860ea9ab188c154830b25be0b9408e945aa9a7185432194d18862522a2fac57d0bea0c62a67c33f1305533634b86b4a4fb123c93e54cb8c460c2c31f437b8a760deaa64ca731cae2942a63c1ed212e07bc9b381b6a98b17fc31f51c585564712a61c3b90d5953061bb940ea97f11f489e54bd830a5172149c049008a0a4aa5dc6010c7d52e62e2879a8abf0144029855ea96f08f438386dea96b01f4123546588665192a59c21505f952c610a8246a95f02dc8a9d15303f5423e04280cd211d496e92d8122a95b03cc089533181e604f499854ab8ec21cfc1bd548b8a5a522a8d1d1a30a81488e3119222a953043422654a7867e09c418e54a58a5e0a0aa51c1bb05ba06da37bc4490ed61bdaa50c52d0b7a1e6aa4fd1230639527621b860ea93716f43d6549986fe4182a4bc2b5005d5256251857f0639524e1c38402a82716dca095491867a0d62a47c7110505523626a81710979522e31787be8e731cc483690990e720a3c1ac948984720c0c17c5487878a0e0a9f1c14127c551961ea84a2a42b51940c54f85a42a15226eacf8507da375283dc5b120f501ce03c80730535521607180aea90716ac3cd5481a63e430c198547f896a12dc306859b0661415e3149056a8fb10cc1e884a2a8f7160c2c8840486cb0d941c45479878a0e1aa3bc1bf01c645caa3ac7851e19415e2da906120ae151aa39c22b005d519e8309467070551c60a9811ea8df014c1cd802ea017098c1234f4d8722402a769c14f02653b2e769835106a63b2a769cf4d06aa3b4aa36c433094551ae027804d03e151a61b68440a1ef43dc2cd84b6a8cf01f41178546a8cb009c220546382de5172a30c18509aa517e98f90c30665415e1159056a8bb0ac41a38332a3a742dc21a91d30fc1516e07d81328a7f1684309853ea8b312fca2bd45302ea515625a84b7087e0f8c0175453887a0f842595451852e09b48b154398f9e15e4a1c544f82f60ac4198544da2c6512e38987daa8931904a23c51d0bc1476e8ed90aea2af10a48ab5445a56e443c3505443853e4b9aa12c0110dd2059290bc651242d1ebe32287ae8eef05043bb52cd82724b329ccc25127310b360a882cca12304f4848441f828a107a8c3c651230d47f630a91fca76f19449db514f81ee453a9eec25127b94fae07b93eaa5a7032c9695307894a4c1a946c573251946f621991bca39318648e4541f807e50929d5c3c3283d4e7609f939ca73f032c9d5538d82764e7a94ac0dd271914be0629294842714bc10946b18a5e1ac2a09c33928254eee0a493baa75f14149d742db878a0b6a99cc51d26714cf60a7933ca597054496552b586164ad2a20c5ad25e54a861df92a0a87f099411847b7826a1eda263c691098d) (ReplayFast.packedGroup 6 0xd04395c72b2bca17ac94455e5a15e179439555e38b5e54e2af0c7870fce1e2488a95b0856f0adc1398332a93b09ec63350a58b7a4292250c3d50941023e047802ea4fb193ca4e47a58f4a49f2ab0c5f70bde17a4a1cc341285e5584a1c8656abbf188c01f803d05c957760b791c4abb716ac13f468d8d1a43eaaecc0e3053547ce29591f2abaf1a3435b50fd8b9243f2260c5a1082e130287fc12121fd43a68dc90e9220555463249550abab085c13b55d386e2573229ec5a10a7a3c2aae6d5cd080957462d09118ab9f0fd42ec55cd83661022ae5c5d90bb603ac21655c99ece14ec78755c781ba541a0e1c1c3264d57161a589b08f87549484f83c10f85570e1228f08ab830d0c4c051d786ee43648eb91fcab7f0a14067827ea3c743c48f14b8f9cae419c5c755bd868625e2addc5c10b862a52adcc7cf2b6f41b481c95b0ab6b0d0c87655b1868249e2ad7c5c3068643baad6d0a921dd56ae2d0865ea4bf11fc92f42798afe09e2ad4d0410f0e48faac6c62d2a3549e687786750af249e23d9c3770f6552e613894b8972f1a345cb51f386ee168c8f9557380f6081a9a7c431269d547e0b891faa95710cc1bb844e9b8b371478b534f88fe11228f9c4170f6546a61e884330b460ddc322852b13523c3476e87850f0645bc3a7879b0ece40dc1f983ef0b76113c12b83b901a205045bb51a18c5a478288cc433261942c63e88658a0bb51f484e90d89fff10cc3ea87cf0ece43c422490d720820ec420e83d729553bde43486cc972f17242694b8f8b8219c25c4c3d523511a0626d8680970318845c0427984f20fca3b4c417079a1da25c0c5c914592dde9a7856696db187c77b49a99e1a4bc490e4413882626a25afc3c107412d3e858923f0cea1e1c2f7912a945b16b49e191670a8a1764263d1190c75130630986570fa213e2209cb6d098228b45c48413098e2d3a209ca2d171213041f2869123422e041e8841316be2e3c1bb84c1145a2e24348861f20ba3ffa5afc4c1145a2e24348958c882728b45c4841316ee136c5cb8b5f235317048e951a1945a2e248d484c0a33b1384a0a4a2d945a2d7a5cac5af0d1e187c8d04a2d945a104c5bb8b9517024514878878d23392e56516841316ee2e542708b9723221f9c351919d96da418e20b9062972b28b420b841316ee2db423f84f50f1a40e48c89415172d28b651690f109822d3c5b6861f0d1e46745c08e5716bd28b65168b4e95e70f5c1ec8010945b104c5bb8b6d08fe10c43c68765098216dc516844906e213345798b8109ea105420283cb0f2e2d7c3c387e723222e5c30f951e95e7130426685b707ba55cc2024a2d89821874a098af289832e5426087cf2b55130651684c1172d28b65ca941523e616a451651f388262ddc2708b5f170210d4ad7930c8d030d34340515989b65052260d03908262ddc31695b0882713045c7841317123896247869522cd2a862d78664898313042098b89172a168426b8b9716be4334ad644c18c3e13042098b890b5e3bda260c4130d222e22209d1f3172a2d7cad48aa108fa38945c084c1169e0f3420b90490f261d64209838d213d3896550847d16da2d7c8f98b950c3e1dfc5a785b70d1e4562550cb6d16be47cc5ca8e25172e56d421b8b811cae1e1c3f390ed06862a82adad1f3172a187ca928b812b6a2db45af91f3172a56a41ea8e570f0a1d640988477071a104c20b84cd169d56d62d7868f0cc938962718e24a3e72d7c8f98b4f2b4a2e5cad587cf21e240e439e8b812b4f10dc26f931ca3e7569c5af90cf1702137c21b8417079a169cad48b6d0cbe18543eb91ad0eb211f48f98412ab6743bc32a87e0ab63546c55055af8c2a2db2ad6d569170156ae3b68a2cab532a842e195a7972e56962719414a5871b7438292c2a9fb020c05a4ef98c3e1992778cf6f1cb211147b34e4d9de23be42228e4c9f030d547c04117828203cc08b51cb8c8e451421a91ca8cdb19b426294fc8dd3047c0da401180221ba40b155a3886a435aa82d5050f9d14fe29f916d1e1556863c984f4ab3f0c149ba559d81e21abaacdc3d10f3554163239504a93316d4a4c507b8c9e41ea969c3ab25a556662d69400aab718b4ab7546d8c9e556a90ec619243949f6315946ca46b134493e417d8b2e05f281bc619206d1f062d292348cdb131419b817b0662180433687c09a07169491a82231a05565e2d885daab2b04f43574ae995a22ba41c88ab883e3025406e81f0ab27168cac451a9899605c426a91a8ab230f1c216526d8a5e49b2ac7c4150815563626591ceab1710cc2188c26a8e716cca39558986ee5602ac3c7d72b0b1d3cac055838d4e0c623d9c3cd0f65560620b940e8cdb1624336557f810e4a5a26bc68d09ad496609a9258aafb05c40f544d789ae43ea92cc0f124b155ee13883188cd7132c3355579898a51faabbc363070955d620a85dca60b105c9825573882a13d2313c6270cd14a36ab987e6a37746ec8575205a51a55ba08bd205022d55ce3519048aae30fb484751a9896a12dc2ff91a8aadf1704857556d8b86170455c556b884a17821ccc5c70732156237bc52b06ee1bdaab4c4bf28fd41861c684128c5316d4314906106fe151c1159057230a0abc08d816b025a042aa98d185218254c4017556781560f7c20555658b6a4304017837f0809558e2d691c98c52)) (q (ReplayFast.packedGroup 6 0x23345838b5317422f3c14f8e5729a635245df8bb71a9e137c25948cd8faa1d9c3eb874f0c26564c9018377269e2fac4668be08a5316142c6841f0bb617748b48531127e250c34a8637189e307490687d70f9e1f6487886a30a523f441df842317f22f2c72b906313fe310c61888cd89be4c22294c5330a62316449f8529084e2fe453e8bcb0b7a5534a8a47f18a6214d41e193d51fa1158e1e19350883f0a5418191690b2a14c42c285332c3e45e402080310fe2005c49f894b0d2a18dc2eb85631e1624c493387d70fb62404466874f0d4a0ddcac9835d1ad6107c6b4561f8c1614c44a18f23067a4e466dd8f0aa2f349949a385d706160a5418185310f624e4459f8a7d15ce45e4a8acb9302fa27faa1fd1b9289651429c8c6370d2a0c2c8b485970c164e44a1f9491a8220cc2a1fc6130b42354c32b8d5119b21f3c279906d167254545c65391a2d2184c2d0830b0606165c305833b0cae1f6c352941129220cca9a3c58d0b0a17648a180eb1fa145a62c685850bfa254c4a893470bb2176c738863b228603ac8b453478bfa14c44a889530b2a165c30586952c3e2d0418594cb287e5894b1482e5272242ec9a38a05268205b484081b305f20bf40f0809ea68f16542cb9347034e064404f539196820c2c30585fd05ca14c4502812b272158a60d1962783624d02b12c95312a217f434a961f168250fc185860b2b3e0b9494780fb035a5892947c5330a6e4ccc94756258bfa1a54b0f8b4112a62544a1f830b0c16567c172819723020cd4ae382f905fa58860f0834ea6bb4d74668543fa9960c2c2fe860b0a6214dc170943f0c1617f41719387268e4b840d0818d2301587e29882bb2c42589499d961ea6e34dc466c56258d2a17f431f962505764a1c298961fac3e33d2b12c9510a62316c2c685850bba4e1c0ab80e9040e05f45758b990d4e2a02b11d61305f9472e31791caac430aec19d895102fa2812b0fcc5b04462a02af6c5950b0a57b2b08c5370a6a5842b0ec1e32735586e14f82c2ac33326c2228d1eac2f088c680561583521012b09c1cb040d58460ba9104a68f055c06d860b040e073c9a3560f866e104a9c3d38719b158360e5834eab3f14c429b943eab0709bc14f835706a6560c8b15391a1024a3a9c2c29f0c3609bc11191631e060b0a898ccff0a7635b269bccdd18ea331c066813d2b3d3476080938499b734dc68e835719b543d62479248a1c3162c2c985da830309d40c0945c9fff039c89a4ecd878e44c2762cec51d9a09ec6e14de78c564812456c8a1068e43d415890e104c63c8c0b78333115a162c8c3863325f522a64548f7095433db4793827b1bcd22a64548fe0915b0adc12348a986aa3bfa450c16f00d600ec0208071068e43d41588131065a0ccc450858b0b26166c89a88a903564e442ee48a980d6004c26c80bd03e522860358013017a07a2345d4970c1d134e34584d28593228445688a90592014c026861f0d222274867850f1541228645688a9091e583402680530592227445888a31ffe229445090cea01b405c71984112019228645688a90d1622848d088b49fff3ffc45688a9291a2002b06c8ad1152143c28d82c920513ffe7ff88b0ac17143c8144fff91363ffc16488ad11520134029889d0d2a433e80d9011082238da7ffc04d059222b4454889d009e147434688b5219e2294abe8800915b13c4032806909320b2445688b11ffe581c30684cd0592014402790290c6e0bf27ffc89b059211f4b0588a52c1a3ffc44e560da0922272b05c2c928a922b61648053009e22b4452960b086e11eab05c4f109b5515621b9606915b0b240299415116a500c4564fff87aa014c027878f218e435c3cb842f08f6228a456c4130c56178e8f088a089b701a403284988593227416488b1115a185445042c98c96178c310853109b622a4032806908fa12644509085059213d43c790c71cae229426f88008593188400f84150d1e42b431d85e120ee0b24a1648ad88fa136c45491ad0bc614e4032805300a201a432c87cf0fb240e435184f709ea03542ae84991142104c7ff9109114a137445a45e38bc622c434785e3116201a403184db28aa471c21645e38bc622b40288f092c16104a2f1c8ad0b42184cb0688a30bc622942708800ac1b137445091191149515645694551162014478484132c161a2430984db115211f48d690fd1135582e2d088b522121f8434f865f114151563478801115a187c26d806500d211f424c88a109be229476e915d1135172e2e5855e89b7227440084db09b2135445a88a317122292a29d45320e25152b04c26d0b520d0c2e1864507a21db43eb87cf0f3640e42f69256a22709b48895607809e014c23d56058566183ab01c17121713aae22b8eaaa95f020ca57560186aa3e6a9f6c05327d957fe13791f28def186437b55fd829a4e82732cf9d1cca11147db55fb8fc24144afcc34128851a9e9d286a728a157de13783450f47170c395471985f2075c17e45558e321e8c2aa546d8f8651b485c83e32a6957d61df83a0aab30a7c30b9558abe717ac32b50a58c5e4292a6bc6230c9e16541f194d6a9b7193ca6d84ba8bf310c431685f88c4f0ce431355f1a88657be829955aa3d310cc8f455ed81561032af5c52b0b42434c785465d8cba0c7aaf4d0d922da4872af3c7d72bcb45bc3e0528984de) (q (ReplayFast.packedGroup 6 0x428e04680c30175336e6b983a719b60ebc6d4c93d1acd360615d92871b0233da6cbc6d326d642526c0cd4f057e068c64f4d4b98ea35260d38d4e9a8f16542c2961524fd34f609e81129a7705b485d4d2b8c36185c53d4d19818e034c6434d179a9634d2683d4230d713416af38f0a99f307840854cd399be334c2a88cea979f2f3c6d44cf38a6e14c41184cef85a64cea66dc3b5077635aa66bc5330a6a0e7a668c5330a6a5034ae64ca9873e359a637c53b19fa111464b4bcf9a2e15446c04af5a6aa32524a6d35d19d50fc6b0c8d24858f165c305949082371f04a9d9442816702cc2fe868f0c76046c05985fd0d1e16143338337061e02cc34785850b1a17648a185310bfa39c40759133058e0c2c181829507e24d1c4599385111d0fc6449938511690b1e059868f109221349a3411b81661a3c49840b3a2d20b1c059811b035e367a08dc3f1058e046c298830d061e4eac93889418b1a16142ee43f1858e028401d811b016616342988585195235cc93885db0bba18dc34a80e51b2e111460e8903183216847858fd10fae108c3a78baf07e22f6a3d4cc711a9e0fb46a842c78166046c163830b0676356a163c11b0166165c30587a900d6018c4a6941106620ccc1798941058e046a4a0c06300d6182430586030bfa03748c481b11b3d1fc62c685850bb11ea64a6811b226a0b1e059853127060c2c1638ae72c2e2a42163c0b3052e34aa097cc6719aa09ec668411b825e046c9c382c703664d02163c2c70c1617f4097811b12820b949c3833b129a1fc43d48cd519e2326c1a982bf19b60d1c4cc494d909205f44b547a986ae5274668411b8166356c94782c72702182c2fe87a90676577c1728197023606b48c095c72c420be23d4d28f058e02cc2cb83350f52517484b8d4713311ea69c0860b064a504417c806b2a0d04be2998537025e4ccc097928f01ce0b1c9c080b30c160be40e587a90535252e073829a8f530cf40fa85970c1614c4037834f28220cc48e281a31a8e287c59f8b411522184c874412f8166356c163812f0f52182c2fe81a305ca252c868807500f2081a097c9312702182c17c82fd0296072c34a820700d6036c0708191035658448c0812f09d2366a498c58d0b0a176a480cd2719fe09ec63e47f19a3233cc13d8c6e8f5316342c285db0a421772163c2c70b1a1614acf85dc858f14a4163851d126114a62fe863e858f02cc67585fd0c76175c9a240b38a6617f48b482c70c7e18ec23e86950a521fc420a80b30f5224046298f0b0fb21a8c27d4931807e0f1c9c0860b01d2055c03f825f2c460be2480c5fd0c7e18ec34a87a9078e182c29885370462420403a807905f20bf449e961326991ea610f85fd0c7e0f1c31d85d70c26168434a8f0b0fae45bc2a08039076a182c29885330a6e08c4840824905fa24f4480894d0ace314c3d481f903ee017a480c90106ae34842a88d049203341c2a88d3a81670b1c2fe863f0fe218ec2eb85290c1602cc91182e5034624c2059c2c70bfa1fc431d85d7016624044a0d627270d24060d181a51aa902ce16385fd0c7e4cf431d87f122d214a430986950b2e24040fa80e9040e252c05990a31522287c57a833f21d124062fe82c70c761fc42eb89410a5218fc4808cd519a2335c13d8a1e9203506c48093429283250416385fd0c7e4cf431d87f122d214a4309869501d2081c4a580b31522523c50f494b8b2e0644a2e833a928317f4163863b0fe2175c294863f1263506c9a1935d12030d5c678853b1a3d1fc629485fd058e18ec34a863f0b1a16142ee928f029e1fc449e959f283616342c285dd0a6614dc999934326d64a3c30582f91262240249ec5330a6a11ac1d0493181ce584a3f8c2c70bfa18fc2c685850bba4a3c0a785290c761a54299853700ee01f41d383c507821fc499996132b3e4d0c480c25d26da4d740a18901009224c467d8cf901aa15445bb49318a76082c6b48d6701aa4e62480ccef0a7634223f8c60b0a6614dc97f4529a2d20b1c29885fd0c761a546278941127a18fc2c6860b0b0a14a42ee829514fa1db43ed86a50fe20ee446682f9067a0d6c1ac80d503ee097493748cd8a6614dc99947f19a7a361412e941b26d635440d58ce103f207dc9374529a2d20b1c29885fd0c761a54627863f082a11f427a85310f1e1a7c9068c1c883f504419942c78b0a163420f85db0c6e0c2c9c191690a52184c2d085dd06063c2c3eb87d522de1c8449887f1119a223c4248901044633f42a08445058d1fc602087f0919b2f3c2c2858d083e1774181916912623f4421388cc9263587c4388297109923363eb8711179e16142c6841f0bb618dc34a830b0a52177420a830322d214cc29a839f129623340be917915c22ce4a288a78919b23348bc893092971f5c3a785850b1a107c2ed869506164e0c2949169175e2f6c60c894b02fa35225e7c52922d23c2c3eb874f0b1a161420f85dd0846176c34a91690a52168420a8bcf22f22fcc5e394c1183145e64df89cf1a931f5c3a785a12b1227725e7c7d70e9e16342c2841f0bba108c1e183bf0bb618dc34a830b270645a42948415060605f4466893117b62ebc4a5c5a12b0214ec19d8cf492631f5439087d70e9e168459c8b8d17e62f1c14f8d49281d23363eb874f0b4223345f994c1178d23363e790f10faa1c842ca86090a66) (ReplayFast.packedGroup 6 0x4dbc10344878d06033c0468cd50bae33b202cc683011a0164243851d0a1e3392243c0d1011a338428f8d8e80b31a0c068808d0c12016423b84751ac2143467040598d0602343db8ae3090e145402c8cab0a2e32e228acce30a2e3642243c0bb06e216542c2840d0a2e1454676405989e2033c046805700b202ec298853318be335466f88cd06c2115c6698397176630b43a383770eea121a62fc5210a2e3682571c68301a202346708d850a06361a4a5c3bf26b11ede299853507491a0e63e808d18ce06ac638408d80b202ec06680c718da023463c8c5f119a320c6358d6118ee0d842a8868318c62b8c63280f70f6e252c1cb92c926b5252e6b08c7708a6115c63f8c7b0a0a0f1c96d47b7811a03343418c6300b231e40638c5f18da23346358c831ac231dc2a8894b01760d8402680c318c21edc22b8c7b078e44b49474ae3a35631fa3dbd29d0f6d1a0e066808d18da31e464180c718be23346358d6118ee15444a5804d1a3a1a0a4a5c0bb0a6214cc01f89350a7631a2341c08d019a31b40638c5f119a31ac63c8c831ac231dc2a880bb0a6214ccacf8c690a761a0c0f089fa8d0716342cb860b0a6214cc6398333082627ec0f1868312962b8a046c08d01aa33e405d8371250a3542046c0c7011a31b42eb8c92811b023406180bc9ac314cc29a940c9a9f0d841c94d19a96e048a636c0d301aa34646368d231a4e0ffc93f47638492096c12b876299f70aec2988537057e08d467d4d4b819a4ecc6a4d24f2791351e079909099e30eac84a4563875e425205dc0bb2836158a3b1c5310a6e08c467846bf81ba4ea2210c6bf0ec6108269dd3f90d5134e668582f5196934de07986ae9a3f186caa345638176158c68f4c6d81a603346364cb7828a04dc65b4d1f8b1a16142ee80bb0a5249949a84d0b809601246854ca9995235e2684d153271133e606a937e99ef0724a2d4cdd8b4a3c5266bc16b1a75331e35d80a48e1304d4ace46c98e121b22659c3ad284d32a66c884571971327e218844e991706a40d38d5498eb1b049cf450d8a1a363a4a5c345016514f6309853c8203013c080808e927b0f0449e46e1824a1b843be848a874303348a742e38c120a66027805308ed076e1e38498824f03ecb0e40bb817635b205fc5330a6a57d205dc0bb193e06c46a740bb817e02ec69c825904aa43a205fc127017634e409f80bf196603c414c81131a8e076a14cc0bb1a7214c429b82bb0741076e02380bb1a7204fc01a8d96817f02ec69c81db0da60a6467b939d017e331a047c5370a6a00ec0474299817634e409f81db0da6043430585fd19f20aec171811301e6499c66341db824e351c0938d6903b602ec69c813f006a42540248d09053201f48684299806a049c6b481db017634e409f90950096335c6b341db874e0edc1d58da91ad5049e05d8d39027e043430585fd0532331c079812705760b94089959f0d9a347c36081db191614c4a1090811a11076e05d810d0c1617f409382e52b3e347c69c85310a6e037c1ab835119ba35d46b081cf0a42081c03c8230824f02ec69c812703b63372093c0bb1a7204fc29985371296049c9998d08929733e467b8299198e03cc05d8d39027e252c08986d30d76347c6a48c7504f632a267cc5310a6e08d2654c085019e02924a5c0bb1a7214c429b83a1857e08d467b4299853249a466e4299817634e40edc357053102ee05d80bfa4ce353a05dc0bf2296331c0ed8c750742347c05d92868743033c8b493728177331c0ed8c75017602fc8a5937522d20a6668f85d71ae9076e66380f3074202fc3678d4919ba04f408982bb267633dc14c81db04ae35ca14cc5330a6a0e9c6b983af1951076e0ed92711a3d076e66e813d198e00d406986ad0d8a076c645938905120a2c68482f11ac1076e01d810d0c12182c29b8535009a0234017810b27ce35ba05dc10d006a182430585370a6a360468480491a8e252c68f824d1a96337409e83551ac20a641448c8b009a076c69b803b01b202340178cf9017534de0ed8d4b1b0234244a58d1f049a01249b5803518ea45a469b41db9296347c6c08d09006a01246a3824d1a96337409e83551ac20a641448c8b03b6030214cd36b0d5a1b1414c91691a9e31d42ca85852b9a066c93f8cc72712322a6a5c94b1a3e02fc6a3914b1a9645a49b98cc724d3064c6b651698a6214dc13d91689297252c9348c8b24e231d404180bf1b0234246a3804926d635a48a58035027a567c67b93f304961ab437886c5016e105c0fd52879ffe337269ec0f31a794a162ca85850366101493f5267833e35b26a3cd690196034406a8c8b18ea351c66e4d8184c6434205fc6db1b0202fa8bcc5050931450e22987b699b70314a7e494b99ba353c0d58d6c8e07072410340bf9a121c0c4a582f3017e35cc1288cdb047a082c9c18cf699b735842c68683068602ca05fc2f31ac21c0c05f813d028233746b5918d039a4e6c6b380231ae64f74a938c8a817f0bcc6b08703006a14c429b8cdb228602fc1059169a50a33da05fd2d51916078c05f4cdb99b6450e125824d21d333dcacf8d1e99b7030c0248cdb0d51252e36d894a9b030bd44a5d37919650e8602480471a120bd46594127ab3e35cc67b820b049e0c0c29985350bfa252c03e863f1b020c1c39286d90e0208fc2a88d67074224f422981271965))))) (q (q (q (ReplayFast.packedGroup 6 0x45148cb87ba830f004c139818690b7079409942e58c460b9242bc0db20f121560a681052551214623e90fe909f0ebc33b4849806634ea421c0c71a8d20fe0638d0887271b1c3a080b700120e4a419c253050e4fba417c26705ae4c649654829876200e406a81430d5120960a9811f0c464b2c1e293f106ce0b32411c153078a126431a93e9059a4b2c21c93f090270c3417c447388e611dc09884ea8fff0bfc91482fa8ff73f3c70f84111fa91fde06693c88fe70ec41dc8fea8e9b30743538ac68e6b09bc14f82230c3616943eb87d50f9e45bc388872120da412c13f95bf2c360b1418f83b504b204fc69b411b8c3609bc39a8d0306a2046a38ac7151dda0d4476c471586ae3e021bcc3b306f119de01b925283830704993445182760492225c4510bd2112a2a5c733222a1e1c3ed84a309c315bc32d44d38d2a55aa149c0130525131e00984c6852744b431d40718b5a4aaa037c013009e45aa036c02707be559c9a4840c808300e41f683b123a1004e33b8012807f166c2044017833e3dc2009c017007e213c009888f0d12246441182971ee900fe0098017111e213c01f804100da21fc344891910460a5cae4406d807e0104639406b853e4e949af82c2802f0a4c0098041231e005c4a8886b12724efc42186a7069222ba00bc041231e004c036806b00de01c400b886f2266152c42440178082463ca0a8715002e23c4901891309c2204a00bc7151232005c450885a802f0a4c34480170b624efc2e4806b00e21d34417920310661784269842c8e9b1a9c6438349113d1c561498689002e16c49df8041231e20a442a88c10d4e0d2444b46fda886088c8368dfe8bab3c2434493bf05e218ea2a5c617287d0a4e1738339066e0a4c34294f90ff617543ff87f70fe61a9c40943e98c364882149c0130baa24fc42483e90526088c2a5888e87d3004c42485d5127e21bc19c8337111e1a9c4594293802621bc4248297123200fc783427dab261d3472b41198d2216bc5b640a38146388a030c5af0b92176a01ec3d50e36395a01dc61f0d2246ba018d15103f5006614f928a8027004c00c87150686018413685c3052e2094a8d87e521320a3c44482932226246401e803b006200fc020868f1e1e39647b38dd31a5a1f1412a827d018a020c09f904307d2029c35c86d10dfa1ab408c8375044d209638a8013111218ac38a85af0d1e4bec33b88848e2b018400c82970686170c00988250c561c542d785d5123200fc34792fb1e1e088c49a4715928a31dc784945104721c2c38a88de904b006403083430026546c3f287e10e224144a2886a1118631dc410c33705cd0186030801310860b9e2d7861f05cd0186009806110851e8eae795ca80c30ce441185af00320d0c34792fb107e436c3f090510d420cdc4124019802621ac00c80610a9716bc31182e78d1e199a030c01310d60ce400cc01310d6175443380410032216c3478fa306ee464c42a4019802621ac19b884f002621ac2ea88671042088c428829f2bf241b430f868f1bfd00561a287a2802701048c7885710b6215c417801310ae22ac478826d0b86152c42b86451e1657ac3eb916f291e0fa482588768027215c00982e710b620bc4788cdd113d004e030801500260064ab148ab8c2e21da439c62d23d5152e2a58857105d1e8e13887a28a97215c4398623116e152c478861310b60a5c1a18dcb2722227c18182ab2bbd21ce42b885b10ee185c8dc87cf207256ba42fc6152231215e42b8677241a1f5c3e7871120da372442f8851109e510c410485f9b92170c42f82710ce5217e020918f115621cca28882490af48343e790392b5e217c42b48a1990e208242fd1910fee228442f48298b6220a2643c377190d324e34795e28a9700fc02085b50a95323689790ee8f6f16bc3db4c8babc244aa643d05522da412a63dc619235131e611c8f0898ef01048c789388e13011c3844c738b5a1522636c2bd089d31a61bb82231e41319602391b298c714ac8aa4c61886a4bb262fd09b1df92b8e1c890a0918722ac2ea88ae907718648d347b78d1e3be239ad5490f811c7631182a924f91a0e1bb904a8bab1894a3945838e6a510a2abc69121e9121e028804f0c1a0c021fcc4870b62121c38e85ad0aae160c75180491d06121c2d690811cfe0fe46dc83ed118614ec754458380923a0c24385ad210239fc1fc8db90e3a0efc2ea95771d0e3aa474d827b0a7620ea1fcc0451bee121c2c58583197a32ec93f83f91d49155e74d83bd2aed121e0228df7090e036c73d80dd1d0e0124741855705e20d5c7454557808a37dc24380db1cf6037474383551d2d121e0228df700923a0c38e8cbd017a009c01280970132155ca5a839e87e3442485495aa81473fcc2088fe880b3016404680a307e206cc66c43f1811a3392051cc8b00b3023402b80bb06e21a0c067848700b2143405f87b71a4233546578d2508ae349c0d28c9b07e203c495f80a314a5252e222929e8f6f016424385158bae45c2286c609129611da02cc0590d06033c06280d1011a030c6708c8d1a464a3c0aa850c890f121c34180d1018a32340468ce102ae0164061850d840e07446c3448780b21a0c06780c501860f1c243850d190e35840ab8609040e074428a450d8d0603140618059090e233428647758bae18ea28ac47b093114362eb8c9302ae) (ReplayFast.packedGroup 6 0x19b65268a2b12ca29f43368a3d107a29ec96c8a64907b29348d3466d949a28ac41e8d2b0cda29ea695ca4d1456259453e918921b129368c98a4d14f5287695a90812301227e8c98a7b113e2934515489fa32629ec4b28a7d107a227c50e8d2b0cb246268c487ce949b259453e8341232e25945268a7ca35333b43c151939042464c51551a7945620f43364d03886e340a4b2c6890d6e0d344b251a58c460c2c31d518784e20d1418e4a4da1da2932532ca65230e465e3f0869f241a29628cac29f0631464e3478b9514da2594a7c8a7d0f6e57842668a591e1a28f27b2c3e11ec91f4627c87d10cb5462681c8965115a29948c3d19114990d261a493bea30b187c3429194a3030aa418582e482370a7c08d5173843e0c0c170516d9cce0afc78d516b86ee469490e47478c3a0a7c2fc423f8aa2159c3d387470e020e54007c00f047d45a618182e4a2af16ec7ea5155853e318a8a9c2d3045d451e1b383869ae712e407f811e995f16bc2e486870bb11b8609d86e0986703449e445738aee15ccaa04737a7960fb439b4a6781ee05924f6c17b1df9276629886210c1d1cf6316862b0e7a22b44ec95111865278e8ee866293b318ac316873d115a451c2f28a6723721f3c81c9233159d1cf6315873d140225fc2e191470bca259cad691b88e7b18ac39e862d13c6205c158861f066e35ca39ec62b228e05ec4f689d90e7a280419b91528e7b18ac4ec815d0bca32bc3f086590f9e43c439e89caa2a7187c8fa89bb22a3545c33151478c5a18ac8a388ad06862b3a8a3c62b068625fa899c6630cea43bc3c39242a25f48dc76e4d1985520b8205ac24d25861b1405a8005000e3462896c153279944962349119839a516a88bc0c522a6336a87fc34524ad43d6310863a8cc748fc33150e9877e5062860c46709c9198e33187e72181198e3db90e921ea198c33087e721b61ccc87792790b72583c30f8e5525e6157c31c84c7878e131a87ac2e721d10c6e2fb831aa1d31f9c3ec90ed0cea43bc2f2856b0b86195c55c50c588fa1162861c12121cd4306ab690eea1770cdc26750b3a93e5192850c25f2961426e2d7868f25f541c6a5391150a961f6c2f48658a0af0474172504d812602ba121c2431e1140de1308f08a067186c1119583270a586c1aa951d0e3d404e21d86c904793fce2d685dc9fe3191cacd43fd87fa02ac7514feb87b60dba7f4c5b50ca2167413a9499005d3f561a090af0fc241443e9c69f0cb217ac3e94fd1a11a51c27e7c3030c81061e14f81869e0709bc14f8033006e00d4afc83410e621cbc3888721050a0b142f2942e8ea31d448254833858a3c0c1424183806e01240c188329c830a2c21d405781ee1b0436c938900ae048a66bc13b02823902009c01319ad3b360098ecc9f03004ca0842c780260b1a7b5c0132c213d9600994d69e2b004ca1d4f0780264fb2345c0130d153bf6009945e9deb004ca364eef8026514a76cc01323fd2e060098b80945b004c516466d802619b2754c0132a6118a600986289d47004cab24e9f80264c8a74dc01329013a5e00994969d17004c8384e87802654d2741c01329b139fe00994589cf7004ca804e23802651820bec01302f9387e009946e9bff004c82b4dd1802651da6e5c01328ad3726009915682e7004c0b942af80260aba6e1c013225936e600990129b53004c8624d9780264c7a0bac01302e905fe009817e9b1f004c9874d878026430a6bac013260d35ce00992169adf004c8c24d6d8026461a6b5c01322e535a600991889acf004c8c04d6180263f426a7c0132099351e00991468f63004c3d847cd80261f3269dc0132249349600990329a47004c8604d21802642ea3e4c0130f9100be009802e80ff004c03f4d09831a342268fcdd11ed60fb47b24d1d95520a5c51b4d0983224902681c64d0c1d15c62b885792b5a195a67cc5c10c5a19c482d906299e3004c1e391169183012c4604ced8c8e47a2659c04b196531be63780ba99bf1864ae842798ae209e266ec6472971061e2d28d1e8137026c0c3484f8096213a411d41b1045334e29b96048f87137c3e14cbb8c3252aa657c6152401010609a804099370ea46a74c7784964fba030c68700c110ee0639388856b0ad421d43098c460c22639c62323f1254631192e0928b188c97542e18c460b821fcc04707f117ee2fd85fd0bfe0b3249fc15102a6190249cc68725e924d6315953c9233186caa249138c2e50f2478c5ad2865230e34a9448808303c4089400987da508c35c80a70002002402048c181aa33c245bc3ed0fed22ce77383531ef522be34f9051053e4adc2b88318915718b4a1c48a1802605ec987945e883f004c2cb841e913f004c311830b066a537c18492e125be486c099457d8afe15f4323843323d254fa43bc61f2165207e031801b015d16ce40f85b3102200840348809102a21dc4038385082e202c1bb8ff090ef16cc43b83dd004201a42d8926a911317fc23b486f9b863bd41f68eee8b6721bc2d980530ffa185ca01881722121f8434f91b90fe921be404853110ee21bc38e84ec8b6722242d9881a912f0d0c3fc48899112206a447c053009e10dc23b48898c4a007c010806700d246c411793f08b6716cc959487789d621da442ce9f08223a8a43fc06500c6081a43bc80910df014c026900c90d73c34978903690cf)) (q (ReplayFast.packedGroup 6 0x32fa497c5310a6617f46c084c700a62f3c49b48a7a90a06da1edc3db081521ee27581b725c23e24a024837925e229c41b8f0310f537be9f9929919b51fce3f98143027a396c7218def0d963972868c04d21a14cce0ab911e87b70f6ca4944b3886e12ca38cc47b0c1a1c640f55327809e04b40f08d66a64757342674d818bfa360431d4cd18c12182c2fe94db099e1654304858519a211ea2c3c5870b32102298fc36107520e5a98cc0f726b54c461b894e69d0f54b4743505f886e417a987ce9705f50026068800880db02ac0364825a836209297fc13d25fd3bd626f8ef49c17141c705530d8c8e5382983c3db2a5d454e1339152883f182c20f4117806a045a424c0cd10914bfe06694ae82e7166c0b952f58c564782978c62b217d4bb6afd9108a5d7251419d52e188c2417c2754e79809639e296dc65b0c2a54ca7d0c46b03d53dfe116833a9e9f51e499a843908f53b5e8f793d108f50c9e193859c99d307a423481ee8e2b1c546744a67810e299a72fd1c7067535260688d489c570d0c1a08a929b7b36f47a78f7f06aa3b5a4c2c0d5018e38aa4b6c13d1cbd255e4cc8957132e26148f4896c8ccf187c3334ddd9f420fb46ee4bfb97f60f5462252c9a1ea51e2434c6ed10d20cea963c3c708054b0e0ac8498a42b031c0668db0895f12bc90a52bf8952139a220c367088121a618a8868a57317f430586091ad14ab619d81b8a52b02b40ff81ba801b032400652938c7642341665245a77218ea334c61f0cd1450e0718292a1a303741494f898b22038c82642cf859e4762796c1d7248900fe2c5803e9e274604154954a9d9f12a42674ec9a6ce06d21efc3df013d39e60238e9c9c8b16142ca84049c7b16142ca840c9c7709d40174d218c1618246904e0b82ae4f1a6d2c3c506ce4fc239fc73f1b4937061e083a29b7b36f41a883571dd536f67b083531d9d0b66295852d18b1085e10b823483174ed416c818a9a6f04f469b4db7809601240228e0a8dab08bc36a8dbc9ae30bb4868860e929b35c44a64da59b4a38ec09c8e449ae3034c6b8494d9ae2035c0678dc0825f2534097866c9a8b36dc12a825d1e5934860858d208fe703540fd86f10de61ab446087f28e7f04f46a240a9876a14ec39f80a89b9f4a4c0b14219843208d46dec5370c1d36de78982571f11369e028826100fd0c1602283048e07036c0a587028e7f1ae439f837c9a2703546894da5827e04f409a8e789b3b01346db4d959d62374c45b8f669b130b640574d7d8c460c4431f4d719ae2033406a8dce9ae336f40688ec89ab3031c8a74d45828604dc71e4d13818e38b2674cf511da20d4c7b148439c223b4472c88431d6133362c38599081532f602983bd00fd02a613d80a8994f09ec3364c8184f62992414c3bb0e11158e02585628b1f4f6c09943f98d9e20a2160c2c119d2163c6d3864f0c9613c46c48ca701aa13cc6ca8d9d0782054c0cc8d13035e33342678499190218dc1f2846b1b4a35143fb83f90286490c35c42c199d2369c1608d8909e618dc6ca42c19a8a0b04674813d006a163c2788d8901aa13cc6ca8d9d078235640d9819f1902333465e86b90932053c6d283f9248532f645b8c33283a35c2160cce90b1e114c6c484f31b2a36742358cbd1ab203c409e81b3033e32046668085024a4a5c92c86db0582452c36788b7186646f408a4ce9a55a33a2648c047006a1a7436c91430931163e95c858f255a369c327864b09e233a46c48d7d01aa367494386371a8a050c2ac8da504ba133c1f28c911a2700d40198ca7035e3202648c3ab00961aac89d878b0822159c6488551252a344a95cd2ad19d236242798d94a55b4ab46ce52b382ae4f32956c1ab1ab14a7603e829aa50f163c2c385dca50b011c06b91b2a4d70ec49eb473787620d8439b526987821262933c5850b2a1022365c411273e1b2c64d526581a21a7435686c10d724f1420b80a69e6f3cdc1268f50a4a7072c988524f829e3c1a921c25d2985278e1588d6c816b10cc4f1400d851202d2002cdab088a00140068736a46f40646f583ed1ff948a670884111ed137966d884111bc9488612a82591e1d00261d88008a43706ac173457b8ae615ea90bd40308251e6e2d4826d0c860f542e292170f361e143eb90d70bd246e290bc5f30bce4c32900cd2306de00ba8e1c4352386568a8ffc26f0b5257cc18c4a2d8c4228b25c0c689170147e6311853325d147d630b90468e5709bc3954291850614bc14851e98b5257da8eec62d0ce93b360268ecca3a303dc1db86e0a35f097401a813f2571469e267844128d206bc1b38408a32f00d4956519381ca0f0c9e7518988ae03c43bb4e4982ae1262455c29f0c2e22aa47dc22322c623ec90e4db781ba01fa6d9ce491b6e03546d94e4981a203347245065868a25d280dc04f00a20bfa6e3c78d09ed34ae3158cec94fb3e8ca798fb494f711f4a724219843208d237ec29f0df91d46ac983770ea129b6963901a8f3b3e7c73384451f710fa61f4879d2095299629d866c94b309ec6ec4a4d9c0a09ec6d64a3d844626a23a6cb2114be1d345b84a2b807200dc0198dc692cb143cac8489f8a760ed4937403b866e00ea43bc56f0bd2127241ec7e70d464192336ca5912ca29f444f833d0cda29b48a88a3d149a28ac21986630f0e12742bb95b314f616de2db84cd10ed) (ReplayFast.packedGroup 6 0x17a623e85e883f307e42d8865c8eff02b44ee80ad09222d543bf8beb0d1e11f45cd8bc3177326fc76e89fe973713343db477f8d1e16bc72a877f171a30f46678c528eff11f43bf4b55815a292e4e789f11cae1e1c3ec920d140921de32d88770cb1291630b8b188b07169c8ed40ad915a02b4abc80ad0b5e1a3c72a8b9b0b0629145b48c09182a0d04525862b286255bc3f2930d04de295a522c49108fa2c342d7868f1caa0ce45eb8b5516124bb45224b0d8b5e1a3c72a87b70d1e0ce42668bc3161a0d0433186a3209213dc57c8a3520662ea2586c4131efe2d122c1cb9b015a124423e85831772292e347861f0f6e124419c84cd17862fb45ad8b0d14960d0437e4bb98b5e1a3c72a8a498f6e1a3c30f8339099a2f0c524834117722cac61b86fd14d52ee62e084331cae48143c287830bda18ac5dc954d14e929265be8af116962f94519c61d2379160e5cd80ad20d216bc3478e550f6e0ce426690bd068228cc5f38a490b062c2a519c3410866322c8998af72bf628ca85ecb5908262d0c2dd92f0a0d316bc3478e55092211f40fc87b70d1e0ce42668bc320d20d0487687e70d46412427b8afd147240cc5dd506988262d247bfd28d22112e6e05684911736362e34787b7067213345e1874c973702b42d7868f1caa12445cd8b8d187a314c5f98ccf87aa1924347861f0f6e0ce42668b3914f22f0c5e3829f04de313c2d5949b237d2e6e056849108fa1dfc3db868f09220ce42668bc317422fe45f58b13147a29423bfc5af0d1e39543db8339099a2f0c5cd8d8b199e1dfc8348a4320662f2a6c5c649188e29cc5df8c430b7a57fa667cb0704fa2cfa5cdcb8516a609f45c940ad815a1f745cd811297df50c45e9c01515812e6e5cd8bd916aa2f4c270d561068244ccaf087e1093a1a7c2704b9b8b822e6c8658b6706823f5487685e50be248943f04b9b96de303caf090d70bde17dc9458ac4822730445ed8c2114be1e6c56340ad8fba02b2076c40701d902b6249847d015a044c5cd88e517c62e762198bf10c2a48343ea876708920dc48c78b9d06ee2fb25f2d4f1169523962d88bf116b648341a087cf2072436c4728bee9737124c23e8ccf1b163dfc30a920d0faa1d9c5ac956108920dc48c78b9b06ee2f927bfcbe91b17362c32a92030fc238ac8994d8b88662d846458b9e999f11f42d885e917d22d6490683410f9e40e486d8be711cb500c2e382431e0e109c2ee45e98b6218a45b091e10bd218ac20a9401082518a621983412bc2198c899849d0d461dac3f0857f079613d48288415063257342f5913c822702b42e081130c5230ec5be861506823f5432c85f10f9e41b4abd8ad48c53395c86595e11715044e05685c108fa044c32e8629082e2ef45a485718c2a48341a085708cbb395c3bf90cb2bc22d42089c0ad08fa16c4089918f06e21972471d2c10bb919760fc85c10c521054acc88e3188a197488485f70bd6548a089c0ad022611f42d881f90c6217043148415250e17742c885c72b9a0dc4a3c84390c1e0a7432e88e38c2a48343ea87cf0ece40e485e84488cbb2e0c622933b15b118a669584f517061e341a0903921d907e607a930b0b8e55d2089c5b108fa395407a85e1082a34ac27a8c4526061e3207ace57171e57843158412815b02b45f9847d0922124c056935b17d62ff421980f50c2a4834988918e81eb16c407a85dd0b2257345fe8371268903d62198415084e2ff447188e511ce2fe403f8615241a16841248ccf0fb24b6c1ba86a309f607e40fb86a90d9e2ff45b1833b14a20aec1378d3d022603d432e40ad88fa02b462a8b8d187a1854219920d0faa1d9c2248371231e313c2959358815b11f4056840718922efc076920d0b4e463c3eb83712b09101e72b877f0f0e48b45e840ed9892310c5df8d8b241902b6249849108fa101c038918f06e23dfc9a180ad00fe254c490861520dd02b603181ff015a03b405c862906754d0e20a84272616248403f44078b624d0c9aa86370c62124c248847d268e101c03f936f250e17742c8935d2b994dbe20a930b189248343eb9099067629cc09882a922920bec1218239067a311c56d85bd11bd101e2d8863108fa109c05692870bba101c9aec37128f210e4307829d26ba1854906906f0f9e2b6c9b6d06d26bf0cfcabd535d9892316c30c906ea6b72fac5fe92031741337678585a119ba1f5a9accf0b0b421f5c66e8ae0a6ab469419d534d8e6644543c387db1cae1db46245349862201fa9a3c9531286337c49053458c2a333a837c43320de395a9a1cb85173248be9178e56a19743248658658a67b0cf409892dea67718ac94552e1a3c61e3294cc617235947ce82991328fbb10dc0b884df217251547b2833a8ae315c43ee51f18fc244ca85ac99f131626c44ba90b18b4e51127c4cb49144e2dfc6438aee9e07480c4d78cdf137139764de827d13f934ae8bd920c978744e431085ad1b024e4c87a4bc18b4219b25dccaff17822ee45e1829f0a5634aa39ac7d70e6a579249ac5ab07a210cc49a4e5b8b8247ca721d40308ce12ca6c5d0b52b2536060388621231e0b3c8f84c8396d22d6c65f8a288bd313d4641878d0bd217948f14ccf886611243b2876721e21f5472b8f0b17f128c65c28b6316e228c465fc5a910bd320e85884f4979f02ec1b8936b19d6362c6418ccf27d6))) (q (q (ReplayFast.packedGroup 6 0x124496c817b0c524ccc0b484dd064e50142c4859110f63f44231c6312b950c9e09680ad02d2194403084a708c618c42e785d3064e4212231c12d015a4b642488bc308fa02b4096817b25b218a40b484dd1a56119ca01843718e62fb43c9920d0f9e40e4884899512ce27ec4e58751137505a6056817b092251540b48463096518a624884df2a42438ca2a84639b0e16242c8927d0c621e8a096c0ad069204b2190c43320b104b6030812d015a0cd432886290c6218dc2eb8fd10eb60c849998493092213ac81a873f1df6405c73a90271f0e3a944c283b904ba3242190c0ad025a18a4318875b00c2174c2eb84eb0cba118c1908be688c706cc0cf90bb066a0adca1680711e9e4c8c01f83330c1a581c69d43218ba6173c3188651067a0c84191860f0b3a10bc23183cb28061cf433a87e1218e1a7c24e920d13dd1d6e23292388e3327ac4c78c8712c118a60968629015a42ec1f281b3033e06c4030812d09d640d418a8ec31c6e37b473b808727e603cc6e7465d94962772314c4eb2051166624990370b8e157c67892f28ae3403c96e8f48825b22b40564113809e1194235812d240102b60568113282a1184326861f0d12491435b4113940202b605687b7098a15c405681130922187c34785af0672471c97d8bc30b3218a41a089d32266262cafd895c8c5316641a0862913d6258437e898e8c530d048a8913312b257ec4c34599882616ec315899f133642fc4d14571815a044c248847d0d1e0ce46c591c7178626b45dc8c4314e62b6c3538b328227018405687b70356124430f868f21a2192c098819f19d207ac2309244815b02b4089833b0e3a112e472847d0896166427085708b33268c865899c8897276c4d589ef0cba16c43144113815a044c4ee833b0c4649f414e8a05241a1f3c83689ad26be260a089c47d13ba0cec502834f13e248343ea87670c2a10cc224844d01db0dc4086918f143902b603082950fba02b4076811306750f6e16488ed09c223fa089c11307b6138452a8407a3d22afa1edcb6714462a5c3b68343215244ca089cc0f14ba4cf45b78ac50b86444464687e50606426415488df0472452207ac91b01ea2382076c7dd015a03b490687cf207241b4ad8920d0f9e40e40898b592b6a2a6a089d0cb22660d0c54a40ed80c21f7405680ed06764cf423e91a50c6e174cab695e121de1f943f0909920a2044c5388ad911be55ec11c875a822718a48a88e57173d03b619d933d0fba2e0c33187871cae2d82056c1130922018423e93550bae174c05680e7034e06ac14d826500e20f6c076935a815b01849aa85d30b9e175c31b847d06760a5451880ad0b32181c2038615241a1f5c3ea87cf0fb21c443b390f10d4613d4a6485a904de0a0c13f80a1043e0b9408681b10896113466683ed08662efa203cc4915d62a045fe833f269a101cabd95cd0bd60dc483740ad815a462c90687d50ece1854311847d05524214307842f08ca118c224844d06e204348c782e521021c62056ca8115d609c419f8c490c46462c5fe80ad21664214307815d08ca07aa518ca3117310a4e1498c6980ce0a6a5cec06700c60a6a056cb9915d60cfc137829d06324d345fe4061815a19345ce80610b921a2435b94150f6a4f0ca7d8321210a187cacb89f713d23c0c4ea4b9d80c20cdc03080ad0b921a24a0a87b5278653ec9db85e12b2e133cac894eb00ea08dc3cdcb9d13b625d44ae89d30f3627025cecb9d13d625844c78c6913692e767818e5d1399018605680611739390e26e9414973b02b4500d41508c24baa0fcd3a52246395a056c1f9172a28040fc80ad08fa2e744ea8d2b886e31cc96c89db1382262c94c89b0973b02b450089dd133e276c4e0834121da1f84828869f23fe2572500c1f9172a2802586c341068625ba51dd0d924a228ea500cb0d015a28044fb920d0f9e40e4a8980ad21da271a586ca01015a27e2500c1f9161a2e74056847d0f26185490687cf207234ac8848415199e280472189ca940346b4876834312e11e4e4de89cd20921e4c3c6874f2072564c88489fd286a280272ace550c2a48343e7903920da56c44ce91ad133539564d589bd139a0d04824905b21d92c365ce81f9015a11f42d892d9161a26ac4e6834121da1f8482892d702ba1eac4b44b0da41a1f643518b0c97db281490687d70e9e4b645f64ccf8b1216442ee4b9d815a281490687d70fb21d3c3518b9d17db26fc2d389cf2b02564c1b8918f13fd2e760fc847d0b622c361ee84c325ae066cac784f483f302b40fc8b0d173a0cdc5f3c9d313b6432c4e04b9d83f20cdc05681f9161a2e745f2c9ef241a1f3c81c89c52b7a43b25cec0ad03f22c345aacb55139a19543f09133068625ca5aace5721961e1cae08662961b277419b8a4a8eff0dc48c741f9815a12443bf81f911ca275423e8b0d138123964e9899f09c2276a0fcc77f015a124423e81f90b5e1a3c72a88e516aa29245f14b55886639544d289f5068218ac90289c691cb02b43bf81f911ca41a44e248e58efe124405681f908661a3c30f85af08fa2e6ca9c8bc311ca0d04645898712b21bf44dc48e593363b744d341f983f227a4249847d16aa23945ce4b55a19627da0fcc1f90ae315c44e245e98d4648fa2b8c5c113de15c44d141f988fa07e42f4865d886619742709203133519764d58c8b1379) (ReplayFast.packedGroup 6 0x44a24c3cfc3272a03540698faf0bae3d624c2c5bb12cf16a4944493196e62e343168b8b145216a45ad8b690b8218548f5492f94ee0d04af894cb166d249618889a5062223be4b189f913ee16a494485c1138d2396828869f23fd227e189934886233efc188887b9f6e3b8c2798fae8623112c7e1831109d91fce2ff86388e7f1cfc77d43f7884e108c03f43118c9e05c40dd81b907ee03942c684b907ba108ca62908302a20c446b947dda7124c54533479b8276096c937458d8b9a16323c9c0450eb7095c44f473fa02e13cc80f45db84b642522c6c5d10af7039482644dda1924112259c21f00e111ae23f8e2e88c745143c38662889713947df41698b9a05a220fc25b04a6093478243db857e09ec50b439f8b9a51ea085c10b056e38ec199419b886615ea0bec3f702d317442ce412da02240b42a88f4a82270f1c2ee40f5878e5062059c3c5258d018605d83b5075235fa009c0130f6e018400984cd0cc2124422540ad91de24941bb88be802702b4248806126a202ec2ca8531002624b447789250b420ddc45f88d910be244426e8e43098605f2009c0ad092201849a8858d0b0a02cc00980f50c6e044c2ee92e52681044e05d80390a62567c99985d726d6367c69f8d4519ca44c40a1808d124649ba07ac06101663682009c06101663dac05680bb007212449a886090c0614c42fe8453002603d431b8689022633246cf8d3f076a09740b4893d025a35e419a841f0096086484b9327039607848988ca3267e33943f98cfb166905a605d803900b232e40238792825b14cc096846a8227004c29b95ed022605a207ac06101663dac1ed84670e7d02ce030858d0b2a182430586030b0a17f424881b1033e06cc05984dd0966118c234819b1ad102ce0d9819f035606c4248806126a202ec2ca85850a6614d424985db099e4c8c31b868907ca109c03f839f049202cc2758c7f194a35ec6658d4319ce04fc02583a9109102ce248806126a2176c31b81b3033e06c4304860b0c0617f40988cd11ad2079c17d40ad892201849a8858d0b2a18242cb860b0c0614c42c285330bfa02b426e8e43096602cc234817d0362130c0cf81b301ea0ccc19e819b1ad2205440b88391035112e2c685852b9503d69a8817d0366067c26181b101661634304860b0c0616142fe847d01ea066ea0c90350bb905f68828f6b0336018c2d98e3d085903d66b48e55101502b60be80ad0d12112a056c17d00c2182405685310c0617f419a82190176124c24880f50eb6013c028805300c6555c02c94ed19fe34446728cb91af2328c1258137075232423adc0ad02fa03d403086090a62180c2fe8335043212449a88f810eb6505423481690f351d6e0be844b80c202cc5f38b5517c903d60cf923b01e905f6030817d015b0184056875b0d12112c059475b8eb63684030475b815a018429885db101e2024405881519be206a07ac0610c12176c2759606815b56940308453015a11a423380f50c6e1d6c9c08cb500b202ec01c8013197235e46cf8d3f19920ea412e8793827203dc8d9475b80c202cc24893510b2a1614299847d2646105427a878f0f1a414481c8629a21256c420940f580c203d46d043db80c202ec2fe849108a6004c31490d1098e323c6c28cc90d9635e207ac061016612449a885950b0a06ac0cf93230bb6555419e89310bfa18ec18182950a660f6c07a9391125d02b6030873f1b3618dc03086092c0e12449a885950b0a06ac99180ad0bae36f239fc0610c12581c2ed8d9a8c5324c403045db892201849a8858d0b2a16142fe9323098e176a2afcd2906ae350a26ec4df0965118e2618f6a82d338f4af681ad1a4102b600981b3264e3342030c169172a02b426e89d5015a05a472184370abe31cc248806109ba4b6432786290e7e118c4fb8a3b21521d6a39fc73f1831118e0b4945508c51d6e2339109280627d2231c1690abe4b640bd84911b0e12cc93e85890b22118a39fcc5514f22ce45e3865d990e313a314c07104ca36022afc1690e3a0cea26ec1690fba0614314416982d20cdc0b48349015a13744f480ad09ba27e42af8599a196271a2afc0ad13ee13764568168864f56a432a85770fc243ba0b4c0ad02d20c9c26e84eb10221a3c030861f098e32ba26ec16908c24bac19380ad13aa02b40b4832708ce500c4fc89a50682137461d8a6b1872185470144dd93ee4bd44fa4327864e1a3c0b484610c3e192c03087b7092243440d5819f19d24ee4886432782d2138c2339403015a0c9c235cc1928622da460b8c150b764a2452b432782d2138c0568467280604b20b5d115280d05a6056941500c2124423e81690c3e1a3c2d7833922ba16645e1816b13f20c9c5b48a571632304c83286fc864f27e452489c682d705a43db819f00c206ac248861f0d1e434409881ea82d302b40b489d502d202b419d9415025a500c235834f25bd05a6056941500c205ac60c943116d2305c1a08a570e5616e42dd8169182905ae03080ad282a4d542e7812d02d3124481b8f092806157c78a839b09ba05ac0b68245005d04b6096816906820c9c90687cf207241b493c44dd8926124481b94031b3a3e82253c62b22ad0c9e61d843318a2379c5f8416996fa320c5c5412d971a30f462a8c5317e629e413785a92a0a4942056c12d066e02b2096c0ad025a10dc639865100c2)) (q (ReplayFast.packedGroup 6 0x1824a6d80ad00b202349f38c8519a902b69c18ca1017600e493f8cf519121e4c6ad408f800a14540d98005194236ac05d860922e231ac04783e523f602b46718cc115ea33ac63383b327921d8c68340ad87ca02b405d8ca51b26332c08b8c7e815b165c30580ad06662f3a047c1b30c12182c2fe84cf011e536a635c08d19aa033c633408f979e023c33dc06900c610b22b0c4e70696139208bc4451a9502b633d84e509d64c9c286408f8b2e182c199867b05e6180c28692b903ce13b2002cdab01760dc468780051c8a4d5c08b8fdd017614c4056808f01de33846c841179e62001608b8dab000a36649b284a926e202ec1b885950b0a3402002c1170ac206740024561833e045e635937118d636644a08dab01760dc42ca85850cc24c8c24d81b3022e15845e7c30b067515862cb860b05e60cca08bd59f119a15846878ca1017600e402c8cad179e1aa43728c9506760aec3ad926f19fa325c6618c6f022d325602c959f017600e418a875b02ce330a635ccab1282343c65080bb0072567c0d98d0d192a23346358561220132a66548ff8a02b067c6ae4ff9817614c445d88e906ee24227fac1ad1aa93fbe16a95569f0307ac4064db381ca02ba6bbcd77017536ae34a91709b07425c64c80bb06e233643d48c71211e3312002cd0f0176354c6a88c71000a3272670cdab194532de02c80bb06e2356c64e8cf51962399412b8708995702ec6a98c9d26c6331264cccb71955325668780bb19c6338464c8c949a1f02ec1d883b31b050c963058f81064a3c8a650cca126f5343605d808d1b66338c6708c99800a319a635c0bb18d6343c686800519313f7605d8d911b0a328c0028c7c9f670ec40024af581760dc457a4c8581923212680c66126452b3e87785c30cea18b48848ace9957338c09d8caa995b01240238cac84a7096c12993831a013e860658e3a9f0f0794a2d4f7f9c562ac419f8b529efb27ec23790889ef31b7c2284e3b882238ea7b5cfd909e63f7279bd429178533366668f369ebf13ac82f84ec9b17362c17d4f4f87fe4cfa6bbc3a9076635da790d0ad236208bc01683829e3316c4a744f01a9fe3442771cf011dc53c4612885629dab096c78c4667891e48aa31ec61f0cce004c31e48198b162062762c25d04ae3c42725c039006e3c824b6ce4b028625b2725ced5027e392a62fcec518be19b27a5c4f31db53c6e2d883fb2802424a532cfc51e363e7c9958a649e030a1c7804f399e723d4c1448e149cef39dc7dc4f338b62333c2044cbda66a40fc65e93931ae53cc605d8ca319924d8c6c84f1987724a12770cf191dc240541da8fee9e330edc78c4e51806a00dc7284a4d8516293278cc3b107723fe2782c25104b63cca770c3b307763fd2249c493092201fa6fac047008a37d2723cf051c8e05047704f05828a04f47314f018516382277dc4f323a13ba61a593be9dcb3ee422b8e929dc73cc47074ecba1e2568a0c1c24d03053b0e11185a505091d4e83187530f7520f641e91909d3f40ec49f4ae38c5e2b8a6e3d1e31b8d39de7d884f31dc939768d48e569cab0d140b5957a9c7b3494a5e4e3b875644ea6c3c3471b0d380e2d685d89bdb18848e64de7a31e19b26eec52d0b7e3fc22adc2390ab5373e24a8dc29b8b16a46dac29704da09fa205c4250b62102a6d7c76d248e28d249fc343220519962d786930cc91ef631683412ab61ef43f047cd86821d1a3d9c52b0f651f1e15482e48a973a2c3e4431b8ef2122a101d5610682152c3e3909d0635056e34a824325e637243e6830f0252080c49f815a99bb0cfc85845f5a0da0cfc2fa955087af14ac66e431b86365252008c3d7002134a61a28d288e370f5438d95a29b1f01c464786409b17402c1804d87830a4c9474f4d8180e219b23dec4310f7935fe78586570b5219b26bdc12108bd291630a8a449ae7188431f47bd8c3a1ef26b4cf0b189d350e8b68f789a7707bc17981ea9a5722cc7cd4cd199a23b920bfc60902fd34a692b9053230d34461ee938e82ff182c0bf94da99f70ac417d4cf18b1216442ec4ce99bba3eca673c5ff0c7532366468f5299a33de41ab8f5a999b093c12c8f34996b48540628e00847f094411f4a33826a4a9451994ac94b3021c0658a5914ce105c9d34ca781760dc493344af9b1e12e2084c109095d099e13382fe992300d40198db4991f099c1174a6d94da3c02646cdc51e2e329c6eb4c8381d241e261cc2b305f5238e2d888e29827180417e4beda9760bea5f3cf7d1d963ba41ab8f5e97cb4f7c01393d29787162c2c985dc97835214012942c97732c7c23f8b2696ab58047ae40fd859a03f49944b1b81e64ffc69e4a59818a299c98a9272949703340638dae94931684a7748ef91de2692119c38b071201f41194a3b9e3229647ab4a31a0423a9c22b900e8c0f181c17d4a1d81ee4e32500c6a320c527ee31192e8938f11148c449bb8c2a184c30b8b1a845308a417049878b522f02049c59d01265752188cd55062124c61859223210245fa3dec29f0f7924be3249154924b0aa4185954b24450c46173844b1db20c444988311124a112c7718171037602847df892f1856315453c8bf3183216a4137925113761f5c8ea8711231e0a14627821f0446488c59c492f930e30a44978bf093773e9ca01915a930f0d047ca81e50e5a261c7484995a0fa) (q (ReplayFast.packedGroup 6 0x321c5444901976a2e245cf48f3957e56345ff48cd8c2e262a42acd6f0c15212611180aa8fe33b947d44005800a3df22bdc0050af505a600281688f5300144fd47a3800a4ca207ec00501f9024e00280928b1b00142c6417d800a05f23c9c00527811dd600292928b1f00142c74763800a340a3adc0051fa11cae0028fe88e3b001442a4691800a4aa2345c0050e3919ee002868a8ccf001493e4661800a550a04ec005013918f6002907a8c1f00148c5460b800a31ca083c005020d182600293da859700141654603800a4ee2166c005059917f600293e882070014081459d800a25122cbc00524711656002908c8b0b00148424575800a16722b9c0050c1d157e2d485a7148514de72b906721d914d61a1950c8a6716c497945318b16164c2ec4529804e00b41f087c88a2f3a1ca6d4515a9061f5a288c2a905f914362e085bb156d12be30b8613160110866eb8e611f1a3e4c7d98f90811b0ec4046440da0364c3a1fec5c31ca90fe625790f687b7183474342e385c618f2192c0a1196902ee09c80ba85c71a4433342c78a3a4b92129c5ff1b4908fe0229264846b098c6b841db81fe469a018c145006106862c487a282ff00d49354151806e1d6a097c40107f9045e2ba8572817f16a439540bb849e0c1a055c61922d5023e1d7823e811b0fb406884212795018607583c71b8501661378c7a800b001402c8d54800b0234009805900c201a40028e490a0e366a02cc08d00c2016431b938080b301646ae408d80c2014c0278005017635dc046808f034236446bc8cb9138e328a047c08d01760dc403085950b0a1034027805305c632a2046c00503560694030804f0176354c64e894b19610186055808f0bfa02fc03085d7098d01860308005034a023429b860b20fe14c40d48235022d02fe2948061800a023c28b808d1906064c0d281a900c2355a047c0ab011a001404781570bfa144c0c981a50352329c05f911f00c205fc17380050a26133a05fc0050352069430585310a6e04bc83f8235017d023e0478528817f182c83f8ca701760dc468d8c9d19ea31c43d483db1a69023e04780ab811a3552047c00502aa02342fe91710a32064c0d281a9194e023c88f806102fe02a617384ce811f00140d4808d2706045a046c005011a055c009808f0a3a076a047c08d002600140ab85fd011e18ec28f81a7035606440d19075040e366c030c60300c1023e047808d800a02ec1b885fd011a18fc8b88cef034e06ac6cf91310bae14c4480866c811b00140d18941000a06ac05d83711c8a567c29881a71b22367c6c28c7d194644c41f68445175101860e881cd257101660d5800582a24e040308d55000a01640a880a900c2182c0cc81af01560b844a882651ace233406e849304a60232055c059212e02360548151251d0166054808d0bae02a403080bb06e201647228dd080b30b1c0a880a900c2001405d83710b2a1614204959f0156067449e8cc519b2327469a8cf51ab635447628059017d0b1e03082e7064a133c054860b0bfa182429b853502ea536c03082c7011a0544344928f07f207941a743f99a2e3362192c695011902ae055819d1a4105460028061025f18dc6ae410181c63622054c005011a018431b9386811b3574030c5330a6a00140098b5f0202018409785d70c6e02340d680592b3e02a40cb815084a7425c9dd92b482a302ec6728d851a7e351463e8cc902860fb4424408d815214cc29a800500262d7c09780592b3e02ec01c81010c6e339467f896d1b3e02343ad412f800a040431b80a9268104066d080a9836202a2009c48f002502a62fe80a902a21dd400281510a1e004c08092c519e5040608081b3015202ec1b885310abe04ba080c325000a054428780130d1206cc0cf83c70a1e094c0804325815234ba129c50f01ea130c27241518bfa02a431d8689015225042fe863b000a1444009866101760dc42ca86090b0a067c19281510366067c12943258c16567c172859706660cea129c4db0c0613b40f281e72571054625d93228203180c24c84db029e4ae205fc3f9273902a600280a90a1e0f1c056c013258502a6002808f8c6e1fc202cc8cd1a150016294800500b2065c0548d5480b302a405681bb0152023c002936902a20b5484b811f0a1a03bc05f8d391aee326402c8d9119fe367c65c8d790cee1b7c9c640ad81523fd400240a9800a023c0d881af26d245c42eb8116811f001404781971aaa00140cc808f800a023c054935703760b5484b8c99017633946c28cc92ae231f2054c005015206c49b840a9811e00140d8830b1b05023e054808f19c902a6687800526d236ac05d80390a62023404793571b2233fc6cf814504ae14ec49193e0811f06bc002c0a9011e02b40df9383000a023c05480ad0202143405f8d77196d02b63db8325179d02a605480ad0bae0012054c0a9011e067405d83710a624e0c09740a9815a1a3c05441179a3602ec2988c7119ea32046ad40a9815a00142eb8dab000a023c0cf9383033a346c04680a90a6e14d4267867b02e902a61f280bb1aa632746388cf51ab6111405440ada02a023e04781b9011e368400285d719ca023c29b9153011a02ec1b885311b22328c6648d271b3e0ecc22280f304a644c44799594811f023c173808f0bfa198431c408f800a36ac04781b507fe133c28a860b0bfa) (ReplayFast.packedGroup 6 0x1f2c4de44d3891e1a54205c6411ffe123c34a86410bc210a4215850b13663582051c0a31be21114717418f884a1a542698cf10992102c57a8695084a33c4264840b09a62b040d380e30b6217642c990fd15f6180414d9135031e541c40983312c1a0bf257fc0e325f92bee31c8dcf0c752bd603395d89583134c34a842519e2132420580e318d2134c34a842519e2132420580e30a4e125c24a8da7091e148c2d884051a9e370c13292ab070e00ac738860105f2216c17e4aa9802618fa022c083008a0334019823f27c1295e8008792946f0a9415394248a8f1654965854693ab16a48dc944b04fd26ce027910a91774f4476b849108f11dce19786698d0a53e2197c581065e1a144d28669067226444b194f704de471c4db861f232a1bf439989f30f0e473c78684c513d119a634291c7136e187c3349077098a27cc89789e8865f187c3428773066e0cbc8e3907713d226dc89789f28ee70d2c90545818e8e30642c08b69277e0d2c4ea47479176305c52b8773148a2b042e183432a1a1d1c3168c00917727542c0951116d11dce4ea858128162da23b8d60929491d1e4ea8581115a2da22c0c58118321a244ea858129f230622c0cbef0b022c646498c168b031dcc32494310ee21d1c2d78c1914ae57e413791151df2426c60a852d0b76471c2628581174e0f446044773a8621dcc60c868f17a6305a3b9c7470ee30a7ca188c17256e1f3c836935f15811d1e14f864928621a148e38ac117aa2e9c9af8271079a1cc4a50909b18291c66a1b84c31ebd19960d882e48c53061471e419b9e124cbc9fb408b886e3d9485c401190420044649808b0e320a3c31687b72136132c2628b0315f22bfc57e90db142e198c3f0826f0ed61dcc82886290bd60c62045c719051e1d1c3168019154d00461478a930022324c57640118c3e00445a584cb0cc90046316951b0fc61f843b790c70f6e225444c862d0c8a13145a28b4908621874873921f0336127404580f70542004238cc66f06863dfc19b90f312e1156e34a918f13b2459c1b39486851f26cc57a8bb7051e156c6498bb48ab7194c554877106865774155833504d628dc68e85a90d921c62147cba311761dc445d8bb515f626cc51b90550f9e40e43eb909928c62aa468e826b0b260d0ca8d85c30e7a156c14748bb9366544445d8b46927b10cc6e348bb862a1dc468e8aa9067e09c4173893d176e22ec9d2833915f524f6347893c8ee32d1c5548bb50ee22ec42d0801517472edc57ac689127b53e44d94771976a2d1c5548771176e47a451b48bb8b861cc488a90990fd2436c1478c7917651dc645d8b808e3348345d146c98fb61a943eb871104fe45cc1ac4629886a439c23f925b0899167e89081e523d91086144823d0d92336a1c9c0cb08220e4a0f8d45b036904ce3b88ae282031a5408081f125e6162c21082b10266190493b921282671a5421087b9056204040f892f30b3e162c2e38a2d234a26eca01848f092e4ef4015836b0b2e18d425f946302660bec19e8628811b020c04646298cae1f3c878903918ce486431690ed1385108634a810103e217842e38a2d1e124694174931328064f4432984f1097e18a43208ee124ee44d417a833b2b8e448406180e31bea28ac38c81e90332391c2108f7f19d236fc9f082571e391c66329833b1f362c3438c874c8c531a5432984fd26aa3f1a0f8c6950a1e27ea080c4c90d2a18a424a87cb15ea07c427e8101068e05bc0f741018d2a18a424a8af5092e248c27e850f091e1f2c27884bf0201248e89c918f00e218848f78265234a47642b941f181ba4344ae38bff03c235846094101a9d650543298dc126aa469408081f117fe425c0f7819d1f2e3dfc6df90cf1c3a377c97f8e68820346948938dc129d6505423e833d02020984186833d130e26ec32b87d70e2218ec30082fd03c224f43a68b5f2406248a080c9871376195c3e790f10faa1d9c3eb8711224e3674080893d0e9a2d7cac5892328fa11340ae9206927b43747e490cf1e3a3e8c29d8bf48f9718a427e9415092e1254247850f0d2a44e426484bf0bc22f5c15887cb067a2f3c49e47cb856231ac0cf87cb04c254aa635c2b10a620cca49ec93d1f8d2b3e3118793124924f64c383351376195c3e79039159e277438cc93d0e31319e4e789f11cae27725ebd4152272194c1a78bd706763f1a5ffc0dd21a2571c6b0860105f12f5e311879325bd2f3e8c78ba5a3de27625afcab1160e2f2ca288a4296030e448e14af58c52143c34a85e08c531a5491384c9097e459c4dd862929f21ee49df833d216a4efc19e87b929f2459c9138f031247261c7c489230cae51143e78afd0bea2c2a314c6950c522ade29289fb885610a44e3cd610c8118a625f84c9244e459c4dd8629138e27ec5d7919b180e13644ee49fb9376261c32b90cd0f9e40e48848bd6938f30446068ba512db16ec31585a723d518a69139167137613244b68629138e480ca6e8a43160e2ac45e5826d289a49424e3c73d23c118a63149203160e2d4c5588bcb053e3dfcaae46298cb21f3c81c906d0c5125b69139167097e132438c922722ce26ec27f84bf099225b4298946292db25b45df8b33170a337456d496d92da56e432c496d9536104c7278b7e8e331c644da49458b4e16845dd4941868656ca49ed203137d248e5558ad7141e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bec22984570bf50b5600588451c21077695e8ed10db607e4744800b1c223dcc0ee89b51d6101d695e8ed103f23a2409b800b1c223dcc0ee8eb101ee01d436d812280eb3dc416a81af05aa452c0058e11257a3b4403a8f6d1ee6079c7b181dd014234cc6ca835310450b5637286cf229607e4744800b1c224af476880751eda3dcc0ee8eb101ee11f472c93b31a7a18741088dd3010a30cc45b91bd02c9084695e8ed1001638447b981e71ee206cc5aa4075a57a002c70880751d9a056438a800b1c22079c7b941f98016204a058c1b31ee1002e0058eb1002e3d72005c00b03f202c41088f508163002c15d82e91d1203dc95e81f9060645f416e92212599002e05092bd1da20b541748e8902ba02c40f5800b069a251c4da400b82ba02c495e82e903d63a2407b8ed1026e0b5419e81f90016021c063845309be138c98c914f250255fc36d86e502c61b0c07f83d50b8a4af47688d330da211cc2fe88bc8da31d5488d90c720a2198c72b93a516411b0e95e81f929c6210c8be447381423dbc23984f320c10b56005815d01624af47b182d503d10b461688572862f004c24c41f983f23a24174c00b110a4af47b182d58e2a0a3417a8f3483f3396407992bd1da204f40058087018e0b5436286e7016e058c0b282e90db61b3c9d981f929590ba695e89b51da10b5695e8ed105a71b744da400ba57a3b4421d86c50dba002c4da8e88847b0b74997421185aa3d72005c20f00164af410882f50e29084695e8ed10876396409e86c50da252b415d800b05e63d449ce8f0f21ea0ba2107c8431eb9002e79a92bd1da210ec36287050dba31dc78789b51d120b4c107800b01e608f472c821119990b4e95e8ed108761b1436e89b51d121c1463b8f0f027a050c72c8f5104230b5c84b420fa57a3b4421d86c30dca021c36287051e6a31dc787816502c61b744da8e8922961b44107833d0e2a0d4c5aa831705a6425c72c93b3295a10cc30e8f71058606cc38f8dd321e244ac3fb420fa57a3b4421d86c50dba26d474487051e6a31dc7b182f3199a404c10782111eba4af4768843b0d861b948a5808702c63dc418c81b30e62374c38887f72bb64dd24dac13724e9251e36d86e509ca126c533482390463d4203ac07501424b144a2c0131eb901d67e78074917b004c8be40759ea201d4033807d1ac122160f28f7290d33ac4422c1dd1ee5210e0d88f70902738440f18f7281433dc40508563a5763b420f0c25d0ac502860508eb1033e3d72050c0a11cb207560d88f5c814313240f081d505de132c27880a12661078606680c71ba649fc70840a18142374c0d98f5c814307ec37686e301e60aec086815d03ea028404288850369075626588131d1213c442181d51d62211472c813d01e607840d98dd3019a021499881fb057621a2442c163062a0cea0f0c8131d12210c0f08b54908b204c744884303c206c45aa484383ea204c7448885108606c44228f6d09fe07bc179917c908b10542f048439c22221475880c703ea13242788e59108604f40fd86ed0d8249cc4228f6d24523dcc9e884fd1de122164098e89033e075c5aa48139ee2204c7b6884589fe3dca409c8131ee206bc6e98813257a3b4406a813709e207ec37686ef0db2452c42293cb014e3d9c1f293d11ed23dcc7b8819909fa3ac450e8f6e908b3dc404281991d61204e95e8ed101aa04dc2788e590f9707ec37687a58db24de22fdd1d51ed117d612882f11e690ec61db83ab07623dbc7b48f6708ce47522adc3b3075a3d9c7b4836325410bbe6998145028604dc09e8f6f1ea23a2472c80fb28b60bbc2fd84650ae5155e4428df689a716bc3439538889f18b4205c67929121f120a6c14d0816113c247c0710c42063c34a91390ab639c48ec444fa2b2030c0c79203051e2f2c78587cf1d962e82205c14d0816480c22786531369113ea0a85c90d2a459c2828e028817063c4df9203029b063c0a691592bae0d242058aef16162bf42d390d90f9e17d4544440b867a102c86c87cf20da268c2d394452886283a205c8bd16922aac5c089452889053630a86430186063c34a9139184e562c5df8b330b4e195c3eb87d522de1d9c0a68c4729160a742ad8c4306ee31b490e414d977e248459985c7145a310c6438a728187123c34a840b091e1a5432091750bfe0a6440985270bc21f2c26c81010aae134c268814d0c4618447128453031e13c44ed89c71dc2113c6b080c301c64c6cab68a2b13fa27bc1bb85a30a563c344358edd13521e143c182570e9e3fc43b38279197621149f1444f9dc2114c278839907920e344fe837713de3c34227878500921e944a349c78c22114c278837107160e241de83a7004e222488382f51b6e27bc227c3d108663c348de87850f061d3c3b3844f0282122c3bd89fd0b4621ac4d483ef07e6034433b4813891e1a548ba85ff053227ea3e5c48f0d2a45d42ff8299156d134e247869522ea17fc14c855709ae13643e584d30856149c0808a048f971364247869522ea17fc14c855709ae10a41cc85270f962812269c48f0d2a45d42ff8299138d0536247869522ea17fc14c8641029a1784214842b1ac10536269848f0d2a45d42ff82990c82155c0c78269158204c40a682f51b923c244094ac18d2a45d42ff848f08ea136491a85571c4a26d60c789bd136a3c0c4d848138a4e) (ReplayFast.packedGroup 6 0x1cb488487951149006e00d8021090e07e2235c69501461a3c344845591fe254c0299403129218ac4968455121a11ac4708b8f1236137c239446b80a6500c4a491090fca1d3c010806911920e0c8c7893b2b26238222ad1090fc61dbc23f8ae311c110ee8a981b8883346e441a40a3a82a1a3c21d80a308321a5422a84dd1266114c0328053009a01a424c846b1205115634780a3083210ec22a890f136611f4481861519be41bc3bf894288ab1a3c05184190912014c474940323c218ac4854419887623fc4a984551cae24343c396070832198a22acb8912a5028e3478455123610ec029804d11fe144449680a320191446232881a88ab1154288945511d9144622a868f0a22160447684651015144621d8053009a4034278806500a60134027806911da23a424c84c31c5e155c45c845720091156347843b00ca014c026806908aa13c480680a30912241424c846a8913014402789b30c6e581c30682fc8147008403484c307065154034806509e21264029804d009e38bc051847f034a06647c044558d1e10ec22a89331222515448391910fc21a7c86c88bf29ea11ce26185b288ab1a3c21d804d009e1154490880f040207ac0ae816f0e5a2292232c04d009e0804abe445580a6013425f900c887710ec34a88d8888f0804404443b91c2239c21d88d288871db4416443b809a013c21d88d52342479c46b81f52afa202221dc0532806515446e92f511ad106619e848687630c2c288439780a601442ae4367a2f6196a197c5a72b0e197a192c68524910bbe21b864f13b10ba62da878085ab496c87342af8c460abc2b942d38cca0b8214cc0530a520e9211ec61d29a108462e4863c841f0cdc335400f875e1544007839681ff188c8e289e3066a0c24a058651159e0cd492086510f5203fc8e2858b04ea47241b3878083f30a6433d40e181c2081a056c68f05ce16bc8b38545015a44320cbc197134a07e417387b721360ce426684c513ea26444b18581065e26dc4f4829f0c3a09bc49a89f883f307e43448197134a25ec0fc820f13ea084411e91a5132108f64fb858110220a7c350872f29a6277ca0a8b811c8650244f983d713d108464bd8197067e2692107c97b032e269419f81f9041e264431185d4841f16044fb8197134a0a7caa7896283f3065c47741e7852e09b44ea41978692160441089f703ce07e410789b70b4e43643e790390fae1c444fc82b1065a0cc44bd833d04d6258c0cb82970d91083e4fc882103ce27dc408897b0b8636a44f489410b0107e64fc817b0b3227a20f3c9f70b020cd44b1834913f249443eb87cf0e2240e40cbc9631322065c03889f328a225ea0cbd32f1e121cf4a8d897a81770f0427e92b0816f387405b81ab1c6902de70e80b71c2638040cb80bb1fde37ca05dc04f1bf203c401a8137024602ec36f41d587ca4ce20cbc0d3173a000205dc04f1bf204d40298e2900a238347888e38816f013c6fc80bb03aa02dc92c8df2816f079c6d8803300a638a40fc8325016e0ebc71c40b7817601440278e0d1bf204e405b80f71bfa065c70e41f9834a38d20f3c1ad1c3902ee05d81d58576007c03395571be60afc1178e068177075471680531c52013c028830305fe37e471b84571c623834127813901760bf439382a90fd62304700850703bb074c43f41d580a638a40278df908ae38c4034806508a645e471b40b7849e3192058c04b02a1028602491c080eb4cdc0da40019ee200042b1401781c253b2000cf5d0002005c75840019eba02c4000400b88324252000c20f1cb203cc6e9800b05de079c03a8e89000207547b381dd279207e437386c506ee05746ca8f6d0142463c05b89f283f303cc36e812283bb0b4c35c40759cb207540ae80751ede07d400580a11a66053c0fc8f5103ba079c0ae80751ede0f1c1e08f6d1eea3da46ca91af0d7107e631a8a5708ca1a420eacdd302ba01d47b781f50016028469983c503aa3a240a7811703bb126400981b483ab03dc03a8f6f06e2079c00582ef014207548968e59024603dc04286db22961b3c37293c9146605920eac075128a3dba000c00b03ba3dc40ea8000822f516c84b84650f5100067b981f51cb203cc84893b30d9a1b043718f71016e3db40fc8117000202146e983b1036634dc5aa821122f9045e00580a1022d08462fa8f7483f301d47b7845308d24a6c74440b780ea002c20a84f523321e3c70890c720a2021c05b843b02c6059486b833f0bee55ea03ac0751eb9079e0668dd30016031c8518e1080eb02c403a4117a6ee059203acdd3002e3ac40428f73001602847b881b11cb203cc03a84f31eda045c9d986cd0dae1b64371877d02ca126c0f3845309cd079e7b9800b05de1224092855b1d11045e23e8ef107f6459ca7940759cb203cc04280cd08fa002c1778d311a5a424499881fb211e4d8403a844708861bb437885ab1ed21b8c3bc83ad02c60594245826f053e0f4422a81170de9077606680c71ba64a4470840759cb203cc00582ef019a423c84883e527a23bc2005c00b1c2221a40058e1105aa3db495e8ed10422374c066803303ba452c03a8f6f03f23a2409b8047014203dc3fb83e521d23da41d6938d0dbe42547b981e728322d541e18f751ece252c33b82511cb23c3c11e8f3485ab08440ee914b00ea3dbc0fc8e89257a3b4416a8eb11b2a)) (q (ReplayFast.packedGroup 6 0x43c44818e5711cd007e005806300d2007c266842c803f007c0338627239e213411788931286088c797404380160194031806700d210b440e84c31266569c487890309b64472010c9531206239c42f8920803b138c404400b801608ec00e93bf070a239a00ec00b277e08ec473823b0016028c0298021009a01a405b8fd91fa60eac00e8e6b04160f9404483831f99007600e82bb0016028c7ec80531fa6013405b80cb00a23d040278e99006a04d402086d31e223f9a00ec00b01463f640298fd3009a02dc06580511e82013c74c801d0476010c00f806700be5104aab8e6b006a04d41138e3b049608bc78f422780a63f4c1d5804d016e032c7f282270d8a49cc75b8b4f1fc212a448b91f510f1089e0278e99026a00d40288f4101423f9a105c0cb083a1d743af86c1229649cc9f98eb7032a378a02fc02100d239bc78f805f070e3f3202fc0511e82092c01b80531fa6013405b804f1d32010c1b0805f2aae39aa044c3ed1fc206bc6f1405f8756032c09a870900be38ec30a874b208e0e5200ec23b0016028c032805300a2010c00e8021009a013c03480b711c216bca9c93bf044e047c73783871ca60a2474c8fd91e823f4c7358f1f1f9a032c1d580f1026a082c12583610d5e017c3548e3b0d321d2c1f3837707d602241ca87af12850a2647093bf05120e161a1885885130194031806700d221c419f88b52a22207211dc0530146002c02680b704761064146828910da1fe441094f907610a2600580a30512106402680b700a608ec14687f9277e106402680b700a608ec14690cf070a0804aaa816f076321c41a08852870b013402784e502e207a40fa886110e221948f3885c8513106402680b700a608ec14687f90d6e106402680b700a608ec14690cf09be21c443184e1115a214a11dcfd908223f4a0eec52b0a5a24da096c051009e0ec2046c26d1bb9002e096800b03ba023465788e0811b028c096800b03ba17240318067011a16c414d85de811b028c096800b03ba1724701833d011a2324462882b0b5e54e4410861f10ea1bf444d408d80ca018c03480671b1200841c2801f0462028c20c812d001607742e58053003a48dc04690071e4e3fdc11d8d8d127624dc2d79539098a154c47a811f1106245473982bd1cb908ee1bb883100c6019c14d8aa0811b013405b80530822105c6f2808d1fd90776051805312a6239c2d782271206500c8e388210232250c4a788d1116a24cc2d185bd109a192413784170f65002e096806500c6019c034800b103a002c051804d016e0cf42e48e03101210640ee88150b42184c11d939106060cf4028804f0ff20bf414e955e84770a243fc41dd8f722002005c0a329f204b447380a30832013402990cf03a63bcc68981df2806253c3f78043009e21c411d81dd1d42401c75f8137136a4e5400586de83bb014ca01894f009a02dc028841103ba407220cc04d016e014c0288f4508223d1a113d539003e00848e78625099a519a0eec4110aa23d1a0e3c2270df231da096c0a300a601440269403038e433c09688dc838f19bc05181c7238e063c22a866f031e07720e3c66f0146071c20c845505ce187c3db84c509ca10ee00986388833071c08c88e10186071c029940302323fec464833d014600840348419097e207c1c192368833170448d91bb11fd071e0299403067a12243f386a30fc21a7c86380a300ca018c010806700d2071c20c8f0b0706463c48a88db1cae23d220cc0c300a6500c19e84890fc21a7c0108069097e0e0c8c78f0b201e24248a08936838f028c3378653038e0cf4785841909da074c21d441980a6500c337802100d2223c1c1847d231e11cc462904911b5071e02680b700a6008403484e5262e114c26783831d82403c80c86cb1ff9028e051869508d61a240e381dd83ba10ec19e80532806151420c87e10913442487688dc88331a7c20c876d1061106634f86150caa106221dc48909860f742d9903d0875122619e805328060194031802100ce01a41c1918f08e61224276888f08fa20744058615100e411c8d688dc8913137c260848911ba242c47b88c70ed224da260c8e7121e240c46887691285122688488390fce23d446288db14022422239c933124e1604524861521b910ee0b8864f00ca007c01080690b620f74a8f84050bfe12641c393f10c7e151c21d41c78d2a11ac344847300ca018c10381c70911110e1588f22838f028c34a846b0d1211cc260806500c6081c029940309be071c26e88dd22121f8434f844289bb014ca01804d0ff60d041a184dd0f9e40e4884919112151376785876d09ba214a0e3c0a300ca1a54031846b0d1211cc10384df093613040e3805328060144026804f129e243c47383910ff63d0c74e8e2720063af414680cb0fb913060328063040e07d40299403004201a424484df09860e0c8c785111266234447384c112851446288874711a623a441e88b88a231854288892712da22fa288d1e711aa0a3c26089088913014ca0184890a22151649088e7245e240a288c62b0b7644247ea87e10d3e3c2c3b684dd0bc6229226ec01f00ce537c1178d808913245c46e88f7197e2102239c47300a6500c032806300ce01a440e8487902e44243f0869f0eda1fd2239c053280655540ae817102de11cc4a7872d082511ce0ae81f9124222d4838887083f3) (ReplayFast.packedGroup 6 0x1684a228abe880f1a248d2434b981e29540f3840716cd0ce60f38b67098230441a0834b06722c5c52a9443222a1fa486d909b1819130633489d28697131c52a81e716ce16a427184c10d120d2a271c5a903ce2d9c7858c0b06ce13062608c10898f0b9c607434b86ce302c0f38b6711d61cd48d28b1683cf0d2c1738a55181e079c2638abf052e0aac2d4826d069630441a184dd8d921db20f3cb1709ba303c30b81e7157d137610f822300e2302a263cedf13a50d2e1a58c11066e0cd46078b1714aa131c4e9434ba77e0d2c4e944db8bd6179497744d18c2e160a263d0550f9e40e483695f916ce22b447944c1802a2afa253c0130943053c2c74493853e0ff2244c52f0ade0a0a192c50302010abe17380130649002e00582ae81ff002c07f4487801618a2045c00b0115120e00588548203002c08044738016145a235c00b0a510186005806088cb002c24944558016152a0adc00b02b50fe600583f8888f002c44f431180160c421fbc00b07ed042e005810a87b7002c1ed44438016450a097c00b025d106600589ec8823002c395409b8016026a1fac00b11410f9e00584c68763002c78a4397801619ea1cac00b1df90e1e0058ef4870b002c777438380163b621b3c00b17010ba60058ea88593002c75142898016558a125c00b1d3508ee0058e96844f002c745420b80163a0a103c00b1cfd080e0058e7a83f3002c71141dd801637fa0c5c00b1b9505d60058dc882e7002c0b9412d8016370a065c00b1b7102de0058d96816b002c0ba40a3801635d2044c00b1ad901fe0058d6080d3002c6a740678016351a032c00b0f61018e0058d2480a7002c691404f80161f22017c00b005d0136005807e80431a2401040439fb613cc7eb4021866a0aac311864d004243ec2c286388043002c9df834b031e50543058d7509ce505200fc48303ee13da00ec5c90ae9006e97084f48017010c010801f0036002c00e820110190076026804f1f01002e005801f0042010c00d8063121a23a400e804d009e142c40684d503d2241419e88d50b8256ca00dc06300420074005806700a6141426c84ff09a2202c407880910360f54ad48da30035014e026800b0042019c05b804309e2007c029804f08f214742878ec11dfe356475340638042002c032806300cf146c28489b280cb0084021801f0016018c026804f0a4214247c040638b5e2db401040438016008402180210016018cb05806480c700740318021009e007c026806703d646443f0869f1016002c34984251036436440340678042002c28e852100cb014c02790251d564042031c021003e018c223804d009e07ac40440638042002c021c5090a0a13fc021405f9b6606da01dd06b0ce1008601d802080a3486c3db403b8016018c0348b9b085900860968021072e2524028803b00390146010881a807718ac445886d2a361f8482893a500ca22c2010c3970076014400e866f00be0194051802121b501961a3844280bf00741cb848680a3104c2218347102d00ee1cb812d003e0074028805f007622ac270890b0f86245a01dc01d025a0e5c02f829f0c2e00ea02fc4a7110d0146096801d0ffa185c14f8817007718aca1c40218fc2209c34f876c803f0144010801f09aa02d200fc0510042057400e803b101e05bc26c88d7114a24141a095ef003d00ee00580510042141427f850902ba0074032806300ce01a402f818b0ca2010c406880909421e1c00d923f0076206a00dc053009e222419e801a80bf002c028802109fe14240ef816f09b20074044801d06823f82010c0cb02de05c40ae801d038a008402f88a48043008445881f9072e104a010c341004107163db819f05cd032e028801d0cde13ac05ac15d003a12a40bd88010e5a1edc40d4051801601940318053009e01440c980b51fbe0714163820708f21484021880c816b007444b816f0cde028e1a183b0811322745c488a280a30074028889700a200743378089101e05ec051834f1fbd028e005806300d212fc261842c811301440ae801d016a202a028c01d00a6013ca35817102de0cf402882c9114a11e4451862d086a481444e4051a8d605c40ae8089033e0b9c028801c811351ac00e87b700a3014402fc72d1235014619e8021840602d447f401f8f5620d200ec01d0d2a01444268063001601a400e805100be1a3c4a9842d11ce24cc20a85a906ce11f401084c3111e007a02fc0532806253a028c689003b00740289159172e135c00584250232172c40d8809102e203c3fc87f5100e203432185bd0a5a09b42d5871a80a3007408c800b003a017c28284ff00a2010c487405f92a6017c481801d00ca018c026804f00ce01a440e846503d624840ae905d11a21324814405f803a0194031806700d2080440e405180ca018c033806909b2207200fc9031266014c48784db072211fc804401d8016018c034801f0c9a014421685c90b62130c1fa84cd07f615d4135805f0f6a203c2e5918f03ba191c00e88ff11ee234c47a8f0b0b7a0f542d090d2803b172433e805f0f6a007472b87870fb2483440d405f8b9219f4a7c84e680a3172c02f808900a601442b8890a8113172c3da805300a215c440b405f88a6136c021c053009e28c200fc01f00a601442ae8571129d007e00f805f0086002c26783fb05d1017e0218921003e254c4a18f0b0f9e))) (q (q (ReplayFast.packedGroup 6 0xd434e86d9029e3a540788e951dce3dec0a18122857f3dec12e8fc88543012c143d1d51f5509e613c85051f6a0a061dc8fc884f3056424c84671f560ebc7e442418a0e3922001c0031f91003e0d28fc280071d0c3a086c70e0e3ed46ef80d100ca000c78e8257048209e47de8e69272e3a540c68eb5010a0a047d183bd1f564e7c70e8cf708a60bd40078f3e85031aec9e540039bbe3ed4032828100060b5c647802925950a0635d8fb51bbe03440328287078a3e8c1f68280850f3eac6af806507920a1c73487f30eea150c41742879f7a3ed46ef80d1006605047888f3f1f860a1c0c98eb4850f1b1c9cf95c71c390a069e48eb504fb064c7e140038e86034473483a707820ef47de8fa32a1e05041f6837d06f214e4001938b2102094479f42798e86034403283a704823ef40a093970cee3a54024826985ea3cfa120c3a707820f147d58fa306c20fb41bd4225875a0ecc7d583631f4508866a492a480cf09940334213878e1474724420f810e1a5a037c26900dd0836146911680df0f0c075806e830f0f1c35e416185e60bd495a9096807f00fc1ef4005861600120afc21f1b8900ee01d85e52359016e21b930908ee137c38e4007808e095415f91970082016c3698007198d046e21f802e821f043c5cd811b02be05845898bfd20aa29420b0c11b02be3c2c1ea811b086614ac32390d70f0a2a042d2903115d5057e0af8a510f9e43c472b415f8f9e43c472b87d70e222c4ca288aba807b191c01e411b8a72044408d8b711642186c2d0829f158e0cfcaaf411b844a2c82088c1871841043e08d820d0c3614e42958647041e1d342198221119e232c5218b530b4a088c14f826f04fa05848b195bf050a096c0878279014e044435c82c512321c14391871f02be45bc83686b30a82510c1b9869b0d620a1c1204161853e088c30d870f0e221c843eb82c3060641545e8868f2219043e137829f04461694219861b0d5a1a7435c87010502043c15082850e1e1c2c3a2892f20da0c7c0b086a70482150410983730d2d09062a78240854309e4053428184de0a7c11185a50c3624644198161014d09f621983bb076a14a213cc08507b2128a110c539041e1d341068a3d0a72083c3a683770b460f4408d820d0c36211c425827904422a0213cc20f041a14e43a68119147a29e413e8a50841f083c13c882117a109e6521820d0a7241543eb871116bd083e106820f044b297c4108c2120aa1f5c3889451158d083e08d820d041e211c425822510422a02112c3770b460f4430d82218cae41743eb87d522de1d3c3b3921d07e6505c1128221010a0ee40689160841f28f4106411b841a046c1078c211a0a297a107c11b0a72061e410874c8237061c435820d0936046c0a68bd0823716bc349820f0235061e435820d0502061c222853d17a2208408dca4302362d4a0c3c20d04f22084521818716a50a064358bc7041a232c46784330c36290c2d282230f8214a43cc879f0f420dd41b990f10d461dac3898e57093a11342bf83d90222043c27b84f501aa107489d87610ebe1a6c8a582a10d624f2c126828084f32f4429f82231485014634787b705ce01440d88e4c841b2c1c106854a844b10cc1bb8cbb02821122106c5a316420ddc1e8888d112214ac786886b1dba26a43c287830f0e095c1dd874f0ece1f641f7924d1976105406881410d521bec1068ff10b7208947858b40844b1a4c2d785d8841b083413c82248a972c1c5908b3904fa2c4a1f4c26f053e0ddc34188fb07d21e641a8951c894710cc137829f063e1ccc3c384a283db07cc0f680db0179151e4d5868929f11516901899e85472a5c2a28aa30d1e0a8a2a2c545154a25bc2a38a99152a152c54995a721962a6a2a5c54b153a0cbc1b88377231e2a7a2a3c5530d1e2a8c54b854b153a151455285470c5a1f543e7876f207241cc884838d242d154e50382a31546152c54e8545154a18b43ef876d0b761f54209876f28060e348398a968547151455291c70f6e426caf184c508262a5c54d85bb0545152e2a581191545152e4b7854501862a6454a8aa523221f8434f8a972342436454d948d1525151e30a91b9140d151654a8545153a45644b745458a8a2a6c54b8e570f0e1f641b38a9f04fa2a4c54b8689241a471c5514545a33a25ba294c61923461122290c011178d145e1788d188a23095c69b4509a05e198a151c4330a5a18ac88490bf0fc61f8444a889915da33b486382a10546487c579849c84cf097c13344ff8c461e4a271c6451cb5131e2ca811e8983052c971434b86820d0c54b431382e21f0a171c2e30b9226c4344867e85c70c4c5538baf05c60d2c5d54383866a0e0a1a5c5bf0c560d0c5d690af0fc21a7c3b68a3485c72a9c5d78313175618ac34785af06960a3c17183030f8a28d21a5c45300210c4e1a58baf062645644d8431386962ebc9df833d282a1a2484d8bad28064f448c78ba909822d141898af90b4251145534313a806188c31c863b08ce4b1483a83131e0d13061a58baf2b8a4efa1a5ca35154e0d2c5a28f090472130414788ad1361130631686788697426c5538bad002a16845d48621069623c45d5434b868216ec86d834b175a259c51a434b8fc241446498af9274a2a9a19cc26f13a9079e19c81e7069630420f3c33903ce101c58b8c0f16ce4efc1b3833d1816) (ReplayFast.packedGroup 6 0x3a540078e6901e204d409286db229603349f980a71c3a020437f40a58152114c0048e95001e39a40788135024a1b7c36386db22963b9c0f28ddf019a029407a8e1c814b020c66d80a5052e56440758f5c81533f1c05480e91c1502a61e3802b89324b0c7e48f7b1dce01bc0078e6900123a54023825d0056048c7d183af050d00ae7bd800f1cd2002474a8047076a0974091400f801e00aa043d1d51f4500ae0048e951dce021c75a802b09e201bc9ca402b9dce02c40438eb51f8606bc6ef80c71f7a460c0048e951abe02a422984571f560efc1ce802b06d60b3432040a9810a002474a813726324a5c36d849b22961fdc1f280a8818f033400493951d2902c67e380b109fa3f0a058c15300123a54773813701623f0c0cc81af1d6a377c06683a103f6114c377912d030e452c7d188b71f6902c67e18ee700de054c7e380091d2a04dc6af819901763ad47d580ef093244b40c383a71f463ed47e480b11e3a031c7bd825d06ae4fac7ae8aff1bbd03be77380091d2a066475a80f71f8e054c05d8fab08fa04dc22993190db61b7c0d7914b0dca1d046ef80850fee4dd494b816307ca16ac24d826f099e41dca758fa319364c7c45b930d2b41031e2fe92ca810f06647e140759dce01be06680c71bbe4d9c70e403181aa0edc0184055aa1e0f0c957404b8a263f0a00bc1a91bbd00267e38009039a01547bd806f1d6a01d42838469224a39a409f918d1f56012c9d78fb5057e021c00b8dde810f05fc9598fa280eb00240e68075010e377c0688fb50a16130203ac0751bbe021e043800880eb01547bd8fbd028e01bc75a80090296073403a8fab08e208949fd9119005603bc73492a11f6a030411083ed1f460a8415f86ae81834754a87407580de3ad4042803300aa3dec7de81470012052c0e681051abe012c1d680c11966425435586b90da61e2c05383e500ea0dd4734950f273a52b478e82bb04664cbc7e485391e7e15442b2407580aa3dec7de8147075a00cc02580c1212a1b4c0378eb5001207349528e6928b6114c03a40c180aa0afa03acfbd075a012c0198f7b028e492a02ac2f51e7e0bcc7cd80551c3a00240e68d5f0e3a01d4050cddf010f06a47e14075851a188c66d86c50e0a31dc78e8c8f04123f2412892d480df09f400440558012015438140619f46543c39b4055801207040e68d5f0296041428192912a4e06f401182cc80133b9c1be8075001201847de9183063e021cafe82f31d6a3e6c02a81451c3a0d547ae806f1f463f2401c81f127121b140508268810f0d840438eb51ef63b9c004806123063ef47e1831f028a01d41be945b1cd206d49f383ff1102030423f8fc904ba34da043c0091f8613c403a81d9257d01869d88061024e078c94881b480c34ec475a8ee706fa38740438fab01f639a401a813d02920bcc7cd83551eba01847da83ab273e1b1417a8fc901423cfa0a4cee7010e3eac07d8e69027a00d49d88eb51c3a22040a7807506fa3dec4598f9b10b600ac17b81b9036a3cfc16d824f1f464ebc1d48fb518ea1a72043c14f001213c403a9268801301d477381491f560024afe82f31d6a3e6c04381c71c3a083409e81611cd1083641f81f1851a09a2043cee700ea0024afe8eb505e63e6c1be8fbd028a07ec37686c100aa387404393ad04d101560f1929103e100260a48fab00ea3b9c1be8f7b02860b5c7de822506a2078c8ea8be52522516c7d1950f1f6a377c106805500110d460a48fab05ae3ef41128ee700ea0df4440820d1f0e34aa16bcee71ef6050c0a48fab00ea0df40a793b106a207ec37881c7110237049de802b081e216c872859f1f3654242828fb524863f220e3c3c103c60e74015939a8293071c7bd814901f639a4773813d06fa07ec37891af1f91071e0a480fb1cd23b9c09e803506fa07ec3798fc91e2209a207dc0751abe03ec7c381271f36387445982f5212e209479f82bb05ae3e8c1468f1d1f9214ec0e3414980ea3b9c7de814506f60524a2d8f872742078c7cd8eb51c3a20fc1468f3f05ea22ca1bdcfbd075a3b9c025807506fa39a410695fd1d6a03cc17990912a1e3f0c773837d1f7a051403a95fd1d6a07ec37686c11f360dec0f18e1d273e39047da806f1eb90dee03a8197097e575c277420d857e3ef473480351dce05149f040c19ef639a401a8fbd1f920974355924b0f16543ca7985390ad101d603a84690c8101d603a80c11d6a07960ce8fc2818303046af81310e3a01d41bd8e6908d23ef42388fab075a012c773814508a60df40798fc322ca543c200862309161dec3108fc9046619dc78e40c19abe04c438e862300ea0dec2348fbd08e23eac1d6804b1dce0df48c18fc307fe067475a80c100020d541798f9a81833f24734806f1782543c2888f1c80eb0dec73484691f7a11c47d583ad1dce114c1be807503b2079475a8f9b006203cc1aa91831eba01bca87877680eb377c2348d5f0e3a03048c1807506f639a401a84691f7a11c47d583ad1dce05141be82f323563e6c17a8e1d1e7e020c9d686c501423f22060cee708d23ef41bd8ddf028a06d417980c11f360bd470e820d1e7d0df606680c71bbe4f9c70e437b88de357c1bac7a9212d0d860f28d2a86a300e47d18363259108961db822525423ed218fc3bb1f910b1607b804701aa4b42161c3510001048e7738f7b0286)) (q (ReplayFast.packedGroup 6 0x9d41948089024a084c0c384251b6606ea091c153078e188c845932d04ea120c24c842b0a360a4c870411582460f1c155816f024a045407281ff036904960a9820b0931048e328851d0a1e1094aee816f0376162c2c9857a822b111c83f41058d0a471a07dc191066503de21887bb072211fc3ab40f58faa1f8c8f240ef8eca1d9c81c87d523c903ae34a80c90c81037e5d2838a81b7533c4d640d9823e06f206bc5b108110076326801c808710540218eea81931a540648155040a0c340ba91350bc103561d2952881931a54064842b085201fa067c4950d2a44e40c785e1085635ac22386350eb5019608c8513020213f4a0a850f08fa1a540c780c3097e01946248c2117a230d4219912b1dba1e0c62d876f28822ff45718c5c80cb030c0c7869508fa125427e850f0a26040425f806501ae248c2f0406588fa49ec316806503ce0b8c89587830ede11641c69403183e2c045ec40658bc2248c0678bc9177a2904557852b0b4a170c1368065173d033e316847d29d6033c78485c723be08e4336867915c9033e1d180cf01aa3b741bb87ed17d1035606a8c4081af30941478c051dba30ba06acb0117ed034667384ba819f311462b8edd1799032629380c10a49031e316843523c61f3c32d856b0ade474a062c29f0479030628084c9099612fc19280c10d02135c1b389ef137a172491e854713fa14ac2d18981139a09c42e2806513c9030619280c10996140427e84bf244e459c02040c1864a12fc06081e70c8a13f426584c90a022ef40628c2524f618b456c951b0fca1f8c8b78767244e459c5988c410c36318c1bb921d057a327a062c0c1097e132c26c89ee818319bc25f80c1018613ba060c3250996132426c89010182301478687870fce56bc56840c187a255b48e940b18676000a053c4a5009d0296a7985e08143028406493f48143383c0678dac810f10f41b7405b8c9e016a040c24d084101d62e6817c806700cc11f406fa41a36ba033cf011e310196323871a80c301fc5f6405d80a6104202ac5910341012e0da8ecf037d010662d810f189100d62d8840480632c145a88019155d00ae300863a801304dc1624003800601d47e3802b1c3a07449f280088057000c06280a08013000c6ef80d123323ed2001c02b1f7a002474a800f1cd203c401880411c3a012c7da91831f86000c23f819303523ad46ef84510db61b7c8a586c71866105c9e2400380123a540078e6901e204d408a802b1f7a002474a804b1f6a0edc0078e69026a00d402386d3212a0afc0048e95008e003c7348035026a00ac7de804b1f6a0edc369909500623f0c8c180030002096c7e4404b9f8e00c427880091d2a003c734929f082a00ac7de800f1cd2543c22283c323263f0c1fd842d14fa03a483b8ecf036901067e3803100563ef40078e6900123a540208481090a4a6a020c031005601047d5804b1f6a460c0e880db00563ef40048e95001e39a4a939291004e02046ef806100aa017412482bf02aa013202ec03525464f6202ac0db006213c4ab9404b80563ef40048e9508ae037c278802b001e39a40048e951f86015494d4041806213c4015800f1cd2002474a80410096460c06f83bf085a3f0c1fd950f2535012e0e8925c808313c40158fbd00123a540078e6901e204d4229847f23aa3e8c08a86d30d761d0c0208fb523064f940e895271bbe02049e5404181be0efc9e9842d06be0f941bc403180563ef40188fab075a003c734804100123a5407886e0806300ac7de800f1cd201040258fc32a1e002474a93d107ca0fec2008fb51bbe0edc018805d1d6a019435c93f303863872032c02b1f7a002474a800f1cd204d418d405d81e24f2489f84508063003c015804b2a1e3ef47e193d107f63ed40188ee68097002474a800f253639a2020c02b1f7a002474a800f1cd203c409a804708a6115c7d58041022a1b4c025938b010d012e0048e95001e39a407881350082045436b877d00563ef402e848c808300ac7de80091d2a115c7d58453001e0302015c0091d2a003c7348135002e13c40158ee700de1f2a015c04b002f02940048e95001e39a401583c11f563f0c9bc8fc91f6a002474a800f1cd204d401a86db0dbe1b3c00b8f11109e078479f8f1d1ef6085402082bb191d000e0d48002802f035406880171dcd00ae0528fb500123a540078e6901e204d40158e4908a6049436f806500ce4962032c0091d2a003c7348135006a011c03280011f92035c1dc85da80cf002474a800f1cd204d401a80471ef63b1c033800101ae0964140909480573f0c0158eb5014a3ed477380d51f8e12a405388b322fa3e6c35f81df1c3a139c0048e95001e39a4078813508a6119c0928fab0dbe02a61d58392814f02947da80091d2a003c73480f1026a00d40238159258609e405d84531f923eac09286df212a0e4c124825b1c3a36747ae402b801e05740da8ee7001e39a40528fb500123a540788135006a00ac22981250dbe1b1c7e384671f564e7c4608e1d0492036423240a5801e0f1c0528fc3014e07d47a781b4814f3f0c0048e95001e39a407881351dce06a46ef821308a6049436d914b0152029c7cd81cf1c3a07549f940a9858e3b9a053c3c701d2055c026807f00123a540078e691ef6496c76382650585029613e80a908a63b9c05280a703ca377a053c3e50012) (q (ReplayFast.packedGroup 6 0x1ee008863300f60f0c8c786950d1218dc1df805b02224c6c211864f09da05c487985d10b9a175c20a8575010e046434887a30c060bb411d8097012207a40a48c8d03ea0a8ca84914d130e1f4208cc64f087e129408f858d037904461e1918f26360f0c08c8423231e0442091c23b0f450366327807b07c20f8c11d87a3087e12c425580d8823300443278633067610640bd82b10b2e02dc1788169043a0312088c64f0bae16345324105831611ac22a81a9013d040e1a79088818b0db421f812281630acca5940ada13208e446f40a981524b4c7bc409d8b9e174c04e40a5802202c2046cf171ea609ec6eb405982063b4a00dca0500232e6c02c80110d0a006c1b387b50cda256400d895d00b2006c5ca893912c1004600d8011172a298402c868714a60d9c8e3866d12720a3a02cc1c3003600446498a1900b20b9c19b81f71449016600d8b950f6e133464981bf0279006e649801b00b2023432981c10221023600d801110420abc5b2861f0d0a0d9c9df84d318060cf437e8b1480b3004400d8059172a079c1a091f3068209bc5ca81e7063217dc3db8c8b099a0b8a02cc82103862d9200dcb9b003501469978f08809f0f3c1e98a368037006c00888210d1e2e542d795390f6e06fc02782e70362071484d805915fa2bbc4c78b2f16462cb42d5837704de1ed40098b3306821ebc0288ebb1cda0f4c58d40598c3e016404683e908760a3a046cb95038e310c9768c3e80b3187c5ca864b16922dfc1bb822302c23c9200dc8210036023402c8c93021e046405280ad1725029602c8c93021e006c2d5811904de02b484d8c59007a2fe2046c17d22a1016600d80110232324c0568939018a1a1449c81c1164a1ed44c9401b8022070c147401180b2004400d80a50322083434381050c3e426c41093bf067a05fc37e808d29f2266a046d145011a1e120bfc82121360164008801b014a064410681050c3605fc1718a5b03b2288a0bfc0590022029410693bf067a208484d801b03220414343843502fe28fc510862f053e24bc0c4420d83220aec087801a83230aec1068191173607045e541918576064410a420d8576083410ac1c10cd9076614f81d8841b0644106408d8b56104c04682a2841b426c00d8647228a1e0c15d81c118b220845c9829f047a3072062c1910cd9029664980a517360164008801b2136070406240f7821e2cfa062c47f018a2c0c3178b0115ed031623f8edd1676219c58740a580b2004400d8b9b05c6324c8a287850eb22c84342898b16120d343dd91211639006e5ca82210036504c0528105166502965ca85b7238e1a145398c43014a2e1200dc68f00362e5484d95e3165e2bf40f3862f01ee2c2a00dc01b04422e5430f909b10424efc19e81e7018a2d2451c86fd17750316218847f0c3e0314324829f041a1bf40c8420d886211fc5ca866d14de18bc37b401b84422e54af18b33172a2efc5ca8a730576310c4108b8507d21d32008cc930382208400d862d002206e464987e1218e114c5ca820d15dd004600d80590c5a114c1a086750fc2431c008820d886a44ac10640118c5a0d0433a87e30ece187c2298b950b5e1a3c8ae953900222cb48da81e68037016400d821510422e540f3843522561e1c0be8662842b114c106401b88a6006c106cb9b0021006e3e6843108fe18b4062861d1dba24f48de9519217e006c8f1866d06aa0fac1f6857921bd03164108b95144e21245bf405988a62e5408c861f0b02324c1068221044a1a3c410915d042a148402c80c514d630dc1f48b7c818b114c08c85811926083411082251042085430f868f22ba148402c909b0c8a3c340bf8783170e03146254059972a046443e8a1b16562cd402c8af0844b2e5408c8c3d021e313a110cc930381085608c8836841b04643b941fb8b5602320fbc493141907c6154893083cb297c5288a690ea629fa0f1c07d00f20c3431f8aa9093104ce09990a4822b0adc08a83328077105c2e0803a83c3414434f935f0bd619620b2c5a9067e09c43b690eb0fae1f3c3ed81f70e2241b4352828304fe529c9af8359010a0a9c12a8165060e1ca437541df8c9e188c3458a5725bd076629691ca8323071c082819106ce1edc84d8b4d082616ac15184c50a5a16fc1368b6b16fe3fc4a3a41918d0a06420e3c68505760c540e38e5f2309071e13786850f6e4efc1b3833d232a1314399878729f2071a0eacaad15863c3456b41c793d626e478689d6807b14b42de803c82c3058410c41c38d1e0b9c30f843a83831edc26681bf82320b9c347918f22ce004c96283c51e4106ee322903924121aca0dcd51b0545068687989f083230cdc00141898afa1cbc8ca417f8c3e44ba0bec34106860a8a0b1cdd51f05058698d8ce6814b1a9c56d404f8716498c052402985520b4a011c0290046041c02741558c5e2c020a5c643079a434c86c41499dc63ce20a3d1d50ab104fe31182d081b72c3406d413d8cda043c53941378d1613fa092c2ad0451048e1f1802e822f16ac82140a785560624311865106624b3c2cd80a70ae5030626780c10d19045613a802e8113532c0449240819f098c12f82e08113188c04485d707cd022608a86510556045c31185950ae6048c0a98089238a05dc0c6819902f6033c21c82891249033e1e39469093205a4067863a81130aac0a983c70c46) (ReplayFast.packedGroup 6 0x5242d4829728a209b462184b304fd003e007820520e9003e08d851f0346003a08dc1dd1c92084c08d818d22320b0c31b85e085870f0496294030ffd063608d81a3277e0694109818d199e12dc225411b8346046a0eed2c50535046e962829b29da074ca0a94ed034a112c9fe85890b22044c72440f39ac60d4c6a040cb81e63bdca56400b8c9e046c00540c189aa0e12019c40303ba451a006c30b00660034060834701950afe907920d1509030631985970019004600880c0808300440204031802200c215cc01122990ace0088bb8855f00445fd42ad8022255a150c0112559076e00881da853300445744293802255b2146c0111ff50a26008915e850f004462642838022316a140c01111f909f60088ad884f7004454742798022279213bc01115a109d60088b6084d300445ef42638022273212cc01116210956008898084a3004461d424d802224aa11fc011125108ee0088b78846b00444f7423380222e0a114c011184908960088c448443004461042158022276a106c011158908260088b3683ef004462841ed802231520f4c011171507660088c28838f00444d541c580222f120e1c01117e107060088ade837f004455c41bd80222baa0dac011186906460088b988313004462e418380222ff20bfc01117a105e60088a8082c300445f44149802231220a3c011067505060088b40827700444cb412380222c9a08fc0111661046600884ce822300445cf410980222aba083c011137904160088bbc81fb004458240e980222d42072c011148103860088a1281b3004453840d58022293a05fc01112d102de0088a7681530044517409d802227f204dc01117ed02460088b3c810f0044617408380222e42040c011183501ee0088c1e80eb0044602406380222c7a02dc01114b9015e0088b6e80a300445ec404b802223e2006c01106760032019c011001a0cec0bd80110c6600cc4ba89810d12260c90687cf207225cc8c8866112ed00ce0198695032d011e03182b707f20ccc1f083e3057200ba019c6330cc213c431b83030d1213b41ca9277053200cc4ee89e7139e280c23f8f4c806713c42768395067a1cf492b87c50fce1a8c38c895b12b22574831895e80473e4c7468f8f1f2202a470a400d8c6600342e785d3004610f42cb864f07c215d4016802704ed008e31b86330d121a5400680230066193c11d87a32a4a3ffc89a8311008e03742528d3a806754942e985cf0c9e0f8c04e8575012e3ffc69d8311094a1a4430181e8804700342e985cf00961a5434486330c6e4a0c01181970066036c03a40478c9e18cc31b87a30cce12b418840338562165c97b832d087a026a011d2830c9e0bac3018667062212ac25684a50aea02dc1a7400d801a18dc344804b1786513c1a7802301b63e4a011c6330d121a540258bc3289e00341a78197061e193c01980e110ae131c06d8e611ea63e447cc8dd71c2a05041dc802280671a245e1944f01b63b6c2798f908047096c0418032801b01ec31b952500b618cc344869500962f0ca27830d061e193c0ff83b1074e008c0e6808703a237d4263800d0a9a3c242e3855900a218f48ea82351ca212940408e6505c6011c731929f1d1d011e66b8fc11f5e3d6420d8090801b18cc327830f00b6131c0258bc30d2a01ec0ff86370d12008c04381d1039a513c6fa830d07620e9ca928ccf0936011c016843d048e12e40a481a9054602846478057001a16045658a8b0f9a2b8202bcc911f76398c7ab8e8f14763c149a5400d814232446fa80d50276015c05f8f55001a3cea06ace8d1c7e39f47428e810282060a02bc0a1029204ec05f80571b9a296475740578276107ca15800d00ae3ab205fce051c2a383c0c18e08808f0e945e18637199e011c0d484b90c1a0c0485080711ca203541f280bf1f4e3ebc7488e190153115c05440bf9bea3eec7318f571f5a3a3c70b8fa5026a096c7d04081aa123e52023c64f037a027c25281228047333c25b81a9061e193c011811f29ea0c341d895251786513c0239509017e01c40cd8081265e0a6417981c902923ca455a40bf88d64c6c1b280d524ee3232040c01103363fcc14c85b90fe2298c6158c29017e2dca023cccf096e06a464894f508d60f6c1d395251786020406c9277039e03540508539008e3d6c7e2879b1f71036609081ed06020094805932f0b8e23c40a38a64810312dc0d480d91eae376474782f503923cf40828e170412020206ccfb11eb63f146ed8e671d663a4c12d8141010a07240198e1a80f718dca92805b0c661a2434a830f0622130c06c84731a7649fc03d40d98d2a18dca9286890622193c31984a50d22180c07e8ec903d1016e0b8869500962f0ca27830f0c9e05e402d907901c2064c03b88e301b210dc08491ef231e4c6c53240d9861a1a2431987a30c06476403880db0716323202dc64f0c66041c34a86890c6e0364188887b00b610dc6698e1f212603f4732858081b318dc34a84a91cee065a048c25b16ed021e0e9907880eb3e447a58f92809701d42eb86890c9e18cc31b830d00fe039402586672a4a016c21b866105da0bac784909301b6463c36a8c8c809701d403f80e901ca0c3c18683f70d2a1a2432786330c6e0c4403d85970c06004434a86890c9e03f40da804b02e2036c7cb407b887e12b437440758c9e01ec2cd807501b1))))) (q (q (q (ReplayFast.packedGroup 6 0x2b320bbc67108ba05da0fcc265057e1f3c81c814d0e7a1434338415b8d2a08040c7815b0202362c4549097114d053677482651522285456390550fae1f543888767058e2b840fc814c858f09947748a910c2e2b1c4568ad3142a518c2c5826b068e4d3c1b8878115ce043c8b191b5010a53741fa951e8003000c000801303b90b1640c945c84e714c4aee426584ca3ba40de4265915a09dc316826504fa08345c781be84cb121c456827704ca07040df919117121f9c13e86a309860424831820c84cb063c08481f904fa10d489587870fce46440df426395aa2ad4ad18aca83c718840f141858402061208bc3d10b8643bc3f090c7093a17cc2f7811682730cf417f40078272001a076c5b5045603b212ec0f50c8606ec3df87cf0589094e9af93a50be20b5200ec7cf21e2435c00e41b185521ea4185842f1af60bf20c2c4d502e207ba0bbc5c1156505460a98f0682570d548fb41158a0a042e37f81ee80bb05bc2d882b128c643cc1a3859304e606c402e8243033608bc2a485590bfe0d8c085812b02290176139805d285a01c202ec2730b2606041a382b11b1604ac017805d0bfe3cdc983412d850605e40f6814102fe060c3a8822081f70d0c12a40e7959a411456b40e38c420102069c185008d005e7ff80170a3e511a00bc0d3042618dc009801681bb0ae415183430321034e31b85e101ce498c09640cda126094c23d401b8422006a064c177017d01a68408516809316a419c8db50bd64db438540458d2a000c066804501d6141c1314045831e030c34a8003019a01244028803051e13c477f82e30c2a483421887d50ece0114000830f1152034c06482f308fa40ac753844d0892096c09a83b527c101160c786950006033402482e3241a1f6c35287cf20720a54022830306b20cf49df89712b5e26fa022c6950006033477f8069008903360d5810080930124034c49701d5012634a82eb061e491c3ed86a501f63bfc022c6951f16050c18780eb20560974024842b01c6037480c8deb1c6a0ee40224049892a0b440c7869500d2369c1328f4900e23cbc02494eb1ffa14ec0a889d712fa033430a948e81f70a5434a81f500560d6c19e80eb277e0b1c07d80da861f1a547c5800106ae230c77f42eb8d2a063c0648635092a0a14a7582eb0bc210ac03f42eb87ce110c91b42638d2a40a2108c349038e0d9c203809d0276095435380be81df05ec023401d85d6098c07789c105ea0bb44e787cf1c860d9c9df868921e22714001904106463c0c1e585b1003903be4e189c108620c3c0cb847f0422273c316831104c603d43b78459071a03bc9a78371231e500c4e483f113950846187819704c627044e182eb05da1f543b38367277e1a24a0a89c9000615848da8323042226ba188c31104c50bae4ce826305d6273c4b9833f1226101c4c442eb933a0d04131830f13820bac90689c30f9e18b49be43118c2a2702187c9c10186270c0c789af04c6185486c84310faa1d9c075847d23ae11243bf89c885eb030c175c2eb05e30bb43e790f1207256bc4ba89791cae25ca175c2eb05da1f5c3e787592072065c96c91092b5e25fc4b989710b824c141c6940285db48343b6895c85d70bb43f0869f05d648344cf84e10d16079a176cb0d21da2674161897285d71a7c906899f13160d0445742e7840a47c20eed07503b90b5e95383fb08d60462168c17705ae063c16842d782ee080416b80c3031e1a540808285130e19b432d87cf20720b9c530828f09aa05c41b291b714a50b9e31691912a36282216bd0cb05ce1f3c81c82d70b8642dc0618a4685cf3c2c33682db8d2a0a1216bc0c3018e2832168d1590186297c5218a6921b21f543b380eb08fa47f41b883771bcd0b361dd83b30a79076e310811a83331f6c3f4904e832b1e243ed887682ef05dc0b9896a82ef257490687cf207256bc4aa4173869205ca053c17b07060cd405341738d12101c05240b38c2a1602019c5b1011219443d4830b2482254401992cf041605cc0ed8441080900ce32887a902ee06640ca80330166532a09bc64f061204da13dca83151209ec8658a90804f009c8bb42cb9d3e56ba164c61501de1132162c5e70ad90b0e2e182271faa1f3c2f28658850b18840c79139231e01c48b383c50c76123c8f782ca848b22bc3f09279221e413a113c271068a170c3394205a18e1a7c43b40fb8a6203ec195418da3720a5c6dd40e9933603a40c68b53050a0814316862b051e104ca92909f1e12004c1cd82450006089c0d0c631070d03a60d080e8840b03a40c68b53040a19c43f0869f0cb10a165a482e301d206345a98e2b064d08160c695bb16a5068630a82e2831b266c0c6919d1691063607495a5051e10d45a190d70f0e1f641b38f0b1699046e31f800d0c7103b6ab382c8810b068434a8c3d0292046c59981e70c2a48343ea876705520c2c042833d13e242ac613934f01da497a042c11b1666079c0a4818d170a483418587d50ece1854539954f0bee021462180f9a31e52fc6b94085831a2e140a481e702362ccc539954f054a17dc90687cf20da1eac07c826f0b521f5c388916f123a247c042821f2302043496d847d299502162d48615050a56fcaf48541010a4f241b994cc8343046c8d28b32831b046c59983350341046e539818d0fae1c4408d8a72831b41540a4411b95b6) (ReplayFast.packedGroup 6 0x2efc17180e5a45e2e82018c01101ca0d1c018401d803a09ca083d20d05c500c601880e5020756bc02e4031806203940b7921100ba1f943f087110d3e040c30b84af142e04160af807082071964018410186860172072c0e90682039207ec6150c5a10c412e40e581d200c40cc91152b621f4c3f0403180220404147803101d20ac41a380e5089e0422018c101051e00c407e87cd05c5040601880fd115a03a42498108806300c415481c506160394080868b014e0a3c07482e30c5a0d0433a87e30ede439c09082fd047219e4084410182020cd407495e1020a0b8c72b8110820300c408c801106160aa491186231f7e07c48bf80ff91e24282018c01101ca0114082810901fe03a4061828f0c5a43fc33c80310fc608e43b782a906161a5417e8851244d03fe061828f0c5a0ac400883470212102c07240f38c4608ac9fb40d199e20342065d403071a431408d404589aa011202fc04509aa0042022c04500bd03269de94c4818355a4008405f80be081c01280c10dfe55f4008405f80be030625f86950a45017e25f80110182009437f81850022075c25b859b096a183425e80c105e6009417b8129043a017c84b82dd024a05d205fc69f040a48340f34097a9760bf2010c0210dfe025c0b44049852e012204cc1710021022678d8f3280b3173c160860e808b08040084033828e3e5a010c0990dfd007e02e8010803b0cd4044401b82f2016c06c915101c9004602c80cb01e6004400f801d1341004607980cb003601140cb801113162634906843108fe18b43ea82c90ede496c22d401f81e6032c0198021002202fc00d8045032e03ec17687d70faa1c443b380c9003e16a48c7807106e2087c6da8975269e25da00fc01b05da1f3c81c87d50ece1f5c38880c9130e007c439862d21f215e42e189750862497c09581bb057a09fa07dc17b0e3103ce06580330042004405f801b008a065c02c89ad13ba279c906847f0faa1d9c9a7837102f6463c4ff91d70e3226fa065c0330c9e008400d801100b20bd421b89ad1332277490687d70e22260c15889d913fe514406440338042006c17687cf21e2319c178801a8043004434483490149007e00d828f13c2321c4e8401180b2004420389ad0036007417a89a0803b00743e7903900b218b40dc401d80360164906899e8023006c022833500061a2419a8089032e007415586510022188c00f887b1f7e1614274401f9a1203fa00ec38300230074053801b003a007c00882ed05ea277410587cf010a10cc0ae90f1093d0046155862300421d8c008401d803e00cc02c801b0b3a1a2c21789a3003a0bb2019c05900360bd44d6401f803603cc00f84c900660cd40018519020100ce02c801b13461514074401f81e60aec02c801b032e00cc4d089a3040a1e3c00f82ed133e1f543e786150ece43c492f93530f2e0f640654033866a00cc08c40f3897e130c0cb80a700360bb43ea876700b22684074899f0c2a46d49a7877f134d036e1a08244817f006c30a88cc80b3032405f801b00b2065c18a80db01e603ec4ee91e912e903ee00d88e50fc209bc2d48315241a1f3caac906d055a03ecad8898281f7006c90687d50ece18542d48015013a279c086925e81e70c5405f834f01b6006c13785a905ea27744c18615241a553caac90eb052e01240c6829d1332087c18186c92112027416980f3027e11bc7ef40bf880e0c5434480a4813b09bc14b8049043e1f6c35287cf20da0c641ac829d22d10166022801b80b20c5400d81470036045c327868b061602740ef92df256a53542538d732101006e02c8315022e084400d813b061604dc081401b80b2006c2498254813b016418a8211069d01660e382b1022e193c07d800d014e02fc04e80710c420bbc6b9932f00b20bf205fc117014e04ec006801b04aa170c05f82b128a2041c38586312072199c85b8278820f02fc08b817b04aa09b414b821511f6041ca6291fa81f702fc12a8297003603ec0ad91a5027600048b3809d1f9e49520adc117042a0b6c34a818f013a041c1bb84bf05d63ff4a758640822f095405f801b068656bc2e187e52132444c38882350cc61e1c08b826d052e08542198e57091212720a6c26f0b4a1eba08bc01b022e08d205dcae7021e2b6a02ed40b008f011c23e80eb00ba099402388ad029a02ec073cacb0b02468456a40bb81762b248658ab2817711fc06381e680bb017413282bf0f9e40e43eb804702de194418a849b05620d1ca3188ad030205341fa826b0b16164c4ec9109042e02ec16680e715162a1423f8a8681cf1c448b782230f82458c761825b0ace0a542ee87a70dfe1b043718cdb02ce37ea05dcadd158611fc566405d808e099445682d11422282c23f8a0c808f0994456814d057e1f3c81c8047141a4644504404784ca05bc158834703020adca31858b02b60afc3ec86a30f9e43c43eb916f029a166c45690f31dd202ec02384c300ba2a3413d826309ea039c20a95d32095011e0b78ee9008e098c27284f703ea531a05dc26502de0ac41a38181056e518c2c5815b057e1f3c87888ad1dd207e4784940325f64cbc9e880710176011c2728f2b03a902ee1c6826502de0ac41a38181056e518c2c5815b057e1f3c81c87d50ede1f5c388814d04d6345445690f3023206ac6c3800d017633ec5f38121052a05dc3168a8722c6)) (q (ReplayFast.packedGroup 6 0xf1cac8807f07f6061c962918f029e054c7898237028e3a4c7338d4324b50126814804900e61782024ccf1023212642d883c5081100a6211807e803f40a40d58002803310bc86c87d514f65312000c0010052007c00880b3016e006405695af0fc21a7c785866d28160122056c3430b86039c2f280ac803305cc00c80010052007c05980b701de03a406340ef82e6040419e80ef2a06130c59c85810062012432e40c782e60004014801f016604042d48f090472237c38b869f0e1a36d410f80711ad102de0b980190002007c00880290166542405b80c701d317145f940c782e60064000801f002200a40599509016e04045c688e50e2e31e446f40b78c86170c05b91e904da031c01880e70bca17b48dc851516b5039e63c8678818f05c4980813f16e502de1618a28816705cc62980b3082647a453a40b3816e29d40b98c530686170c059950c816f05cc39e8c52815b46e43eb80ad1e110126310819a803f05cc000801f05462b8450892f912cd00a6008817300522b8400080e5130a2842014c54d003200a41898010805300440b980010c8600640149509009202dc5c68c2b16720a7c9d2872f047a160205bc62b0b7e02da024c5bf009218ac05bd0af0fc21a7c9068580809305cc0148b8d17e609c40b982a918560e4431785bf0a5a160418581010b52052c01894f522fe08e42aa88de805305cc2df852d0052540c10195dd067a00c413585810b4e18540a590dd17e500a60b985bf00522ce450d862b06862914a86402982e616fc30b80291856298c31585348053160431785bf0a5a01241a184d1005200c2024c17317e60404243826d0b52130c0a580308053130c243400182e607b40e08343003200a40f4804903ee436c3f486a50fca1c44315864f016e09b414b86790472029c158820906b2458c181828705fa0be40ed82ef068e1284000404982e607b41a185c31e1208e405b826d052e19e446f862d0e2e076438680a7056208241779163050d00a60b981c104e207b41a185c3003202dc113873b052e1c2c1ac83030092130c0188129043e01c4143945100520822024c17303da07041a182710b861cec05b829706b224fc0a1823f049a006432780490be20a9c14f92571a5219e410487e50fc608e4127868b21321dbc784830703b20a940d8911303ee1c941c7820e809305cc00c81ed03820c542e18049016e136c14b858104e20d0c2fc935f03b21ce4a3f834e80930a741fe401982e6031c18a95090032004402481c101ce05cc0f681f70c56070413883152a12436c3f09051024a0c2c1549149047219e405b40e782e600440f68f0904720e6412183b10386500c2e1831521da048c3f282092132188c18594cb214e2aa4233829519a101260b980e7187a05cc5f98ae107ae313c038821f009229e2073c2c315aa432c55a40c782e6004407280c7171a54245be81e90b8656cc2c040c78032027645680108033004404e801901d202dc53180c714d500660b98011013a0c54a8480190586039a00cc25103b20704316843521fe09c400c87e30fc208243b7905106320a7418580b70cf208e478482fd03ee048422f8391038503a604e80e50b8603a40958251184604fe2d4862d0166476a095c09d01d203942c081732aa6027409f925103b218b4902812a827f170c3eb87cf0e224264878903911be444c72b82391e1204fc14b826d0b521dc204ec17303da30f42c081010b5249443eb8711013a2e3402e826d052e36d410f8071189e043ca6f82ab066a0cf4364409d82e60c54a8481730b0207b40808c3d24a230ac14486150faa056404e8c5304de1f3c87895a30fae426438885a915c20a5c0fd85bf052102760b9831503da500c12194cb15c2542483a8151013905660b984351672043c14f8c4f291618840cd8c52827f436c0fb40e1aa6e4754a0140a984de09c4070409186ae347a00dc0a900360d040bc408381d2004201ac63700690196048809b0106021c3de8282806b05642f0803500ca41d489a403582b21784678813f006a00c4938923682b305641e38499061a05d209fc159078a12640c7828529d504ee962849907ee0f1401a413783ba061c2f0412b97ba2f8c5f991a1038504a62d58db4803b004400e81dd0251007634a801c82530d1c87994630562345418b858b0b26044a08ad46303ba438200ec01d02de063c100834728c6060415882b70b164bec6c5909701d6019408a88a705890496104919503d1048e0f4829f07fa070206ac0d51cae036208bc2770926048a088c4330a1104262bb857f053e0d040b58318820f124c106410185a229e2074c10102f9039602e82a281c722b406e408b8c46038a022c27708fe0832018c011008a00c40bf8689008a00c4a7c817e808b05cc0188045160e290c82a87d70e2200c40b98ab1008a290c2af808b16bd011602280e901ca05ec0b98031066a0aaca8191c51486157ca6e833d04d61372072c17300620422045c4b31b690116045817300620c547bf8ab1008a2efc08381e1032a1f3c38b911521e24d7c3cb95a3148653742f5857724da523a022c03102e601145e38ab1062a3dfc24d8913148653740b2408b81ca041c3e7906d051e01140088315006205cc7bf8ab1294e244c0ae8b0701160462072c28f002200c40b982e328fe03945df4045802205cc01880450213) (q (ReplayFast.packedGroup 6 0x190c0d887ad01de04fc643807680070204001802b002605ca040c011115a00aa020c01b044a0abc020406b802201ac8d28081005622b4044801b015a022c05cc10700c502b600d80a1823e124c13e408b8036044429b810904b1022600d8275046614dc02b40818022006c03d82650686007c26f8171090e0004872834728c606ac08a8eed1ed6438489b864080f74694052406b8106006a034cd19035a1f1a030c123274a03a202fc05700f6016c0a6808080b345fc0084053868e0042026c08305cd0106088807a806b547c0cb403387ee0fec08e81b6805705ec00f401b82d2006c015805f000100ae019815f029600ac018801b0c9e1da40ca85ad0ea6056447885ff1e12500c9e8854923f24cba019c02b00361a2c060812d002216b426f8131062622ec12195c31f0900ae00d818f00020044ad3951f29ea057c2ff860d029611fc015940302b204cc11c811b006a45fa015d51f07ba130c2d889948053130c24380fa803700ac0af8033003601040a08071043e1874014830300d6059a014c01b02920504020918f06e218746b9847d0051006e015815f01160c2c00d8031007f0044554803d85520c2c8a481310186249468c830912a2033c8c78d73070208ac850804d05d20ec4a01816d017206740f5401b80220f9418a816704e2006c015815f07ca052404585ab007e4f44a018159007a052a01fc2a906164524855918f155201a2019c011115a056a015c02b00021a540a4818f05b6022c018912f032900ae0a4802b08fe114c3088619032a052c070815502b100ae0a4847f09e2114c015803520ea4b14045814b07aa05541908159021a500c070924f1e260102015d4cb08fe0524020918f06e200a6837814a804705ac08780ee802b2af400a8b64802f03dc0ba4007a0a2001405f80070396005c0d38fbe802f0f9486380171cae38cc2978de8802f0f940fa80170346016c0b48ddb1c360b2c6f740179d4a4a7c73a400783ea021411983412b621fa4352835b01b20a5c13e4005840200140e98119035206ac0c981a50396001c1f28ddb1d66399c7d88e9318661e9435a4007840200140e981cf023207f40e5833d034a064c0d581a9000207d420a83f708460b5c8c78007002e11f427d878f0f1a431c34f90392482090c0de808510ee010200bc475210e49dca6240078492007c2eb82131f8a399c7dc8e9301421e7441440058402046400380050402007c2d881a5032606a400081ff03fa0ad409881f3002e175c02c4017802e01f4121830d04ce421c61c8607019a014c01080d6802f0fdc232808908f1001e1f28005030206940d581a9040207fc00382130846007c2eb924100c21c0c00b4007800a06040d281ab0352080400081f5000e07240119241015a00cc06e8fc51d2632447338f5b1f6247dc07881351da9008e00082c10b62007c2e7860e800f00141f28181034a06ac0d480072482005e0198ddb1c363d6c1458dee800f08040fe81ff1ffe001c6d38e4929760be2003c1ff25390016100817b037607f40038461298a001418683f6800b001c0ff81bb039a07440c081ab035207d400b8461298a0c0c3068605000a01841808ded283e037404687db0d4a020c1ae813d149a02ea00bc1ab000e11840e6846d03a2008a003c1bb039a001c0ff81a9002e00a401590aa802f14cc67880d7212611dc00b93210c75001e0dd81cd03fe001c211806103ea08040008007082a13e43c7869f03760fec8c781fd07ee175c0e68181034a06ac0d480170c6200fc8448138837b43bc919850c8273353410c8c8c807f04e412f82df0385001e10081fd03fe06ec0e681d1030206940d581a9000207d40e0847d002e1244232863109ee1e3c34f803f037a0dfc003908903870374046c9bb1afd001e17f82671b4e3c5c7308dd71d1a3ddc050808d000d06f613393f0807f08040e0819d035206ec0e681d103263fac01f8587037907060fe81ff037616c40e681d1032606a423b8cbd01ae00fc2c38369037b0e5c319840c8377080408c4181835643ca0b7c4f1021705ec7ef40498cda0ddc05b401f8002007c0248a6d002206ec0b78181068e042a0ddc04902e7532c052401b82e6006a032c17300c9038e0b980e2811705cc04540bb82e602ea07dc17301f503760b980dc825b05cc096408582e602120dcc17303c903de0b980f6827b05cc09e404182e60102087c173021d06d60b982b8836305cc16c419d82e643020cbc17309d906560b98282832305cc5bd418d82e62f820c4c17315a5061e0b98b28830b05cc55d418382e62d8a0bfc173069d05ee0b984e482f305cc275417782e62a420bac173166505ae0b98bea82d305cc110416782e606f20afc1730369056e0b9819082b305cc0c4414b82e6060a0a4c173029105060b98140827f05cc589413782e6287a095c17314a104960b98a68824705cc5c9410182e630c2077c17317f103a60b98ae681cf05cc59f40d182e62c82063c173183902de0b98a5e816705cc5b8407782e62f6a039c173180d01560b98ac680930044814804929ea05c4039896500aa00d40684055ac06124402a407380ee41d402a9602809301240399074815b051c749929f1ccd01ce0098fc68093007c00880490922004c232807f00564524130917c8093007c008902900920674a85814f026d012600e90290092) (ReplayFast.packedGroup 6 0x29c158800f011a1f3c81c81030021003e327801e8017002403a800b014e002c31180170c5a0f940048003001a193c24d87a900b610bc01f828100ae012c1a091dd0fc61f843b7905101964b9c3d5804f00bd002e0058017001202e402b400b8012004402e801705620d1c227805a8013000c00680170016002400c8031001e008c00d80250fc642dc2e18265002100961588017000218b43b790e70242014c17d4023802e000431686150b4e03f490c80f5053a0cf43b790c305f5006e0058147001100660148146801f000c006801707ca003c01f801b0c2a467c00c80228037000c00683e5001e00fc04c80170036021a007c0090c9e003c03889d903c60b3a007c017001e021c30a919f00471f3c81c95af1599003e04c8017001e006e13480010036138c1a0826b04765174008400f802e56ac3e78011207241b4ad895af01c90026001800d0132008c8c78025006200bc1bb802d0002193c00b8645006618b423f8431236a1bdc41d80ab0eca1d9c14e8257006e1d243c8800f08b2439c27b84f51d720ebc00440338006003404c8023231e0094018802f06ee000400b801121ca00ccad5832f0f9e56dc5ab40338006003404c918f004a00c400b8269047606d400d402f8002005c04c80030046463c00680250062002c017819721ca019490687cf207241b40198cf901fa2d7414f8b0e806756c45ba402f8002005c04c80030046463c016800b0c9e0f6c125800f00ca3ee4906847f0f9e56dc5ba402d8006003404c8023231e0094018802f049600b41bb8f9e80330ddc00c402f8006003404c8023231e009401884a501463e741bb802d887a002c001800d002e03240329403241a1f3c81c9109082630b44558b3a804b193c00185b109860f748fd9437073e01b4306843d087e15d40cb802f043645fa011c0990006002c0068023004a47ec2ff860d087a011c0cd807121420162012c003001a00cc001800d0132002c012802d00e2076c96291d8805b53aca5d4025a7a2500c001800d0046193c06f89d900fa0e240168197048e45fa011c64f07b611aca1b8389003f00fc4ec401b800233e487687e50fc21d3c34f959321b2021a007c6310ae5002e32787a9000618342178001003600ac0188623001a005c00582d3043e420478492b50c7e0cf423e80ab001e00ec67c8086801f026c0118bf48017532c005801f000610fc006800f210202c495a92531e5a528a007d0750006007c024802b27461834018800d2302415c007829b0932317c1e3809102c5002e00f8003009200ac9d1843d0c1a00c415d800d0316002c05a80c5004a392c8c0922320ae068ca659075093205446a283a7078e21bc0b18143060e1c9c0ee8bc3129a027c84a81271cf101269628d7c804b08c496294c4803f000c053843f0c1a00ac006864f0b1a01a400f9081256a0bf49298025031608c403c885a804b18340008025015e05fc83a917f0e7d00ae001800d0c9e16c426183dd04061ea421e8067008e00ac0344047a8f2531201fd18f006710f4a4394c480471854823401b800601c411680f3231e16b4006864f0f5235cc21e843f078a521c00580b51c92130c09780332acd005e001801b007e185490687d50ece005c011864f001a011c3d4842f01f2000405382bb009204940c8849b003602040c44049814e0aa415d849b0006006c000920d0faa1d9c30a925f269e04341b8806b006246d40248123010203a2023c0030046003400b801b000200fc90687d90d461f3c83687d50ece1854023806f08fe497c9a78011021a0dc40b8807300c246d401881470b62130ca8f94f5252a3edc150839f0c1a45fca8381130481018603080e680e70004014803120c646d4077406f807e005c0118047003648343eb8711030e04040c494510249011e001800d0036000490687cf20da1f543b38615231e18846b9837108fa4d3c2248187085e165c0c893a50311008e00b803f010a008c00d922f000248343e7906d0faa1dbc3b38615031a060c92f82530309008e008801b007e0214917920d0fae1c44a058047025604140114017802e01bc042803f0036185490687d50ece10cc039810f245e1f3c8368721002204c44568077231e01c41b8821f265e112423e80970606586c0c14077915a048c9d280ba802f00fc00d8615241a1f543b3806f010a10cc03987d70e22005a039c6230616532c554847d295248c200bc01b002e04dc03885a9043e36d40bb406f8006004402ad52502e2068201fc0b700ee01cc00d803f006201bc3eb871100aa0a5c13681290126087c06892230c460c2c554403f80ee01cc02a829704da024c068862306161a2c01f403d807a0042049c01b0c2e275410f822300e2031a03bc01b0126029405b90550f9e41b403b802901664e9402a40778036024c05b90550fae1c443a78001006201dc00d85a92b020dc48c780c728a20152052c0930036021490787cf21e2568c03b4093803602dc2d48093010a318403b4093816e004424d80d1281602cc00d800100aa020614b816480d716c4327800d09860f741728d1100570e7c049401f835e06cc83f4003a34a02940088347003e000c00884df02e201ac00080a501a6017415b84c30062491c3e7808100564bec2c5945c805740e4ad7802b0371020600f80030022137c0388d8f258a08ba015c26d0b4e)))) (q (q (ReplayFast.packedGroup 4 0xb043d48027017a0774667808901520c2c00b829321de1f8482880110b62001c18e8cd102ba57340f5860908810036008800902f6002c2d88003082a109c211800f001a11f431886370932053c0a98095067a006c00a82a91e260bf407980e121a9006e00b80010bd213d2006c00b002e05f400d800b0022108c00780030bae00240bd83e5001a35947f18f611fb63bac1fd83ff00420eec12d814514963f2c6f08e2100720c149f9401b8846109c20a80110016005c19e94cb00fe18fc30880150cb206643e79115003340e4919927901c90056004801700020a4c04490ef0fc21f9c82886a309ea0acc3508044801f105400b800103ea0ec40be824324c206f2006c0090215002e0048017001600340418327241a1f3c81c923323ba2b22006c0170526002400e808321de1f8486380d5001a09f472b81be801b002400b90ef0fc61dbc3f2909902f6000446f82391e120a34020800d04522e3c134400d88fe41cc8118ae3011d002e00480170562002c02d8075041a014c227400b809a079a004c009006200a4001800900620f74261800d001e183421f800b0276055c0a9801102e20a840db802b00d6415c8c980ec801f00d498e400b80060034a624009801e002c2d38009248e1f3c81c8017002a0d2c8ee400f80160f94001800d002e) (ReplayFast.packedGroup 3 0x154000c001000a00c400b92470f9e40e4003808321f1001e0008017009a000400480050062491c3e79039002e56bc5644001800a00c40048017000208a403a808322a1000600280310012005c000800703cd000600b8009000200140188cf902c2005c003c08308c50016005801702fa00240bd8001001a0b0400885b1001e001c7eb816f0006000400280430c6e36f42e7860f03de067c7cb400f8012005c173819903ce445490680190f9d001e004800b002e0004149808921de1f8c3b78007022e18b4007907303ce2e24028400f822e0e34a01804105320e442498258800f000c004800b299641d40bd8001001a)) (q (ReplayFast.packedGroup 2 0x4a6580130079000e00b80070682001c00180050012022c0314009800a000c00380170116041a002c017000a000c05080078006001404480030022038c00040038022000c0008055000e005c1a084e100122c2c87680bf0fc1002600b80db000f005c002804d16b2170405f87e1010643ba002c0110006) (q (ReplayFast.packedGroup 1 0x30c00086950006007403d400381d60006000809d0006188c000868b06162aa40028119000e05e47df400786160aa417086230262452407f8924800b) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30841 : (runProg 6 (evenMask 217) (s30841,get4 s30841 0) p30841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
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
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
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
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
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
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h47 h64 h78 h86 h87 h91 h96 h103 h106 h116 h120 h123 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30841 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4068 u15 15),(R (R Z7817 u64 64) u116 116),(R u1 Z8 1)⟩,⟨(R u78 Z788 78),(R Z5049 u15 15),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1968,(R Z5754 u106 106),Z1968,Z1968⟩,⟨(R u121 Z2934 121),(R Z6945 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z175,Z4291,Z175,Z175⟩,⟨Z1099,(R Z5192 u86 86),Z1099,Z1099⟩,⟨Z2247,(R Z6020 u47 47),Z2247,Z2247⟩,⟨(R Z3260 u123 123),(R Z7217 u30 30),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4586 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5357,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2483,(R Z6394 u116 116),Z2483,Z2483⟩,⟨Z3498,(R (R Z7487 u47 47) u64 64),Z3498,Z3498⟩⟩,⟨⟨Z639,(R (R Z4935 u15 15) u87 87),Z639,Z639⟩,⟨Z1750,Z5561,Z1750,Z1750⟩,⟨(R u53 Z2736 53),(R Z6650 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3735,(R Z7704 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4122 u86 86) u87 87),(R (R Z7845 u46 46) u64 64),(R u65 Z27 65)⟩,⟨Z879,(R Z5103 u86 86),Z879,Z879⟩,⟨(R Z2056 u56 56),(R Z5788 u106 106),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7006 u47 47),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z228,(R Z4384 u106 106),Z228,Z228⟩,⟨(R u57 Z1244 57),(R Z5230 u87 87),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6150,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3335,(R Z7277 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z493,Z4648,Z493,Z493⟩,⟨Z1474,(R Z5381 u106 106),Z1474,Z1474⟩,⟨Z2500,Z6466,Z2500,Z2500⟩,⟨Z3566,(R Z7542 u46 46),Z3566,Z3566⟩⟩,⟨⟨(R u78 Z689 78),(R Z4970 u15 15),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1815,(R Z5662 u103 103),Z1815,Z1815⟩,⟨(R u53 Z2758 53),(R (R Z6698 u46 46) u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3783,(R (R Z7746 u30 30) u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4172 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z942 u27 27),(R Z5136 u86 86),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z2131 u106 106),Z5826,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 (R (R Z3103 u116 116) u123 123) 124),(R Z7049 u46 46),(R u124 (R (R Z3103 u116 116) u123 123) 124),(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩⟩,⟨⟨(R (R Z333 u87 87) u103 103),Z4490,(R (R Z333 u87 87) u103 103),(R (R Z333 u87 87) u103 103)⟩,⟨Z1304,(R (R Z5270 u87 87) u106 106),Z1304,Z1304⟩,⟨Z2382,Z6234,Z2382,Z2382⟩,⟨Z3382,(R (R Z7394 u46 46) u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u4 Z561 4),Z4691,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1557 32),Z5417,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2585,(R Z6520 u46 46),Z2585,Z2585⟩,⟨Z3635,(R Z7604 u64 64),Z3635,Z3635⟩⟩,⟨⟨Z732,(R (R (R Z5002 u15 15) u103 103) u106 106),Z732,Z732⟩,⟨(R u68 Z1853 68),Z5687,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2820 53),Z6787,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3839,(R (R (R Z7764 u30 30) u46 46) u116 116),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4220 u87 87),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1002 68),(R Z5157 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2216,Z5958,Z2216,Z2216⟩,⟨Z3200,(R Z7128 u30 30),Z3200,Z3200⟩⟩,⟨⟨(R u68 Z371 68),(R Z4548 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1336,(R Z5297 u87 87),Z1336,Z1336⟩,⟨Z2443,Z6326,Z2443,Z2443⟩,⟨Z3430,(R Z7448 u30 30),Z3430,Z3430⟩⟩,⟨⟨Z619,(R (R Z4913 u15 15) u86 86),Z619,Z619⟩,⟨(R u1 Z1663 1),(R Z5540 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,Z6570,Z2669,Z2669⟩,⟨Z3691,(R Z7657 u47 47),Z3691,Z3691⟩⟩,⟨⟨Z748,(R Z5023 u15 15),Z748,Z748⟩,⟨(R u117 Z1914 117),(R Z5724 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R Z2910 u116 116) 120),(R Z6853 u47 47),(R u120 (R Z2910 u116 116) 120),(R u120 (R Z2910 u116 116) 120)⟩,⟨Z3882,(R (R Z7793 u46 46) u64 64),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4080 u15 15) u103 103),(R Z7823 u46 46),(R u1 Z14 1)⟩,⟨Z811,(R (R (R Z5062 u86 86) u87 87) u103 103),Z811,Z811⟩,⟨Z1973,(R Z5761 u106 106),Z1973,Z1973⟩,⟨(R u121 Z2942 121),(R Z6961 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z187 1),Z4306,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1135,(R Z5200 u87 87),Z1135,Z1135⟩,⟨(R Z2266 u60 60),(R Z6062 u30 30),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7237 u64 64),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R u65 Z431 65),Z4600,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1423 91),(R (R Z5363 u103 103) u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2488,Z6418,Z2488,Z2488⟩,⟨Z3505,Z7505,Z3505,Z3505⟩⟩,⟨⟨Z645,(R (R Z4941 u15 15) u103 103),Z645,Z645⟩,⟨(R Z1763 u106 106),Z5567,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2740 117),(R Z6664 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3741,(R (R Z7728 u46 46) u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4142 u86 86),(R (R (R Z7850 u46 46) u47 47) u64 64),(R u65 Z31 65)⟩,⟨Z892,(R Z5108 u86 86),Z892,Z892⟩,⟨(R u120 Z2073 120),Z5800,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2981 121),(R Z7021 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z254 u14 14),Z4396,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5249 u87 87),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2325,(R Z6162 u116 116),Z2325,Z2325⟩,⟨Z3351,(R (R Z7290 u47 47) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u91 Z525 91),Z4665,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1487,Z5389,Z1487,Z1487⟩,⟨Z2507,(R Z6482 u47 47),Z2507,Z2507⟩,⟨Z3586,(R Z7559 u116 116),Z3586,Z3586⟩⟩,⟨⟨(R u78 Z693 78),(R Z4974 u15 15),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u4 Z1822 4),(R Z5666 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2762 53),(R (R Z6710 u64 64) u116 116),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3799,(R (R Z7751 u30 30) u47 47),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4186 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,(R (R Z5140 u86 86) u103 103),Z970,Z970⟩,⟨(R Z2157 u46 46),Z5837,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7076,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4508,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1315,(R Z5277 u87 87),Z1315,Z1315⟩,⟨(R u78 Z2389 78),(R Z6278 u46 46),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3388,Z7428,Z3388,Z3388⟩⟩,⟨⟨(R u68 Z574 68),Z4704,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1592 91),Z5524,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2609 u116 116),(R Z6530 u64 64),(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3647,(R (R Z7629 u46 46) u64 64),Z3647,Z3647⟩⟩,⟨⟨Z736,(R (R Z5006 u15 15) u103 103),Z736,Z736⟩,⟨(R Z1865 u116 116),Z5696,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6799,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,⟨Z3861,(R (R (R Z7768 u30 30) u64 64) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4234 u87 87),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1013 68),(R Z5164 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2222,Z5974,Z2222,Z2222⟩,⟨Z3207,(R (R Z7136 u30 30) u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u68 Z378 68),(R Z4556 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1340,(R Z5305 u87 87),Z1340,Z1340⟩,⟨Z2450,(R Z6340 u47 47),Z2450,Z2450⟩,⟨Z3446,Z7456,Z3446,Z3446⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4919 u15 15) u86 86),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u65 Z1698 65),(R Z5544 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2692 u56 56) u60 60),Z6606,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,⟨Z3712,(R Z7672 u64 64),Z3712,Z3712⟩⟩,⟨⟨Z752,(R Z5029 u15 15),Z752,Z752⟩,⟨Z1931,(R Z5730 u103 103),Z1931,Z1931⟩,⟨(R u57 Z2917 57),(R (R Z6878 u46 46) u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3886,(R Z7800 u47 47),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4096 u15 15),(R (R Z7831 u47 47) u64 64),(R u1 Z18 1)⟩,⟨(R u1 Z825 1),(R (R Z5066 u86 86) u87 87),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1984,(R Z5767 u106 106),Z1984,Z1984⟩,⟨Z2946,(R Z6981 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z207 65),Z4311,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1153,(R Z5207 u87 87),Z1153,Z1153⟩,⟨(R u124 Z2276 124),(R Z6092 u47 47),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3302 124),(R (R Z7253 u30 30) u46 46),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z456,Z4624,Z456,Z456⟩,⟨(R u124 Z1435 124),(R Z5371 u103 103),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2492,(R Z6434 u46 46),Z2492,Z2492⟩,⟨Z3531,(R Z7512 u30 30),Z3531,Z3531⟩⟩,⟨⟨(R u78 Z681 78),(R Z4945 u15 15),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1782,Z5575,Z1782,Z1782⟩,⟨(R u117 Z2744 117),(R Z6674 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3760,(R Z7735 u30 30),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4152 u86 86) u106 106),Z35,Z35⟩,⟨(R Z913 u86 86),(R Z5114 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u57 Z2086 57),Z5806,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 Z3090 124),(R Z7030 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z281,Z4416,Z281,Z281⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5257 u87 87),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2339,(R Z6194 u30 30),Z2339,Z2339⟩,⟨Z3357,(R Z7342 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u91 Z538 91),Z4670,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1498,Z5395,Z1498,Z1498⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6491 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3594,(R Z7568 u30 30),Z3594,Z3594⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4992 u15 15) u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u4 Z1831 4),Z5674,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6730 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3806,(R (R Z7756 u30 30) u47 47),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4198 u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z5147 u86 86) u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2162 u46 46),Z5845,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7085 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4512,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1320,(R Z5283 u87 87),Z1320,Z1320⟩,⟨Z2428,Z6294,Z2428,Z2428⟩,⟨Z3415,(R Z7433 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u68 Z586 68),Z4730,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1611 32),Z5530,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2623,(R Z6546 u30 30),Z2623,Z2623⟩,⟨Z3677,(R Z7642 u64 64),Z3677,Z3677⟩⟩,⟨⟨Z740,(R (R Z5012 u15 15) u106 106),Z740,Z740⟩,⟨(R u53 Z1879 53),Z5707,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2899 120),(R Z6825 u46 46),(R u120 Z2899 120),(R u120 Z2899 120)⟩,⟨Z3874,(R Z7779 u47 47),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4252 u87 87),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),(R Z5170 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2233,(R Z5990 u30 30),Z2233,Z2233⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7160 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4566 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1372 91),Z5333,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2454,Z6354,Z2454,Z2454⟩,⟨Z3471,(R Z7467 u64 64),Z3471,Z3471⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4925 u15 15) u87 87),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1712,(R Z5550 u106 106),Z1712,Z1712⟩,⟨(R u53 Z2725 53),(R Z6620 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3721,(R (R Z7684 u46 46) u64 64),Z3721,Z3721⟩⟩,⟨⟨Z756,(R Z5035 u15 15),Z756,Z756⟩,⟨(R Z1948 u46 46),(R Z5736 u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2922 57),(R Z6898 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3971,(R Z7804 u46 46),Z3971,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4114 u15 15),(R (R Z7839 u46 46) u64 64),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z5079 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2035,(R Z5773 u106 106),Z2035,Z2035⟩,⟨(R u57 Z2954 57),(R (R Z6997 u30 30) u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4375,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1205 u56 56),(R Z5226 u87 87),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2290 u106 106),Z6118,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3319,(R Z7264 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z466 u14 14),Z4642,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1469 u30 30),(R Z5375 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2496,Z6450,Z2496,Z2496⟩,⟨Z3539,(R Z7526 u30 30),Z3539,Z3539⟩⟩,⟨⟨(R u78 Z685 78),(R Z4951 u15 15),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1799,Z5586,Z1799,Z1799⟩,⟨(R u117 Z2749 117),(R Z6686 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3775,(R (R Z7739 u30 30) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4166 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z917,(R Z5130 u86 86),Z917,Z917⟩,⟨(R u121 Z2123 121),Z5818,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R (R Z3099 u116 116) u123 123) 124),(R (R Z7036 u64 64) u116 116),(R u124 (R (R Z3099 u116 116) u123 123) 124),(R u124 (R (R Z3099 u116 116) u123 123) 124)⟩⟩,⟨⟨Z309,(R Z4476 u106 106),Z309,Z309⟩,⟨(R u121 Z1280 121),(R (R Z5266 u87 87) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2346,(R Z6218 u46 46),Z2346,Z2346⟩,⟨Z3375,Z7372,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z554 4),Z4686,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u78 Z1545 78),Z5402,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2560,Z6502,Z2560,Z2560⟩,⟨Z3614,(R Z7588 u30 30),Z3614,Z3614⟩⟩,⟨⟨(R u78 Z701 78),(R Z4996 u15 15),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u4 Z1837 4),Z5680,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2806,(R Z6761 u47 47),Z2806,Z2806⟩,⟨Z3830,(R (R Z7760 u30 30) u47 47),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4212 u87 87) u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z987 4),(R (R Z5151 u86 86) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2210 u47 47),Z5856,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7117 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4528 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1329,(R Z5290 u87 87),Z1329,Z1329⟩,⟨Z2434,(R Z6310 u30 30),Z2434,Z2434⟩,⟨Z3422,(R Z7443 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4909 u15 15) u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5534 u103 103),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R (R Z2660 u116 116) u123 123),(R (R Z6560 u30 30) u47 47),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,⟨Z3684,(R (R Z7648 u30 30) u46 46),Z3684,Z3684⟩⟩,⟨⟨Z744,(R (R Z5016 u15 15) u106 106),Z744,Z744⟩,⟨(R u53 Z1891 53),(R (R Z5715 u103 103) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 (R Z2906 u116 116) 120),(R Z6843 u30 30),(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩,⟨Z3878,(R Z7786 u64 64),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4284,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1082,(R Z5177 u86 86),Z1082,Z1082⟩,⟨(R Z2240 u123 123),Z6006,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3237 u47 47),Z7191,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4581 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5353 u106 106),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6374,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3488,(R Z7482 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4929 u15 15) u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1734,Z5557,Z1734,Z1734⟩,⟨(R u53 Z2729 53),(R Z6638 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3727,(R (R Z7694 u30 30) u47 47),Z3727,Z3727⟩⟩,⟨⟨(R u32 Z778 32),(R Z5041 u15 15),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1959,(R Z5742 u103 103),Z1959,Z1959⟩,⟨(R u57 Z2929 57),(R Z6916 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R (R Z4056 u15 15) u87 87),(R Z7810 u116 116),(R (R Z4056 u15 15) u87 87),(R (R Z4056 u15 15) u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4073 u15 15),(R Z7819 u46 46),(R u1 Z11 1)⟩,⟨Z791,(R Z5050 u15 15),Z791,Z791⟩,⟨Z1970,(R Z5755 u106 106),Z1970,Z1970⟩,⟨(R u121 Z2939 121),Z6947,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z176 1),Z4292,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1100 u30 30),(R (R Z5197 u87 87) u103 103),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2249,(R Z6022 u116 116),Z2249,Z2249⟩,⟨(R Z3263 u123 123),(R Z7224 u47 47),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4588 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,Z5358,Z1394,Z1394⟩,⟨Z2484,(R Z6398 u64 64),Z2484,Z2484⟩,⟨Z3500,Z7489,Z3500,Z3500⟩⟩,⟨⟨Z640,(R (R Z4936 u15 15) u87 87),Z640,Z640⟩,⟨(R Z1760 u106 106),Z5564,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2737 117),Z6654,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3737,(R Z7708 u46 46),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4126 u86 86),(R (R Z7846 u47 47) u116 116),(R u65 Z28 65)⟩,⟨Z882,(R (R Z5105 u86 86) u106 106),Z882,Z882⟩,⟨(R u120 Z2068 120),Z5789,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7013 u47 47),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z244,Z4388,Z244,Z244⟩,⟨(R u57 Z1245 57),(R Z5233 u87 87),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2320 u46 46),(R Z6154 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3337,(R Z7280 u47 47),Z3337,Z3337⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4651,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1475,Z5382,Z1475,Z1475⟩,⟨Z2504,Z6470,Z2504,Z2504⟩,⟨Z3568,(R Z7544 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u78 Z690 78),(R Z4971 u15 15),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1816 u103 103),(R Z5663 u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2759 53),(R (R Z6700 u46 46) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3787,(R (R Z7747 u30 30) u64 64),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z88,(R Z4182 u86 86),Z88,Z88⟩,⟨(R u91 Z952 91),(R Z5137 u86 86),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z2140,Z5827,Z2140,Z2140⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7057,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z334,Z4491,Z334,Z334⟩,⟨(R Z1310 u30 30),(R (R Z5271 u87 87) u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u78 Z2383 78),Z6238,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3384,(R (R Z7396 u47 47) u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u4 Z563 4),Z4692,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1562 32),(R Z5521 u103 103),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2606,(R Z6522 u47 47),Z2606,Z2606⟩,⟨Z3637,(R Z7614 u46 46),Z3637,Z3637⟩⟩,⟨⟨Z733,(R (R Z5003 u15 15) u103 103),Z733,Z733⟩,⟨(R u68 Z1857 68),Z5688,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2821 53),(R Z6789 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3840,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4224 u87 87),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1004 68),(R Z5158 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2217,Z5962,Z2217,Z2217⟩,⟨Z3204,(R Z7132 u30 30),Z3204,Z3204⟩⟩,⟨⟨(R u68 Z372 68),(R Z4549 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1337,(R Z5298 u87 87),Z1337,Z1337⟩,⟨Z2446,Z6330,Z2446,Z2446⟩,⟨Z3441,(R (R Z7449 u30 30) u46 46),Z3441,Z3441⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4914 u15 15) u86 86),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u65 Z1689 65),(R Z5541 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2670,(R Z6588 u46 46),Z2670,Z2670⟩,⟨Z3696,(R Z7659 u64 64),Z3696,Z3696⟩⟩,⟨⟨Z749,(R Z5024 u15 15),Z749,Z749⟩,⟨(R u117 Z1917 117),(R Z5725 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 (R Z2911 u116 116) 120),(R Z6855 u64 64),(R u120 (R Z2911 u116 116) 120),(R u120 (R Z2911 u116 116) 120)⟩,⟨Z3883,(R (R Z7794 u47 47) u116 116),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4084 u15 15) u106 106),(R Z7824 u47 47),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5063 u86 86) u87 87) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1974,(R Z5762 u106 106),Z1974,Z1974⟩,⟨(R u121 Z2943 121),Z6964,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z193 1),Z4308,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1137,(R Z5201 u87 87),Z1137,Z1137⟩,⟨(R Z2267 u60 60),Z6070,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3296 124),(R Z7245 u47 47),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z436,Z4604,Z436,Z436⟩,⟨(R u124 (R u91 Z1424 91) 124),(R Z5365 u103 103),(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2489,Z6422,Z2489,Z2489⟩,⟨Z3527,(R Z7508 u46 46),Z3527,Z3527⟩⟩,⟨⟨Z651,(R (R Z4942 u15 15) u106 106),Z651,Z651⟩,⟨(R Z1764 u106 106),Z5570,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2741 117),(R Z6666 u116 116),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3756,(R (R Z7729 u46 46) u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4144 u86 86),(R (R (R Z7851 u46 46) u64 64) u116 116),(R u65 Z32 65)⟩,⟨Z899,(R Z5109 u86 86),Z899,Z899⟩,⟨(R u120 Z2076 120),Z5801,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3010 57),(R Z7024 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z263 78),Z4398,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1268 121),(R Z5250 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2326,Z6174,Z2326,Z2326⟩,⟨Z3352,(R (R Z7291 u47 47) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u91 Z531 91),Z4667,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1495,Z5390,Z1495,Z1495⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6486 u116 116),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3589,(R (R Z7561 u46 46) u47 47),Z3589,Z3589⟩⟩,⟨⟨(R u78 Z694 78),(R Z4977 u15 15),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u4 Z1825 4),(R Z5667 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2763 53),Z6717,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3800,(R (R Z7753 u30 30) u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4187 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5141 u86 86) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2158 u46 46),Z5838,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7078 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4509,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1316,(R Z5278 u87 87),Z1316,Z1316⟩,⟨(R u78 Z2390 78),(R Z6282 u47 47),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3390,Z7429,Z3390,Z3390⟩⟩,⟨⟨(R u68 Z577 68),Z4706,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1595,Z5525,Z1595,Z1595⟩,⟨Z2611,(R Z6534 u30 30),Z2611,Z2611⟩,⟨Z3651,(R (R Z7631 u47 47) u64 64),Z3651,Z3651⟩⟩,⟨⟨Z737,(R (R Z5007 u15 15) u103 103),Z737,Z737⟩,⟨Z1871,Z5697,Z1871,Z1871⟩,⟨(R u117 Z2843 117),(R Z6804 u116 116),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3866,(R Z7773 u47 47),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4246 u87 87),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1023,(R Z5165 u86 86),Z1023,Z1023⟩,⟨Z2224,Z5978,Z2224,Z2224⟩,⟨Z3208,(R Z7144 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u68 Z379 68),(R Z4559 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1368 91),(R Z5312 u87 87),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2451 u103 103),(R Z6342 u116 116),(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3447,(R Z7458 u47 47),Z3447,Z3447⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4920 u15 15) u86 86),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u65 Z1700 65),(R Z5545 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2721 53),Z6610,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3713,(R Z7674 u46 46),Z3713,Z3713⟩⟩,⟨⟨Z753,(R Z5030 u15 15),Z753,Z753⟩,⟨Z1936,(R Z5731 u103 103),Z1936,Z1936⟩,⟨(R u57 Z2918 57),(R (R Z6880 u46 46) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3910,(R Z7801 u116 116),Z3910,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4098 u15 15),(R Z7834 u47 47),(R u65 Z20 65)⟩,⟨Z833,(R (R Z5071 u86 86) u87 87),Z833,Z833⟩,⟨(R Z1998 u47 47),(R Z5768 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2951 57),(R Z6991 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4312,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1154,(R Z5223 u87 87),Z1154,Z1154⟩,⟨(R u124 Z2278 124),(R Z6098 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u120 Z3304 120),(R (R Z7254 u30 30) u47 47),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R Z461 u14 14),Z4626,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u124 Z1436 124),(R Z5372 u103 103),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2493,(R Z6440 u47 47),Z2493,Z2493⟩,⟨Z3534,(R Z7518 u46 46),Z3534,Z3534⟩⟩,⟨⟨(R u78 Z682 78),(R Z4946 u15 15),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1787,Z5576,Z1787,Z1787⟩,⟨(R u117 Z2745 117),(R Z6678 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3761,(R Z7736 u30 30),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4158 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z914,(R (R Z5127 u86 86) u103 103),Z914,Z914⟩,⟨(R u57 Z2089 57),Z5809,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 Z3091 124),(R (R Z7031 u46 46) u47 47),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z297,Z4418,Z297,Z297⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5259 u87 87) u103 103),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2342,Z6202,Z2342,Z2342⟩,⟨Z3359,(R (R Z7359 u30 30) u47 47),Z3359,Z3359⟩⟩,⟨⟨Z541,Z4672,Z541,Z541⟩,⟨Z1499,Z5396,Z1499,Z1499⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6492 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3595,Z7573,Z3595,Z3595⟩⟩,⟨⟨(R u78 Z698 78),(R Z4993 u15 15),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u4 Z1833 4),Z5675,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2784 117),Z6733,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3808,(R (R Z7757 u30 30) u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4200 u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z5148 u86 86) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2189,Z5846,Z2189,Z2189⟩,⟨Z3158,Z7087,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4516 u103 103) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1325,(R Z5284 u87 87),Z1325,Z1325⟩,⟨Z2430,Z6298,Z2430,Z2430⟩,⟨Z3417,Z7439,Z3417,Z3417⟩⟩,⟨⟨(R u68 Z587 68),Z4732,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1612 32),Z5531,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2633,(R Z6550 u30 30),Z2633,Z2633⟩,⟨Z3680,(R Z7643 u30 30),Z3680,Z3680⟩⟩,⟨⟨Z741,(R (R Z5013 u15 15) u106 106),Z741,Z741⟩,⟨(R u53 Z1881 53),(R (R Z5709 u103 103) u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u120 Z2900 120),(R Z6828 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩,⟨Z3875,(R Z7781 u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4258,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),(R Z5171 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2236 u123 123),Z5994,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z3233 u64 64),(R Z7162 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4567 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1373 91),Z5335,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2472,Z6358,Z2472,Z2472⟩,⟨Z3472,(R Z7473 u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4926 u15 15) u87 87) u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1720,Z5552,Z1720,Z1720⟩,⟨(R u53 Z2726 53),(R Z6622 u116 116),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3722,(R (R Z7686 u47 47) u64 64),Z3722,Z3722⟩⟩,⟨⟨Z757,(R Z5036 u15 15),Z757,Z757⟩,⟨(R Z1949 u46 46),(R Z5737 u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2926 57),(R Z6900 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R (R Z4050 u15 15) u86 86),(R Z7805 u47 47),(R (R Z4050 u15 15) u86 86),(R (R Z4050 u15 15) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4116 u15 15),(R (R Z7841 u47 47) u64 64),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R Z5081 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2045,(R Z5777 u106 106),Z2045,Z2045⟩,⟨(R u57 Z2955 57),(R (R Z6998 u30 30) u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4376,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R Z5227 u87 87),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2295,Z6122,Z2295,Z2295⟩,⟨Z3321,(R Z7269 u47 47),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z472 78),Z4644,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1470 u30 30),(R Z5376 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2497,(R Z6454 u30 30),Z2497,Z2497⟩,⟨Z3540,(R (R Z7528 u30 30) u47 47),Z3540,Z3540⟩⟩,⟨⟨(R u78 Z686 78),(R Z4967 u15 15),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1805,(R Z5655 u103 103),Z1805,Z1805⟩,⟨(R u117 Z2751 117),(R (R Z6690 u46 46) u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3778,(R (R Z7740 u30 30) u64 64),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4167 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z924,(R Z5131 u86 86),Z924,Z924⟩,⟨(R u121 Z2125 121),Z5821,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R (R Z3100 u116 116) u123 123) 124),Z7038,(R u124 (R (R Z3100 u116 116) u123 123) 124),(R u124 (R (R Z3100 u116 116) u123 123) 124)⟩⟩,⟨⟨(R Z329 u103 103),Z4480,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1288,(R (R Z5267 u87 87) u103 103),Z1288,Z1288⟩,⟨Z2347,(R Z6222 u47 47),Z2347,Z2347⟩,⟨Z3376,(R Z7376 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z555 4),Z4688,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5403,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2576,Z6506,Z2576,Z2576⟩,⟨Z3615,(R Z7591 u30 30),Z3615,Z3615⟩⟩,⟨⟨(R u78 Z702 78),(R Z4997 u15 15),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u4 Z1838 4),Z5681,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2817 53),Z6779,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3833,(R (R Z7761 u30 30) u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4214 u87 87) u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z989 4),(R (R Z5152 u86 86) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2212 u47 47),Z5862,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7120,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4532 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1330,(R Z5291 u87 87),Z1330,Z1330⟩,⟨Z2437,Z6314,Z2437,Z2437⟩,⟨Z3424,(R Z7444 u30 30),Z3424,Z3424⟩⟩,⟨⟨Z595,(R (R (R Z4910 u15 15) u86 86) u103 103),Z595,Z595⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5535 u103 103),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R (R Z2661 u116 116) u123 123),(R (R Z6562 u30 30) u116 116),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3686,(R (R Z7649 u30 30) u47 47),Z3686,Z3686⟩⟩,⟨⟨Z745,(R (R Z5019 u15 15) u106 106),Z745,Z745⟩,⟨(R u117 Z1903 117),(R (R Z5716 u103 103) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R Z2907 u116 116) 120),(R (R Z6845 u30 30) u47 47),(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩,⟨Z3879,(R Z7788 u47 47),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4285,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1088,(R Z5181 u86 86),Z1088,Z1088⟩,⟨(R Z2241 u123 123),Z6010,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3247,(R Z7199 u47 47),Z3247,Z3247⟩⟩,⟨⟨(R u65 Z415 65),(R Z4582 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5354,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6378,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3489,(R (R Z7483 u46 46) u47 47),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4930 u15 15) u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1735,Z5558,Z1735,Z1735⟩,⟨(R u53 Z2731 53),(R Z6642 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3729,(R (R Z7696 u30 30) u64 64),Z3729,Z3729⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5042 u15 15),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1961,(R Z5745 u103 103),Z1961,Z1961⟩,⟨(R u121 Z2931 121),Z6918,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R Z4058 u15 15),(R (R Z7812 u46 46) u47 47),(R Z4058 u15 15),(R Z4058 u15 15)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4075 u15 15),(R Z7820 u47 47),(R u1 Z12 1)⟩,⟨(R u78 Z799 78),(R Z5056 u15 15),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1971,(R Z5759 u106 106),Z1971,Z1971⟩,⟨(R u121 Z2940 121),(R Z6949 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z180 1),Z4294,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1101 u30 30),(R (R Z5198 u87 87) u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2253,Z6042,Z2253,Z2253⟩,⟨(R u124 Z3291 124),(R Z7228 u30 30),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u65 Z428 65),Z4592,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1405 32),Z5361,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2485,Z6402,Z2485,Z2485⟩,⟨Z3501,(R Z7499 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z641,(R Z4938 u15 15),Z641,Z641⟩,⟨Z1761,Z5565,Z1761,Z1761⟩,⟨(R u117 Z2738 117),(R Z6658 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3738,(R Z7719 u46 46),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4134 u86 86),(R (R Z7847 u47 47) u64 64),(R u65 Z29 65)⟩,⟨Z885,(R Z5106 u86 86),Z885,Z885⟩,⟨(R u120 Z2070 120),Z5794,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2977 121),(R Z7015 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z249 u14 14),Z4392,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1253 57),(R Z5234 u87 87),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2322,(R Z6158 u47 47),Z2322,Z2322⟩,⟨Z3339,(R (R Z7287 u46 46) u47 47),Z3339,Z3339⟩⟩,⟨⟨(R Z515 u15 15),Z4652,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1476,Z5384,Z1476,Z1476⟩,⟨Z2505,Z6474,Z2505,Z2505⟩,⟨Z3581,(R Z7545 u64 64),Z3581,Z3581⟩⟩,⟨⟨(R u78 Z691 78),(R Z4972 u15 15),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1817 u103 103),(R Z5664 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2760 53),(R (R Z6704 u47 47) u116 116),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3789,(R Z7749 u30 30),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4183 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u91 Z958 91),(R (R (R Z5138 u86 86) u103 103) u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2151,Z5830,Z2151,Z2151⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7071,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4492,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1313 u30 30),(R (R Z5275 u87 87) u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u78 Z2384 78),(R Z6254 u30 30),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3385,(R Z7407 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z564 4),Z4702,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1568,(R Z5522 u106 106),Z1568,Z1568⟩,⟨(R Z2607 u116 116),(R Z6524 u47 47),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3641,(R Z7617 u64 64),Z3641,Z3641⟩⟩,⟨⟨Z734,(R (R Z5004 u15 15) u103 103),Z734,Z734⟩,⟨(R u68 Z1859 68),Z5691,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2822 53),Z6793,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3841,(R (R (R Z7766 u30 30) u47 47) u116 116),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4228 u87 87),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1008 68),(R Z5159 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2219,Z5966,Z2219,Z2219⟩,⟨Z3205,(R (R Z7133 u30 30) u46 46),Z3205,Z3205⟩⟩,⟨⟨(R u68 Z373 68),(R Z4551 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1338,(R Z5301 u87 87),Z1338,Z1338⟩,⟨(R Z2448 u103 103),(R Z6334 u46 46),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3443,(R (R Z7450 u30 30) u47 47),Z3443,Z3443⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4915 u15 15) u86 86),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u65 Z1692 65),(R Z5542 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2690 u60 60),(R Z6592 u47 47),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3707,(R Z7663 u46 46),Z3707,Z3707⟩⟩,⟨⟨Z750,(R Z5027 u15 15),Z750,Z750⟩,⟨Z1924,(R Z5726 u103 103),Z1924,Z1924⟩,⟨(R u57 Z2914 57),(R Z6868 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3884,(R (R Z7795 u47 47) u64 64),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4088 u15 15),(R (R Z7827 u46 46) u47 47),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R (R Z5064 u86 86) u87 87),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1975,(R Z5763 u106 106),Z1975,Z1975⟩,⟨(R u121 Z2944 121),(R Z6970 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z202 65),Z4309,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1146,(R Z5202 u87 87),Z1146,Z1146⟩,⟨(R Z2268 u60 60),Z6078,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u120 Z3298 120),(R Z7248 u30 30),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z440,Z4616,Z440,Z440⟩,⟨(R u124 (R u91 Z1429 91) 124),(R Z5366 u103 103),(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2490,Z6426,Z2490,Z2490⟩,⟨Z3528,(R Z7510 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u78 Z679 78),(R Z4943 u15 15),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1765,Z5571,Z1765,Z1765⟩,⟨(R u117 Z2742 117),(R Z6669 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3758,(R Z7733 u30 30),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4148 u86 86) u103 103),(R (R (R Z7852 u47 47) u64 64) u116 116),(R u65 Z33 65)⟩,⟨Z905,(R Z5110 u86 86),Z905,Z905⟩,⟨(R Z2078 u103 103),Z5802,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z3011 57),(R Z7026 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z269 78),Z4400,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1270 121),(R Z5252 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2328,Z6182,Z2328,Z2328⟩,⟨Z3353,(R Z7322 u30 30),Z3353,Z3353⟩⟩,⟨⟨Z532,Z4668,Z532,Z532⟩,⟨Z1496,Z5391,Z1496,Z1496⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6489 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3591,(R (R Z7562 u46 46) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u78 Z695 78),(R Z4978 u15 15),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u4 Z1827 4),(R Z5670 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6721 u30 30),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3801,(R Z7754 u30 30),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4188 u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z5142 u86 86) u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2159 u46 46),Z5841,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7081 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4510,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1317,(R Z5279 u87 87),Z1317,Z1317⟩,⟨(R u78 Z2394 78),(R Z6284 u47 47),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3412,(R Z7430 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u68 Z580 68),Z4707,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1598 91),Z5526,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2613,(R Z6536 u30 30),Z2613,Z2613⟩,⟨Z3671,Z7638,Z3671,Z3671⟩⟩,⟨⟨Z738,(R (R Z5010 u15 15) u103 103),Z738,Z738⟩,⟨(R u53 Z1874 53),Z5700,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2893 120),(R Z6819 u30 30),(R u120 Z2893 120),(R u120 Z2893 120)⟩,⟨Z3868,(R Z7775 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4248 u87 87),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1027 53),(R Z5166 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2226,Z5982,Z2226,Z2226⟩,⟨Z3209,(R Z7151 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z384,(R Z4560 u106 106),Z384,Z384⟩,⟨(R u91 Z1369 91),Z5328,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2452 u103 103),(R Z6346 u64 64),(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3469,(R Z7460 u64 64),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4921 u15 15) u87 87),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u65 Z1703 65),(R Z5546 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2722 53),(R Z6614 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3716,(R Z7677 u64 64),Z3716,Z3716⟩⟩,⟨⟨Z754,(R Z5031 u15 15),Z754,Z754⟩,⟨Z1937,(R Z5732 u103 103),Z1937,Z1937⟩,⟨(R u57 Z2920 57),(R (R Z6882 u47 47) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3967,(R Z7802 u64 64),Z3967,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4100 u15 15),(R Z7835 u116 116),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R (R Z5072 u86 86) u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2030,(R Z5769 u106 106),Z2030,Z2030⟩,⟨(R u57 Z2952 57),(R Z6992 u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4373,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1182,(R (R Z5224 u87 87) u103 103),Z1182,Z1182⟩,⟨(R u124 Z2285 124),Z6110,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7256 u30 30) u64 64),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R Z462 u14 14),Z4628,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1447,(R Z5373 u106 106),Z1447,Z1447⟩,⟨Z2494,(R Z6442 u116 116),Z2494,Z2494⟩,⟨Z3536,(R Z7520 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u78 Z683 78),(R Z4947 u15 15),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1788,Z5579,Z1788,Z1788⟩,⟨(R u117 Z2747 117),(R Z6680 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3762,(R (R Z7737 u30 30) u46 46),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4160 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z915 u86 86),(R (R Z5128 u86 86) u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u57 Z2095 57),Z5816,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 Z3094 124),(R (R Z7033 u46 46) u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z302 u15 15),Z4420,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5261 u87 87) u103 103),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2344,Z6206,Z2344,Z2344⟩,⟨Z3372,(R (R Z7361 u30 30) u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z548 4),Z4674,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u78 Z1532 78),Z5397,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6494 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3596,(R Z7577 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u78 Z699 78),(R Z4994 u15 15),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u4 Z1834 4),Z5678,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2785 117),(R Z6738 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3809,(R (R Z7758 u30 30) u64 64),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4206 u87 87),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u4 Z984 4),(R (R Z5149 u86 86) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2197,Z5852,Z2197,Z2197⟩,⟨(R (R Z3179 u46 46) u64 64),Z7088,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4520 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1326,(R Z5285 u87 87),Z1326,Z1326⟩,⟨Z2431,Z6302,Z2431,Z2431⟩,⟨Z3418,(R Z7440 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4904 u15 15) u86 86) u87 87),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1614 32),(R (R Z5532 u103 103) u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2639,(R (R Z6554 u30 30) u46 46),Z2639,Z2639⟩,⟨Z3682,(R Z7646 u30 30),Z3682,Z3682⟩⟩,⟨⟨Z742,(R (R Z5014 u15 15) u106 106),Z742,Z742⟩,⟨(R u53 Z1885 53),(R (R Z5710 u103 103) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2901 120),(R Z6835 u46 46),(R u120 Z2901 120),(R u120 Z2901 120)⟩,⟨Z3876,(R Z7783 u46 46),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4268,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),(R Z5173 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2238 u123 123),Z5998,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7167 u46 46) u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4568 u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1375 91),Z5339,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6362 u30 30),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3477,(R Z7475 u46 46),Z3477,Z3477⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4927 u15 15) u87 87) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1726,Z5553,Z1726,Z1726⟩,⟨(R u53 Z2727 53),(R Z6626 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3725,(R (R Z7687 u64 64) u116 116),Z3725,Z3725⟩⟩,⟨⟨Z758,(R Z5037 u15 15),Z758,Z758⟩,⟨Z1952,(R Z5738 u103 103),Z1952,Z1952⟩,⟨(R u57 Z2927 57),(R Z6907 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R (R Z4052 u15 15) u86 86),(R Z7806 u116 116),(R (R Z4052 u15 15) u86 86),(R (R Z4052 u15 15) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4118 u15 15),(R (R Z7842 u64 64) u116 116),(R u65 Z25 65)⟩,⟨Z859,(R Z5082 u86 86),Z859,Z859⟩,⟨(R Z2053 u56 56),(R Z5778 u106 106),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2956 57),(R (R Z7000 u30 30) u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4380 u103 103),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1235,(R Z5228 u87 87),Z1235,Z1235⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6130 u30 30),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3323,(R Z7274 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z478 78),Z4645,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1471 u30 30),(R Z5377 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2498,Z6458,Z2498,Z2498⟩,⟨Z3550,(R (R Z7530 u30 30) u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4968 u15 15) u103 103),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1813 u103 103),(R Z5656 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2752 117),(R (R Z6692 u46 46) u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3780,(R (R Z7744 u30 30) u46 46),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4168 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z938 u27 27),(R Z5132 u86 86),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u121 Z2126 121),Z5822,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R Z3101 u123 123) 124),Z7042,(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z4484,(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨Z1296,(R (R Z5268 u87 87) u106 106),Z1296,Z1296⟩,⟨Z2376,(R Z6224 u47 47),Z2376,Z2376⟩,⟨Z3378,(R Z7379 u46 46),Z3378,Z3378⟩⟩,⟨⟨(R u4 Z557 4),Z4689,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1553,Z5406,Z1553,Z1553⟩,⟨Z2581,Z6510,Z2581,Z2581⟩,⟨Z3619,(R Z7592 u30 30),Z3619,Z3619⟩⟩,⟨⟨(R u78 Z703 78),(R Z5000 u15 15),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u68 Z1848 68),Z5685,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2818 53),Z6781,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3835,(R (R Z7762 u30 30) u64 64),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4216 u87 87) u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z990 4),(R (R Z5155 u86 86) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2214 u47 47),Z5868,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R Z3183 u30 30) u46 46),Z7121,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4536 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1331,(R Z5292 u87 87),Z1331,Z1331⟩,⟨Z2439,Z6318,Z2439,Z2439⟩,⟨Z3425,(R Z7445 u30 30),Z3425,Z3425⟩⟩,⟨⟨Z599,(R (R (R Z4911 u15 15) u86 86) u106 106),Z599,Z599⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5536 u103 103),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R (R Z2663 u116 116) u123 123),(R (R Z6566 u30 30) u64 64),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,⟨Z3689,(R (R Z7651 u30 30) u64 64),Z3689,Z3689⟩⟩,⟨⟨Z746,(R (R Z5020 u15 15) u106 106),Z746,Z746⟩,⟨(R u117 Z1905 117),(R Z5718 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R Z2908 u116 116) 120),(R (R Z6846 u30 30) u116 116),(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩,⟨Z3880,(R Z7790 u64 64),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4287,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1095,(R Z5182 u86 86),Z1095,Z1095⟩,⟨Z2242,(R Z6014 u46 46),Z2242,Z2242⟩,⟨(R Z3258 u123 123),(R Z7205 u30 30),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4583 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5355,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2481,Z6382,Z2481,Z2481⟩,⟨Z3491,(R (R Z7484 u46 46) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z637,(R (R Z4931 u15 15) u87 87),Z637,Z637⟩,⟨Z1738,Z5559,Z1738,Z1738⟩,⟨(R u53 Z2732 53),(R Z6644 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3732,Z7700,Z3732,Z3732⟩⟩,⟨⟨(R u78 Z785 78),(R Z5045 u15 15),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1963,(R Z5752 u103 103),Z1963,Z1963⟩,⟨(R u121 Z2932 121),(R Z6931 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R Z4060 u15 15),(R (R Z7814 u46 46) u64 64),(R Z4060 u15 15),(R Z4060 u15 15)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4076 u15 15),(R Z7822 u64 64),(R u1 Z13 1)⟩,⟨(R Z809 u96 96),(R (R Z5059 u86 86) u87 87),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1972,(R Z5760 u106 106),Z1972,Z1972⟩,⟨(R u121 Z2941 121),(R Z6958 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z186 1),Z4296,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1134,(R Z5199 u87 87),Z1134,Z1134⟩,⟨Z2264,Z6054,Z2264,Z2264⟩,⟨(R u120 Z3292 120),(R Z7235 u47 47),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4596,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5362,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2487,Z6406,Z2487,Z2487⟩,⟨Z3503,(R Z7502 u30 30),Z3503,Z3503⟩⟩,⟨⟨Z644,(R Z4940 u15 15),Z644,Z644⟩,⟨(R Z1762 u106 106),Z5566,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2739 117),(R Z6662 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3739,(R (R Z7727 u46 46) u47 47),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4136 u86 86),(R (R (R Z7849 u46 46) u47 47) u116 116),(R u65 Z30 65)⟩,⟨Z888,(R Z5107 u86 86),Z888,Z888⟩,⟨(R u120 Z2072 120),Z5795,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2979 121),(R Z7018 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z250 u14 14),Z4393,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1254 57),(R (R Z5248 u87 87) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2323,(R Z6160 u47 47),Z2323,Z2323⟩,⟨Z3341,(R (R Z7289 u46 46) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4656,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1478,Z5388,Z1478,Z1478⟩,⟨Z2506,(R Z6478 u46 46),Z2506,Z2506⟩,⟨Z3585,(R Z7556 u64 64),Z3585,Z3585⟩⟩,⟨⟨(R u78 Z692 78),(R Z4973 u15 15),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1818,(R Z5665 u106 106),Z1818,Z1818⟩,⟨(R u53 Z2761 53),(R (R Z6708 u47 47) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3793,(R (R Z7750 u30 30) u46 46),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4185 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z966 u87 87),(R (R Z5139 u86 86) u103 103),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2152,Z5831,Z2152,Z2152⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7072 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4496,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1314 u30 30),(R (R Z5276 u87 87) u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2388,Z6262,Z2388,Z2388⟩,⟨Z3386,(R Z7410 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u4 Z566 4),Z4703,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1591 91),Z5523,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2608 u116 116),(R Z6526 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3642,(R Z7622 u64 64),Z3642,Z3642⟩⟩,⟨⟨Z735,(R (R Z5005 u15 15) u103 103),Z735,Z735⟩,⟨(R u68 Z1862 68),Z5692,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6798,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3854,(R (R (R Z7767 u30 30) u47 47) u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4230 u87 87),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1010 68),(R Z5160 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2220,Z5970,Z2220,Z2220⟩,⟨Z3206,(R (R Z7134 u30 30) u47 47),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z377 68),(R Z4552 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1339,(R Z5302 u87 87),Z1339,Z1339⟩,⟨(R Z2449 u103 103),(R Z6338 u47 47),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3445,(R (R Z7452 u30 30) u64 64),Z3445,Z3445⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4916 u15 15) u86 86),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u65 Z1694 65),(R Z5543 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2691 u56 56) u60 60),Z6602,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,⟨Z3710,(R Z7666 u64 64),Z3710,Z3710⟩⟩,⟨⟨Z751,(R Z5028 u15 15),Z751,Z751⟩,⟨Z1925,(R Z5727 u103 103),Z1925,Z1925⟩,⟨(R u57 Z2916 57),(R Z6873 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3885,(R (R Z7796 u64 64) u116 116),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4092 u15 15),(R (R Z7829 u46 46) u64 64),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R (R Z5065 u86 86) u87 87),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1976,(R Z5766 u106 106),Z1976,Z1976⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z6972 u30 30),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u65 Z206 65),Z4310,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1151,(R Z5206 u87 87),Z1151,Z1151⟩,⟨(R u124 Z2274 124),(R Z6086 u46 46),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z7252 u30 30),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨Z450,Z4620,Z450,Z450⟩,⟨(R u124 (R u91 Z1430 91) 124),(R Z5367 u103 103),(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2491,Z6430,Z2491,Z2491⟩,⟨Z3530,(R Z7511 u64 64),Z3530,Z3530⟩⟩,⟨⟨(R u78 Z680 78),(R Z4944 u15 15),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1779,Z5572,Z1779,Z1779⟩,⟨(R u117 Z2743 117),(R Z6670 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3759,(R Z7734 u30 30),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4150 u86 86) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z911 u86 86),(R Z5113 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2083,Z5805,Z2083,Z2083⟩,⟨(R u57 Z3013 57),(R Z7028 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z277 u86 86),Z4414,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 Z1271 121),(R Z5256 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2334,Z6186,Z2334,Z2334⟩,⟨Z3355,(R Z7333 u30 30),Z3355,Z3355⟩⟩,⟨⟨(R u91 Z535 91),Z4669,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1497,Z5392,Z1497,Z1497⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6490 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3593,(R (R Z7563 u46 46) u64 64),Z3593,Z3593⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4991 u15 15) u103 103),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u4 Z1828 4),(R Z5671 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6728 u47 47),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3803,(R (R Z7755 u30 30) u46 46),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4190 u87 87),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z5146 u86 86) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2161 u46 46),Z5842,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7082,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4511,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1319,(R Z5280 u87 87),Z1319,Z1319⟩,⟨(R Z2395 u106 106),(R Z6286 u116 116),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3413,(R Z7431 u47 47),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z581 68),Z4708,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1603 u87 87) u96 96),Z5527,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2622,(R Z6538 u30 30),Z2622,Z2622⟩,⟨Z3675,(R Z7640 u47 47),Z3675,Z3675⟩⟩,⟨⟨Z739,(R (R Z5011 u15 15) u103 103),Z739,Z739⟩,⟨(R u53 Z1877 53),Z5701,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u120 Z2894 120),Z6823,(R u120 Z2894 120),(R u120 Z2894 120)⟩,⟨Z3873,(R Z7778 u46 46),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4250 u87 87),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1032 53),(R Z5167 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2228,Z5986,Z2228,Z2228⟩,⟨Z3211,(R Z7155 u47 47),Z3211,Z3211⟩⟩,⟨⟨Z387,(R Z4564 u106 106),Z387,Z387⟩,⟨(R u91 Z1370 91),Z5332,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2453 u103 103),Z6350,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3470,(R Z7464 u46 46),Z3470,Z3470⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4923 u15 15) u87 87),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1706,(R Z5549 u106 106),Z1706,Z1706⟩,⟨(R u53 Z2724 53),(R Z6618 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3719,(R Z7681 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z755,(R Z5034 u15 15),Z755,Z755⟩,⟨(R Z1945 u46 46),(R Z5733 u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2921 57),Z6890,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3970,Z7803,Z3970,Z3970⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4104 u15 15),(R (R Z7837 u46 46) u47 47),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z5076 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2032,(R Z5772 u106 106),Z2032,Z2032⟩,⟨(R u57 Z2953 57),(R Z6996 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4374,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1184 32),(R (R Z5225 u87 87) u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u124 Z2287 124),Z6114,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3317,(R Z7262 u47 47),Z3317,Z3317⟩⟩,⟨⟨Z464,Z4632,Z464,Z464⟩,⟨Z1459,(R Z5374 u106 106),Z1459,Z1459⟩,⟨Z2495,(R Z6446 u64 64),Z2495,Z2495⟩,⟨Z3538,(R Z7522 u30 30),Z3538,Z3538⟩⟩,⟨⟨(R u78 Z684 78),(R Z4950 u15 15),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1789,Z5580,Z1789,Z1789⟩,⟨(R u117 Z2748 117),(R Z6682 u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3763,(R (R Z7738 u30 30) u47 47),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4161 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z916 u86 86),(R Z5129 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u121 Z2121 121),Z5817,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 Z3097 124),(R (R Z7035 u47 47) u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4474 u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1279 121),(R (R Z5263 u87 87) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2345,Z6214,Z2345,Z2345⟩,⟨Z3373,(R Z7369 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z551 4),Z4676,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u78 Z1536 78),Z5401,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6498,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3613,(R Z7587 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u78 Z700 78),(R Z4995 u15 15),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u4 Z1836 4),Z5679,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2787 117),Z6742,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3823,(R (R Z7759 u30 30) u46 46),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4210 u87 87) u103 103),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z986 4),(R (R Z5150 u86 86) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2198,Z5855,Z2198,Z2198⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7093 u116 116),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4524 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1328,(R Z5286 u87 87),Z1328,Z1328⟩,⟨Z2433,Z6306,Z2433,Z2433⟩,⟨Z3420,(R Z7441 u47 47),Z3420,Z3420⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4905 u15 15) u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1623 32),(R Z5533 u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2658,(R (R Z6558 u30 30) u47 47),Z2658,Z2658⟩,⟨Z3683,(R Z7647 u30 30),Z3683,Z3683⟩⟩,⟨⟨Z743,(R (R Z5015 u15 15) u106 106),Z743,Z743⟩,⟨(R u53 Z1888 53),(R (R Z5712 u103 103) u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 Z2905 120),(R Z6839 u30 30),(R u120 Z2905 120),(R u120 Z2905 120)⟩,⟨Z3877,(R Z7784 u47 47),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4274 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5176 u86 86),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R Z2239 u123 123),Z6002,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7171 u47 47) u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4572 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1384 91),(R Z5352 u103 103),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6370,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3481,(R Z7478 u64 64),Z3481,Z3481⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4928 u15 15) u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1729,Z5554,Z1729,Z1729⟩,⟨(R u53 Z2728 53),Z6634,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3726,(R Z7688 u30 30),Z3726,Z3726⟩⟩,⟨⟨(R u32 Z777 32),(R Z5040 u15 15),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1954,(R Z5741 u103 103),Z1954,Z1954⟩,⟨(R u57 Z2928 57),(R Z6914 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R (R Z4054 u15 15) u87 87),(R Z7807 u64 64),(R (R Z4054 u15 15) u87 87),(R (R Z4054 u15 15) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4120 u15 15),(R (R Z7843 u46 46) u47 47),(R u65 Z26 65)⟩,⟨Z864,(R Z5087 u86 86),Z864,Z864⟩,⟨(R Z2055 u56 56),(R Z5781 u106 106),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7005 u46 46),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z225,(R Z4382 u106 106),Z225,Z225⟩,⟨(R u57 Z1242 57),(R Z5229 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6138,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3331,(R Z7275 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R Z490 u106 106),Z4647,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1472 u30 30),(R Z5380 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2499,Z6462,Z2499,Z2499⟩,⟨Z3563,(R Z7538 u64 64),Z3563,Z3563⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4969 u15 15) u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R Z1814 u103 103),(R Z5661 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2753,(R (R Z6694 u46 46) u116 116),Z2753,Z2753⟩,⟨Z3782,(R (R Z7745 u30 30) u47 47),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4170 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z941 u27 27),(R Z5133 u86 86),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u121 Z2128 121),Z5823,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R (R Z3102 u116 116) u123 123) 124),(R Z7043 u30 30),(R u124 (R (R Z3102 u116 116) u123 123) 124),(R u124 (R (R Z3102 u116 116) u123 123) 124)⟩⟩,⟨⟨(R (R Z332 u87 87) u103 103),Z4488,(R (R Z332 u87 87) u103 103),(R (R Z332 u87 87) u103 103)⟩,⟨Z1302,(R (R Z5269 u87 87) u106 106),Z1302,Z1302⟩,⟨(R u78 Z2378 78),(R Z6226 u116 116),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3380,(R Z7382 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u4 Z560 4),Z4690,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1555 32),Z5407,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2582,(R Z6518 u46 46),Z2582,Z2582⟩,⟨Z3620,(R (R Z7596 u30 30) u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u78 Z704 78),(R Z5001 u15 15),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u68 Z1851 68),Z5686,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2819 53),(R Z6783 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3837,(R (R (R Z7763 u30 30) u46 46) u47 47),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4218 u87 87),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z999 68),(R (R Z5156 u86 86) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2215 u47 47),Z5954,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7124 u46 46),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4546 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1335,(R Z5296 u87 87),Z1335,Z1335⟩,⟨Z2440,Z6322,Z2440,Z2440⟩,⟨Z3427,(R Z7447 u30 30),Z3427,Z3427⟩⟩,⟨⟨Z618,(R (R Z4912 u15 15) u86 86),Z618,Z618⟩,⟨Z1659,(R Z5537 u103 103),Z1659,Z1659⟩,⟨(R Z2665 u123 123),(R (R Z6568 u30 30) u64 64),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3690,Z7655,Z3690,Z3690⟩⟩,⟨⟨Z747,(R Z5022 u15 15),Z747,Z747⟩,⟨(R u117 Z1907 117),(R Z5723 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2909 120),(R (R Z6847 u30 30) u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩,⟨Z3881,(R (R Z7791 u46 46) u47 47),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4290,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1098 u30 30),(R Z5186 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2243,(R Z6018 u47 47),Z2243,Z2243⟩,⟨(R Z3259 u123 123),(R Z7212 u47 47),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4584 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5356,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2482,(R Z6386 u46 46),Z2482,Z2482⟩,⟨Z3495,(R (R Z7485 u46 46) u64 64),Z3495,Z3495⟩⟩,⟨⟨Z638,(R (R Z4932 u15 15) u87 87),Z638,Z638⟩,⟨Z1744,Z5560,Z1744,Z1744⟩,⟨(R u53 Z2735 53),(R Z6646 u116 116),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3733,(R Z7702 u47 47),Z3733,Z3733⟩⟩,⟨⟨(R u78 Z786 78),(R Z5046 u15 15),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1965,(R Z5753 u106 106),Z1965,Z1965⟩,⟨(R u121 Z2933 121),Z6932,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R Z4066 u15 15),(R (R Z7816 u47 47) u64 64),(R Z4066 u15 15),(R Z4066 u15 15)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30841 ok30841)
