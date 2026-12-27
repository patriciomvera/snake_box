import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s22642 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1144040758250029158) (lf 548869) (lf 548869)) (node (lf 11879653541) (lf 9372026979807314968678) (lf 11879653541) (lf 11879653541)) (node (lf 1576329145255452758) (lf 140747555192854) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3178773)) (node (node (lf 7379454317793767374980) (lf 1008905279020564532) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12416508055) (lf 124805307678752) (lf 12416508055) (lf 12416508055)) (node (lf 130857387704518) (lf 140752253648932) (lf 130857387704518) (lf 130857387704518)) (lf 3178833)) (node (node (lf 1237015) (lf 8412697184591615311930) (lf 1237015) (lf 1237015)) (node (lf 12027736550504451858438) (lf 17181728956) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 13577312605488510992432) (lf 936856481612562500) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3506557)) (node (node (lf 990879889287708812) (lf 125359358771296) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12544308434414017740820) (lf 7674566188674247294990) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2089211) (lf 138547391594572))) (node (node (node (lf 1597575) (lf 1008908577555300396) (lf 1597575) (lf 1597575)) (node (lf 11879669903) (lf 124809334849548) (lf 11879669903) (lf 11879669903)) (node (lf 123710025212121) (lf 140747823628314) (lf 123710025212121) (lf 123710025212121)) (lf 3244321)) (node (node (lf 9887797105876965343236) (lf 1144013269855010868) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34638576115755) (lf 1022431475628900388) (lf 34638576115755) (lf 34638576115755)) (node (lf 909387) (lf 1153029268558086192) (lf 909387) (lf 909387)) (lf 3277145)) (node (node (lf 12416393367) (lf 15301640268) (lf 12416393367) (lf 12416393367)) (node (lf 7047159881) (lf 124807858159686) (lf 7047159881) (lf 7047159881)) (node (lf 958547) (lf 17181671528) (lf 958547) (lf 958547)) (lf 123151745122309)) (node (node (lf 122056529363094) (lf 1080981565829988436) (lf 122056529363094) (lf 122056529363094)) (node (lf 122609976631447) (lf 1153029266276384782) (lf 122609976631447) (lf 122609976631447)) (lf 9335178535360133824700) (lf 15436144742))) (node (node (node (lf 122887) (lf 16912449580) (lf 122887) (lf 122887)) (node (lf 131953274978448) (lf 140754333843470) (lf 131953274978448) (lf 131953274978448)) (node (lf 141302345441489) (lf 140750106132512) (lf 141302345441489) (lf 141302345441489)) (lf 3309873)) (node (node (lf 3288604689) (lf 8855464075059188760628) (lf 3288604689) (lf 3288604689)) (node (lf 4228325425) (lf 124807187660848) (lf 4228325425) (lf 4228325425)) (node (lf 1859755) (lf 8191291218610912624696) (lf 1859755) (lf 1859755)) (lf 3375461)) (node (node (lf 1532059) (lf 1026943867054456908) (lf 1532059) (lf 1532059)) (node (lf 44535388872717) (lf 17181728872) (lf 44535388872717) (lf 44535388872717)) (lf 1728691) (lf 1008905279020367879)) (node (node (lf 8338730055520019054755) (lf 9371927891819419615318) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564384969) (lf 7231862348601457147924) (lf 14564384969) (lf 14564384969)) (lf 17249067233) (lf 1026938371845161046))) (node (node (node (lf 598057) (lf 1035951066443415596) (lf 598057) (lf 598057)) (node (lf 11363716797751741530148) (lf 1022425977131155478) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1859779) (lf 1153018272636338212) (lf 1859779) (lf 1859779)) (lf 3522881)) (node (node (lf 1812127763) (lf 131953878499386) (lf 1812127763) (lf 1812127763)) (node (lf 1613893) (lf 12617277502) (lf 1613893) (lf 1613893)) (node (lf 16980517101) (lf 140751985410136) (lf 16980517101) (lf 16980517101)) (lf 3482023)) (node (node (lf 12684845205) (lf 16107044948) (lf 12684845205) (lf 12684845205)) (node (lf 131956429430928) (lf 990893082486964236) (lf 131956429430928) (lf 131956429430928)) (lf 7986798679) (lf 1080966174076698682)) (node (node (lf 15503532199) (lf 8855464095949909688410) (lf 15503532199) (lf 15503532199)) (node (lf 122610245066907) (lf 990899680093700116) (lf 122610245066907) (lf 122610245066907)) (lf 3383707) (lf 1135030259721961477)))) (node (node (node (node (lf 155659) (lf 1144052852743716988) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 1022401787203895308) (lf 1400875) (lf 1400875)) (node (lf 14967070935) (lf 8191327228716233981974) (lf 14967070935) (lf 14967070935)) (lf 3162391)) (node (node (lf 5033271307) (lf 12080283700) (lf 5033271307) (lf 5033271307)) (node (lf 101167016493206) (lf 1022435873407041568) (lf 101167016493206) (lf 101167016493206)) (node (lf 62129454243941) (lf 972880884745830438) (lf 62129454243941) (lf 62129454243941)) (lf 3342673)) (node (node (lf 1237139) (lf 8412724206189379584058) (lf 1237139) (lf 1237139)) (node (lf 8486466154191170060422) (lf 17181925438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507191877809) (lf 1153035867104346182) (lf 132507191877809) (lf 132507191877809)) (lf 3408255)) (node (node (lf 990895282853150860) (lf 139653010145376) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 52232775720983) (lf 846767998940528654) (lf 52232775720983) (lf 52232775720983)) (lf 1711436586065756268) (lf 139646433067015))) (node (node (node (lf 1597603) (lf 119852807847980) (lf 1597603) (lf 1597603)) (node (lf 130853696258214) (lf 1022405085873045518) (lf 130853696258214) (lf 130853696258214)) (node (lf 123710025179345) (lf 1153035864151556122) (lf 123710025179345) (lf 123710025179345)) (lf 3424547)) (node (node (lf 1215980696489771014) (lf 9298122882434240004148) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 11585104751532957843482) (lf 140752723410980) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 614443) (lf 1153035865627951152) (lf 614443) (lf 614443)) (lf 3440987)) (node (node (lf 12416458905) (lf 17046683724) (lf 12416458905) (lf 12416458905)) (node (lf 14027399365) (lf 124809335406672) (lf 14027399365) (lf 14027399365)) (lf 974899) (lf 131948911886343)) (node (node (lf 1318945) (lf 1144034160575987796) (lf 1318945) (lf 1318945)) (node (lf 999917878962176150) (lf 120955809366030) (lf 999917878962176150) (lf 999917878962176150)) (lf 14093884496544902398014) (lf 16912539772))) (node (node (node (lf 1171591) (lf 131948912214060) (lf 1171591) (lf 1171591)) (node (lf 3557187603) (lf 103364025933844) (lf 3557187603) (lf 3557187603)) (node (lf 9445746397716005191888) (lf 1153029267484344352) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3227961)) (node (node (lf 10805715087) (lf 12482871354) (lf 10805715087) (lf 10805715087)) (node (lf 175926021652528) (lf 1022431476434206768) (lf 175926021652528) (lf 175926021652528)) (node (lf 1941613) (lf 999900279326097464) (lf 1941613) (lf 1941613)) (lf 3506533)) (node (node (lf 14698111115) (lf 1144037459110920268) (lf 14698111115) (lf 14698111115)) (node (lf 1712209) (lf 5903624713299868942348) (lf 1712209) (lf 1712209)) (lf 8389566517) (lf 1080962874132037637)) (node (node (lf 55528894341157) (lf 9371954913417183887446) (lf 55528894341157) (lf 55528894341157)) (node (lf 1008925627905540248) (lf 990888684977258516) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 17248952545) (lf 1035947770123173978))) (node (node (node (lf 1384583) (lf 1144039658134208556) (lf 1384583) (lf 1384583)) (node (lf 103915996995749) (lf 1022407285701640218) (lf 103915996995749) (lf 103915996995749)) (node (lf 107598678076773038304280644) (lf 103365099716644) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195205)) (node (node (lf 14161191059) (lf 981886979388637242) (lf 14161191059) (lf 14161191059)) (node (lf 97926090784102505085681668) (lf 108864268427334) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523751535) (lf 140752388063326) (lf 8523751535) (lf 8523751535)) (lf 3473779)) (node (node (lf 14832607387) (lf 123159664394326) (lf 14832607387) (lf 14832607387)) (node (lf 5839167571) (lf 120955674804236) (lf 5839167571) (lf 5839167571)) (lf 17248755897) (lf 1144016568389681159)) (node (node (lf 2751782949) (lf 9372026973210245202010) (lf 2751782949) (lf 2751782949)) (node (lf 9224371956933029609626) (lf 120956212019220) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260681) (lf 1144037459110920199)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12080021548) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400971) (lf 1022413881831981068) (lf 1400971) (lf 1400971)) (node (lf 1843297) (lf 140747555536918) (lf 1843297) (lf 1843297)) (lf 3293463)) (node (node (lf 10403029131) (lf 125356405981236) (lf 10403029131) (lf 10403029131)) (node (lf 3825639449) (lf 140752723378208) (lf 3825639449) (lf 3825639449)) (node (lf 13282128667113555558440) (lf 990893084902883376) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3490133)) (node (node (lf 3825410071) (lf 8855464078357723643962) (lf 3825410071) (lf 3825410071)) (node (lf 5436416071) (lf 124809335308356) (lf 5436416071) (lf 5436416071)) (node (lf 141303419117745) (lf 990910679236673616) (lf 141303419117745) (lf 141303419117745)) (lf 3539327)) (node (node (lf 14966595735) (lf 139653278580836) (lf 14966595735) (lf 14966595735)) (node (lf 103367511432038939215151126) (lf 1153018271159943182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1711436586065756268) (lf 14362386518))) (node (node (node (lf 172037) (lf 138546787221548) (lf 172037) (lf 172037)) (node (lf 130853293572238) (lf 103363623280654) (lf 130853293572238) (lf 130853293572238)) (node (lf 123710025113761) (lf 140747823972378) (lf 123710025113761) (lf 123710025113761)) (lf 3227943)) (node (node (lf 1187857) (lf 8486484157588052852788) (lf 1187857) (lf 1187857)) (node (lf 9224218816401005428890) (lf 1022425978204897318) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056429) (lf 140752253747248) (lf 2056429) (lf 2056429)) (lf 3162463)) (node (node (lf 50031738707987) (lf 131948912214092) (lf 50031738707987) (lf 50031738707987)) (node (lf 6107537483) (lf 124809335472216) (lf 6107537483) (lf 6107537483)) (lf 111830139851395718072385586) (lf 139646432804871)) (node (node (lf 1319065) (lf 1080990361923141716) (lf 1319065) (lf 1319065)) (node (lf 1777753) (lf 6789077440436839301140) (lf 1777753) (lf 1777753)) (lf 1153061709118554334) (lf 117656804573268))) (node (node (node (lf 139271) (lf 1008923970718318636) (lf 139271) (lf 139271)) (node (lf 12148170899) (lf 124809334915092) (lf 12148170899) (lf 12148170899)) (node (lf 9445746397715736690848) (lf 120957017325600) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3391803)) (node (node (lf 11879456909) (lf 1080966172667117626) (lf 11879456909) (lf 11879456909)) (node (lf 4765294659) (lf 140752723509296) (lf 4765294659) (lf 4765294659)) (node (lf 7584194605) (lf 120959433932868) (lf 7584194605) (lf 7584194605)) (lf 3342697)) (node (node (lf 12550627467) (lf 1080990361923141708) (lf 12550627467) (lf 12550627467)) (node (lf 12396644407632368042000) (lf 846761401736445964) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2072821) (lf 1144013270459334708)) (node (node (lf 1026913085091496068) (lf 9371972927815693402198) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12765696389844702937114) (lf 828743702276407316) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3195139) (lf 1144034161046044762))) (node (node (node (lf 1384581) (lf 1144052852273938476) (lf 1384581) (lf 1384581)) (node (lf 101716973625493) (lf 1022424877887946778) (lf 101716973625493) (lf 101716973625493)) (node (lf 1099008066820260036) (lf 7674728330355460833316) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3342661)) (node (node (lf 46732801122323) (lf 1144016568389894202) (lf 46732801122323) (lf 46732801122323)) (node (lf 109964384813188) (lf 124809066807384) (lf 109964384813188) (lf 109964384813188)) (node (lf 1974511) (lf 140750776483902) (lf 1974511) (lf 1974511)) (lf 3449251)) (node (node (lf 12684894349) (lf 138552827412566) (lf 12684894349) (lf 12684894349)) (node (lf 14430134467) (lf 1153035863212032012) (lf 14430134467) (lf 14430134467)) (lf 16376332472) (lf 5637767175)) (node (node (lf 3825541157) (lf 9371972933313251541088) (lf 3825541157) (lf 3825541157)) (node (lf 16980353243) (lf 846767999477399574) (lf 16980353243) (lf 16980353243)) (lf 3244301) (lf 1135032459349426276)))) (node (node (node (node (lf 1597573) (lf 12482723884) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 1022424876948422668) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287299617) (lf 1153018271965249562) (lf 53332287299617) (lf 53332287299617)) (lf 3244315)) (node (node (lf 7453250302387237781643) (lf 963869282075836468) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515689) (lf 103365099675684) (lf 1515689) (lf 1515689)) (node (lf 893027) (lf 999902483181191216) (lf 893027) (lf 893027)) (lf 3490135)) (node (node (lf 5972893717) (lf 688204) (lf 5972893717) (lf 5972893717)) (node (lf 5973286981) (lf 140754334285892) (lf 5973286981) (lf 5973286981)) (node (lf 1153054011731607728) (lf 1153043564356943952) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 8926101548)) (node (node (lf 14966546575) (lf 138554572243056) (lf 14966546575) (lf 14966546575)) (node (lf 119311441748119) (lf 140750105985038) (lf 119311441748119) (lf 119311441748119)) (lf 141304224522429) (lf 15033475168))) (node (node (node (lf 1220741) (lf 14630469676) (lf 1220741) (lf 1220741)) (node (lf 7583703085) (lf 1022431474152505358) (lf 7583703085) (lf 7583703085)) (node (lf 123709890961569) (lf 1153018272367902752) (lf 123709890961569) (lf 123709890961569)) (lf 3440941)) (node (node (lf 5435957263) (lf 8412724202890844700724) (lf 5435957263) (lf 5435957263)) (node (lf 16980091067) (lf 140752723427366) (lf 16980091067) (lf 16980091067)) (node (lf 2056431) (lf 101162049585208) (lf 2056431) (lf 2056431)) (lf 3440993)) (node (node (lf 1270064576834265106) (lf 1008926169741606988) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 14698504331) (lf 124809469722718) (lf 14698504331) (lf 14698504331)) (lf 2007219) (lf 12080685108)) (node (node (lf 87650737709102135901454371) (lf 8265123247394833252438) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12691760790363645214744) (lf 7674566191972782178324) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 17249067261) (lf 139646903238740))) (node (node (node (lf 335889) (lf 1008926169741606956) (lf 335889) (lf 335889)) (node (lf 12550824099) (lf 1022413882503069718) (lf 12550824099) (lf 12550824099)) (node (lf 811075) (lf 846773497975144484) (lf 811075) (lf 811075)) (lf 3522875)) (node (node (lf 14027202705) (lf 119859250413626) (lf 14027202705) (lf 14027202705)) (node (lf 13624729795) (lf 124806918291512) (lf 13624729795) (lf 13624729795)) (node (lf 8389501005) (lf 972891881338503248) (lf 8389501005) (lf 8389501005)) (lf 3285391)) (node (node (lf 10805797005) (lf 14362001492) (lf 10805797005) (lf 10805797005)) (node (lf 132506252353681) (lf 7674638245168773726220) (lf 132506252353681) (lf 132506252353681)) (lf 16980549813) (lf 981886982408585274)) (node (node (lf 1324080283297005574) (lf 8855446081551400173658) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 122610379350219) (lf 140750106034196) (lf 122610379350219) (lf 122610379350219)) (lf 3326211) (lf 1026943869403299936))) (node (node (node (lf 1646737) (lf 8855274923874838855732) (lf 1646737) (lf 1646737)) (node (lf 9002857885867424759956) (lf 1022408385615937568) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1892455) (lf 990906278237306916) (lf 1892455) (lf 1892455)) (lf 3342663)) (node (node (lf 10182981059645284720644) (lf 8855401027962940342330) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 125357748953220) (lf 124809469460574) (lf 125357748953220) (lf 125357748953220)) (node (lf 1974385) (lf 140752387293246) (lf 1974385) (lf 1974385)) (lf 3391869)) (node (node (lf 14832279693) (lf 126458467762266) (lf 14832279693) (lf 14832279693)) (node (lf 981902380672499858) (lf 1153002877996924942) (lf 981902380672499858) (lf 981902380672499858)) (lf 1040507) (lf 123154362794060)) (node (node (lf 7046897705) (lf 9372081019704308629600) (lf 7046897705) (lf 7046897705)) (node (lf 53332690034775) (lf 936852086653059094) (lf 53332690034775) (lf 53332690034775)) (lf 3211535) (lf 1135033558861054054))))) (node (node (node (node (node (lf 90119) (lf 1135039056419192944) (lf 90119) (lf 90119)) (node (lf 12416524453) (lf 1022395190134030348) (lf 12416524453) (lf 12416524453)) (node (lf 15101321435) (lf 990900779739562006) (lf 15101321435) (lf 15101321435)) (lf 3195157)) (node (node (lf 1138699) (lf 1035926877187440692) (lf 1138699) (lf 1138699)) (node (lf 12013854871) (lf 1022424878290599968) (lf 12013854871) (lf 12013854871)) (node (lf 130857387704486) (lf 1153043561404153892) (lf 130857387704486) (lf 130857387704486)) (lf 3211601)) (node (node (lf 1252013892092182534) (lf 8855419042361449857082) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 127008023044291) (lf 17181925564) (lf 127008023044291) (lf 127008023044291)) (node (lf 13577312605488510795824) (lf 1153035866970128452) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3539325)) (node (node (lf 990895282853200020) (lf 126458870415456) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1761367) (lf 1153009475066789902) (lf 1761367) (lf 1761367)) (lf 2056411) (lf 138547525812300))) (node (node (node (lf 1597579) (lf 1080966172666970156) (lf 1597579) (lf 1597579)) (node (lf 11879637135) (lf 1022439170599796748) (lf 11879637135) (lf 11879637135)) (node (lf 123710025212113) (lf 7969876230037792391194) (lf 123710025212113) (lf 123710025212113)) (lf 3277089)) (node (node (lf 9887797121270329483268) (lf 8043744285419708792884) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34638576050203) (lf 1022435873675477028) (lf 34638576050203) (lf 34638576050203)) (node (lf 909355) (lf 891809490222497840) (lf 909355) (lf 909355)) (lf 3342681)) (node (node (lf 14563877015) (lf 15435874380) (lf 14563877015) (lf 14563877015)) (node (lf 13490512069) (lf 140752723689542) (lf 13490512069) (lf 13490512069)) (node (lf 958515) (lf 140752387375198) (lf 958515) (lf 958515)) (lf 125353251864620)) (node (node (lf 122056529363086) (lf 1135024762163740756) (lf 122056529363086) (lf 122056529363086)) (node (lf 118211661586583) (lf 1153030365788028942) (lf 118211661586583) (lf 118211661586583)) (lf 2089087) (lf 16107217008))) (node (node (node (lf 188423) (lf 17046683692) (lf 188423) (lf 188423)) (node (lf 1466419) (lf 1022405086275698708) (lf 1466419) (lf 1466419)) (node (lf 123709622460577) (lf 120957016981536) (lf 123709622460577) (lf 123709622460577)) (lf 3375413)) (node (node (lf 5436088337) (lf 9371972909123995729972) (lf 5436088337) (lf 5436088337)) (node (lf 4228325409) (lf 124806381420592) (lf 4228325409) (lf 4228325409)) (node (lf 2056363) (lf 1153035866164822072) (lf 2056363) (lf 2056363)) (lf 3391845)) (node (node (lf 1794203) (lf 1035951066443415628) (lf 1794203) (lf 1794203)) (node (lf 12249124497688531386436) (lf 17181925480) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1126034062429536434) (lf 1026919680013271092)) (node (node (lf 1351717) (lf 8412724221582542372950) (lf 1351717) (lf 1351717)) (node (lf 14564384921) (lf 1153011674492731412) (lf 14564384921) (lf 14564384921)) (lf 17249050865) (lf 1144031962157006934))) (node (node (node (lf 79791760605869320014184452) (lf 1080987063388209196) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11363716796102272647188) (lf 1022435872735952918) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1859747) (lf 990893084097576996) (lf 1859747) (lf 1859747)) (lf 3547567)) (node (node (lf 10134659219) (lf 138550948364346) (lf 10134659219) (lf 10134659219)) (node (lf 55531042021443) (lf 15235252286) (lf 55531042021443) (lf 55531042021443)) (node (lf 16980484325) (lf 122060556173406) (lf 16980484325) (lf 16980484325)) (lf 3359091)) (node (node (lf 14832328853) (lf 16912449620) (lf 14832328853) (lf 14832328853)) (node (lf 1080987069898621072) (lf 999902480765272076) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 17248985305) (lf 1080966174210916410)) (node (node (lf 1368227) (lf 9298185953719744233562) (lf 1368227) (lf 1368227)) (node (lf 120410684874907) (lf 1153029266679037972) (lf 120410684874907) (lf 120410684874907)) (lf 3178761) (lf 1135030259721961479)))) (node (node (node (node (lf 286731) (lf 1144052852273938439) (lf 286731) (lf 286731)) (node (lf 3959791659) (lf 1022405085738827788) (lf 3959791659) (lf 3959791659)) (node (lf 17114587355) (lf 999920073622405142) (lf 17114587355) (lf 17114587355)) (lf 3211543)) (node (node (lf 1812062219) (lf 117659824472116) (lf 1812062219) (lf 1812062219)) (node (lf 12349390998) (lf 124809335013408) (lf 12349390998) (lf 12349390998)) (node (lf 57731273498665) (lf 103365233934374) (lf 57731273498665) (lf 57731273498665)) (lf 3375445)) (node (node (lf 1761431) (lf 8855446063959214129210) (lf 1761431) (lf 1761431)) (node (lf 1035945575395639430) (lf 1022425980218163268) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 141303419347153) (lf 999920076843630662) (lf 141303419347153) (lf 141303419347153)) (lf 3441023)) (node (node (lf 10805797015) (lf 126459138850916) (lf 10805797015) (lf 10805797015)) (node (lf 48934106488855) (lf 1153012773601722382) (lf 48934106488855) (lf 48934106488855)) (lf 1711436586065756268) (lf 139647037456460))) (node (node (node (lf 7158066364012550996100) (lf 123151745384492) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071953479747289230) (lf 1022407284896333838) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 141302345490649) (lf 8191327230915257237530) (lf 141302345490649) (lf 141302345490649)) (lf 3178789)) (node (node (lf 148435143614470) (lf 9371909858729212428340) (lf 148435143614470) (lf 148435143614470)) (node (lf 11585104749883086422042) (lf 140754334023716) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 109412288176133264657432618) (lf 1153040263674527792) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473755)) (node (node (lf 14563942553) (lf 119852807913548) (lf 14563942553) (lf 14563942553)) (node (lf 14564270277) (lf 1022439175163199568) (lf 14564270277) (lf 14564270277)) (lf 811091) (lf 138547391594540)) (node (node (lf 6509830169) (lf 1080987063388209236) (lf 6509830169) (lf 6509830169)) (node (lf 972895731106496662) (lf 140752253468686) (lf 972895731106496662) (lf 972895731106496662)) (lf 14093884496544365527102) (lf 17046741118))) (node (node (node (lf 1237127) (lf 138546787287084) (lf 1237127) (lf 1237127)) (node (lf 1482931) (lf 124807187431444) (lf 1482931) (lf 1482931)) (node (lf 8302034753247350751392) (lf 990906277968871456) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3277113)) (node (node (lf 11879456911) (lf 981886979388571706) (lf 11879456911) (lf 11879456911)) (node (lf 175926021586976) (lf 1022435874480783408) (lf 175926021586976) (lf 175926021586976)) (node (lf 7584194661) (lf 1153043562746331192) (lf 7584194661) (lf 7584194661)) (lf 3457383)) (node (node (lf 14698373275) (lf 1035953265466703948) (lf 14698373275) (lf 14698373275)) (node (lf 62128917192781) (lf 846758103201513484) (lf 62128917192781) (lf 62128917192781)) (lf 7852564565) (lf 1080962874132037639)) (node (node (lf 88255274414891845003001860) (lf 8486529212276024311894) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1794139) (lf 1153018271562596372) (lf 1794139) (lf 1794139)) (lf 1157564759124345056) (lf 1135026961187028997))) (node (node (node (lf 1646727) (lf 1135033558256893996) (lf 1646727) (lf 1646727)) (node (lf 103915996995733) (lf 1022413882771505178) (lf 103915996995733) (lf 103915996995733)) (node (lf 107598678076773038304280612) (lf 140750106165284) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227973)) (node (node (lf 10403111059) (lf 1008908577555513402) (lf 10403111059) (lf 10403111059)) (node (lf 97926681079912863791333380) (lf 114361826566224) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523735143) (lf 17181409384) (lf 8523735143) (lf 8523735143)) (lf 3506547)) (node (node (lf 10805747853) (lf 125358687682646) (lf 10805747853) (lf 10805747853)) (node (lf 6107603027) (lf 140746884104204) (lf 6107603027) (lf 6107603027)) (lf 17181868248) (lf 1144016568994218042)) (node (node (lf 3288670247) (lf 9372081016405773746266) (lf 3288670247) (lf 3288670247)) (node (lf 9224362949183415074970) (lf 140747421319188) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293449) (lf 1035953267547095140)))) (node (node (node (node (lf 1138821) (lf 981883680853491756) (lf 1138821) (lf 1138821)) (node (lf 12550758563) (lf 1022418279878557708) (lf 12550758563) (lf 12550758563)) (node (lf 53332690018385) (lf 1153009475872096282) (lf 53332690018385) (lf 53332690018385)) (lf 3326231)) (node (node (lf 11476770955) (lf 131953475846196) (lf 11476770955) (lf 11476770955)) (node (lf 1405154423310975000) (lf 1022408385884373028) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 13282160193960348811304) (lf 8191183127821809025072) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3359063)) (node (node (lf 5972893719) (lf 9371972912422530613306) (lf 5972893719) (lf 5972893719)) (node (lf 5973286983) (lf 1022439174357893188) (lf 5973286983) (lf 5973286983)) (node (lf 1153054011731837136) (lf 8191327260602071187536) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 139646903238663)) (node (node (lf 14966595727) (lf 131956831289446) (lf 14966595727) (lf 14966595727)) (node (lf 103367511405016791359471638) (lf 7674674275065304383502) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 208915598835820) (lf 14362402902))) (node (node (node (lf 303109) (lf 139646433067052) (lf 303109) (lf 303109)) (node (lf 1450033) (lf 124807187382286) (lf 1450033) (lf 1450033)) (node (lf 141302345490593) (lf 1153011675298037792) (lf 141302345490593) (lf 141302345490593)) (lf 3309863)) (node (node (lf 1140973581) (lf 8855419039062914973748) (lf 1140973581) (lf 1140973581)) (node (lf 1126002723126591642) (lf 1022431475763118118) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1941707) (lf 1153043562209460272) (lf 1941707) (lf 1941707)) (lf 3318163)) (node (node (lf 50031738707979) (lf 139646433132620) (lf 50031738707979) (lf 50031738707979)) (node (lf 5167996939) (lf 1022439175700070488) (lf 5167996939) (lf 5167996939)) (lf 2056437) (lf 139647037456428)) (node (node (lf 1319057) (lf 1144040757645852756) (lf 1319057) (lf 1319057)) (node (lf 53332287348821) (lf 846759203250028564) (lf 53332287348821) (lf 53332287348821)) (lf 140754603163886) (lf 123154362794068))) (node (node (node (lf 204807) (lf 1080981565829988396) (lf 204807) (lf 204807)) (node (lf 1532083) (lf 124804502716436) (lf 1532083) (lf 1532083)) (node (lf 9445746396616225063072) (lf 140752253616160) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3440955)) (node (node (lf 14026940557) (lf 1144016568389828666) (lf 14026940557) (lf 14026940557)) (node (lf 97322144410151951708749891) (lf 140754334122032) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 8389501029) (lf 999906882033008708) (lf 8389501029) (lf 8389501029)) (lf 3359083)) (node (node (lf 14698111115) (lf 1144040757645852748) (lf 14698111115) (lf 14698111115)) (node (lf 12396716465226405969936) (lf 6493974566855176880140) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2007269) (lf 12483338298)) (node (node (lf 8412526037914533249156) (lf 9298194958719975735382) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12765696388194831515674) (lf 936852086518841364) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227907) (lf 1144034161180262490))) (node (node (node (lf 1646725) (lf 7896044232040197341236) (lf 1646725) (lf 1646725)) (node (lf 134702591025301) (lf 124809334964250) (lf 134702591025301) (lf 134702591025301)) (node (lf 1099008066820260004) (lf 990899681167441956) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162439)) (node (node (lf 46732801155093) (lf 8043744288718243676218) (lf 46732801155093) (lf 46732801155093)) (node (lf 1026930679425286276) (lf 14765490275) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17114718439) (lf 140751447654462) (lf 17114718439) (lf 17114718439)) (lf 3187075)) (node (node (lf 14832377997) (lf 139652339056726) (lf 14832377997) (lf 14832377997)) (node (lf 14430134419) (lf 120955675148300) (lf 14430134419) (lf 14430134419)) (lf 17181638840) (lf 117656804573260)) (node (node (lf 7046766629) (lf 9298194964217533874272) (lf 7046766629) (lf 7046766629)) (node (lf 16980386013) (lf 990888685111476246) (lf 16980386013) (lf 16980386013)) (lf 3260685) (lf 1144039658604183652)))) (node (node (node (node (lf 1138823) (lf 102260219002924) (lf 1138823) (lf 1138823)) (node (lf 11068532859376786292772) (lf 1022425976460066828) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1585320401457315920) (lf 1153022670011826202) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277083)) (node (node (lf 1155085) (lf 1026919677798547508) (lf 1155085) (lf 1155085)) (node (lf 1515673) (lf 124807187562532) (lf 1515673) (lf 1515673)) (node (lf 893003) (lf 140750106263600) (lf 893003) (lf 893003)) (lf 3178841)) (node (node (lf 3825475609) (lf 14362001484) (lf 3825475609) (lf 3825475609)) (node (lf 7047028805) (lf 1022435875957178438) (lf 7047028805) (lf 7047028805)) (node (lf 1153054011597390000) (lf 140751447851088) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 1089580)) (node (node (lf 14966513807) (lf 139654083887216) (lf 14966513807) (lf 14966513807)) (node (lf 122610110881991) (lf 936826793187852302) (lf 122610110881991) (lf 122610110881991)) (lf 9445872513900345131228) (lf 15033491552))) (node (node (node (lf 1351813) (lf 15033172012) (lf 1351813) (lf 1351813)) (node (lf 11216124826914660876304) (lf 124809334865934) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 141302345474257) (lf 990893083829141536) (lf 141302345474257) (lf 141302345474257)) (lf 3457325)) (node (node (lf 2214731789) (lf 8855446060660679245876) (lf 2214731789) (lf 2214731789)) (node (lf 16980091061) (lf 140754334040102) (lf 16980091061) (lf 16980091061)) (node (lf 1958091) (lf 140749836894264) (lf 1958091) (lf 1958091)) (lf 3473761)) (node (node (lf 1270064576834265098) (lf 1080983764853276748) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 44535388921925) (lf 15235514472) (lf 44535388921925) (lf 44535388921925)) (lf 2056419) (lf 12080701492)) (node (node (lf 11208532131) (lf 8486484176279750525014) (lf 11208532131) (lf 11208532131)) (node (lf 12691792317210438467608) (lf 990879888884105236) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 141304359002353) (lf 139646433132551))) (node (node (node (lf 598033) (lf 1080983764853276716) (lf 598033) (lf 598033)) (node (lf 12550824083) (lf 103364160151574) (lf 12550824083) (lf 12550824083)) (node (lf 811043) (lf 7231916400593078714404) (lf 811043) (lf 811043)) (lf 3350935)) (node (node (lf 1204243) (lf 123157785346106) (lf 1204243) (lf 1204243)) (node (lf 14161600707) (lf 1022424879901212728) (lf 14161600707) (lf 14161600707)) (node (lf 8389500973) (lf 120960239239248) (lf 8389500973) (lf 8389500973)) (lf 3375473)) (node (node (lf 12684894363) (lf 14630469716) (lf 12684894363) (lf 12684894363)) (node (lf 131956429430984) (lf 990888684440387596) (lf 131956429430984) (lf 131956429430984)) (lf 16443547829) (lf 1008908577555300357)) (node (node (lf 10847144904496058220550) (lf 9298167939321234718810) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 122610379350171) (lf 120956211675156) (lf 122610379350171) (lf 122610379350171)) (lf 3416479) (lf 1035951068658057312))) (node (node (node (lf 1384601) (lf 12080218164) (lf 1384601) (lf 1384601)) (node (lf 9002839869819446395028) (lf 1022413883174158368) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65427989127207) (lf 1153035864822644772) (lf 65427989127207) (lf 65427989127207)) (lf 3375437)) (node (node (lf 12147925139) (lf 9298122885732774887482) (lf 12147925139) (lf 12147925139)) (node (lf 12027664485213765386246) (lf 12617318499) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129856913489) (lf 17180721214) (lf 62129856913489) (lf 62129856913489)) (lf 3416479)) (node (node (lf 14832607381) (lf 131956025983066) (lf 14832607381) (lf 14832607381)) (node (lf 48933972254741) (lf 6124994650483552600078) (lf 48933972254741) (lf 48933972254741)) (lf 1007707) (lf 125353251864652)) (node (node (lf 11342766245) (lf 9371981942711529554020) (lf 11342766245) (lf 11342766245)) (node (lf 69825498701915) (lf 972880883672088598) (lf 69825498701915) (lf 69825498701915)) (lf 3244303) (lf 1135033558256893959))))) (node (node (node (node (node (lf 155655) (lf 1144046255673950320) (lf 155655) (lf 155655)) (node (lf 12416589993) (lf 1022398488668962828) (lf 12416589993) (lf 12416589993)) (node (lf 15101321431) (lf 990906277297782806) (lf 15101321431) (lf 15101321431)) (lf 3277077)) (node (node (lf 1006739467) (lf 1080962874132234292) (lf 1006739467) (lf 1006739467)) (node (lf 12349489318) (lf 1022425977802244128) (lf 12349489318) (lf 12349489318)) (node (lf 127008761233574) (lf 1153018272770555942) (lf 127008761233574) (lf 127008761233574)) (lf 3244369)) (node (node (lf 10256777027746147745798) (lf 9298140900131284402234) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 963880284776317062) (lf 124807723647038) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 141303419363537) (lf 140750642544708) (lf 141303419363537) (lf 141303419363537)) (lf 3359103)) (node (node (lf 990895282853200012) (lf 131956428636256) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 52232775721031) (lf 846766899428884494) (lf 52232775721031) (lf 52232775721031)) (lf 2056379) (lf 139646433067013))) (node (node (node (lf 1335443) (lf 622636) (lf 1335443) (lf 1335443)) (node (lf 16040468623) (lf 124803965845516) (lf 16040468623) (lf 16040468623)) (node (lf 141302345490653) (lf 1153029267081691162) (lf 141302345490653) (lf 141302345490653)) (lf 3326241)) (node (node (lf 79174300680324) (lf 8265105214304626065460) (lf 79174300680324) (lf 79174300680324)) (node (lf 11585104751532957909034) (lf 124809335046180) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 811083) (lf 1153030368069730352) (lf 811083) (lf 811083)) (lf 3359067)) (node (node (lf 12416393365) (lf 16107044940) (lf 12416393365) (lf 12416393365)) (node (lf 14027399367) (lf 140754334302278) (lf 14027399367) (lf 14027399367)) (lf 974947) (lf 126452763508780)) (node (node (lf 122056529330318) (lf 1144031961552699476) (lf 122056529330318) (lf 122056529330318)) (node (lf 122609976533143) (lf 1153035863346249742) (lf 122609976533143) (lf 122609976533143)) (lf 14093884496544902529118) (lf 16107233392))) (node (node (node (lf 319495) (lf 117653516222508) (lf 319495) (lf 319495)) (node (lf 3959857203) (lf 1022408384810631188) (lf 3959857203) (lf 3959857203)) (node (lf 141302345441441) (lf 140748226281504) (lf 141302345441441) (lf 141302345441441)) (lf 3424565)) (node (node (lf 5436219409) (lf 9372026952319524274228) (lf 5436219409) (lf 5436219409)) (node (lf 4228259873) (lf 1022424879364341808) (lf 4228259873) (lf 4228259873)) (node (lf 1663147) (lf 120958627938360) (lf 1663147) (lf 1663147)) (lf 3424613)) (node (node (lf 12550627475) (lf 1080987063388209228) (lf 12550627475) (lf 12550627475)) (node (lf 12249124497688531386380) (lf 846754804666581004) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 8389566565) (lf 1026919677798285319)) (node (node (lf 55528357437477) (lf 8855446079352376918102) (lf 55528357437477) (lf 55528357437477)) (node (lf 15101272265) (lf 846767999343181844) (lf 15101272265) (lf 15101272265)) (lf 17249050849) (lf 1026940570734198874))) (node (node (node (lf 1187975) (lf 1135030259721961516) (lf 1187975) (lf 1187975)) (node (lf 11363716797751741415444) (lf 124809334931478) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1876069) (lf 936852087592583204) (lf 1876069) (lf 1876069)) (lf 3490115)) (node (node (lf 10403094675) (lf 139650460008506) (lf 10403094675) (lf 10403094675)) (node (lf 55531042054213) (lf 107764756799556) (lf 55531042054213) (lf 55531042054213)) (node (lf 138554573168868) (lf 17181671612) (lf 138554573168868) (lf 138554573168868)) (lf 3391859)) (node (node (lf 12684845197) (lf 17046683732) (lf 12684845197) (lf 12684845197)) (node (lf 1080987069898621072) (lf 140750105968652) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 17248985273) (lf 1135009369739460666)) (node (node (lf 1892519) (lf 9371972930014716657754) (lf 1892519) (lf 1892519)) (node (lf 9224371956933029675210) (lf 990906277163565076) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211529) (lf 1144037459110920197)))) (node (node (node (node (lf 548875) (lf 1144052852877934716) (lf 548875) (lf 548875)) (node (lf 1400995) (lf 1022407284762116108) (lf 1400995) (lf 1400995)) (node (lf 17114587351) (lf 120956346236950) (lf 17114587351) (lf 17114587351)) (lf 3227927)) (node (node (lf 2885804043) (lf 119858847760436) (lf 2885804043) (lf 2885804043)) (node (lf 11946737814) (lf 1022439171941974048) (lf 11946737814) (lf 11946737814)) (node (lf 62129454243881) (lf 140750106181670) (lf 62129454243881) (lf 62129454243881)) (lf 3424597)) (node (node (lf 1677910037) (lf 9298167921729048674362) (lf 1677910037) (lf 1677910037)) (node (lf 1646665) (lf 1022431477776384068) (lf 1646665) (lf 1646665)) (node (lf 141303419347121) (lf 140752253927494) (lf 141303419347121) (lf 141303419347121)) (lf 3473791)) (node (node (lf 14966595739) (lf 131956697071716) (lf 14966595739) (lf 14966595739)) (node (lf 52232641372183) (lf 7674638246268285353998) (lf 52232641372183) (lf 52232641372183)) (lf 208915598884980) (lf 1089620))) (node (node (node (lf 1089541) (lf 126450682921004) (lf 1089541) (lf 1089541)) (node (lf 130853696258190) (lf 1022408384407977998) (lf 130853696258190) (lf 130853696258190)) (node (lf 123710025179297) (lf 1153040262198132762) (lf 123710025179297) (lf 123710025179297)) (lf 3162407)) (node (node (lf 1187983) (lf 8265123228703135580212) (lf 1187983) (lf 1187983)) (node (lf 1126003273486450858) (lf 103365233893414) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1958125) (lf 999920075367235632) (lf 1958125) (lf 1958125)) (lf 3490139)) (node (node (lf 14564139161) (lf 125351037141068) (lf 14564139161) (lf 14564139161)) (node (lf 14564335817) (lf 124808529248336) (lf 14564335817) (lf 14564335817)) (lf 811059) (lf 139646432804869)) (node (node (lf 6509830161) (lf 1144037459110920276) (lf 6509830161) (lf 6509830161)) (node (lf 999917878962077846) (lf 140747018665998) (lf 999917878962077846) (lf 999917878962077846)) (lf 115457101795695841518534718) (lf 17046757502))) (node (node (node (lf 1368199) (lf 139646433132588) (lf 1368199) (lf 1368199)) (node (lf 12550840499) (lf 1022424877485293588) (lf 12550840499) (lf 12550840499)) (node (lf 9445746397716005191840) (lf 1153035864554209312) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3326265)) (node (node (lf 14026940559) (lf 1008908577555447866) (lf 14026940559) (lf 14026940559)) (node (lf 175925618933792) (lf 124809335144496) (lf 175925618933792) (lf 175925618933792)) (node (lf 8389533805) (lf 14765490238) (lf 8389533805) (lf 8389533805)) (lf 3178857)) (node (node (lf 12550627475) (lf 1080989262411497548) (lf 12550627475) (lf 12550627475)) (node (lf 53331750395921) (lf 7674512144379207122956) (lf 53331750395921) (lf 53331750395921)) (lf 7852564533) (lf 1144013270325116980)) (node (node (lf 125906229469349) (lf 8855464093750886432854) (lf 125906229469349) (lf 125906229469349)) (node (lf 12765696389844703002698) (lf 7674674278363839266836) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3162371) (lf 1135026961187028999))) (node (node (node (lf 1187973) (lf 1144040757645852716) (lf 1187973) (lf 1187973)) (node (lf 103916265447589) (lf 103364428587034) (lf 103916265447589) (lf 103916265447589)) (node (lf 107598678076771388835266596) (lf 90166933307428) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260741)) (node (node (lf 7748434236364146507923) (lf 1080966172667183162) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97926681115941660810297348) (lf 124808529936464) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175194343) (lf 140750642249790) (lf 16175194343) (lf 16175194343)) (lf 3539315)) (node (node (lf 12684894357) (lf 126458199326806) (lf 12684894357) (lf 12684894357)) (node (lf 6107619411) (lf 990899679556829196) (lf 6107619411) (lf 6107619411)) (lf 17181868216) (lf 1089612)) (node (node (lf 7046766631) (lf 8486529217773582450784) (lf 7046766631) (lf 7046766631)) (node (lf 9224371956382669815962) (lf 6789122477532624715798) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326217) (lf 1035953267681312868)))) (node (node (node (node (lf 1204357) (lf 1008905279020367916) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 103363489062924) (lf 12550758539) (lf 12550758539)) (node (lf 53332690018337) (lf 846767999745835034) (lf 53332690018337) (lf 53332690018337)) (lf 3162395)) (node (node (lf 13624254603) (lf 138550545711156) (lf 13624254603) (lf 13624254603)) (node (lf 12416622745) (lf 1022413883442593828) (lf 12416622745) (lf 12416622745)) (node (lf 13282160193960214593576) (lf 1153022671488221232) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3408215)) (node (node (lf 2214797333) (lf 9372026955618059157562) (lf 2214797333) (lf 2214797333)) (node (lf 7047028807) (lf 124807723941956) (lf 7047028807) (lf 7047028807)) (node (lf 1153054011731837104) (lf 1153040265822011472) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 98964972404780)) (node (node (lf 10403111055) (lf 138553901154406) (lf 10403111055) (lf 10403111055)) (node (lf 122610110882003) (lf 1153022669206519822) (lf 122610110882003) (lf 122610110882003)) (lf 141304224719037) (lf 14630821978))) (node (node (node (lf 565253) (lf 688172) (lf 565253) (lf 565253)) (node (lf 3288703017) (lf 1022424877082640398) (lf 3288703017) (lf 3288703017)) (node (lf 123709890961617) (lf 7674638256163890004000) (lf 123709890961617) (lf 123709890961617)) (lf 3326247)) (node (node (lf 2214731791) (lf 9298140896832749518900) (lf 2214731791) (lf 2214731791)) (node (lf 12685107381) (lf 1022435873809694758) (lf 12685107381) (lf 12685107381)) (node (lf 1941675) (lf 140749300367408) (lf 1941675) (lf 1941675)) (lf 3375457)) (node (node (lf 1270046982567772170) (lf 1008923970718318668) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 6107521035) (lf 124809066119256) (lf 6107521035) (lf 6107521035)) (lf 2007267) (lf 837768495663366196)) (node (node (lf 1843361) (lf 1144046255204073556) (lf 1843361) (lf 1843361)) (node (lf 53332287332425) (lf 1153003977911222292) (lf 53332287332425) (lf 53332287332425)) (lf 140754603163870) (lf 125351037140999))) (node (node (node (lf 204805) (lf 1135024762163740716) (lf 204805) (lf 204805)) (node (lf 1466531) (lf 140752723279892) (lf 1466531) (lf 1466531)) (node (lf 827491) (lf 140748226625568) (lf 827491) (lf 827491)) (lf 3473723)) (node (node (lf 11879587985) (lf 12482936890) (lf 11879587985) (lf 11879587985)) (node (lf 13356277955) (lf 103366441852984) (lf 13356277955) (lf 13356277955)) (node (lf 7315693645) (lf 140750643232836) (lf 7315693645) (lf 7315693645)) (lf 3391851)) (node (node (lf 14698373275) (lf 1144046255204073548) (lf 14698373275) (lf 14698373275)) (node (lf 12396716473473078722576) (lf 7674566187574735667212) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 2007221) (lf 12483354682)) (node (node (lf 1026919682161262724) (lf 9371981935014948159574) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 104576584825607806998102042) (lf 972880883537870868) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3260675) (lf 1026943869269082208))) (node (node (node (lf 1253521) (lf 8043618184630142189620) (lf 1253521) (lf 1253521)) (node (lf 103915996881045) (lf 140752723329050) (lf 103915996881045) (lf 103915996881045)) (node (lf 1099004218327990436) (lf 1153029267752779812) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3227975)) (node (node (lf 10182836929063844724740) (lf 8265105217603160948794) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1026930679425286276) (lf 15235514556) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958119) (lf 122060555403326) (lf 1958119) (lf 1958119)) (lf 3219847)) (node (node (lf 14832607393) (lf 123159932829786) (lf 14832607393) (lf 14832607393)) (node (lf 14698569923) (lf 140752253452300) (lf 14698569923) (lf 14698569923)) (lf 2056315) (lf 123151745384453)) (node (node (lf 3825606697) (lf 9371981940512506298464) (lf 3825606697) (lf 3825606697)) (node (lf 138553499295962) (lf 1153018271696814102) (lf 138553499295962) (lf 138553499295962)) (lf 3326221) (lf 1144039658738401380)))) (node (node (node (node (lf 1204359) (lf 963872580610506796) (lf 1204359) (lf 1204359)) (node (lf 11068532859376786292748) (lf 1022431474018287628) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1585320401457315872) (lf 936852086921494554) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178785)) (node (node (lf 42334217707533) (lf 1080962874132299828) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622761) (lf 124805576114212) (lf 12416622761) (lf 12416622761)) (node (lf 892971) (lf 120958090723376) (lf 892971) (lf 892971)) (lf 3211609)) (node (node (lf 5972959257) (lf 14630469708) (lf 5972959257) (lf 5972959257)) (node (lf 5973352521) (lf 124809335324742) (lf 5973352521) (lf 5973352521)) (node (lf 974965) (lf 140752254074968) (lf 974965) (lf 974965)) (lf 1105964)) (node (node (lf 87971266216078) (lf 139654889193596) (lf 87971266216078) (lf 87971266216078)) (node (lf 122610110881943) (lf 120955809021966) (lf 122610110881943) (lf 122610110881943)) (lf 9445872513900345131196) (lf 15301910628))) (node (node (node (lf 1613957) (lf 15301640236) (lf 1613957) (lf 1613957)) (node (lf 16174686377) (lf 124804100063246) (lf 16174686377) (lf 16174686377)) (node (lf 123709890896033) (lf 1153022670414479392) (lf 123709890896033) (lf 123709890896033)) (lf 3506477)) (node (node (lf 3288473613) (lf 9371954894725486215220) (lf 3288473613) (lf 3288473613)) (node (lf 138551150198964) (lf 1022418282294476848) (lf 138551150198964) (lf 138551150198964)) (node (lf 1958059) (lf 990899682509619256) (lf 1958059) (lf 1958059)) (lf 3490145)) (node (node (lf 1269907) (lf 1135026961187029068) (lf 1269907) (lf 1269907)) (node (lf 44535388921869) (lf 17181728988) (lf 44535388921869) (lf 44535388921869)) (lf 1859795) (lf 981883683873701940)) (node (node (lf 11476967587) (lf 8855419057754612645974) (lf 11476967587) (lf 11476967587)) (node (lf 12691792317210304249880) (lf 1153009475469443092) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 141304359002337) (lf 139647037456468))) (node (node (node (lf 335897) (lf 1135026961187029036) (lf 335897) (lf 335897)) (node (lf 1482805) (lf 124807187447830) (lf 1482805) (lf 1482805)) (node (lf 1876195) (lf 7969786163542802956324) (lf 1876195) (lf 1876195)) (lf 3375425)) (node (node (lf 1543675923) (lf 125356808634426) (lf 1543675923) (lf 1543675923)) (node (lf 14161633475) (lf 124809335210040) (lf 14161633475) (lf 14161633475)) (node (lf 7315497005) (lf 140751448539216) (lf 7315497005) (lf 7315497005)) (lf 3408241)) (node (node (lf 14832378011) (lf 15033172052) (lf 14832378011) (lf 14832378011)) (node (lf 123159329702032) (lf 1153018271025725452) (lf 123159329702032) (lf 123159329702032)) (lf 8523800679) (lf 1026922978548154426)) (node (node (lf 1324114368224616454) (lf 9371954915616207143002) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 121510733439179) (lf 81370840285204) (lf 121510733439179) (lf 121510733439179)) (lf 3514795) (lf 1080987063388209157))) (node (node (node (lf 1646745) (lf 98961684267060) (lf 1646745) (lf 1646745)) (node (lf 12416606375) (lf 103364831240224) (lf 12416606375) (lf 12416606375)) (node (lf 57731273252903) (lf 1153040262869221412) (lf 57731273252903) (lf 57731273252903)) (lf 3457357)) (node (node (lf 12147957909) (lf 9371909862027747311674) (lf 12147957909) (lf 12147957909)) (node (lf 12027736542807803314182) (lf 15235252328) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129454063665) (lf 7674737355146901635140) (lf 62129454063665) (lf 62129454063665)) (lf 3441021)) (node (node (lf 14832607373) (lf 138553095848026) (lf 14832607373) (lf 14832607373)) (node (lf 12544308436063486623812) (lf 1153003977508569102) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1007675) (lf 125351037075463)) (node (node (lf 11879653543) (lf 9372026978707803340900) (lf 11879653543) (lf 11879653543)) (node (lf 69825498701911) (lf 140750106050582) (lf 69825498701911) (lf 69825498701911)) (lf 3260687) (lf 1135033558995271782))))) (node (node (node (node (node (lf 548871) (lf 1144046255808168048) (lf 548871) (lf 548871)) (node (lf 828759099802173604) (lf 1022399588180606988) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 17114603743) (lf 1153035863883120662) (lf 17114603743) (lf 17114603743)) (lf 3326229)) (node (node (lf 1812045835) (lf 1144013269854945332) (lf 1812045835) (lf 1812045835)) (node (lf 12349489302) (lf 1022431475360464928) (lf 12349489302) (lf 12349489302)) (node (lf 1071983720075411622) (lf 936852087726800934) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3260753)) (node (node (lf 1253527) (lf 9371927876426256826426) (lf 1253527) (lf 1253527)) (node (lf 1035937878814244998) (lf 15234564158) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 141303419363505) (lf 936857581124190278) (lf 141303419363505) (lf 141303419363505)) (lf 3383707)) (node (node (lf 990895282450497676) (lf 138553498501216) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 65427317923927) (lf 1153011674090078222) (lf 65427317923927) (lf 65427317923927)) (lf 2072701) (lf 139646903238732))) (node (node (node (lf 1597587) (lf 5637767212) (lf 1597587) (lf 1597587)) (node (lf 96768433111182) (lf 140752723214348) (lf 96768433111182) (lf 96768433111182)) (node (lf 123710025212065) (lf 990906277566218266) (lf 123710025212065) (lf 123710025212065)) (lf 3359011)) (node (node (lf 1171471) (lf 8855401024664405458996) (lf 1171471) (lf 1171471)) (node (lf 11585104751532957909018) (lf 124805576458276) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 811051) (lf 990906279042613296) (lf 811051) (lf 811051)) (lf 3391835)) (node (node (lf 14563877013) (lf 16912449612) (lf 14563877013) (lf 14563877013)) (node (lf 14564270279) (lf 1022435876628267088) (lf 14564270279) (lf 14564270279)) (lf 974931) (lf 131950321729580)) (node (node (lf 122056126677134) (lf 1035947767908483156) (lf 122056126677134) (lf 122056126677134)) (node (lf 999917878962176198) (lf 8191327224318187470862) (lf 999917878962176198) (lf 999917878962176198)) (lf 14093884496544902529086) (lf 16912523388))) (node (node (node (lf 581639) (lf 123151745450028) (lf 581639) (lf 581639)) (node (lf 3557187619) (lf 1022413882368851988) (lf 3557187619) (lf 3557187619)) (node (lf 141302345375905) (lf 990899680899006496) (lf 141302345375905) (lf 141302345375905)) (lf 3473717)) (node (node (lf 9731956877) (lf 9372080995515052818484) (lf 9731956877) (lf 9731956877)) (node (lf 3825606689) (lf 1022425978875985968) (lf 3825606689) (lf 3825606689)) (node (lf 9224444023323630321834) (lf 140752253812792) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457381)) (node (node (lf 12550627467) (lf 1135030259721961548) (lf 12550627467) (lf 12550627467)) (node (lf 12249124496039062568972) (lf 1152999579327774732) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 8389566549) (lf 1035926877187244039)) (node (node (lf 55528894308389) (lf 9298167937122211463254) (lf 55528894308389) (lf 55528894308389)) (node (lf 15101272217) (lf 6789194534027151147028) (lf 15101272217) (lf 15101272217)) (lf 141304224686305) (lf 1026940570868416602))) (node (node (node (lf 1253511) (lf 1144037459110920236) (lf 1253511) (lf 1253511)) (node (lf 101716973740181) (lf 1022439171270885398) (lf 101716973740181) (lf 101716973740181)) (node (lf 57731139018789) (lf 999902482375884836) (lf 57731139018789) (lf 57731139018789)) (lf 3178821)) (node (node (lf 12013707411) (lf 963872580610719802) (lf 12013707411) (lf 12013707411)) (node (lf 55531042086981) (lf 124807724630084) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584211047) (lf 122058408001630) (lf 7584211047) (lf 7584211047)) (lf 3424627)) (node (node (lf 14832328845) (lf 119861129461846) (lf 14832328845) (lf 14832328845)) (node (lf 1728595) (lf 936825693676224524) (lf 1728595) (lf 1728595)) (lf 16443449529) (lf 1144016568860000314)) (node (node (lf 1384489) (lf 9371981937213971415130) (lf 1384489) (lf 1384489)) (node (lf 9224371956933029675162) (lf 1153035863748902932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227913) (lf 1144037459580928096)))) (node (node (node (node (lf 548883) (lf 98961147199532) (lf 548883) (lf 548883)) (node (lf 1532075) (lf 1022408384273760268) (lf 1532075) (lf 1532075)) (node (lf 1144037465621479638) (lf 140752253534230) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3277079)) (node (node (lf 9597722763) (lf 123157382692916) (lf 9597722763) (lf 9597722763)) (node (lf 1515577) (lf 124805308022816) (lf 1515577) (lf 1515577)) (node (lf 62129454227497) (lf 140748628934694) (lf 62129454227497) (lf 62129454227497)) (lf 3473749)) (node (node (lf 2214797335) (lf 9371954898024021098554) (lf 2214797335) (lf 2214797335)) (node (lf 4899528773) (lf 1022435875822960708) (lf 4899528773) (lf 4899528773)) (node (lf 132507057660081) (lf 140750776762438) (lf 132507057660081) (lf 132507057660081)) (lf 3506559)) (node (node (lf 10805764239) (lf 138553766936676) (lf 10805764239) (lf 10805764239)) (node (lf 103367511432038939215151174) (lf 990888684574605326) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 208915598884972) (lf 1106004))) (node (node (node (lf 106501) (lf 131948912148524) (lf 106501) (lf 106501)) (node (lf 130853696225422) (lf 1022413881966198798) (lf 130853696225422) (lf 130853696225422)) (node (lf 141302345490641) (lf 120956614672410) (lf 141302345490641) (lf 141302345490641)) (lf 3211559)) (node (node (lf 1171595) (lf 8412697181293080428596) (lf 1171595) (lf 1171595)) (node (lf 1126003273486450842) (lf 1022424878693253158) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1941731) (lf 120958091067440) (lf 1941731) (lf 1941731)) (lf 3539291)) (node (node (lf 1269787) (lf 126450682986572) (lf 1269787) (lf 1269787)) (node (lf 972891882211819716) (lf 140752723771472) (lf 972891882211819716) (lf 972891882211819716)) (lf 679987) (lf 139646903238700)) (node (node (lf 1297089471455625232) (lf 1144039658134208596) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 999917328870719638) (lf 5903633724897170210836) (lf 999917328870719638) (lf 999917328870719638)) (lf 141304358887647) (lf 117653516222471))) (node (node (node (lf 1630343) (lf 981902372551442476) (lf 1630343) (lf 1630343)) (node (lf 12148170915) (lf 1022435872601735188) (lf 12148170915) (lf 12148170915)) (node (lf 9445746397716005126304) (lf 1153040262600785952) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3359035)) (node (node (lf 10805715085) (lf 1026922976333365306) (lf 10805715085) (lf 10805715085)) (node (lf 1597507) (lf 124806381764656) (lf 1597507) (lf 1597507)) (node (lf 7584194637) (lf 17181409342) (lf 7584194637) (lf 7584194637)) (lf 3309929)) (node (node (lf 14698111123) (lf 1144039658134208588) (lf 14698111123) (lf 14698111123)) (node (lf 62127843418129) (lf 846759202713157644) (lf 62127843418129) (lf 62127843418129)) (lf 7852433461) (lf 1144013269854748679)) (node (node (lf 810740302977712260) (lf 9298185951520720978006) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12765696389844703002650) (lf 990893083023835156) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3187075) (lf 1135026961925505114))) (node (node (node (lf 1253509) (lf 1144046255204073516) (lf 1253509) (lf 1253509)) (node (lf 103916265447573) (lf 124807187480602) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705543946405) (lf 140748494716964) (lf 134705543946405) (lf 134705543946405)) (lf 3293509)) (node (node (lf 1220629) (lf 1135009369000935482) (lf 1220629) (lf 1220629)) (node (lf 97926681115943860034904068) (lf 118759873077336) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 17114734831) (lf 120959567183934) (lf 17114734831) (lf 17114734831)) (lf 3252619)) (node (node (lf 14832378005) (lf 131955757547606) (lf 14832378005) (lf 14832378005)) (node (lf 14698602707) (lf 990906276626694156) (lf 14698602707) (lf 14698602707)) (lf 140753864687800) (lf 1105996)) (node (node (lf 3288670245) (lf 8855464099248444571744) (lf 3288670245) (lf 3288670245)) (node (lf 15101305051) (lf 1153011674626949142) (lf 15101305051) (lf 15101305051)) (lf 3195149) (lf 1080989263820882020)))) (node (node (node (node (lf 1335429) (lf 1080962874132037676) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 124807187365900) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332689952801) (lf 990888685379911706) (lf 53332689952801) (lf 53332689952801)) (lf 3195163)) (node (node (lf 10403045515) (lf 139650057355316) (lf 10403045515) (lf 10403045515)) (node (lf 1515701) (lf 1022418281489170468) (lf 1515701) (lf 1515701)) (node (lf 909421) (lf 120958896963632) (lf 909421) (lf 909421)) (lf 3424599)) (node (node (lf 3825410069) (lf 9372080998813587701818) (lf 3825410069) (lf 3825410069)) (node (lf 5436416069) (lf 140752723673156) (lf 5436416069) (lf 5436416069)) (node (lf 1085498367919390896) (lf 140752254009424) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 102263507337260)) (node (node (lf 14966546583) (lf 139653412798566) (lf 14966546583) (lf 14966546583)) (node (lf 119311441748167) (lf 936852086116188174) (lf 119311441748167) (lf 119311441748167)) (lf 141304224653501) (lf 14630838362))) (node (node (node (lf 1155205) (lf 14362001452) (lf 1155205) (lf 1155205)) (node (lf 3288702993) (lf 1022425976594284558) (lf 3288702993) (lf 3288702993)) (node (lf 141302345474265) (lf 990888685782564896) (lf 141302345474265) (lf 141302345474265)) (lf 3375405)) (node (node (lf 3288473615) (lf 9371927873127721943092) (lf 3288473615) (lf 3288473615)) (node (lf 139100906021045) (lf 124805710676006) (lf 139100906021045) (lf 139100906021045)) (node (lf 1958115) (lf 140750106329144) (lf 1958115) (lf 1958115)) (lf 3408225)) (node (node (lf 1270064574753816586) (lf 1035945568885194828) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 14698504387) (lf 140752723837016) (lf 14698504387) (lf 14698504387)) (lf 2007251) (lf 98961147199495)) (node (node (lf 2617548835) (lf 1144052852273938516) (lf 2617548835) (lf 2617548835)) (node (lf 103971162662587912732344344) (lf 6789122476433113088020) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 140204511707358) (lf 138547525812308))) (node (node (node (lf 204817) (lf 1144031961552699436) (lf 204817) (lf 204817)) (node (lf 1466515) (lf 1022405086409916438) (lf 1466515) (lf 1466515)) (node (lf 843875) (lf 846768000416923684) (lf 843875) (lf 843875)) (lf 3506491)) (node (node (lf 14027071633) (lf 117660227125306) (lf 14027071633) (lf 14027071633)) (node (lf 14161584323) (lf 124807187726392) (lf 14161584323) (lf 14161584323)) (node (lf 7315693613) (lf 140750777450566) (lf 7315693613) (lf 7315693613)) (lf 3457387)) (node (node (lf 10805797013) (lf 1144052852273938508) (lf 10805797013) (lf 10805797013)) (node (lf 132506252353737) (lf 990879888347234316) (lf 132506252353737) (lf 132506252353737)) (lf 16980549861) (lf 102263641767994)) (node (node (lf 1026919682362613892) (lf 8412724223781565628506) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 122610379350227) (lf 120958896734228) (lf 122610379350227) (lf 122610379350227)) (lf 3293443) (lf 1026943867054456839))) (node (node (node (lf 1384593) (lf 8264979113515059462196) (lf 1384593) (lf 1384593)) (node (lf 9002857885867424759972) (lf 1022407286104293408) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003074083391570215076) (lf 1153030367264423972) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260743)) (node (node (lf 10182981044251920580612) (lf 8412679170193105797178) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 125357547602052) (lf 122058407960670) (lf 125357547602052) (lf 125357547602052)) (node (lf 2089199) (lf 17181671486) (lf 2089199) (lf 2089199)) (lf 3375485)) (node (node (lf 12684796045) (lf 125358956118106) (lf 12684796045) (lf 12684796045)) (node (lf 14698569875) (lf 140746884448268) (lf 14698569875) (lf 14698569875)) (lf 1024123) (lf 123151745384455)) (node (node (lf 7046832169) (lf 9372026976508780085344) (lf 7046832169) (lf 7046832169)) (node (lf 1826911) (lf 990893083158052886) (lf 1826911) (lf 1826911)) (lf 3162383) (lf 1080990363332509798)))) (node (node (node (node (lf 1335431) (lf 981886979388424236) (lf 1335431) (lf 1335431)) (node (lf 11068532857727317475340) (lf 1022435872064864268) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1585320401457250336) (lf 140750106083354) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211553)) (node (node (lf 9887652990688889487364) (lf 1135006070466052148) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1531963) (lf 1022424878559035428) (lf 1531963) (lf 1531963)) (node (lf 909411) (lf 140749300023344) (lf 909411) (lf 909411)) (lf 3227993)) (node (node (lf 10268893333) (lf 15033172044) (lf 10268893333) (lf 10268893333)) (node (lf 7047094345) (lf 1022439174492110918) (lf 7047094345) (lf 7047094345)) (node (lf 958563) (lf 140752388325470) (lf 958563) (lf 958563)) (lf 119855693643820)) (node (node (lf 999887088542466190) (lf 1026938369496236116) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 119311441649815) (lf 140747018321934) (lf 119311441649815) (lf 119311441649815)) (lf 9445872513900345000124) (lf 15436128358))) (node (node (node (lf 1105927) (lf 16107044908) (lf 1105927) (lf 1105927)) (node (lf 16174686353) (lf 140752723230734) (lf 16174686353) (lf 16174686353)) (node (lf 141302345474209) (lf 120958896832544) (lf 141302345474209) (lf 141302345474209)) (lf 3522861)) (node (node (lf 5435957261) (lf 8486529193584326639668) (lf 5435957261) (lf 5435957261)) (node (lf 8523341883) (lf 103365904982064) (lf 8523341883) (lf 8523341883)) (node (lf 1859787) (lf 990906279579484216) (lf 1859787) (lf 1859787)) (lf 3514795)) (node (node (lf 1269899) (lf 1144034160575987788) (lf 1269899) (lf 1269899)) (node (lf 59928820162629) (lf 140752723886174) (lf 59928820162629) (lf 59928820162629)) (lf 1859763) (lf 1008905279020367877)) (node (node (lf 12013838499) (lf 9298140915524447191126) (lf 12013838499) (lf 12013838499)) (node (lf 15101272279) (lf 6493992585651732906004) (lf 15101272279) (lf 15101272279)) (lf 17249067249) (lf 1008923970718318597))) (node (node (node (lf 598041) (lf 1144034160575987756) (lf 598041) (lf 598041)) (node (lf 31339638464533) (lf 1022424877619511318) (lf 31339638464533) (lf 31339638464533)) (node (lf 1892579) (lf 990888686051000356) (lf 1892579) (lf 1892579)) (lf 3408193)) (node (node (lf 1812111379) (lf 126456320278586) (lf 1812111379) (lf 1812111379)) (node (lf 8338874188302428700867) (lf 124806918635576) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177957) (lf 120960776110168) (lf 16175177957) (lf 16175177957)) (lf 3457393)) (node (node (lf 10403094669) (lf 15435874388) (lf 10403094669) (lf 10403094669)) (node (lf 131955422724240) (lf 7674674273965792755724) (lf 131955422724240) (lf 131955422724240)) (lf 8523800663) (lf 1035930177937129530)) (node (node (lf 1384615) (lf 8486529214475047567450) (lf 1384615) (lf 1384615)) (node (lf 121510733439131) (lf 140747420975124) (lf 121510733439131) (lf 121510733439131)) (lf 3547567) (lf 1080987063388209159))) (node (node (node (lf 1646761) (lf 981883680853688372) (lf 1646761) (lf 1646761)) (node (lf 12416606359) (lf 124807187529760) (lf 12416606359) (lf 12416606359)) (node (lf 108203214782563297027211302) (lf 120957285761060) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3490125)) (node (node (lf 810731505810817156) (lf 8265123232001670463546) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 98531217821732469624815622) (lf 17181409379) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13577312605488510992464) (lf 891820485338775620) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3473789)) (node (node (lf 846764701211852940) (lf 139652607492186) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12544308436063486623764) (lf 6493974567954688507918) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2072827) (lf 126452763508812)) (node (node (lf 12416524455) (lf 9372081021903331885156) (lf 12416524455) (lf 12416524455)) (node (lf 69825364451415) (lf 120956345892886) (lf 69825364451415) (lf 69825364451415)) (lf 3326223) (lf 1144040758115811430))))))
set_option maxRecDepth 524288 in
private def p22642 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11c2709ce13130d38561d683a905b60c1a709c3fb12f93846193832b05bd383e14c80809c1b0a642b64dff80d2007c0e947058096013414646598cb2198c6ff464f8aee1c122f0c5e10c9d380e3218261051e15b26bdc54509a6162e2bb858a8e6b37e47078d7b1c061cd415e8e0c9c1f380c2618df909e216cc3a64e0384ba130c6bd82bd09e200f46f685b31c061fcc3ae8e0d857e333a701c03b1c0631ac66781c9057e1c5a705c26104363826323863b8dc218ea701c03b1c061cba703cc6b17b2097c65b4d7b841e130c6bd4e058c2a04d22c6c5770b19380e0e48c6a9aef13b428a47058b1635dc3824e0187fe16926f0c37b1bc137e62aa8df89bff1c446d24dfd84c21b1e36386e10c8d35ee1298d7a9bf71b1437886389bf300e401d824b052e09ea6fbc1c915352ade0f48ab69bb7376c03140a380c6376c0514df585ce31d2277c4ef0b6537ce27684829b6b10346da4df19aa61972352c6a50e0e1ad420d467b8cf60d0a6f7c3bf0ad537b622e855308e137ae37086c68b9f01042e740ab808202aa2f3c6ef0bce018a312c689035e196c3124de986aa2c2658480629bcf1b1437886fc9bcb04840404abb95760eea6f1c69b0c131bcc3044533825214ca372c6fb0dca14c22f4c5e900c52aae0d78aab0c1937866f080f70d3a180e37a86029bc30c641de4ddf80c6027c6edc75f0bc92d0e06e810492cf259c1fc83fb12e5259e4c483ff12d117be1fe8966827704ec2f74b258a9a1b9e37886e70a611a7e377869e963318742fbc6f30bed2aee34f8aab8dde18823fec6830ebf1bd42f74575825614ce06a80808987130c6ef853b097214cc28a85130ada376c10280d90aea1d7c0408d5f009e120c55d87fc8aeb15d43afc03b007a2d0c5558467163115d606c85330ada08141198ddb0102357c25c853b0906013c2a284d30a6615b414785810aea161455d875f10020afc16486bd0b152aee5a18abb08fa2c926efc4b90a66144c6eec32d0ad5130e2618b029bb714cc2b5812d0ad9130e29984c30ad937662f786f50c15373e170837c8f8f1f1c3e2808085f300f417c45e98bd203dc36c86049613179c37786848987373c25c85330a2a144c2b580d9065a04b42c082051baa161458484c3057e1d72261c4c30972357c0408dd7809208c26eac7f30fea02026e7c5851b9e0af26e9c0cd0101374609680809b9f14ec2aa856d04da11ca6e6c20b0551372e278822c9ab734d42a38d5a9b93160c1f484bb0b6d371e2c084f70b65371632c86630d5d1a5e37886969b8703640404dc18cc61962365c6e10d951c16382864f0b4f15e42d38529054936fe35b841c9b7b0db41fc83cc9b7703641b2807f048136e62ae84eb0b4936de25f853d07d5367e2c28d2b056234b412c825b1b3d185637986149ae735cc0314d2b8b0a131410982151a5519260d782930c421bbc3244107820e02022f0c5e10c6d164627485908daf13a42d244ab8dae12aa6dac4ef0b6136ce27882289b3b16142a0825904b636741f642b38b0a0acc1f346f98b0a0fbc0a583e907ce1314159c5410565176e2ed86f89b2315ec19884d91b21357610784c68b2315ec35385911ab936c60a082ae8b231a942d285e10a3a16426ccc7070d4935762bd83d1079e12846cc45ab8af216aa35ec6f90df6197a353c5770e0a1c242f085db0dee1a9c6ae45dd8bba1af21c8c3b307210abe2c28253055d36be2c282b29b5b16140aa8d949b57042c1464da989b216226d3c637043916262bc85891b0636962bc855d09d6169a23fc45708fd368e26c85938a8e164a369c5e10da612aa356c5dd0d59368637d86a69b3f0ce46cec3370055366e2d2836186c21a9a280c2390a01366629385a49b2f1184231802a9b2b0dbc20483ec9b271bfc33ec6e10cf9173e2e785f70151364638485db0d4e1c142f086f70b1214841e64d8f89d236362bc85a69b1708e42814d8988ba155c27184729b0f083c1164d8582160a1a6c1cd770e0936062a083ae9aff0dbc2048d7d82160eba2d2c5790b4919ee35287070cf535ee0a082b29af31a946bbc7070ded35d607180fe9ae71b642f44d71807607ec0dd81d29adf180c09dc6f50c3d04e61b783e681d304ec004813881cf03a407385429adb09341564d6b84960a1a6b4c3950a85359e0dd81d1039e156c13c4d65837607426b1c55504f10bce22e846105e5358601b80a49abf01340ff808098ab315427e8c4c8ce71bcc33945918dee16426aec3cf07a214846adc49b0b2135662bf84e30aae167203ac0750791355e0a78153005535561b7858307da0cdc1834d538e0e193a6a8cd4708350d862ed870886b70d6c03c83609a9f042c0d34d299a520fb269dc4550a9a135c69d4d4d82160ea26a5c45d08e1198630686ef0bf5177e2ef86609a930cac2b54d479a621ad26a2c58f093a0a926a1c54909b6162a69ec5791a8519462bc8d3d0bc21bdc69c86510bb61c246a1c5a90b56147424b858a9a730a9c2918d389a831c2469fc6fb0ca134f62bc864f0e0a0a9c29485a89a7707242364d39855212742c54d378af21a9435385e10bb61bdc3848589092e169236ac4ab0e121bec36a4d358af60dac1e64d3385aa0c8c2a982f49a631c1c3824d2f89b6163a696c3eb0a820ac2695c3eb1a530dd41bb802a9a4f117c27a81e5090d349603a807b0481) (q (ReplayFast.packedGroup 6 0x3b4e0548ed30bf118660708137020a183430c4ed38ebe02822d3cd311aa6169a32fc65f0cba34fc69885a69da314fc1444ecf8afa149425586550e1a169a292c5250a5a3b366c68ecb9a820a92764c20103a53b1e10181d09d8b043c75c80e11d8717ec30681049bd30c7420c80c31bd13b060478d609d7f14a41524ebd81c2040a75dc0b7016a30d275cc08b01512dfe06180b916fd2f06018803500662f0224ac5e50d62125275bc3730751351e076802a883f16ac6a3841e9d6b094c7524eb386d20dfa758c0f51d5f180c3054ead841e39fa755c1f31ae53aa62a38e3e9d4f13547404ea5841e36ba751c331068d3a862a8856a9d3f094c1564e9d83ca0a3274dc4d90b1d3a6629384a107990ab610782ac9d2f0a5c7464e958e1e1c0469e4e938a3a162a748c2530a853a3e1d8856a9d131554744446b839215342354e8d8496358a745c5470b193a2614b856e9d0f092c14b82769d0b07241304e7589b239d2741c36b079d3a06173846c9cff0ad46b64e7d849a38a46b6455b8ab6352a156cdaf02d20ab273dc08f005539e626c8d449cef09341584e7589b620ba739c3311249126624c858a9a1717b437b439186d20e424d0c36d06d626822d2c49f0b49302e605838b1a1539c612682789cdf151c6ad8d790de939b60a58d9e96132c241a94e5f86d6397a732c5470abe0ecc732841c9a6f152469b4e6b8a8639a616b82f09a6f34dc1e6849b0942399e2c58d830b49397e2a386ef1a6e0f343848e5e9ccb1adc35a85db1a62398e2c584970b49398669883cd1cbf12842d24e5d9b06162a72dc1bf039d396616a83049caf13541d9854b06d23956173837d0686394e33e868e9ca31ab43878db89c9f36841e6444987e61122726c4e30aae166a725c6e50e1138de2718e369c930b9c5a14dbf87661bbc6df4e478bca18cc0ec4e4583da179a721c245054d1c1e26a870696872d0c37a4e418e12368437a4e3f89b6162a377cda10bb61bba71ec2e707660da42a5837c9c7717442fc4e39820a18242ec4e378aae352a71ac2b91c670fcc2cf4e318966166a701c3310d9d37362348dbd86fa36d634886c89acf0fc42cd4d5b89b2162a6aacd790b1934e626c8d391a8b35e42c54d3986da34be19883cc9a5b08040eb4d298aa215b25a1c37d0d1a1aa2383c2e708d11bee35683cc8deb0cc469a46f38a9a380a051c02f01451bc62bb8d448ddf15dc6ad46ed8b0634a2375c03b1acd1ba62bb8d3888e3117423846e3809e3552370c5851a591b7e0218b428db316046da4533840a14ca368c57d1b991b3e2bd8dbc8d8715dc69746bf81a20902154c57d055111a622a846881eb00c407a41cb8066072a175c03505d50ba601a82e885db00d4176409f805e027a050c02f0141041602181048207010c08140a9808202a20edc04503b5076602281d881f300c407c42ef806a0bba0eec04503b903de01880f685fb011c17e42ff808e0bfa17dc04705f50c0602383008b5315e42d446938df61b0a2f6c7070bd917ae38385ea8d0f1c1c34945d58db21752336c6d90cd917ce36c85f28bfb1b642fe46778db21a1a33ac6d90ced174e37785d28cd71bbc33546318dde18c2306c6ef0c19198e37786748c7f198c31f42d38d7e0b4a34cc6bf0d311a4635f86908cff1afc33f44ab8dc212aa362c6e10dbd06e637881b88c8b1bc4322468d8de21a32338c6f10d89196e32d86708d67196c36846a38cb61a8a344c65b0d1119e632d86788d631acc36746418d661902319c6b30c65174637a85d08cd31bd433446178dea185a2e6c6f30b99199637986b08c5b1bcc31645318dda14c2314c6eb0a61189e37485308bdb1b8c29842d38cca0b4a0dcc629037117ae31381b880c717b403145e58bd6018a2f1c5e500c517662f180628023176400845d58baa00422ebc5d70021174e2e980108ba3174400842a58afa0a92153c57d054d0aae2be82aa8b1f15dc2c745ad8af216b21e8c57b07a10f562bd83d4879b15ec1e643cf8af60f3a1e9c57b07a511ae22a846a88db115423642d9809e0b62708c4611c2113be2c084ee898715fc2614d75807235d26cac5831b2904e62c181389adb16146b64d6583f63592717c0d31ac10c2602783088617013c1854307809e0c1a182c04f060916d62c085b48b6716042d945b18b0216c22dbc5810b6d074601d81d087d3160c1f443e78b060f9a1f6c58307d90f962c183e487d7160c1f5459f8afe167a0e0c46303810b7e23082de890f117c24340ff807203fa239c45d08e511d622e8474890b117c242448388be120a240c45f0901073e01d81ce83af00ec0eb41d38076074a0eac03b03a90bc601e82f085ef00f417b42f5807a0bd2156c58505590ac62c282b09a8715dc6a1447788ba11da2d0c57f0b4116762bf859c8b3715fc2cd4e1b8aee386a6ffc03b1bfd38b626f8dec9b6f160c6db42f3807a0bca699c03d1a6517362e680109c57150c0768e249c53130410a82130a860dce1b883730055389e6208cdd08323382712c4c11c49378608c80351bc1389625f80991b2d388e6208cb7058e326a052c1890306024405242d985b20c1a710c5350ad537ce22f81e51be5387e2a9856a9c3b135c0e4821a9c3715ec2bc89ea9c2b385402783ac9c3315742af89d29a9b10146a64e0f8536383a70bc98707fa25c2238c5531a92) (ReplayFast.packedGroup 6 0x6ba3a2c8f30e8914961eb8d9e893f127c2924dbf87f236fa5a1c36b168539262a58e488dd707ec3754f87822e3e1a7f3c0b91d713f9605c80a89f1f0c6c7c74f8b82263e2a7f1c11501ed3b4e0598ed28373116c0dc45eb88b617aa169c45905a53f7e0688fde9e0304947804ef3852e3bca75dc4df1e3939d610081d09acb02e475d4b7f818a2dfa36fc4cd1ce91b5608686de8d7f081435f43a380820e8a179c32b05e5130e25884c284a300ec6b2424f88ae1b546d241b384a2093a0d8c1b3036202027f0cd5305493b3624b849d1d9937461028dd09fbf08041204fdd8402073a2adc1cf0ab607427edc07f00f213c4120400d85f600340544fd9877e0eb22e7c61d0012173a7ebc0d706c9093e127802a9fab0b547bc4fd3819a0d727e8c4d906620d0a0a3c147028b05146cb4fcf88c2117c29e83a7045f0c941834227845e12f41134fcd88ae139c3694fcb8aa2167a5d0c4e317413f2638885aa9f8f37ac2364fc587d606341f24fc3826e18543004edf81ba3b7a7cac31705a23e62774c10d1dd1198e3318f949f831d7c7cb4fbf9e7e12427dec08501660282139c44304e53eee0db81d89d8b02d47624fb9864e02027dbc419035d37166e28d2e9f6b159c073413b827602827d9cd730d420eea7d8c67306013ebe6b98623035d3eb627c835a9f570cac1784ddb810e02fc6ed8fa09f5304147d3c64105fd3b761dc8edd0d3935d66ba81ae9f4b0b5419182f09f470cac1e44fa1817e0d040504f97810e0282331c6850d06198c3af8f971f3f0c4417d4f67821e2aac0824edf821a3b7c7b34f9d810a02cc05444ef8b7e13ba7cdc32706093e661c682fa9f2f00340504ef9808e3be200ac015003a0202009c013003602027cac31106a109ce1968f2e84cf03fc13382730a853b8608a8ee0812b024c04a84c6993307ec64c4f9380ee01fc6b0802305e117a601885e89f2300c408c831d0bd13e3e168847d05f9169e15f820b0b4d3e3616b82f6844b088411284c69f170e2c0824f8981a602546b04f8781be097c07a4f858066044c02183211d553e0e08780e11556040a03ac07900e93e060f481b703953dfe10184729db7043476d40018cea35cc00082fa9efb06bc6b780f69cb30c8c72c4f7b806a0c646b94f7986520bc2571c2c315c53dde1628ac09eeb2b041638ad69ee7025c6cb4f71852e074a595c04b16553b46025804d1da13dbe05780989edb04f47b64b2b8a7a01ac027806506ca0eac2078b2b0f353db609f8d969ed702d451c4a43948604645444f69821a3d9e06e81029ecb14fc1468705021238927abc53f031e0a3255bcf57162a0c5c5964a9395262adc5534a4f823a04545274f6381763d86043809e9d9311742318ec89ebf064c1184f5d95da10645784f5b85ce2b9a549c1f303da2a4a7acc03500662a7a7abc31f06362c3250ec0bb01862872599c27103a52a365958a89151a104c5434b2b96662c9c20a8b2a9667106420b8b329eab183c0824f5381be37827a8cb2909fa2b327a7c0b31ae504ee09d81ae83a7117423181d29e9b354c3214f4b88ce2a0a7a4c10f02093d1e023804314c13d1629e845f08c20c1c1d54f4395163d0659484191661373626a82e71b990f3e1fc836d079d3cfe35885e49e7b2cdc597841915213cee2448b409e7314fc1434f37831e0a1a79acadf058e2b3a799ca9708ce2b6a798ca8b15ba0b1c5664ddd81a60d92699c0d306b9054e29a8ddc829f054c0a78d9683a7080c0e94b1f8b46259c4ba4a67963e2ccc1c58a669743155c2d048f387fe0fec47a474591e60ff447f43a380862df41d18555008a2e2c1408b950746011c5d1811f16f234cc2a98ba11ae21d145d64f2f81ae0d725c3c555023d1d165c3825f08ce1d121d1c0451716011c5d18a41147e0a0c2a183a305b60c2c02281e517150e8e1d185429aeb187c30180f4823f047c6ba4c998376073a5b1cb6318ce086464c450f8aca150a284c50f0a12131a0d3c04b0092069a796c1551b3a055410a8dae9b3b15046ce4215898a084c10a86ec88d30b9c23441d78406075a795c02503a5146e2fe861a8a33146c256851887c315041eb83e11a5636ba794cd7907a536761f683391b393c9e1b783a69c03157c7004d9f87c2367a6d6cdad02aa13146d74e918b0a3a42792cd311b7116ee2dd859c9e47122427385009e43363425182a49e3f08e410d450189a2140278ec4ed0a253c6e6f586aa88d311a41a18f198cfe1b226a4cd4905f13c5e27482bf1d9d37c66f882c89e2b092c2a14f1384720b22788c20b05493c3e1fd8db88d271a4c36e4f0d84a203ec13c4f0b852e35aa784c127079139f62c28e7c8bff19e42ff4f0789ea08a2782cf050bb11896061862506a13bee18782d101ee3bec1744f058c12040a781c02f017e1762780c27101fd190633c861284771794320823a8beb0ba432d85f49dff03641b24efd80fe01ec1e44efb8cb6181a691c4fd1a453be618a85e69def133477ac5490b153bce12582849de3042c6c0cd811b553bbe27a81e509053bb62ac85a09dd70e6c1e44ec1818e3b02774c0dd01ed3b9e0df81d29dcb10d41e44ee38aa611ca13fc27f0a853b8606f80f69dbf182c76ec60301ed3b6e06e80f70c02182436f4ed983b618ae316862a9daf06dc0ed4ed3810a3b4a76ac75f0bf13abe07a8eaf0209))) (q (ReplayFast.packedGroup 6 0x15446b350a987fa157c36b50a787f6366a852c3fb0b561bbc3844c4f8aa2166a624ccab17960dec6504bbd9892313c1bd8bbc99770b1465d4f6f841e3dba851c70705ce1992850c0ff02fd17562ea861b0269427e0e18d889abb03742f445858b0a3572740c54b1d01425618d9042a0430fbc810507f8b0641fa753c54b1d4d11fe2ae847e828b13040a247078a961c1a235c4d708d51b861f882b902960ac429c90950dc137f626b846b039237f284ec1150bd10f9e1f9814308060f9a84dc32d06b9156615d8558a1330fcc726455987e61562729ce53068d0e4e02380430725425e1b5836913813c662718f188bc31784152509589661682849c2e11c6d3abe0868eaea123050c0cf4eaf81ba3aba847c4070b6941761f8905ca11b379c2c5459f8696133c28144ff89d213fa2acc5590b3d24861a58920a1170d2c43d5089809601240cf43d59b821c4432b86ad06da0ffc2d684a107a938c61fd8d2e827b04f401548c19c9a166c27088c087d30d0481643e787ce0fa429b8e30a10f13d4241502388aa0b9c811508587de4172841c13f015e068a840cecd1cb941fe22f901ea0f7007483d507d899a162a83dc06701fd41e62748984a0ef012c024819c9a97352c7d28d269b5b0dac1b489b89b3b05542048d9d1b5939f62ac82b71cf941d66fd8e1c9e9b091410581c905563d341315073804e00947fe4eed85763bb2838c4d1099e20aa837cd530d8141b62ac82bb0b3941ae1088230a0d3150480d833707d9419e37e868d06fd41960a4833907d911fe275847ea0c709148264d0b848a342c77a506185ee0cba82fc36f021610241d4501b84aa406a82ec1430271416e05a81ae8ca30afc32850598b4e18da09cc40902710f961f2816907d9415e6a98f7c849f13ac1274e419c8216a26cdcd9b0de9415617c83290a25414e35686f4a0a30554752449f8af2127a6c5c4d11b15409e1ff8e5e9e4336dc81383ea8a63052c75a44a78ca6129a24fc49f0a621b9c6e084a78e163c8224fc4a7093d35762788d5ca093338466a837b17b1409e1ba8377204e131a81fc32905f13ac606e810d1d61406615c8db099b333642cc8d109ff30cac17c4ff586ce3a8a78cc03d007611da724c40d2025390e1b58e488543172415047d187de100c1f38541036a40fc0d38f1905091af6346837c84a7049407f414584a63fd40a8870502890d3e25f854285430a842e0899a85430a84151c2a307de4062151c3ef0286100c1f38541036a40fc14b828520023c62150c2a10b8224a2150c5c10d7a41247fc85c1069e390c2a384cd0b161bdc37e9051036a3664151900f0fa61f4477789e705420efc80e8d4d027e15041b981e31b55414626685771f9a3bbc4cb4e43836a151c266858b0dee354c37e8897048a390c097901d1dde25cc324d04d132d0d3e7fc90490b820d3c32486bd866225fa324c24b052e36147798547099a162c37b86fd054207944cb42a19b3213342bb8fcd05460a84807904d13810d3e12e8ff90a8e41242089051099a162c38185df0dfe1b1431d867d041608e435e8f1f05960d3c08d81f10c9141462e08842a09f06cc2a1504d8a8e15dc825c369202914b6253852d05490d4618f8350a0933fdc2e088e4a08f155414b8570a08b0684648504388ce0baa820c4030df140fe01b803903010d4605f8351014140f629b8570a0770c7c2f3503982860fa26e7c3b11b9d21b6434848910d940de11c8842a06b14e42b8503385920b2c18f81f90186046c7d75031809a013c2434c9d825e40723fec61702690d1619883448343068464e43518ffa0d42789c1bb05111af671f86bd1e250d3e1a780bb0a0612841a2502f81522c6658c81aea05b021c05d813aa0570b041638c429d633ac40814d7581be04546ba4d6f9ade06ba814c031006a0e0280ac4572029175e31985d6838309540e05027842208340154db59b6a11b27fcc5c51ff14096173854b08aa0cc42678deb0cfa12ac38384fb06853a1e2aa8e869e33078c7f94ea381de0dfa0d0c2c3186d041e0d181a1015a041a332cf191d4510063328400a0470df4314c6910c5140860a1840307cd407e1b78542a03b101408581a0a037095c01542a987a612a41545019836a100c0a190189be337c47be50198342068c08f90179d82060280ac5610dcd404e27b85b6867b0cf42814b61997e0d045b0501181a2358210ac2151b3a0ac2805c54b05ce402c807c36b06620f4a76ac09f1daa3e72806c5ed0d81402e78d846c814b062406880a49ffb352c7fe82f0a013154c6938fa508e93efe18f8fbea00f049c07f5005809e0c0c0154f2384023fea349c4cb09123c8c349846a9e0f0794783500386d60f4a800c04b009206927ffc0d904810ace15984c507d1375e0268dd69ffb01fc0e78472843b134410e46e58af60dac3724ffb819609027fcc5c113393fde0a08eb49feb094c6d74e4f9c020db41ff8e4f0e1135b61078d6c838308340f181c09fe7100c1f78ff19fe2355c1f383e906ee0ce40154ff186ea0cdc1f24fef89963fb42f08f7c9fdb07241058f1e9fc31bdc2518fe09fd7050c1f6463f8c7e1c0a7f4c5730886146272ece5d1b193df61228f10849f15e41274663817e198a76ec1191db9099e09282668003011c0004f67822a3df26f4c11d1bd138a62c28e289b3f03847b348f3821e) (q (ReplayFast.packedGroup 6 0x191437f8deb03922a8c550846d04c2099420c82491bc121a622e89f1118621a42a48e3f0e06177c1668f5d028a0af256fc4b7095e144c0a980d91c1d231e29a845d1012203429f8adf118e0a5c5968db71e6e39c413d4f3782da3c360bd8f309b6f2034404853515be231c59682970a7e43ec13d8f3901c605dc29a8adf118e20344048b2d052e14fc87d827b02c236168808e24966b3d2c53b4b2d852e14d429f845d08c609dc73a853f0a6a09e487e8f371e1a05ac0ab8e2495bf117412e8b2d166a074c56f4d479eba29fa59ac5350ae22cd412e8ec908ba2b7e56f8a9a966b2024406813d096e12bc28b832d21fa04ac79b80d721e20202596cb2d10120512596c25d05792b7e4ff81c910e12b4623184611b6d04f656f8297027a14d45678ad10ad60a8422e845f13652b462b48d8516812b3e22e899090db09141304801848a17b209ecadf052e351c22e845f1e762b7c56882970b96351c25b84c108c61184400806d00ca2b3c43680cb04620a040ce813f02792b3e032806d00f214cc06b8b2d069620cc22e845f12a6253c349888690db21b46a348019a8e2b7c56885cb0532090414d8297051e117422f846308c2406459a8dd5002a004c8828f7500562b3c2448800966b351c56885cb166a21b65678f6510d92c1e523837b15892b3e5678a8f058a2c1a7b2c239158216645664b359a8e2b442e58adf0ad22cd48848f64966b2cd487a8acaa21312bc29a817102e61682882c45d08be37547ba81b10ea21ccc34988009eeb1d9c397874d047243ca7b2cadf15a215a414b8d4700e63dd4140818b031e3d927bac53d08ba117c7ba8b2d064a0eac4d983b310ae27544e8869311552cb65968ac921eb08e44364f75869624a279dc9f113ea22f4349886695a3351c22e845f15a227c479d89f495a32b7c6a38b41053221b411c8ad10d7e09040658a2701b228fc5978ed386963b4a6c2cf711552119c1798b1695bf14d42b691050a6a15c42e28adf035236147ba85991e6136de6ab8db69b0b14fc6c2828500ea07f41204adf9a8e14d42b88f5b220a171456f82f30a7e117487a910d14ee2a0c23389f1050a07f412080d922122a1a87acd4715be21b411c90f490db117422f886ca1eb12dc26090f514f52b7e8858adf151e443425b910f898208b2886c53f01aa09040ef828495bf2b7c1618b06a21744048858f378a7e3cda885cf35151d44261a5894ea20f13f456851058a6a15b42e5910385422592880c53f04460a1287fc1fb050943f67ba8a7ea1f711742318e74a1f312dc26090f59e72063c1164f519ea22cea7adc53f08ba39c612882849a8f351c48a8f5b118a43d487d84c10a7e12bc29a90f9056e0ac473881630b4143d687a8f5b84ba3d6c0e990fd08ba27f443781c915513d6e6a3891521f643e412e845d13fa118c43781d503920ae454d4d479a8e43ec7ad90fda1f2097422e89fd08c621bc0ea81c91536166455245e18416091416382c30bc238727adcd47118a3d6c87d82bb21f143ee29a856ca1f3172c87bc2a113693d6e22e89fd0a6a351c2b889b505e63d6c4aa4d479a8e43d614b88c49a8f11744fe828f1a8e08cc43790f3848a153410581c91c3a38241304f73954a119c5884df788ba118417b4d479bee0a3c22e89fd100e201425b853d098214fc2318461052e3dc4462854d048a21bc10581c9152a09843218d531efa0aac162812f045208b453b8281015e05b46a34df7852e11744fe81d3118a37dc4374ad981d63dca540cad915860b1c54050f1896e13040ef822aa1df0a842e550ed865a0d8a750c3bf1d41374e1968dd2936722844d9884d136a1a4c4d750eb809e012c1b783aea1d336e446f50e780d6019c1e444f389e640c24dec9bd07fa0ffc4ec49bd938a0fec4de50e58096013c1d750e38f4a1e8c0154e3b9c7602a2817c085205d43861628cce9f73013c7dc50238a96408a5ebccd117ae0dec66f50df8e1234fc86ec2bf1ef90f562af83d4a0ff0c941af46e38dc641fc6ca833920d1436e1928308a09f15542c184bf0672413a1a7c583069e0fb286cc3690abe127a2d6c55d0b59435e0858e9ca1ab368c6f38ea6a1a71bfc765cdeb08d5193e10582bf0c9e434c2918ecaa1a7363428e864ea1a3138483650cf8d5a1c3c3578dc1217d084e12c82131b5d433610c8a0a88e7165c2394091812200aa80fc583203d420629785270a423f8615f8ecd21023f842c550cb8aaa00ec01c827aa193259c4bf50c5a18a1c1a371d05f1afe0c9c37150c787fa235a72ec2bf1cb943166f38da2a187087c05e821a9cc3366473050c19aa634c485fc2bf1d7d42f626985929d670ecc75942178952085a75fc5ab0b52128c75f50bb8816404a85ccd7b0dfa1a3437f867d06d60b9c7378fd108260df2255c369095519ee1b582e7070112ae1d9837c89270cc41b584d505ce15e422a90b10dea390c35586a91bd619f4255868d0e0e0d1c1a184eb070207cc18f80bf0232124a332c2e70cca3a9a265c4cb05ce0cc437a834b0cf5409e2af9026a16f13a42d5508da11a1c1a85ad00f1af2368a23fc047008a11fa859c2bf1b1a3cfe6c18e8a842f085c1a344939e7e124a640c1c9196234b464050b18dea3c6c75350af864e0c2274acd911d2a16a435685271c6142b606a8240a133171484c50ab89d2393a6b3c4e10b86) (ReplayFast.packedGroup 6 0x1174231825d142508ee02180ab15b6045c0188605156e35ca0f5c0ab15b608ec3028279153e3e1c0f58a708123118c2308037012109e60558adb022e08ec30280ef0a7e14d4557825d04f203d406f8f3314e108ee04f8acf013e2c3411d80ab15b6045c01885351ae6011c5858ae30062027c586823b01562b6c08b8d73008e2a04585423b861a0c7418882cd161d027e05580ef0a7e14d404f827b21f62b1456d82c11609027e04f823b1505074e30085f7016a3ae204fc7ff14e2037c0558adb022e29dc07a86010c2a12dc04f8f3903a6440451a8191021616dc045813712ce2c4a04fcaaf153e1ffc53880df01562b6c08b8a7701ea18142f98ac51572286410c809e955f117423181d4813f021c05e809e94ef02ac56d845d08c6284e12f81d5153d1ffe11d8ec7150508ee0558adf15b507ae7998ae683a7111c58b40ab95ce3ccc05581d3162902ae3ff8a831b6e29c406f80ab0c06284c07a41d39b6e1d7c53881eb143208ec56287ff150602ac0e98a13823209cc587423b817a36147b041d38ffe2a0c12e81d3153e08ec0558a7103d628645968db70ebe00c450980b3146a088c7ab4a1383e63d840e48a6909f2125211dc0ab0ffe2a0c06b8a7103d628646db875f00b63d846c28ac5040a08ea3ffca7103d628640558db70ebe3d8c6c28ac5040a036411dc2410a222c5a0f5ca7101be2cb46db860315722a0c08a80f504ba074c54f823b03d607cc58a423b88be11841868b15062a29da0f5c0ab14e2037c6db86031506045407a825d15ce07ac56286bf0a22284c3ff41eb9506045453880310182179c2fd8f2700622a0c08a80c10bce188401b80ef0a7a14fc23184610092023c01580ed03362c4c0d78415162e15a458740ab806202ac5578045159e2c1c56281eb157a2a0c08a8b0d1c1a2adc2f385fb047636145738a1902ca3b045388f279d7228d255ecb07158a36dc567875f157a36147b08a711d8f05745884d8588ba118c10c8ec7153d2a8e06f8aa2960f02ac5578acf1e4e2adc6c28a83022a2c1a799c16916212c1e54f81e9160d3c9e102845d08c607426c2cae702ea2c42567cb0d017e030c56740ab956e2c3405580c501722b141118a34815702ac1408a5f021a2cb40188d730c1e3da2055cd850c1e17f47938ac5044602ac51a4f2788ba07bc54f8d7104da2b9a6dbc60b1b0a36da786c3830da9391e2fc8f9c9c1b13f458a4de98a2229a2117c45f08c208ba6dbcdb7155d375605f85e29b6f36dc0f68b149b6f18bc7b88fbb153d36161408f6914bd2cd602281ed0bc52cb60228043155e0a0452f4b238b3605d42ce4b07808a2a7c7ac81b71c8d2b8e1938570859b0b345854adf85862c12567ca83157b286455cc17115cd2a8e08a80f4953b2b8c56b4a97a1a635ea04bc03908c6118404b80e500552a3e2e1851494f32a1453c847d151d29ae5358b40952b09b40e94a8188be11841834a77860e2c2a535cab908fa2c8a534c2051ffd1dae5a08b1708ce2aa23b3cb35151d054e5838aca827b11ac8378f7c805b00b409e85350b8615b4534802d027a14d42e184af0b3a0ae414d813d005a170c25784b70a26054c22e85351c1a03646ea8a6b052e0a3c119876b15be1d9c879874c8ed71dac3a84a6b827a00b42e1872f0e662b7a534c02d027a170c25784b70a29284e25785350b3a05f42cd48c7954228341a08a9e8fff0594156476ba1e61daa103ca1715ce0d04576402d805a081c3ff8297057a2bf23ffc53f1d6a1c143ff872f028d1ffe29f87051d6a081c260845d1d3e39fc0a381d30e9a1fcc0e48aa48e6b282c53d821914ed081e39a87ff21fa081c0be8f30855b3ad415e4207840e14fc29a87350ffe284c13d90fd057a29a415688c714f60b0c5404a698e5e0512509cf0d21f9231e16390cd14ed21a65348a6b043228223ffc02d15fa081c768853f0a6a1ffc15e90cb04f6058407d81771b091ffe768802d0982117475a8e7f028e20243a687f30f0e1524269908d0f711cd610387350ffe056c75a47ff8a7e14d415e816d04f51cd60168afc8e272b34552821914410ab655e8a970432284a103c207027a12dc25790fb0a2d081e24582ad040d122e29a8570840f04f40168a8f0a6a15b42888f34805b00b47ad8206855b00ec1968ed10a7e035c09590ff0101081e09e8535005a15b4156851121f2122a0efc1df040d122e09e8535005a15b41568511159e15c41798f33166a0b1c54a846715890ab629a802d0ae23ce409182ad096e12bc09e85171da2122c0fe823f0f560202245c53f05090b3622f8461073e0c22156c02d0a6a15c4567807f0656117423181d11e660b342338b11160a0ab457342cd95362a7455282ad82ea0b0c59a402d918e2b3c6bd82cd095e04f425b802d0a2a15a42e48acf118e117c230830705590b3656788c71af604f425b84af005a145c19285150ad217244638acf055b25944c489290dfa1a342a290b905ce12ac4bf897304931024793402d84660a3c463813d09f21174257845f055a092401e802d0e261cd43f987ff0ad214442458d7b0e061ee43c385df05ce0b345878de916190ab629f870484930a5c7b8813d118e2b7c2e485690a2208cc14788691af614fc38185df049222f415682cc84931c0c2ef854509a614fc166824910ce0ab67ae8f4104cb0ab415e42498dfa)))) (q (q (ReplayFast.packedGroup 6 0xb343bd8477059a1fc426485510f1a0c24037806d00e201cc26e80370b8611ac2ce82b907e21d743e3836b09ca0fcc3ea44e587f6433c71844c9899213843bd8037861201b401b803d00e209043f784e90472140c1a587d50b8a32841a08b5c88ef00ec01e874d0ea6154c27284768ea7350c37b8d31061201bc036807100e61d4a3a6cd430dee34c4184806f00da00f403880731c5a004c6f9874c89cb161c01d803d003213923cfc4e90a011e766a18de71a75124e2a584928f33010c533479580263bbc6dc87f68f230cc4727476d8a4e1b5a3a9c0131dde1d366dc87ea8e5f115459246e186823ef2221c421086e16c2184c3091b8e404c85d85b907ee1e343ca87a71cde1db2184c30908861fcc6fc874d0f721cbc0e486e10e5e01b401d80710b86090440287530f0f08e462f46e188861fcc3a681c90dc11d4e40284430fe601b401d803d00e60fcc3c383650fce0b9c1a58c708dc3110c3f9803b007a37d43c34475841e1b82184cdf90e9a202439782cd0fe6072426d87b90a9e162c37f8deb1d021e1a166c03b007a00662a98474802f02140598ed48027004c166878d0101004e166808100320fdc8098013002e3bbc1838d7f0f560c243ca401787ee0efc00b471b8a96373225dc307075d11ae2e18c4e86130fec3cc401782160ea470a85411d39005683a846a80270b34040876d059a02040098015061212ec3c88eef07ee404c3d58443002e006401e879f0f4e1c6c71690e28e37151c2348da30dfa41341219051057e1d4a25dc3f720261e543c883ff0f550c2616680810f220fdc80982cd01023bbc3d58019061200f41b4879f0f3a0b9c2a584bb0f46122467f83851b9912ee3ce82e707fa1e6438d803b007a37e42e48739039231d223ec2e71a7511a626685888887155c78c44338cb23df21dbc5c51d410b361fb9013059a1eb2117c04d009608ba1b1c04d0092131425d8230859b0fdc16681a70f260ffc0a18796859b013c026804b07ee3602117c5410519054e066907e829b053412d8ea4821300bc0208f4e812f1354234405180a2004404b810902fa29fa084c0111515025e028817302e22bd202bc03708c6118416640518022015c04f82e100a202f404b8109011e07ac1178ac714f62964565838b159a05bc523815301ba3bec04e884484770dec76f422f845e042404b8de91c4108be04b848a811f14f404783aa812f025c084c051017e02f456480b31472088c29f828c812f025c02880bd01660cb4084823b145e08bc095853d03260eda11dc051016602c404b810904760cb4540423b84760d8c1118a3302ea28ea1b1cf57147a28dc23e8a2c84770cb411d8362876f0ebc1e4423b813e117422f822315be28f401d823a86c70cb41b185111eae28fa11dc7eb08ce28aa084c32d012e014405e8011016229ec1b185111521025e0288011012e042422184351515042605f8011150e1114597409780a202fc008853d012e0eac1d4822f08662a1a04bc0510022042404b83b70476295c21e8a64876f2a2421e8b308477104405e80b30022015c02d809f08ba117c11d8a2914f62a1411182d1071629e417f8937139619cc173869b076d08ee223843d1679025e02880bf0022025a084c051017e00440f58097836a2a1a047c3251e8901465108011141605d450b401180b6027c05d80b51422023c50e8a0304462894507822f14360b4423e8011140e025c50480e100a2042417f86411e9104261178a1b07060e341c58a23143e10a41968f0880a3023c05d8011140e016c50e80b5140628441118a0f144a08bc50d847d00a2027c168804901622814041838b143e0cb456d4097813e08bc50d82d1012e06645028a23071a020e7d386d4802302ec0478a11143a289405a8a030446283c1178a1b08fa01440248ad90021014604f845d08be00ec3f584671419004600880390476023c05d80b5015e280a008c0bb011e282450880b51406088c5078a1d144a08bc50d847d0092027c22e845f21f6283423380110fd604246cb4011811e02ec50880b51406088c5078a0d036e027c50e8a25140a037c1178a1b05a2014401a8083002219e47c7408f811e3b04538408f811e284429a848b1bd215aa047c0b5011e08bc51b809f142228f4231845d1cea28ac23380370162117c1968ae315be28b423e87ed15b52b8e196809f016a023c1178a37142228f4231845d1cea28ac23380370162117c0258123010207f4516847d1315016602d80590d62124256fc04d15b7374479c408f811e02c46b04ac385a20bea508c0c114222b340be8f7715852b3e1888d72958b0c546b94abd8cc23da255ccfc10bc52ac654182811e8d2abe06f85e8953f002c0ec423b809608ea508c0c101762842531c11d021e298a541c047008a2ac253bcb191d7129c60618f6a94cf04346ae438186d20e0204fcdf7013d29865a09107165d297e33086d4886710cc59745ef8bde2c7a526ca67149a0e141c48a60949b2c6c1c68a6281d7012c0758090946b04143098a198d460eea509c0bb1b3d1ffe29e804b009e0eaa166c0491cf509e62888efe8477038c6cb409f813e2c4204bc049012d07ae22f846121b5027e04f8a4d02f62b9a055c75f1ec1027e04f80ab15b607d40f88ac521f62a7a04fc09f01562b6c08b81eb14be037413c80f5159e08ea13cc0ab15b6) (q (ReplayFast.packedGroup 6 0x2652582c41107960fd45828b07960e01ba582c70f160e1c045858b0d07f642dc1b585ab09420f346d890cf16092c361fd90b71331040608083909617429424b8592960f0fec38790b70cae2c2c5838ebf11c12c2e1fd870f0b5a195c75f8b071be6237a583c41107960ae41fa4b0580de23822d6c4eb0b592b9e10584e90472416410e47fd8ffa17e2571c3311e52356a4cbc3f72026265a07ec0fd04f519863308f9c812b02546b0499787f6265c1fd841112ce1eb40858d2703ca13d474e830314ce02bc83545d7808a175c3f945e18a9a07242f090f310da0b1482b864295bf137c28b46f1857e36343848d3f0bb6163429186f0959300d45648cd0958f00bc01a8331099e394c5634adb87e600e256cc5c1211d2b460739006959f16e46e34acb8416091401780330062437415f86550ca618ec322821f04c614747664ac9805e00d40188b6d02ee2f82563c36b20512b0e1318e09043d004e0098f6c9577004c6e94ab980262b620a2c0130289051e0098146951f004c5684a858026413a0d8c01303612a060098fb88dc7004c3714a79802639b2538c0131e590856009821494cf004c80d4a5980263672523c01320d128fe0098e7c947b004c7904a3b80264012052c0130149041e00981069473004c7f84a2f80263fca0d9c013036528b60098dd09457004c6ab414f8026053a1f0c01307c114960098524944b004c75b437380260dca511c0131c51287e0098e2a943b004c7124a1b8026383a2bac0130ae914ce00985329423004c69546ed80261bb2504c0131abd00ae009802a8103004c0404a0796ca08646354a058b02150a501c1bb1cea156c26f8fde9367004c1968dc2926f152c85c47c7808e1f1a27fc31d09fd127620890c8842f127410b480987f63a523bfc0470efd0dc6179837082a305447b7467b8a9619ea402c4d52145199626a86649007135480547f987fa39923eac10d0fa91fde1878ac28fe707a47dd42778aaa09da3f8c54d1e991f460a187d08fdf134478f47ed8af640920d0d02b03411fae2e48fe88fcf3f9420b8b188fab037407a47c781862b3a284c0d320223e2412080930a111f161a087388f77043406e838d001a3d5227fc41309fd1ee662082c3196d1eae2ed8d3f048a3bd424e82a48f4f157c7f045a18aa216823d1c065003635823cecb5718960d04623479589c63bb23c6c6f51e361c1a13dc55504f51e061c68d9e8eff0c54392477b805e2ae23b0c0b514ed00362fe867500191d7601780bf0bc91d4e10182711e563c023a6c32b05e20b5c1334371824e0cac1e48fb504ce0dc4178474385320a1213cc32d04f11ce605d8f968e570c5c18f8cfe846726bc1228015041626bc0e484d70e561ce4323863b04363fb411989b509c213c45474739848a26bc2a6825d04c20a3c2a88eef0ada170c4d9472b935e135c4db87bb1dea04f610582450392153426b86ff0dfa1bdc6f5863b0c8a354c69d821b218621b413182ab063607d408b8aae802b153410580151bfa0b0409e47278e4e31141608c3c8e4f0b1c65d42e986320ba2392c0331d551c8e08981048e3f0d2c46d47038cae3704356870307a61c6624d858e8e2b004c38a47178026036438acdd10ad91bce27a848319324022372c4df1dc513fe08c83890776378c36a44c98026012c6f244818a8e3514801447782d232c2235cf7d0392354c37943098a9a3a12166c5510b8a38ca039cabb035d01c615c806f89c215442e1859c80db13b4240403d9b0641f201dc2e70f3900de38686c509fd00662e190d0802737e401b8715061201bc036807100e6004c01e82410e4e11dc38b82bf048a42dc3848d3f054a082400c8f070e490066038806f00da01cc0098037007a1c9c18484770e2e0afc85b870900320b34395803b0f1a152c22a855d08d511de01b82cd20321caa01ec037059a1cac01d878d0032152c22a8309007a37cc38487250aba11ac74f871688d71c5412286e507e21c7a166c019006e35ec37b8d31007a0c24037806d00e201cc1208727002636e485b8725057e11dc38b403d861201bc036807100e60b3201dc0370f1a0c24037806d00e201cc01d803d0e32368c37b8d31059b004c6f98db90e4900f600c8037007600f439384891dde1c9201ec78d218a1c6201dceef006e1c9401b803b061200dc00c878d00de01b40388073002636e43868deb0e4e1224383871880771cac01cc4e108d500de00c878d061201bc036807100e61ce40e48037002637cc01c803b0ff236e43868deb1d4e1e0201dcdf3039201c4037806d00e6004c3c683091a86435437b8d311b721dfa01cc78d061201bc01c803b007a01cc2bf85510b8613842358c7517862aa464182e505c60dec07980f118fa10841e4838307360e746b48c7717de090c7d48f250de500de39c8019039200dc037806d00e201cc009878d059a3aa440183091dde1fdc6dc90df20321d8223bc20f1e0d0b36184806f00da01c403986f71a621e5201bc78d0612168c0368039007600f403884f9047209046308c5b18b22efc1bd8c5f18ba166421b85ca803300ec01e803700321d0a01bc037059a1c8a01bc03b007a006418480370dba34fc86e84770fe215443ae84c90faa171471a44c988ee1fc418480370dba34fc86e875d099211d43e244c9806e1b746d0878d06120dac718877a806f) (ReplayFast.packedGroup 6 0x2ec431245f599222e3c5e48ca7195e010475c80310be92f366638cb1058233da5e3cd191a4632ca42bcc5f10ae219a49ccbc7179924d64a4893907fe24d260bcc17184d2fde08d810f17ed305e60b84fd185d2f3e08a8bce905b13e462c892118a212247f78bb910592dde682834116ed341e21a835a976b04540878bb49823187460882bc98ff04b41e44bb7865a37725a3c0b501762d1a1bcc72b1f5e31fc5db42d785ae0de2608c29f1c09287e29a853f0a7a287a5c0cc1117ea13f46034b7f96fe2e022ebc1b70bad34062b680e704cd33f61fa8c4a995b01a438a4ca396ba2ddc27e8b7097d72f2c5f584fd17cd31e60938fab05f239a40138b1704d603fa625cc4b1a2d318e2a88c5585762b42625ccb109fa34825aac5510f4703443d187148127024c6e345af98f2318c5f2458181961c52215cc55187109a61348e5a801f003c6564093a02610ac03a8093031a13e477e82410ad216e427c807521da050c625422d87b60fd2049c40b085601d477e8093045a13e412085b90ad243b4625422d89f209042b1842b21da16040b781911ea23c2c5684093885616e42d7822d01263b046514093885616e45aa842b0b5e16e4116807509f23bf41208093030108b603a84f91dfa09040c8819308160fd467e80939ac2024c1164cfd830e361c78582bc9807010c6014cb982860fd2651cb55030131fe3958c7f1f5d2ec6188831f1945003e163800f176232fa636cc17195a1d845c74c4b87ea06860d08b7a9763105c3954b5588160fd20d0c1a116aa32fa5bdcb7b18950a161008ee71ae20a12490c92113012ebe5d88bae83bf0a2c64c8cbb03be0202290c52118d931fe18d831519f92d9e00b8b66978f045408d8bc696ab2d548224bcd822a046c5e64b5589fa2d52631c25f197d2abe08a8aae97db3b241008e5b0a852d4e13e910f0a851d9e5a98766976f341c1878d00975f2fb45d78111176d3146845888e96ab0b141638cb896a703045a9476796a6031405e8b548e6b1d9c39a883c986f318c0f881f918fd2dee61b84fd18a11f1e0218b7a8e57030c0d786210c46179c3e3872a96ff03045bf4b8197022dfa5d8c11517612e060628b8097a308e400b41bf837e07542318542978f2f1c27e8bd096f701140208b7a98fb31f44a04c6398c607cc6624dd3809a07f40404dd181be3e421d5c34b0edd0e9e1d383aa8ab712d4106855a9987330c1618cf2971b030c5c64bed822e04540868bec969b01245a64dcd98322d743e28ca08e033b4c3804c35986a346c18a8d08986b0c7c1888d0e96b3155414e857096a72d4c05d80c316b12d4e5a980bf186917d62fa85fa9763046c0878bb0995b32b420b8ca69acb01240638080971b02d45d24b7f9aca2dfc5c64d939b263f426e1cc9518720b0c64f4dbd89ea40c25c0c0b7170135be10c8c5c81f304546b780f8958b011c56240a38472028a455c5f50be1229645288aa9993182478683c8897313e42e544b18b0212e4258857f0a2e172a660c3171bb5324e19383c8972717dc7ce4b5f82462a022fac1f920750e9e0cb83a6801f324c66084fd199100266f0837b0012003c2fa4b2396be005c5c945b38b7215442d984ad1645281e5038c9a9b6f133c33e9093068536762a48da89b2f157c1fe85a89577012455d4d85864207e47d94d8386223e626c0c0e1063a28d26bfc1f90062045c77c45ff9fce17fc17e4d6981a6357e194835c9abb03747a44d5782560f22685c5771a151e9e12285490f4d35460e48e1d1bf63a9a6a2c3b321520ff46a84d3d87b60672695c3ff0de9166e257859a98bf168c42b8c5f10b1215e42b83fb07fa213a42bc85f07f2215a67fc41918512ee61a5883a91fb23f41fc8906969b032c0404b4997722d340618b48977302fc05d8bb89977012c026828a99071ad420e4c7d8912250a63bccd5207e337235ec3b10d7931c66a890b6837f06fc0ea446b848a11aa62fc3ff10a1229645283fb07fa228a452c8ad07fe2292455c8bd116e0fe445548c38a96153c46146c786121b1c69d4c5d88ce20f262dc22319193166470871f8e3e2322618cc19185213f46184c4783922db2119c8a1109a08cc4784c45974a3e745b84c3d832a05fa3a7c4b5095a375a3a3c74708fe1d3a5eec435213512764b3849c8bdf0fec41d449d8bde12744ee452197ba097c65c449588ce0c6c24a449b893614841e64bef9de609445df4be18aaa0a5c2b64bc3848a0a92542c33715092efe125829704f50056122801496db0dac19882e71d4e42c45ab86c9082619fc1a14b5785ce36f4753433d89d2082c11c82bf0b4e2b9c76786db06792cb62a7824521b100f601e90a8964b0914397494793b634bc4a3426d84da073a51ac11314692c7e05f8f968beb3e841a085f49633038409b4b1788ba154c2a14b15892e0fec8294b1387f6125c2d485ab0d5a3a62588ce8f1c852c3e1258276961b049c7d14701816640ba2d6c5530ad9125e1fd870f216e1c0424b85ad160f3bbc4c947018e1e1c041fd8d3c960b0c947e94497892e0fec38785ad1be6265224bc039160a2c1c24b4b0b8aa235dc78e90310ad61c5e1968716960b2c141fd870f216e2582153c52f054d125e1fd870f216e1c0458585a90b56147424b858b1be62662585c3fb0e1e16ac387870107f6125c5858e930b512c2e1fd870f0b5a))) (q (ReplayFast.packedGroup 6 0x6862bc855d1c9636e209cc59701960dbc0d0826509c2170c6bb82bb12b6257c46a8889027220d20d0c36f0b2e032c0d082658b8615441e082bb04ca260446d888f107611ae15f846a83430dbc2cb80cb09c2170c6bb82bb03420afc2588979107210cc44644b1857e0dac2728b1310f6437c41241a191b2237c46483fb09d606821b7c59701960f041b785c305760994119436f9312165c06585c307820aec1328929118626444bf88971086137462340cb81960dbc4b2895d12c623544ad81cda1020afc1fd8b13219e1c241e685db0e31032e1b785970762032c0e6897506d6261c2a38e8b0dfa1a341be82e11c5a247c1738980839b0ec40e684b10a8e3a2c37e868d11b242041be82e11c5a24741738976896325f40e6c3fb039a1bbc737870916260afc46441cd86d6238c27289268197165c1d887010e3e165c38a8e2d05c2032c390897e81971b940e683c10962032a390c349133a24a46c98e8a8e3f26242cb83c104ca1c564bf899d125224dc4c8470193f227742a3836b129213642c586fd0d1a0df417082e71c5a27c2331c40921d62962312ce610d6916be0858f0a8b2f3fdc1cac00f072a417426f45819a822c4a26fc00f0576137a290c6f313250e561ca836f86de050c20487391b290e561ca899889bf266c4c284d3801e25ec47082bf162620fc86f8892872b25844cd839509870afc470439592f60e544cd89850dde1c24589439593360fec4c242d99196207c480803b10e90996261855309be032c7bf85ac844b134c41e413d8dfe04f476540cb8dca154c71682691cd5003e11283c1001e13e469284b70982032c0688ec11ba608c2065c225019609942b482bb05b2047c79c42d9844a0f0406582650b3215a400782d9072a0e7479c43958a7a439400942d989f2349425b853d098211840c080d51ba63d7c0b2818f1a9d099600782250c4a43ec597809f05c211743b58920844b003c06582650b2e15fc1e083950446089484382d90a42064c778452181960e54132857f0b32318c2908199202d1486065800f072a09942cb857f044a0f04111908705b23bc21cac4f9001e09942b48d2507820e5406a815b1ba6353c1ce828a872b003c06582650b7215a42cc857f18c6154415d82b90c4a0e0c3318395073a0e6c5f68d271b1216bc2ff871f18a20afc41685208a731f943ad872115961cfa132c00f019615441e08265097301242c0426589f2003c06583c10aa214e45aa857f18c60ae431283831c9209941ce84b9171e17fc38f8169057e314c5b58b9f176a1c02132c4f9001e032c1e085510a7209940d1453981aa32b485644bb99863132132c15b0cc5059624184ba8197189400784f902ca01240658e490b96099468b8cf70bfe0afc62c81411d4a3fec29c807f0e2917fe2ff892884cb392427c85cb04ca003a0b2c62509f239242e58a3d1a2e2eac5238b7502ca05c45c74a4789f2291c7fb8c58948f005c7ce85f90ebe3ef419e85fe947b05d4502c169171d1ce68728a85057909961e087150a72155413243e586de0f92331c10b0349164626685908c4b13e4007832d1dfd17fe1a5898889732f9c6228a5f180d10ae1888082873f0c442ff41df85a20c3c17f40a3882e06ba007c00f02ea12e427c842b09f20d6c25c81df073a2f1c1cf800f02f60f041c1817d186a2fac08a80310ece028c33186251952329420b8047035e3ebc30e848d1f61198e68d8d0f16ee105c17881af059e18743398f9e8c4b13f41628cf2814730d45f5811519461d9c33180a31952105c31246639a36343c20b8662814707dc27e8d09008e028a0efc00f02d2077a215c35b0855077e25c8fad001e077c0be8ca283bf10ac1c18c310e722e0408780e1020a182c3af81df1ec51ce65c0810f14260384082834b0e7112e672484b8927303847a447e7a0ca291a25cc00f0b3212e23a6c0c30fcd0bce179874c8dc71024371477b89c22c2a19ec4cf067917d60f48ed684db080c1364279888209e22cac049157111ce2ab8472873302ec3bd43978b0628f21bcc6090da909ae1fd855d1cbd077e11c8ca8834315746cd4139a1be3c3a007c00f0ad2312c27c837909f20cb46ee800f0ad22c8a007c00f02ee003c7608139001e05c40d0826b16f624e40ef8c6c84d7003c0bb839d0272003c0b881a1175e3b045bf8b7b182e17d40efc2c7198a13f465f413989f22edc007c1a1027216540078fad19f9003e0ef816d03be16547d68b7b0ece3d4427c84b10b96158c1e0840d15a231e413a826b159230dc5028399072e003c5b9c0471805003e5fb800e8b2b16540ef859b16e516562ca81df1f5a3d442bf8c548b3714d42cd4b738afe318a5b3c58f0a8e419a5adc40d0b61077e0ef8bcc96472eac6588bd116e91ce66ec87388b5f16bc5d441cd839a0af20efcbc91646064c8098bc9164603240c784f902562ec41e081de9647042c5e484f917ca0e0c5918b67177208e45ad4b67985e13f45b94b23994e08e45b382c116452d9e5b38b9a97d339a47d283ae97cb0cb47eb4bc9834206025d4cbe51d5e30125c7c19d073a068a5b9cb73181a2ea45f486611ed12d6e5ad8bf317922e3c33086d48e4f1c9c6e14379819a43b20d0c15b0341003e007837883433eb40d04c2f96b62fcc5c78bc91f7a376436a4c278bfa3e7258cc08b16312ec615d85ca8c4b) (q (ReplayFast.packedGroup 6 0x2914598400b928e002600580e500123cf454683db13f2351a004c00b00ae059c004405782d2002e0058d4700163cf42cc805681db29643e040578f820ad4156400b9452015c0be800a80af0514512817f045614f429f80ed028a28940bf805703392896260853f0b3236bc3e0c297057908ae2608281096e08aa2cac011150e031453d41459e7a28a479e8a2481cb122c0a284b70982039414085950461039671080e5028a10bc04781eb149a1dcc00947b182d22c023b9c09f08ba1dcc3d882e70f81051624580e51c4210ec0a28a47030a09bc2e28a5d857a2966260853f1b5d291e71080e50876051451bc17715e9282e137907a828b0514245435f80ee0d7a0a2c2971c421714072843b028a060a187c30f013d03962458a37024a282c072829701fd282e5058a37148e104414b8a57823e293e4ed809f05c229fc1038a17205a29ba523ca3702be0a5c08f8ec1033928de5058411146e0026382809f15e22bb450b8009149528de7b88a3701d6282c3828167148529166f08a509487014404f82e115fa292c54d8a5d17ae07cc3cc4a3794161044514c09f15e2292c7a98a6e93b7298c4ed4a0b9416122a020c047008228da382c09f062e0c64593422b9d8208aa0a3c53f0e0a051a505ca290b8a0a5c0a2c1450579002e507809f05c22adc50590fb141a002a507c53b009a088c1408a1e8017027c1708ab71526002c5074a0d949e290a505c09f00222d245448a870012282a005c045013e00d42f185e50ebe18cc0ec87f300162a847d08a0c941f027c5078ab5156600245224a3d813e2cc45948a5100122882514c45302f6114c2088a2582fa281604f8b370632027c59b8b2f14aa002451340b7816e28a24fcc59907e9276e544811314ad271e0fb81ef1ee22a9a1b2c06b00ca0d922ddc4e10b751c863908c2c937b0c94699430f861e0c6458d49b99b1238dc0e7802905e1003e0078092935b07b456249ab806a00cc6394117822e046c5e741179876045c5dd498199ce319c6698b6318b925de1d6804f1449251e04f8a5114e63d4c59846bf8d7e15c249bc4191b0124d608c8bb291fb072426b821e91d736e44c948cd9cc2320a461ccd91a291dee2e184ed0ef5226e1888b0890af2dc42cc8b6e90a325ec1ff896e908f0a844d4475b8abe0ffc3ad4703867a20da0d0c45703411ba615f8b2c8b8f171c87b4483849609ea0f0c1e109050a9e84082bf0e061ba46bc82a68553091480a42a7854e0aa241fc339066e0d8c015482d82aa069c53847e599c22ff41c48ce88fbf1b9441e47dd8a92342a3ecc7b9199d053e29e853f029e0d3a3d9c5370ad90fae1f083ea8e8b00c40178b4a8e7f080c0e7472199fe304a2ffc1bd1ce912f61178a1a896b12d425e851687b3160c1ec8221098d16868708c9a8b3714442e5454581be3f0c55144b3870a0c4c1dd44b19a3a303c1c58d0c893703847c543d58e8a23f201bc037216d0e5e2ff899a8703155478a42b18a8e15142a4889a844b13c41cb40a589b6089204dcaf50962166c259809b0b4212d42bf81410562060c2a0825b04ce40d204dcba100de026c4e4890f13ba27dc4d689f11292219c10582390fda152c1738c970d1e0e0407780a481371cfc24d820b07aa04bc390818501362b9a390c9d90fba1f7c4a289ef135626f4249449b91fe23d4466849b12161c84475475b89d2366a39fc86310b22144423885710561c86274855f1b350f5615f86d11b821c441ea833d126a42da1eac9c507aa2762259c4b10e42050c2d084b317420fac2a08739852e39c4743472189621684259814307d6060c1bb80ff024a40f238fc4550afa09148068d3a8e331544748459b8b3612c2380c57d1649166e037859a8c9f0d2c6a2459b86b61c02258c4b10b963392269c4cd09d2193a258c4b114f2166c46d859b09a6262238ac4eb09b6193a2cdc59b0e03337c61f841919b5166e25887010b3612c2380c143030a3e241f586ef8a6e15aa2cdc583028602540c2451b9d72146c58c40958a0a02522cbc041092b07cc24a451583ee35ca258cdb10961025628580d30129137e70186ad092d12c62588cdf187e10542078ce28963411c25888f5121e243443b88ff0936157c1b68d368963386c67285cb0962271c4ed89f906da0ffc8678946896312c426989c9117a0db412285490b1a1bf480a8df313e9134e15f8ccc896322b44dc87a713b9126e3a2890e8433097c10c880e87cb242c15f89f6872b3e2428584c686df0cb47e94111813e0c6c1878b208197032c29e811121ca10241b741118222032c1b783f1151d0dbe007811101960dbc01c8961013e11741ca80cb06de04442cd85b9005a0aec15c803909a50e564f782e712890dbe0b481110b3205d406584b7095e14d41e0836f171e12e428a436f8222166406584b716b60ae426f43078f661f6417387788223032c25f836f01960e0c183839d07360e542b483f51da23d1c028809f006a004c5328b1d16762b74539830f03f204440708e38878736e485f88de872b032c1fa8b3c860f032c1e0853d08be11841838d7c86df10241f2423f9b823f22065cff71c92032c1ca836f007205d41e085510b8612e4502423d847a08fc040436f87820f0c0658395057a08f411f808100963c2a065ce49019509962ae90a68273163c24d858c81973fdc065905d0271) (ReplayFast.packedGroup 6 0x151c85a812f203a235c15f84691dde25b2187c1151f5d0ab607283f709d21e44841830f12b1054e0a989288457042c11541539d3e259415690b5025e40740d18da30dfa25cc88188e508a23a240a988971a4e0914324430f9a9a042c2a0830786e6078c14642b59cde24a2159cdc7084a404a156c3f71cdd0a7628e85470de223a213fc6f50d5a1c3c85b426f94262d72136c1c9013d099e6f5847c84570eb40a981a4801300241ec422980120e0210cc0090a1d081e0048718812b002404a41eb80120e520f0c0091a0107560048508838b002413f41ab8012407a0c4c0090b0906160048266830300247da417180123a42073c00901cd059600484c682b700242a14029804600a419b86ec829f1f9c1a741478dee34c46a983c2828b0fac15941258a9a1c7a08bc5410fcd04462de85c681db042c6b540eb89ea0782072cd910dae147419885271cf20f32039c11d00e5036e01984948197152c5b640b783fa280a04fc54b16ad024601985d6802703641968a2c801f0e9c207400b8416124a004c00900262bd2004c00f011e002c03580b70011004e2608009001e002c21c804d00d612dc29e8d571ebe4392007c00b009e012c00487ff0ee62934260804d096e3d7a005c09f0012004c06b8535087a024400587170a2243b2005c00f001205bc00584630a7e358c22e817303aa03b2007c00b001e02460048013087a002c25b853502ba05bc0b980911f9e16dc0a7849d15f1004e009809f80162bd2009c00b0012004c25b853d0982118429a843902ba05bc0b9809f0122053c065806f215a01fc0fe8efd0462063c0b240cb801210e41fa409f801205cc0b7853f08ba118c0078d6303aa027a009c0130915027e29f8d63013e0b845608a4b1536285c103821915ad004e0058af50012002c29a8013087e05740b7817301960814048814f07ea01bc85640cb801205cc0058f7101d9004e004800b095e14d42ce801302ba05bc0b98091029e0fd2009c009082205bc0b98a048017002c0478009096e14d4009856d088a05c40ba815b02da2a3c04885b7093a2ce2048c53b0121004e005856900262cf205bc1b51aad002e004809f05c214d400585711c422a54223817102ea0d6c59d8f730a221174389883c801700240b6800b001205d404f82e121f611740b88b3116762ca45108a511ee60d041bd892c8123064c0c88a1e801700240b680090a6a15c425784b70a2e2a540ba800b013e056c5988acd16523d445398a5114421c4c05e89c70e520dec6e8401382ea0022005c1710013002c0048a9d14fd0026004800b001f15a4580400b801e117c2308009011e42bc05b800b21f6004c0bb80910ad209e40888161013e2a2c5948add186e2884539811b06820e62008cefd0481003e009845f08c2002404790af016e002c87d809f006a02442b480cb00ea3bf406d8a8b154a045c59d8011092a13e400785ca81b700e412040cb816e024400482790ad2004c22f8461011e42bc00590fb0822027c01a82e115162ca408b8c370e5502de0098009012215a47984091967a004e0bd8012811f0efc0654041886a0dba009c013011e14d42b6859902d214fc87d8040811f11740478251096e1304114408f8a6a004c2b681690b3214fc020c27b14b9004e0b48009002610d4196802d819631fa009c009152a15a422f84610026032c8578ab102fa00b45078a930081014603a82408083027c01a8a91165e295453a8a27022a3302016cab1001215a425b84af0a26027c01a82e108ba16545308735005a2aa45a081ab092900b604f82e1156e1174431894513de21a446382e708ce07145578a52802700242b484b7095e144c54a809f05c212fc29e845d08be11841df8421088642bc1f6802d167e21440be8a61141e29ac3b5898a801701041118a828013122c004800b02c2004c57a400b802602440c2801300160024599812504de047c07f808f01b607ac558830f13b601445988aa51676299458e87250c1e3e2a048c013146e0022009c009001605ec0bc8b331c4237a4076400b8012002c0b08af50012058c005c0090016004c7a1818504de047c4ed809f15162ca453983e91441004e004801302f6351a009ce210016002459980e502f629fc00985b90b860fc45958a57053a03ec50e8ffb01d9004e072800b001205ec29f809f0a7a117429a8a5701f60fd4183834f143a066c527400b8026002c54540138e0a002459980e5013e00d422e801100163d0c5988aa5167604740f984670fae3eba005c17900130244005800901ca004c0c48f7101ca00240058091002603ac04781eb061e290a009c0b700720d9400940b7828e1f02048c00b0012059c04880b70b32170c7b88a6901db2b0404f845d142e2a6c6b78afc816f0394004800b08c611841fa8057145502463d8800b8016060c0058b3d001202dc0488a8a816f14d428886bf03010246005846304da004404f82e108ba2cc45288a73159a2cec18c837b01be271c7b987b52139002e0058091001201bc072835a8123002c29a85990ad5002e00480e501da05fc1fa80911c42002c2cd40918a7e14d429e834f00120394580800b0b9613e404880510022066c05b8a7a81233dc4506809f006a3b0454d8a330b2e2bf202bc06b00ca0d72005c5bf06b50026072870500123d0c0058a3d013e1174183809101b6))))) (q (q (q (ReplayFast.packedGroup 6 0x40b41c18341161a32820cec12117ea029c5c88443187201dc0638d6515020cac6528ca1071a3e5432089388243110c0908bcb196209bc61c4121814e2e440cd8cb3088630e400b80ef0242030c05d8ca916ba080c0ce8cab189210544ae419d888630e403b812307d504860ce80a71722110c61c8115033632cc03b81af0e4e105420b812119562aec654419d888630e408a80ef014e2e440cd8cb3032a306430f86210c061a7c770819d1956312420a84b3088d06760538b91032a110c61c875f00ee005c0918abb1952067404783c90656373423bc17d1961067622185a11871029e0538c1908ee326a0b0c1610b41029e0978443014e12bc0ce427584ea3262257c4af08860a0439344af814e089a24dc31300e512560878ebc89170dc464a44739556357203bc077051e110c393407780ee11a6658817d1935118e0af8c188407005c6b44077992a110c61c8b5d0176080c630803300ee01fc03d8a09190a06dc0228cb503ce005c569846317ea043c0ec862d0c661764308832106363da46558ca106e22f2a231c1e700ee01fc03d8a090406318464281b7088630e45ae84691722065460c8473022a2f2c24584630be1122e5ae8f63140e05ec658447383ce01dc03f807b1412080c6308c85036e110c61c84691722066c65980bb002e118c31081af082a105c655909b195111a605d8c85010a02a42fd84638c620762221cc9b02ea32c200bccb1002e06d461c405b83f22b1200bc3f300b62fd42088017032a30641378bcb022a037c2d0817d16ba02ec0438d75035e0974608426f82f6168200bc1a9172209bc60c8463002e32a421181a2802f05e45ae805b17ea047c0bd808b08d21084659874d0236005c2218c9488d30d240d4805b17ea012c28c815288c72e441378c19016a10445e5811514ed09be0b485a080b706d46588463195210d4655842319660e2461c810f082209bc5e580dd1aba182430e81af00b628d2137c16302f209bc60c446388c632c40bc8b5d08c606d461c80c3021e32c420881af0c3a187c304875f08e63e846508fa5194a122c659878108d1122e65881630842306424d8caa88e732c4043846982c63062231c1b51872030c0878411179611860d7845f8c3a18247b4445d82ee1682223cfa51949111672c8ca4888709c45034439999218721f5c0c3016a32a455d8b9087d3042c2e48def0a6e0efc20283a887b3023c2b843c380b606ba1e0c5f70c5a2a7c05443a7957a02a21cac4db1c7e18fc10d43939f4a2fa41e083ac87030cf41c0427b82f609ea1bfc40506fe0fdc1c98405081225d21c9c2bf20f216ac3848da112ba1bd448f40eb8c7603aa1bfc405081a2622156c3bf036a0ab21a7c23910490c1e80c88c906fe0d3c183891b07260e5415d806f04ba157c49d882f07fe082c2d4870b0e121a3434b8d3f054a148c14e839912890e561c9834f05760c1c1f88eed0f2a138448d83690abe25342a5849f04861ce21c9c34f057601bc498437f91920c1c48d855f1b1e1c3438487110c761b1469f85df06fe0e4c3b88381104d0e4e1a7830712360e4c2af8d8f0e22177c3848d3f0e1a1b1431d8395073317142ac439590561ddc1c0439392360da42af83071b1e1c442ef87091a7e1c2c34b870d0d8a18ec1d98393070220921bfc91b0abe0c1c6c7870d0d8a1e7c412434f860e246c2af834f06fe22146c7870d0d8a0e543cf880e872b0d3c48d830706fe22142af8d8f0e22177c3848d3f0e1a1b1431d8737101e0e0627484d104162b9c11c86d10fde0b2428182cb03e20c7c08d839886ff0d3c183891b0abe00e43bd83f307e2220c43e888110fe369440784970e12082c34886991a7e0a7429182a4869f0c1c48d8b2d0abe09141bf849f06da24ac1f88039104e0d3c4988fef12590dfe596854d125a0d3e41386f321ba19644974307857e406446442cd85720b3216cc36b07f62332158c55d21650aa66aa83cc853b0fe41b6839107663ac41bf40eb8fde070c239400d81720032052c0a502a610dc21083ef1d3e0f141df83b1211e0aa4075897f12ca151c1b5907d0dfa1a341be8929216a0b9c0978991020e0a642d640eb89d20a7407589190f222562075c547204e0dac46b891b15c60afc0978469020e03ac4b642a9933621442618cf8814b37cc05241479cd22c5a052c0a5078e0f1411e80a5086a172428c40a58b92371c2e480a508a20d641ab8a1b0ae502961fb83ef1d12387c15880a50552051c4998d39080a26920a3c3f71d3e051a15acdb912bd051e15881470b190aa64d489a712560a36275855d09b2399a052ce891c3e0ac41468e9f014a162c37b8d311aa60ad41fb83c2851b3a2470f82b107ee0fbc1f98e1b080a3a7c14682d90b161bf437b8d311aa642fc84b89c1116e0aa44f342b587ee0ad2146c4db09b220a20a9cad907e6054c4cc83f302a6249c1f981531d3e2674471833d1081054e0a9828d07de25ea146c15307de3a7c146829d055b10146a685410216420c183429d89d20a7483e86f71a62236415682bf1b4a3bbc4dd42ad89d2157c378428d920e26a4423828d138208ae202822b08a10a362a3907d0dfa3a2477788b720c6279a0a9c153133624944b0828d193a42d2146d02712dd054e0a982ad1232409c48d84051a9a042c8418541051a078c4bb42ad82a613a474f8791055a) (q (ReplayFast.packedGroup 6 0xfe0da801a8043135411d401d809e012c258401b80ae003e007801d003601940348241002e08e438e401d803a13bc3d683630e9e062400fc2bf0ea9007627787ad09f2003c0278021009201ac0608cf319e20c4400e8bdf04ca02341788cec803b007412e800f19e6013c6788049018202e40268c8f00963004018810d0faa18144d68cfa803b003c679804f19e2012406080b9009a323c0258c01003a13e401f801f00d2019c75d907b17be00c4086828d113607a40e78c6e851b013c678804b18020c4402480c101721eec67c84f9051a17ec3428eb906aa30844048cf707b61f246ce873c851b012c600810d00620134647812119f5099605c83530d021a0c2fb875f1d723ef4610815f16d5019e010806b1bfe31bc03382f519d9019e0268c8f03d200cc0278cf1009203040258c01007e0b44033907b17bd02361a08cf702f22daa033c311017204343cc80631136151c33c8da905f9007627c800f00ce013c026803f003a0084024804b00d603043d484e120da13bc13280ff1bfe0bd45e0828d180233cc6478cf117be31bc67680b90622037408681b703d20b442f480630bc6226c2e8867906760b9c19f808d05fa093c3fa428d8f5213bc270836303121d5415f87ac84cb41b400f80210aae3ff2117cf810c561fca01ec08f0ad5003e01e8265069a0dc400785870b9606a4027806d07ee08bc20487ad0f1e151c1d587db051a1de21d5c7f90f2508be027806d07ee1e843d6855d09d636e437887090bb635ec361822f0eb2397c3ab422f803e01a475681cf0fbd003e83b8143009e32ec1178569001d0e263288db90d4e1d621b8c03d081600f41a685bf081a32ec2b284f300ca012c03587a50f2e1e843c984cd1e1612f40b884570ac20db439d87dd0ea90d361a687a906e2006e010801f0036007487143718b720dc21c0c6db0b3d0dc63d6876f0e3a0cf480c8754869b170c3d44265807a099414585c5069a0fdc20187cf09d615743c18d9b0f6d0d361fb8db90e12176c1b8428b8b820a2a132cdbd0f41069e2d386db0f3d00f601e85c100921e6c01e8067009601ac724879304ca069c3cb81430f1e0f243b783b31a262e9c6158c09069a146a0d3c04f0096069c09783cf1b321ad480081a902ba302c20e426587f21e5c0a181a6807b099401e426b8092012c0da9090807b007400d801f00421eb43d4803d0f3609ac3cb83810b92438a1c0c78f210a1e4c2af854709d2133472e86f90ea909ae02787ad009609ac7ec879284d7409c3c7403d8f521eb401e826b0f1d0dc6361871c84d70124025826b0f26409c3fc879703524242135c04f00da43ac3d0826b0f2d00f63d487ad0f4a1e3c2a3803d0f2608bc872426584ca16e43d642658b8a013c025878f0f36170c3d284e904ca0eb41b883b30f2509963cd878f009e0134873848521d61e843cb82650edd0dc6027804b075a1e4c1fe83ab1a250a2e15087bc84f7013c02684ed090d09de2dc8d28836715540d9815a84eb09ec13b426f8a9e412a0accc4302b22da211dc36b06623952101c3fb0d561c343b683cc83ab054c225419d802e34b4619402d8b8601bc2708e1f08e200b4694416189d20afc1c0850082070c9c2108eea81832e640608175175503065cc8161172a29045c180c10206282c5bc40c180d22d1c0608b8d03aa005a081c04b16fa0374018810f0206183c0258b7d021a013c5d1804d171626b45d6416180960134147828a81b709c464c404785a200d402381f300c6196c84a834b01b504860228e44814f2e1c0bf40778c261824351861d07860eea00bc017014e2e440b08ca9160a01dc655812117ea029c5c8819d183206646598389088630e420a846916ba02ec24d8ca4833b029c5c881611952110c61c846916ba02ec0178077195604845fa810f0086005c0708b05194a0c4c7c5860f1ae63f4c2d08329196a328411d872503da2f2c63082751909058623481610ebe01dc655812117ea110c61c819d1832373449b8383071611120cec07719560c742218c39083211a45ae80bb02422fd40538b91033232cc1c4807282c304845fa84431872182c0b0819d0daa24e42318bca833b04845fa861f00ee32ac2218c39021e029c5c88017071632945828ca901863eda0b0c44318722d7405d860b0c3e01dc655812117ea043c0538b91035e10546598199092a306203bc443187204845fa810f014e2e440b080771952105c6598199183203840ce860b02050676658819d02f206743af80a7172205842218c3900ee32a420b8cb3193e066400b8ad31b9a0b0c245419d8c2e180c3af812117ea029c5c88161088630e403b8ca9082e32cc0cc8c1901c20ec45e58ee11546153c2348b5d010e2c7c3e28b43026d01de22180a7172201dc55d812d0e4d05860908bf5014e2e4403b816119522aec0938bcb1ed2110c61c86090c3a326c0ce80bb08ee2d720cec12117ea110c4798c3882c3110c61c812117ea043c0618161179611cc0908bf502c22f2c2218c390186327c1618c95025a0674659810f002e0e3465281af064e10e20cec12117ea110c61c80c3014e2e440cc8f83183105862218c39018604845fa810f014e2e4400b8ad302c232cc0cc8c9f058632541b881af0c3e1d7c22e8dcc82c3110c61c819d02c230620cec127088630e40908bf5021e005c0ce8b5d1426) (ReplayFast.packedGroup 6 0x31e02f8a490062048c029845b08ae04cc556804503b618b430e813514fa042c0638a31016a176418683c90822014c82d40c7821604d453e845b08ae04cc55681db0c5a1874317804500be2924018812300a611640ca8a6d01be17440438a15018e066c5708af700ba2bac19683c900ca11043dc41e5865a3b920eecfd3146104d622d845702662ab40ed862f008a017c524803108b2062c53680df03ba1742099c28115aa2b840998a7d031629b4091845908ae0b0455f80d503fa2a0410a818f15d22bac1cf8a3082672b8414082c315a9028e0f68afa80bf017c0998a7c80bf015456a82c315c1017606180a280ab0a04779811e80a7116c22b805d00a629f408a811b021e292456a8a5b0502047c5568ed90269014e029818b14b604340ab8a4880a729b40998a49021a296c06f805500a6116c22c805f0d9a17340eec08b031e28c202fcafb00be01740eac45708aa124209ac45b08aa097413881348397021c0e3c16b142906e60ab8a6c826b072c54c413382de2bca098ce4d1079049627a81e51a4e435c1188303015e0502088c3bf03a90006061800081e70ddc01540f18472266a04ec015041609141b584550af608d411b81110d8e0c2417282e30c8e190c078863b1aa617b407988fd0556049404e81310be218c409a4111846e08d400a84d705820a447be80f10caa0b947e3409786a626da01dc097112e153423284550af63fdc119836b00761e243c2883311a6135c0e48245041604440998e1d2186087c0fb80f1013a028407985f104c61fc431886470c8604c46f585ed08da0b8c09ac5d3038e17aa099c2450392135c2a686390c7a18ec33886450bba1bfc236826304c20dec1478d4312ae34a42e182a10bc225544a4841d0912265a078c20b048a072426b836b0a9a179c2ec85f10c5a04940788135043e18e431b86710e02354c1558133038e11b40dc82e30b99071e23d81dc826b02740504125841609140e484d70a9a1fc45618133014104461b5832106360ab204ec087066a0cea01dc4651fee08cc1b58097112e153422a857b0662135417381c7082204d40e4803b08fa1994858809f0d821b24017809d07ee0ec433f869106860d341a4812505a6091c1a487690222082c27d86d285a7123c088424788fa1b24348867b01e215341a684d506620b9c33f834306d6072404f83210cca02744018087005e3c0c03186150d120d5427e83631aa1049648b880b048a049436383871b0904d62328ff704660b9c26a8331012e225c2a6872d0e62091c09a8870848f3fdc44b84650466071c2a685510b8a0fcc0da802107ee2c420e3c84309aa07240658345121d04d62c590b50dfe1bf46f5867d0d1a3a9c1a38fd1069a071c043831f017e377a04bc929026a225c2a684550af60cc44b2836b158e0b9c402878d0e0e025c38d86c10d920d2c6cc8691201e19ec04380f1218a0d941c2838705a617b412282470baa1fa440582cd0ed10d964b2889706ca04d20ecc1d90c661d721b2c36b0f1a1c6c2a68331012e0d2c18e87070d921a441a683bb08021a6a09ac897026a0d944db8a9710990d9609a846506a740641194135826a24a200fc5c3007201bc00f817b177904d61b588970a9a11542bd8331100a1e34383871b012e1b04364831d08263664348900f0cf60d3404380f106a61a8430d83bb070e200409a4111822211221b1c20b02690d4e05f867706a90d361b582e70cf604641be4021889a113c1d8834900410d16105824505ce11f46a886c70d820b0482b433b86d6082c12282ab0cae1ab41e94037866200da17acdc70b72238c27b90bb0b6e0fdc46c8e6f11a90bc63f6868f0cf50ab62a58db506f902ae1838948806f133c2748e4f07f60d2c58a849718e2107c0558036835b0fec37d849681571ab433f811d06420ee40d683d1068a02ac34e428d8afe08a47fa8e8c85170c1c4aa40e781ce03fa126c2b71ad9019e2aa824d00ce39fa0d3c4e9034d09ee1a58db684d7082c1ca426583861fba129c425087610fc21b81d4814b109c05241b381ce094a007c00f0365075600781d48483003c51f423d801e0ab20a9c00f02a5029600780a4829f003c0a74029801e00a2009c00f002505160078144844b003c112409b801e026a11dc00f0479045e0078116842b003c4d941b1801e1c5a0cfc00f0361062600786e282b3003c10a4141801e299a083c00f020d03060078a388153003c517408d801e28aa040c00f07c101ae007852480d3003c1b94067801e288a032c00f1435015e0078574809f003c299404d801e2842015c00f0055012e0078080807f380c1a586a4803b0ff485488ea8037189420d400f8036003c00e81b52111003e00d800f0862007483b401f807205d4037401d801e007c01f8423085e05043aa801d057e33da01fc1410286007c1fb812f003a012c01f87590ca21f3a01fc3f7007e1d942c883890ec609ec46f404b801e0d94024c03902d201ba00fd0010352055c0ae801f009e0124025815917b633d45ff8cef173a021405980dd021a0e3476180a8803f00740a0801e807f0a9c3d4401d803a0a2c00d401d8036423c00d801d07e6156472687510fea37fc39981c915b61ccc0328069100e09043c3401d801e006c01f84290846101400e87c2807f203401f87bd00360124025826b033e1f4c09790b50f15))) (q (ReplayFast.packedGroup 6 0x2d9405f804f01460cac66a83410105028e66b8b03009e0cbc0518bd90dde078423787528147338466e8b65017e00bc08c89ad191a3394051815d183d028e2fe8fe704462e62041cf97183e057467240078cda02fc5ec830d064e0c8c6708cd5209204641a082ef05d211940038f7b04a207b464640638cda02fc027830d03e6017c670811902121c945cc804518b5017e18683270656335c66a82d10682410a02cc11900620c746ea40578402015a029c06300a62bbc099805f14b6028c52480dd00b22b9420887230c263e9409a831315d1018e02f8a5b0146292406e805315de04cc391860b08b2116c02f8a5b0146292406e80630086174402c8ae501060ca46b48a15010a0772029c0c70146292404180c914fa02dc50a80bb017a2ba402f8a5b00a6104421481af15ee18741c68378818f020c063836f146103261398082818f116422d805f14b6028c52480dd00c6010c05b8a15010a057a05ec08300b23f5457240b780b22b940418f79004638bc04140a380b22b9404183290146049c05e8a1501a602da05ec0bd00b22b9457d831503f902f6063806300be296c0218053019218b40678abf017a17943588afb018e0752067c0a3024e016457280830652115c06c82151ba6080410f40c9818e115c22a86cd0329031e05181270106079c10a80ce8147020c02c8ae500be296c577813315e63f545748313014605bc33c8a7d0c2624e406840b79f26012a041c08300c700c401780631491020e57580c914fa030c02c8ae500be296c029845901062bdc20b81af0c3a19cc6c181fc810702dc0cc8082816f020c575805f14b628c406d8a4901ba05ac0428a1502ce2bca041ca6d031a021c50a812b0c06185c0648a7d00be296c575805915ca02dc577832b094a147c2958af302f23e945248ae91dc20c44063837d01060e343458af71b32354c21083cd18fe03a456a82c30a5904ae0648a7d00be04ac52d418d819229f402f8a5b01c2010c22d84590ba204ae30584948193016457280b715de0cac575805f14b6010c029845b08b204ac0c68a6d01c206e450a802f017e021c2e881c71462032402581e70bc60c440fe41c780be296c070816a837305cc579418d80b22b9405b8aef0656017c52d818d0706355c2168af7071a07f20c6c05f14b60164572815714922bac0fe80c788b2115c21540b7816e29f457580c71492017c52d818d01c206e20c6caeb016e29f40638a49026606340ab81cb14d9063602f8a5b0086116c22c87230c16174401781c682d702e402f8a5b00860632063c05915ca017c52d80c702d5063622d84591c7505ae0b58af700be296c06e80310086116c22c86d50c1617445798173142a02140438a31033229b20b5c05f09fe296a09ac053143104ce02c8ae500be296c063c383071604ca05bcaeb0832030c18e805915ca017c52d8053035e187433981fd0147116422b838b05fd016622c845500b202dc5778319018e0bac52480a3016e2bbc02c8af3018e292402f8a5b08ae058c53680e102de29f40b58ae9031a10440bc81351f0505ae7c5864102d5063602c80b715de031c524845915e6017c52d816314da038401a804308b62c144de8a31142a022c0afc5d11c8d02de05b8aeb02be29f406b8bdd15e5057e0af8ad50ad22bfa0afc0b715d60b1c0af8abe8107017c52d80c308b2115c1c180831b3e2ba420b839b15ed02de22c845500b20c5c1758341142a2bcc05b817314f902de57d80c308b2115402c831705d60d0450a803505c2017c52d804300a6115c7df81ed03ee07cc5568abf016e2a620afc27915fd03460b18a6c81472bac1a08063942a05e457940598462028c53e86670c12017c52d81ef149201640af849514d9016601a865b00be296c021805300c60164067c18d157d016602f8a5b0086014c32d803500c6079c0678aef03de29240938669042a2bac02c8a3115f62cd40ef4059819e2bbc0f78a49024e19ac2f886670ce600d40f88ae900b203443708a1483e3116422b82fc83df199c304805f1ed2296a0efc223155906360fb8afa819f028c53e865b0c0e017c52d80cf149203741bd8fe282d70e2c0ef415f8176057c50a40cf8cce033c53680db82c62bca067c60900be296c0298ebc8147199c01a81f101462bbc1bd816b1491028e118865b0cce00d402f8a5b0086014c22d8459031a02c406a80c9019e018c55f8a31142a028c0fa81ef010a2ab456a8a990b9a036c06e8a48831b08dc575812b0462199c339803500be296c02c8ae91f2a063457b40598cb619bc02f8a5b0086014c22b84551502079c031805915f508de095866f04621ac422b845501ae0cb402581e7032908c618d8afa843f2ab42fa8a9883e3196c303805f14b607c47748a4883e3199c01a816b80be296c021845b08b205ac0ab8a1514da021c07085cc831b017c52d804308b611640c6819314da28c407081f083fb3e9457441f1811617320edc20503b504ce72c8ae880bf04cc55680a300bd076e19480d90991017e02f8aef03b60c8457d41db88b6115c0998aad03b6115431a86b3032b124457d40c78632031a09ac0bb142904ce1408ad50506017c577805308ae115457d81f906421244359864d0526097408f8a4904be1bac54c40c788b211541bd82ec80bf017c0638133155a0a0456a8e8d03e2326454c41338146) (q (ReplayFast.packedGroup 6 0x33420a8c4100021f945fe800317b20374086803100861c8c305860f0c06013c6b9804b209203da025c3290095013e0068ce100022ff40018bd901ba04341da80f6808b0014006804519ae013c0c98e268097079c05181290095013e0068ce100022ff41c580cd082200340018bd900022ff4023c0db1db501160028411001a064c5828e26800b0034670804519ae0c4c0018bd9000a00045fe80dd146901160068003000a0154020c00117fa000c76d8bd8800b0034670800117fa000c5ec80dd021a010c1c1838b19ae010407b8605008a3dec002404580022ff40018bd901ba043402080f70c0e1a8c0068ce100c20ef2020c00d19c200045fe838b19ae0e0c0018e59209100360008bfd00062f64086800d0822010462080b508c101060da800c806b2e4c5b2402783a63b82012c19317310036012800117fa000c5ec800d064e335c6728f6919d633740008bfd00062f6408680310c16183c3018027135a1dfc02d8c8d18d632dc0dd87d504ba1cfa003c173000d009e06180bf01a23102006c02519ba00045fe800317b20374086800d1aae0e0c082860f006a009c757403580022ff40018bd9021a00c4021804f002e33ac062831f0a29009e0008bfd00062f640868031008632dc7038057002e03140fa80831ae50036672802519ba310406180270fb2009466e800117fa000c5ec80dd021a00c4021812d18fe018c081838319d6335c082860f1ae600340f381f717322d3464d4027804a33740008bfd00062f640868ce908be0172012c003065a009401381a91a6605fa013c273188100960128cb919c900967e5806f1a0d000e0128002800b396466a400380022ff46208003183e001420880b51f05001662080050006307c672817916ca00d46708e27019200045fe8b0300820e0c1c58cd7064a0c1401382db030a15ca020c087017600bc0008bfd021e010c49c86190c16183c1e5875f1ae63d8c11a83f5193601bc6dd4035817600047c18bfc800b001401a842119c900d6093800117fa3104087803519ca058c0bc8c1f16ca02ec50981af0706187c58681e50ebe33543e28cdc806b339462080b5024e00140008bfd021e2c0c0b18103183e335c02083c9161a07941868cd519ba33ac01a804718d6017c65b81f9018d0106620800117fa058c60f8005024e040c66b810f070624e430781790cea2d94043861907960fd46ac8ff90fee3352002cc4100022ff467480050822105c20a8cdd19ca33841968163024e0f2460f83831d8a01045cc4005988233a40028ce500022ff4087804302c6307c0bc8b65005e02ec0d787810c42188c66b80450bce00045fe8043160633ac0fc8725196e31ac02fc1811e010116675831b063e33547ea8cdc800b00043f28ce1188200045fe810f00ee24e460f800382c63392000c001000a02da000c04517b2017c620800519c20474001800100e62e6482d85cf1ecd01ce02f8ec11879011602f8013816a3102002c003000200141e2895c800b000c085805f18822c0c002828100ca159c14b8c8d19d602c406c811f008a07b466b8bd9062a00c418740058006000402f8c41196e046c1638c9b000a15542a9811f17b202d407c82851c0d001602f8c41002633a40d884b90f4633745cc8b65010a1d32001c10b00be3104009800319d10006085805f1882004c67480010007105c20a8cdd19ca338409181e48003042c02f8c4100023384091800300ea3bf41e48b5f061a0cb466b8cdd01860382001c00119c2017c62080b501c60c9c0918ceb17c201cc08f8bd9006204540d7861f0c421d7c30180e905aa335418d8ce51f5e048421a8003000a0e8c6468cdd1f4203d41408b651c0e07ec6b240e982163e6a071c0e319ad01ce0fc81ed00e5038602f80e11881038e02f8c41016a33ac18a80e181c204545ec8be1023d038602f8c41035e18846758be1023e2f640188d7f024201ce0398cb68003017c620811d0762042c0098ce9016e412472c8cd706260e14259869b0d4219cc33b830105f60b3c7bc800119b902de744811e8003030c0008355091a33aa05ac0bb016a02dc5b240db9abe412202fc1b500bd03460b98b6480bf042c009818b031e017c0678c1f01be2e6404585b519d22d944b38137184e186a067c17319c9004e0c8801280ab3e9482440139882033c02a801319c2389c06487d9032e307c667819b023a2e641628c9b03b6335467580351d7217ec090807385023232009c19b032e307c62080cf173201cc66b80d117b200c408a87d9199e0b1464d801319ba0c447f385fb050233ac0908c8c80e7048c02a841100e6324a06cc327038a0b6c182405598821f640cb8c1f03362e643b0811500aa2f62068cb0301c6333c3dc8281023e0bcc646825d04e233546358ceb08ce08ba039c39d0ae603445ec839d19c20e9466b831318820e0c0678197183e333c03980df058a389c64d81db20923b72068c3a11606038c0c287d8819f02d40cd8b9881930c8467540c781c2010c0618f04817b054c22640b79d822e62051ccb703f233aa031c06308523374041c31f19d5018e09683c90736335c18a8cea800f001c675405f97b200960b78ce4800f19b42fe8cdd16ca02fc027800718d6017c0318ce117b23e145fe8157183e3f9c0c78b98800f2d9466e804f0106001c138873f004a3c02041c5f319ba) (ReplayFast.packedGroup 6 0x3445d88ad0eb622f205dc54f0706003403d8dad0afa0914374886713ea082c22b85610c4e02ec4fb40a1801a14e2043cacf001a0284433807b13ba021c1c180ab05762574126890f0416033c4f882f101de3a5a067c00d10ce01ec4ee80ab12ba0934487820b01761aac24e86f481770034433863b014b427c3f740a1801a0e0c055895d010e1d6c03d8859067a093447f4087801a0e0c05582bb00de257403d89d913ee0ffc2af800d13ee01ec4ec8e411d5a0f92008c00d002102162bf855102b501ee03d8085010e417448d84750e06235a043c0851ace41744b7408587e211d403d855f010a0ff41c18d67060e02843ca8087057e16a4385868d014a193c71e898c814b359c052807a81430e0c03d830708ea359c04280870142029641a80a512c1028632786e91125021e46a864f11c102161f8905d001a00e4042807b107602944c24085801a11d446d407b959e00344c4905d07e2033c006896512e60ecc01c835b072e01ec6888ca7002301d4008407b81e2210a028c07f00f60a642b883d9079100be4fb886308d627ba013c23909a213a401382bf04162b9c0d385a7067a197c78b82cb05921b6c04480bb0236362c01780a10efa22aa013d019004e003411c84e91212167c36d86c51a6242a447b905d12020cc410140279fee233a001cacf04ba0034043857d041601442718e4d1ab205d40b4817d02f602142688239002e1bcc6dd80e9000624a41a58c4d174a30a442b8be71f3a022c06f80270bf617e43068617092a04dc60383310096330c238810b001a27541d98c7f1185012e2738fcd0701000e11c8551067a012c183828f0005021612e899b057e43746e087111b4a1482028c051002e08e44c64051931a021c0008acf001a248412e800d1b76154468b8cf302ea05ec15f82331a9212ec0428205011e0142043cacf01c608e4000801711ba00346dd8e4d02d205f40bd80e9001a316442b8be71852311404380df0ff903a67918d8881c7097448a88d1122239341f888ed12060fec37a86ad0de6038638790e8818f031c0df40d989c603647d28dec81b7170c0378551007903662428c991b110346006806f0b8638b470f808f1dfa0cac4dc40cf8816050c1f88dc8800f001c46d40c58af234c42d285ec812f4064478404b857e37c2006c5c5001a0fcc62784ad080e16c2006d099018a0e64006805d0b8a2b6c025830680431544588400d87e600341db80c507324264010803b132100862e28399018a426404b875b059a06d4010833d047221cc64088f680431d6c41e881d0a96008415f83f704fd025e2e28399018a426416680390aa2025c43c88a7102e23043a5874904160ffc2494097819e0dac2af8d2b0d561aa43578deb1b82025c23e87011045025e09890dd122100362e2800d07d2012a006c399213203142c3809720320cc406883f7001a00e406c80db057e0cf410589a1113a37145e140db91da42ac47340d9909242ac42240d1873242642c3809701a203141cc9019213217141f98d1f07fe239c422899f0bc22262068c5c507e606d462940cf939a23e41a28852819701fc1af40c996c232f2063c1d70f6503162e283e7018a0b34483909913ca17142ac81b510be22dc0e485e115b627a411c819c818b0b342e28559018a2b6c84c85c507ce1714025830712b60afc064833d13c2031c45940c9857e204c596884e818f0d147f7893a818b42641cc8adb018a17141f340c590ea2404481881f0d2602de77788de8083415417c8fdb008102d627584e91a9626c2059c9fb00ee2742058c23909d21c3438886c50bbe362c819879e814b0cf418340a3857e10ca042cbe71a060dec68a4083867200aa025c3bf009501de09290d71a4e08341088257147501ce37e870b1cc501562e480550ae5018e0a382f880c3094c2e5405f81fe061a02ec03b129d016e185906080ab17240da805506b20d5c03240578b920f1c1e284350476146202ac453001a1142027c6e515be06f47ee404b836a08aa023c24504dd003615980a5008e0fcc212842107de3a2470f800c808f02941f7804712b6108421283ef07e624f474f890510ba3a2470f88b5068a278a023c0a507e60fdc202892712e2157c4b18e411d3e0afc4714045a04e2462021c2bd0001010681f8518806b0dd416f40318a0a07aa012c3e90221004e26a80ca801b27fc01d89ea800f0fec46c4005821e031a001c08f0add00060028013001a000400187e5004a001405980cf16c9000e00280b1001a00045fe800317b23b6c672904902e62d9405f8cdd087a357a002c00d19c200045fe800317b203740028045173200d47138ce5000e0ecc0b98b650cc21c8a003c00117fa000c5ec80dd021a03dc0068ce100022ff401a8cdd063a000c5ec810d0062010c3028d73014600045fe804300062f64018810d001a338401a8cdd063a18146b9800519ca389c003801703ee33aa01ac00508220034670800117fa000c5ec80470082335c0228b99000a10440008bfd00062f6406e804b009e31047f18601137a00d2027c0050822010466b83251e5d01060228b99000a10440068ce100022ff40018bd906260e2c3dd8ce90082012e1a4800d19c2000c5ec904906f60ca46b48ce506ba31dc06b8d59045a05fa023cce90fca105462080d7008d01160068ce1000a0114674841319ba)))) (q (q (ReplayFast.packedGroup 6 0x6c00a80191229005611c801480370dac58a83fb1c620afc3568eef01c1002e0088acf0006002c00d801c804302c46d2401d801a243c198836b00f6001c03b83cd1ca2237a00dc5af0216003400d85c306fe0e4c71b80df067a22ec1a289ee8037042c00685510036138c01680d91ab211c41bf808f1c29006e00680df067a006c01788ba803700f4037400b801a15444e487bf11ea0cf44e2802d0b8643444e1846b001500561a584dd066215ec273804b0a06082410586dd1b42403c09788e5056e39da009c36b1c621aa434686ab0d9619f41fd85a30a96132c17380132052085c249874b0ef61d1a008c01110f6000c2d7891a802340642a7825d0006246c1b588c9048a006c00a8011159e154403785c3011e387c02e801d08d6252a008c2450a9e0dac0088951003a2b3c4aa401d87f60682008c20b069e13440088acf003a070c10d86371aa64374494401d925236240134015803623242a7825d001a0dac2bd8943002a25040688945213e0d3c006907108ae082c1228e0b04360a3c31c82770dce15744a44015801a1dd43bb85510036232410582450a9e000c48d846509ae072400a809d1c1631f4147894507b201ba00dc8c904ba006c3bd8acf01b2253c013894c80371dec492801184ba2b3c7f782bf0075000e010801b0022000c277805304ba00ec00e405384ba014c56780d1129d014e567877b003a15ec70186a904ba03444fd80711226091413789ae8007004412e8021003600745678003012e014c4fe803f06a5014e010801b012e2b3c0088843003a15ec701836d0d56000c043901900a5021e11c8086812f008400d8011159e000c12e805d0039014e437891513fa091410584550a9a3bbc5008561202a17b431c86530c8638747be82c10611000e04b800307060a2c029901911a5014e12e801d06da15ec12280a100a6246406c8e370a9e254c17085610c5212aa050c833048a082c00e836d0af63bbc4a984570ac203ac313854f1231000e2328d5910660ae40014097803a138c1fc80970766153c5a182e11bd9025e00e83311c061aac13d89b48023004404b80210036007405080d110f60ecc1fc8e4311210286010801b012e004400e8acf110e00fc4624011814216e42a880a100223a2201fc3b307f200fa008c2bb0b760e0c15d85b3002216e414b8e2281430aec03780210036003404b8397003a0ecc1b683f90706106c35d86b70d8a368469786cf10660a2c2508d8a812f008400d888901560ec404b80a1016a213204bc097016b16e474440a18042006c00e891911120aec70186ab0c7602842dc80b48157007448c8e031b321ad400e89192032380c355863b01562284478884d057602d6105806f136a099474340ab8aa20fe420d834b11120aec2dd8960810f18ec3628e1d0946167a00ec087003a01ec2e185b913d2217c49f89e50696256c71e8e570d1e1284052c6c51b15021e567801d00f6028404388b681430aec000408780f6279449f885f001a09740e4808713d20d2c11c80171b7634b463d408780f6217c12e89e500e2241c1a28232803b01ec232801d053e028412e8087159e217c0688002810f16e4122857d00f6217c10585c313d2021c77789e704de256a050c383014201ec2bf85b9116e0aec74b822901f60b5c71b40a189c601ec8368dc7116d021e31c80a4803b406403d890705ea232a00dc02100360284043801d00f6256c1c183070c9e034480c8902803b0e0c06880d9060e00741b08e02810f00842af83fd07060afc2d487091b42033c03d895b0042028400d807b0dd2021c06888b28143006c0108383060e0aec2ab84e300f601bc050895b016a1e42050c383060e157c1fe83b30c9e02ac58a82bf1d5a0282055c2bb00de01ec0558db1120502ae15d806f00f6216c15f820b0b521c2c384868d1a7e0a5c15285230519006e80c801b00420ff405d80ab1b7202da055c38300f61c2c384868d1b42038c15d806f060e011c70180aa81c71c246d083fd070601ec06788748177006c010855f07fa0e0c15f85a90e12368405d80cf86da34bc18340bb8abe0ff415f85a90e161a341c1807b017613842e1906d060e02ac45740bb810e157c1fe82bf0b521c2c346838300f6278418380ab9c7a256a043c38300f6256c3278306803700842af83fd0af201ec00d8087048a0afc25385a90e1234fc86e883d0e5e0db44ad40878042006c043901900f6256c050c3312156393c27588df0ef62382043c383060d011e41e80271221006e1c183070dd20da41d9855f07fa193c023854f1c860b645a18e411b36006c730883d058a0cfc1a084a31b4d011e03d804700e2216c13689e0808f01ec40f826d120100861c1807b001a25740438acf0176037c06784f900e20284055800b004221644eb834511fd00861c1800d12ba021c56780bb01be033c27c80710142170c055800b0ef615e41ff8d2b00421aa4484804713d9002e03d800d0e82205445688b9114a002c43b40cf8706033c1c1807b001a02ac071885913b20cf480c88fe81c70034695875b0d56218c13389ee81bf01ec00689dd007627c205dcacf010e00344ae80d11c6e02ec1c1800d117a033e0678306817700344ae80d109c615441c1807b015641cc06c82d70176037c0719019121d038e03d800d0eb6081c47f40df801a406448540cf80f6) (q (ReplayFast.packedGroup 6 0x31c015800100b207344cd402b802625ec02c836b0a8e404c1fb8e730551004e85d80011336016406385470b1a1bdc6a98d31057e42fc6d283fd132601dc4b74001800204bc75a88e08003032c06384112176023c00088e1018e104485d808f20a2053412c883f02aa3084009882d0102198c063841102ea05f4609835b02a20b0c390802b1836384463f40cb92f6016485a80c70a8e163437b8d991d060fdc1fd901312a9031e4c280590a8e031c06580cd2082238415f8eef0b12264a066c1b5019a25ec02c896f1fee238464e82a6819b0164813897a81971b7c02c40c785422b640da80c7036a0fbc2018143089a113c19680cb020d031e02c854713d225541b58e6f15c63274428899a804f10140da8026815b049c5404027849603b40858dab004e07fc14a81a5075e0ea40568a80817f12742078cca81770d2c02340b98ad23fdc14b800a802f17246638017058e1fac62940138296004a05bc3fb0156073438490e8816b2b64421409d8aa60272059c51f093102be1fd83fd00cd02ae6d085db02710296362863b047212a42508335043a362c1a885008143158c0c4409d8ae200242b5409b8aa615c2007c58301e6003a004c2970012026c0a185411d49026e2b281710011000e00190ee812f000c70c40958006384a048c0031c2d023e00185ca8117000c3fd408780061f32042c0030f95020e00188e280ff000c4b8407d8006225203dc0030fc501c600187e080df000c47d406980062412033c003137d019600189f280c3000c486405f8006261a02ec0031329016e00189d280b3000c4cc405380062672027c00312f9013600182bc8097000c454404980060fd2023c003124d010e00188308083000c42e403d8006215201cc003108100de0018864806b000c43540318006263a017c003139d00b600189a2803f000c44f401d8006212a00dc00311dd005600189628013000c15e80088027013410981451b5e0cdc19c825b0055002685d80030aca160c0d9800900c2172c0a181b5030500262c185650ad216fc2e480150536004c283850d20be006c1ba8337038a08640b2827d009e17fc2c1833702ca0dd416780090136088469e81a4801308ec18683cb1f8a050c0b98feb02de00243a2801f003a2d445a78b451696022c05c83a6803f30745fc8bd318ca321c5cb808b01ba024200ec02d0f8e007460a8bf11916315c6448b89178a2c640f9861700b1007600f801c805b00b45fd810d17a900b60898934803f07b40f48c68803b02fc2ec81d9078206dc5c2401b8ad2417c009850d0a0e0a6c2e485bf0b06159400d81410432039c00e816507c60f7404d80d51ac2061a00ec0130036160c0a0821906ee0834015401b8a1a141c2c1833904220592009c01b0ad2050c00a84b50026064c6e540138532067c82f802909e237cc009401b8ad2417c0a185650b7e172400a84b50536026c00e814f03463b0400d401d8b9215a482f85bf0136160c1eb821904fa36ca00ac0150a22159403280cd003a06ac13e8226803b005403280d7019a034c14d85050a2217242df85830aca15a404d801b16a6089a00dc37707be428200ac583002a1314018801a802b01f419485c90b7e0c9400a85830286142c2828165006a007410c8211028100762c1837707ae03fc04a8186802b000c2e58583012a006400d9039064a0ca42b482490032006c01a85830a1614140b2801d002a0fb200ec58302920f7c0a082188037160c03e83370672050410c837707c60f7402f4019800620b415e401580060ca4716807f0a2217242df820f0422083404a855b057a00ac1bb840f093a2602009cadf00b5004616e83770105003612a8f128017010c001cacf001a002c0018836801b0034005807b10710036008800b001a006c4ae801500ce00644158821057e17bc0094015801a154400e801510c50076006895d09f200740428ff710420dfc013401d801a20542a7836b2032090c0068821057e127c2ae807710c1006e008801b1232154400a800b203221240058037057e206a00dc0110016006c7fb801d057e206200ec36b07f6125c58986ad0e120f3469f84a91fee20445e1881880370044005824100362092009c00d162a09fc43140119086002e0058011159e2592008c0030016004c008801d00f6256c15f8581057e082c03d895b054a14bc2728918803b406447680db11cd005603785c30079004e005801109d201ec4ad891906620d2c05282028023002c006895c8017002c00190190022170c03d84e120da00e4068804100de05ec024877b002621fc43a88b1114622bc26e82e704161b6404788b7057e093c00f8c2517c60ccc2a240138aa2004c00a8345007a246a00ac07b159e279405189de8027154403d857f1196240417381c9018e31d2008c00b002201ec4bd40118016406403d891d00f6236419e8acf12fd002e80c801106d6002c00a801d162a0fec71886ab0d5a37ac38782bf1b72237c06c877b008e11f4009401d959e239456780150076002c0088003001a00740168990803b082c01d801d08f20364059401d80760dac4cd84dd066215ec11c804b132e27ec1e6827b0d550056008800b00362b3c198836b057600741058015132e0f34355863b00323a1c0e187ef160d005600a80191335009e6d581e300d204fc0578d4e803b00440058acf016e) (ReplayFast.packedGroup 6 0x50c01180c7009a004415780311d161bdc6988d53006e004c46e8245112100de85f88f68053000c02480090286008c06380170056008401b8159008600a4026c3fd12d5010e015854b004a0b9c0488cd2804b0b9c01240378006008c063801707ee0f5c0358cd105ce00a6001837500220124004802b01b200c40368e8b0dee34c46dc88df13961e9c45f40238092002401b8003009200240a18011004600a4066809d1dfa396a014cff92069008e02480090052160c031815b162e01e417b8023050e35840c880a68053160c08b802905ee00e458b40419b2e008201fc08300fe1ba403e403b8ac6056a008c583045201242a080350012003e007803b04e9003e01d81c1000600fc02480431f1a0dd42a0801704ba0024060800f011a004402089ab177e3a1c07e816d208e01d41e480ad186e0c34196879d0192046c149864b009a02cc068404d8006034c3b380991ae6066c5b940439dfa2d62020c1d11dfa40f201fc0490012013401dc2511de500e600180c7006f0dd47d5903c806b000c02480c70012160c114809b06ea3eaa015c003009200e401585471d161bf434680370076160c004803504520d9c01f80c71b9e026a01fc0430072008474586fd0d1a151c75980ef17dd00d601d8037007200ac74586fd0d1a00fc0208021002e38f401a4041806e010a01fc00300920024005c0c7019a026c1958efd0792048c005403b806e00ac001803900423a2c37e868d0a8e010c75984ab01de0b840638bef007500de001803700b200fc01580390a8e3a2c37e868d06d6017c322810b1fee00ec06380cd05c2070c64c837d0762035c147886d008100de01580390a8e3a2c37e868d00b200fc1b5803700bf155414b904707b20ec47518e8c80b30124029d05f02860282024cbe101a9011e01c8049008e01f200dcff7003501365878177090501167fb80b6807700fc01d8034801b0034040403b801a00ea021c00d12e5010600688e4807f00344bf4039801a014a01bc00d112d00d60068990805700344b240278196237a012c3671b461bf435e903c804300344c480030196260c02f80210e2a20ea010cff711b5003600180c4801700340e74007878a0152001c03f0056001c0058003011e0a8c0da8027004a008401f800b0056000c02c804d09a208e427482bf0b4e2b9c105833d0cba1b6c76782c90596362c044811b018604ea013c03f0016023c013823d000e00fc015800309d2023c15183491b161b6c69885a71fee01a4700806e804f001c01c402180860102005c04500c20a7c00582bf09d200ac0038eef0042009c01a80971b1a0a8c15f8059000e021404380b10081008602c800700e201ec01b802100c900d615f84e9004e025c6c6870d0e121c4431d86cb0d8a34fc2ef803508fe058402140358e22177c3848d3f0e1a1b1431d808b02c200d2030c00700b200ac7fb800b00c20a8c013806900de1d6c00b4045800e011202cc007008a013415f803f0822023c00380ba809b001c7fb808280930dac0d6403f800e00fa023c4a10952091415f823f054900ae00a80078056011c003897f099a01247fb88d9057e162477789788093151c4ad400780920134003805901a901360238049009a001c0da8411099a3ab402c896511ca151c1b580b5206e09ac0e1809307ee02f41d8807716cd024e37b8d990dfe39bc0528d34809b13342c9896480933fdc0038049025e1044266804d0b2642d424086ff054e029440c40499fee001c0da901d0092409c026c8d509a620d2024c83709a6235a003cff7000e0124026804711c9013677780b6800f3fdc02380490056243c00b800701c9012602380491312134c41d4049808e012412e84cd039a163c4b286fd0a8e1a3434b804d0a520a742d78972809b011c0e684cd0b1e1bdc6a980491086023c4b2802b1e22013414b80ed017d013614782c301da36fc4b94049808e023c14f800a808f00ac2bb8ff70092011c0268ad9111e236c2a48ef7048a1bf4724896906da40547778982809b2b644ba4047802e3fdc1a58411009200ac026804680933924024407781de2efa024c093208d011e0248fad19b500ae85d82a3011e00aa022c053007f2b6472480172026102c02f807f009e00fc00a4017808e005c0228928802f03147fb88c9099a2b6448f8e492176246c48e836d07f2163c05586fd0d2a1a3403b8eef1232248c2a3801680ef15dc2a48245202a3bbc49140459fee036c02283f70152037448d83ff1239011602280db05462472022c045124615740238e5f1231011603b891b008a011a06dc8c9057e036a009c5470abe0da41fe801281b7036c48d80dd9232037403b892281bb011c46484eb0561036e06d83fd123d036e02389190abe3cfc2d440bb9f5a33cc05d805e815306d405440d99f3640f2054c0a907de050c810854101b200243e840d9889e1134196810703c61d0a06bd035051103567fb800a804b10140124043807a1d6c02140178ac20a72000c017000102f627c80bc80ab0154000405780ae0002001c4f90005034e25a800081a3089400040cf84760002066c6e5000101b60368000819737cc00040c79c5a0002062c4ef0001023e27c808e8167143400040518aa60142040c41107a901662e09102800300044b0402b97c214c4005401380e615dc06286e70dee02ca000c01312f6))) (q (ReplayFast.packedGroup 4 0xac010800b00122362005c04900a60016001800b002e00140158021001a019c0168b15057e3fdc037400d802e00140158021001a256c26f82bf003500360158005004202bc00b804f000600ac2af802109be366c15f84eb1fee009a005cff7000a00ac010800912b63a2c37b8d31001601046d280cb1375002e00180050056008415f80cb001a43a2004ceef0089001600b80490012160c0028229006a092c00740058006012400280111fee3a6c06580090056002c37b8d3100261ebc4cf8899108a04f4473401380420ff415a4011802a001629880490012004400b8005002600fc0154013805600841fe855f0a8e004c03982430d2e0404143400580920024002803900fe151c012896a800b000c00285830032033458b805104d1006601580210032013401785471ab61bdc6988d530a6200da00cc07f0006006401590bd0dee34c46dc80cb12d90066002801107ee0062002c143002200ac0108017006200141fb83fd02b2431c4458345106d001602481430046005c01882e7005200842c1802b0af200f42af83b306d238f4811871b013e1a2c346824303e600cc34386b900760e3c1c8841d0836308c18a8004807b050c018802b055e00f485e86f72182235a01ec0110056000c02580cb0a62016c03780a3007900c600180210056) (q (ReplayFast.packedGroup 2 0x2e00283c70013000c02a80059fee00142d7802b001a0afc006800b001200ac0108095001e0044023801e8023003c0058009001a000c010802b012a011c065805d01460072007c00b0012013a006c083001301240028053001200ac01081cd111a00ac0108009057e1eac3848da50006073406589788013) (ReplayFast.packedGroup 0 0xa000c0058007001202e402b80cf0001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22642 : (runProg 6 (evenMask 217) (s22642,get4 s22642 0) p22642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h39 h46 h64 h78 h79 h86 h87 h91 h96 h102 h103 h106 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u91 (R u87 (R u79 Z1596 79) 87) 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s22642 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4708,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1008 68),Z5865,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2426 u15 15) u39 39),(R (R Z7264 u64 64) u95 95),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,Z3412⟩,⟨⟨(R u68 Z174 68),(R Z5356 u102 102),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u91 Z1375 91),(R Z6314 u95 95),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2660 u116 116) u123 123),(R (R Z7563 u46 46) u64 64),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3689⟩,⟨⟨Z493,Z5560,Z493,Z493⟩,⟨(R Z1790 u39 39),(R (R Z6566 u30 30) u64 64),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2881 u64 64),(R Z7806 u116 116),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3878⟩,⟨⟨(R u78 Z700 78),(R (R Z5732 u39 39) u103 103),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z2161 u46 46),Z6940,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 (R u117 Z3142 117) 121),(R Z4506 u102 102)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5108 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1158 87),(R Z6014 u46 46),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2481,(R (R Z7369 u64 64) u95 95),Z2481,Z2481⟩,Z3471⟩,⟨⟨(R Z250 u14 14),(R Z5381 u106 106),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1458,Z6378,Z1458,Z1458⟩,⟨(R u53 Z2728 53),(R Z7666 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3729⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5657 u39 39) u102 102) u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u4 Z1838 4),(R Z6646 u116 116),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2917 57),(R (R (R Z7851 u46 46) u64 64) u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4161 u86 86)⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z5757 u106 106),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨Z2228,(R Z7015 u64 64),Z2228,Z2228⟩,Z3209,(R (R Z4536 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5146 u39 39) u86 86) u103 103),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z6100 u64 64),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2497,(R (R Z7452 u30 30) u64 64),Z2497,Z2497⟩,Z3550⟩,⟨⟨(R u4 Z351 4),Z5404,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1611 32),(R Z6454 u30 30),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2748 117),Z7720,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3775⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z5687 u102 102),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1937,(R (R Z6710 u64 64) u116 116),Z1937,Z1937⟩,(R u121 Z2944 121),Z4287⟩,⟨⟨Z859,Z5795,Z859,Z859⟩,⟨(R u124 Z2276 124),Z7087,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3296 124),Z4600⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5173 u86 86),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1310 u30 30),Z6206,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7511 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3619⟩,⟨⟨(R u1 Z398 1),(R (R Z5538 u39 39) u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1712,(R (R Z6533 u30 30) u95 95),Z1712,Z1712⟩,⟨(R u117 Z2781 117),(R (R Z7762 u30 30) u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3830⟩,⟨⟨(R u78 Z684 78),(R (R (R Z5713 u39 39) u103 103) u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z6835 u46 46),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,(R u57 Z3013 57),Z4406⟩,⟨⟨(R u87 Z950 87),Z5824,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2334,(R Z7148 u46 46),Z2334,Z2334⟩,Z3341,Z4665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4730,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,Z5966,Z1023,Z1023⟩,⟨(R u79 Z2440 79),Z7284,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3422⟩,⟨⟨(R u1 Z182 1),(R (R (R Z5363 u39 39) u103 103) u106 106),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R (R u91 Z1391 91) u123 123),Z6330,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2667,(R Z7592 u30 30),Z2667,Z2667⟩,Z3696⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z5566,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1815,(R (R Z6600 u64 64) u95 95),Z1815,Z1815⟩,⟨Z2895,(R Z7822 u64 64),Z2895,Z2895⟩,Z3882⟩,⟨⟨(R u78 Z704 78),(R (R Z5737 u39 39) u103 103),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z2196,(R Z6961 u30 30),Z2196,Z2196⟩,(R (R Z3179 u46 46) u64 64),(R Z4511 u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5130 u86 86) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u87 Z1177 87) u95 95),Z6042,(R (R u87 Z1177 87) u95 95),(R (R u87 Z1177 87) u95 95)⟩,⟨Z2485,(R Z7387 u64 64),Z2485,Z2485⟩,Z3481⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z5388,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R Z1471 u30 30),(R Z6398 u64 64),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u53 Z2735 53),(R Z7677 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3737⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5662 u39 39) u102 102) u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u68 Z1857 68),(R Z6658 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2922 57),(R Z4175 u86 86)⟩,⟨⟨Z758,(R Z5767 u106 106),Z758,Z758⟩,⟨(R Z2238 u123 123),(R (R Z7032 u46 46) u116 116),(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R Z3234 u64 64),(R (R Z4548 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5153 u86 86) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1245 57),(R Z6129 u30 30),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2501,(R Z7467 u64 64),Z2501,Z2501⟩,Z3583⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5521 u39 39) u102 102) u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6470,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2753,(R Z7730 u116 116),Z2753,Z2753⟩,Z3782⟩,⟨⟨(R u78 Z634 78),(R Z5692 u102 102),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z2030,Z6733,Z2030,Z2030⟩,(R u57 Z2953 57),Z4297⟩,⟨⟨Z882,Z5801,Z882,Z882⟩,⟨(R Z2290 u106 106),(R Z7114 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u124 Z3307 124),Z4632⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5182 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1319,Z6238,Z1319,Z1319⟩,⟨Z2581,(R (R Z7529 u30 30) u116 116),Z2581,Z2581⟩,Z3633⟩,⟨⟨(R u65 Z422 65),(R Z5543 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1734,(R Z6541 u30 30),Z1734,Z1734⟩,⟨(R u53 Z2808 53),(R (R Z7767 u30 30) u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3839⟩,⟨⟨(R u78 Z688 78),(R (R Z5718 u39 39) u103 103),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u57 Z2086 57),(R (R Z6852 u46 46) u95 95),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u124 Z3097 124),Z4419⟩,⟨⟨(R u4 Z973 4),Z5834,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2345,(R (R Z7168 u46 46) u116 116),Z2345,Z2345⟩,Z3355,Z4671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5077 u39 39) u86 86) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5982,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2454,(R (R Z7292 u64 64) u116 116),Z2454,Z2454⟩,Z3428⟩,⟨⟨(R u65 Z206 65),(R (R Z5367 u39 39) u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1406 32),(R Z6346 u64 64),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2690 u60 60),(R Z7639 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3713⟩,⟨⟨(R u4 Z554 4),Z5573,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u4 Z1825 4),(R Z6614 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2905,(R Z7833 u46 46),Z2905,Z2905⟩,Z3886⟩,⟨⟨(R u79 Z738 79),(R (R Z5742 u39 39) u103 103),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z2212,(R Z6981 u64 64),Z2212,Z2212⟩,(R (R Z3183 u30 30) u46 46),(R (R Z4518 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5136 u86 86) u102 102),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z6061 u30 30),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2489,(R (R Z7397 u64 64) u116 116),Z2489,Z2489⟩,Z3501⟩,⟨⟨Z334,Z5392,Z334,Z334⟩,⟨Z1498,Z6422,Z1498,Z1498⟩,⟨(R u117 Z2739 117),(R (R Z7684 u46 46) u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3750⟩,⟨⟨Z618,(R (R Z5668 u102 102) u106 106),Z618,Z618⟩,⟨(R u53 Z1879 53),(R Z6674 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2929 57),(R Z4187 u86 86)⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z5779 u106 106),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z2242,Z7042,Z2242,Z2242⟩,(R Z3258 u123 123),(R Z4556 u106 106)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z5158 u86 86),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u121 Z1271 121),(R Z6154 u46 46),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2505,(R (R Z7484 u46 46) u116 116),Z2505,Z2505⟩,Z3591⟩,⟨⟨(R u68 Z372 68),(R Z5528 u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u1 Z1663 1),(R Z6490 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2757 53),(R (R Z7744 u30 30) u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3800⟩,⟨⟨(R u79 Z639 79),(R Z5698 u102 102),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z2052 u39 39),(R Z6769 u30 30),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u124 (R u121 Z2973 121) 124),Z4312⟩,⟨⟨(R Z913 u86 86),Z5806,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z2319 u46 46),(R Z7126 u116 116),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3319,Z4646⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5192 u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1328,Z6262,Z1328,Z1328⟩,⟨(R Z2607 u116 116),Z7540,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3641⟩,⟨⟨Z450,(R Z5550 u106 106),Z450,Z450⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6550 u30 30),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R (R Z7781 u64 64) u95 95),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩,Z3861⟩,⟨⟨(R u78 Z692 78),(R (R Z5723 u39 39) u103 103),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u121 Z2123 121),(R Z6873 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u124 (R (R Z3102 u116 116) u123 123) 124),(R (R Z4475 u102 102) u106 106)⟩,⟨⟨(R u4 Z984 4),Z5842,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u78 Z2384 78),(R Z7217 u30 30),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3375,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5104 u39 39) u86 86) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,Z5998,Z1088,Z1088⟩,⟨Z2472,(R Z7342 u64 64),Z2472,Z2472⟩,Z3445⟩,⟨⟨Z225,(R Z5373 u106 106),Z225,Z225⟩,⟨(R u124 (R u91 Z1429 91) 124),(R Z6361 u30 30),(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R u53 Z2722 53),(R Z7649 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3722⟩,⟨⟨(R u4 Z561 4),(R (R (R (R Z5653 u39 39) u102 102) u103 103) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u4 Z1833 4),(R Z6628 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2910 u116 116),(R Z7841 u64 64),(R Z2910 u116 116),(R Z2910 u116 116)⟩,(R (R Z4142 u86 86) u102 102)⟩,⟨⟨(R u79 Z746 79),(R (R Z5748 u39 39) u103 103),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2219,(R (R Z7000 u30 30) u64 64),Z2219,Z2219⟩,Z3200,(R (R Z4526 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5140 u39 39) u86 86) u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u32 Z1197 32),Z6078,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2493,(R Z7433 u64 64),Z2493,Z2493⟩,Z3530⟩,⟨⟨(R u4 Z341 4),Z5397,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u78 Z1536 78),(R Z6446 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u117 Z2743 117),(R (R Z7703 u95 95) u116 116),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3760⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z5680 u102 102),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u117 Z1917 117),(R Z6690 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2934 121),(R (R Z4270 u39 39) u103 103)⟩,⟨⟨Z833,Z5789,Z833,Z833⟩,⟨(R Z2266 u60 60),Z7076,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u124 Z3291 124),(R Z4586 u106 106)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5165 u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1279 121),Z6186,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7502 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3596⟩,⟨⟨(R u68 Z379 68),(R (R Z5534 u39 39) u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u65 Z1698 65),(R Z6498 u95 95),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2761 53),(R Z7754 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3823⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5708 u39 39) u103 103) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z2076,Z6823,Z2076,Z2076⟩,(R u121 Z2979 121),Z4392⟩,⟨⟨(R (R Z938 u23 23) u27 27),Z5819,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z2323,(R (R Z7136 u30 30) u64 64),Z2323,Z2323⟩,Z3327,Z4652⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5336,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1337,Z6298,Z1337,Z1337⟩,⟨Z2613,(R Z7553 u46 46),Z2613,Z2613⟩,Z3651⟩,⟨⟨(R Z466 u14 14),Z5555,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z6558 u30 30),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2859,(R (R Z7795 u64 64) u95 95),Z2859,Z2859⟩,Z3874⟩,⟨⟨(R u78 Z696 78),(R (R Z5727 u39 39) u103 103),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z2131 u106 106),(R Z6900 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4488 u102 102)⟩,⟨⟨(R u4 Z990 4),Z5852,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2402,(R Z7251 u30 30),Z2402,Z2402⟩,Z3384,Z4702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4714,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),Z5954,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u79 Z2431 79),(R Z7274 u46 46),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3413⟩,⟨⟨Z175,(R Z5358 u102 102),Z175,Z175⟩,⟨(R u91 Z1381 91),Z6318,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7565 u64 64),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3690⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z5562,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1805,(R (R Z6568 u30 30) u64 64),Z1805,Z1805⟩,⟨(R Z2883 u64 64),(R Z7807 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3879⟩,⟨⟨(R u78 Z701 78),(R (R Z5733 u39 39) u103 103),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z2189,(R Z6945 u64 64),Z2189,Z2189⟩,(R u121 (R u117 Z3148 117) 121),(R Z4508 u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5111 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1161 87),Z6018,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2482,Z7372,Z2482,Z2482⟩,Z3472⟩,⟨⟨(R Z254 u14 14),Z5382,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1461,Z6382,Z1461,Z1461⟩,⟨(R u53 Z2729 53),(R Z7671 u116 116),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3732⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5658 u39 39) u102 102) u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u68 Z1848 68),(R Z6650 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2918 57),(R (R Z7852 u64 64) u116 116),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4166 u86 86)⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R Z5759 u106 106),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z2230,(R Z7021 u64 64),Z2230,Z2230⟩,Z3211,(R (R Z4538 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5147 u39 39) u86 86) u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1235,Z6110,Z1235,Z1235⟩,⟨Z2498,(R (R Z7457 u46 46) u95 95),Z2498,Z2498⟩,Z3563⟩,⟨⟨(R u4 Z352 4),Z5407,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1612 32),(R Z6458 u95 95),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u117 Z2750 117),(R Z7722 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3776⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z5688 u102 102),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R Z1945 u46 46),(R (R Z6712 u64 64) u116 116),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R (R u121 Z2945 121) u123 123),Z4290⟩,⟨⟨Z864,Z5796,Z864,Z864⟩,⟨(R u124 Z2278 124),(R Z7094 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 Z3301 124),Z4620⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5174 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1313 u30 30),Z6214,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7518 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3620⟩,⟨⟨(R u65 Z415 65),(R (R Z5540 u39 39) u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1720,(R (R Z6534 u30 30) u95 95),Z1720,Z1720⟩,⟨(R u117 Z2784 117),(R (R Z7763 u30 30) u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3833⟩,⟨⟨(R u78 Z685 78),(R (R (R Z5715 u39 39) u103 103) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z2081 u103 103),(R Z6845 u30 30),(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u124 Z3090 124),Z4408⟩,⟨⟨(R u91 (R u87 Z954 87) 91),Z5826,(R u91 (R u87 Z954 87) 91),(R u91 (R u87 Z954 87) 91)⟩,⟨Z2339,(R Z7151 u64 64),Z2339,Z2339⟩,Z3351,Z4667⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4731,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1032 53),Z5970,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u79 Z2443 79),(R Z7287 u46 46),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3424⟩,⟨⟨(R u1 Z186 1),(R (R Z5364 u39 39) u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),(R Z6334 u46 46),(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩,⟨Z2670,(R (R Z7595 u30 30) u116 116),Z2670,Z2670⟩,Z3707⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z5568,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R Z1817 u103 103),Z6602,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2899,(R Z7827 u46 46),Z2899,Z2899⟩,Z3883⟩,⟨⟨(R u79 Z732 79),(R (R Z5738 u39 39) u103 103),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z2198,(R Z6970 u64 64),Z2198,Z2198⟩,(R (R Z3180 u30 30) u64 64),(R Z4512 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5131 u86 86) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1178 87),Z6046,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2486,Z7389,Z2486,Z2486⟩,Z3488⟩,⟨⟨(R (R (R Z306 u15 15) u23 23) u39 39),Z5389,(R (R (R Z306 u15 15) u23 23) u39 39),(R (R (R Z306 u15 15) u23 23) u39 39)⟩,⟨(R Z1472 u30 30),(R Z6400 u64 64),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u53 Z2736 53),(R Z7681 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3738⟩,⟨⟨(R u68 Z590 68),(R (R Z5664 u102 102) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u68 Z1859 68),Z6662,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2926 57),(R Z4182 u86 86)⟩,⟨⟨(R u32 Z777 32),(R Z5770 u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z2239 u123 123),(R (R Z7033 u46 46) u64 64),(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R Z3235 u64 64),(R (R Z4550 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5155 u86 86) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6130 u30 30),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2502,(R Z7475 u46 46),Z2502,Z2502⟩,Z3585⟩,⟨⟨(R u68 Z366 68),(R Z5524 u102 102),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6474,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u53 Z2754 53),(R Z7731 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3789⟩,⟨⟨(R u78 Z635 78),(R Z5693 u102 102),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z2044,(R Z6738 u30 30),Z2044,Z2044⟩,(R u57 Z2954 57),Z4299⟩,⟨⟨Z888,Z5802,Z888,Z888⟩,⟨Z2295,(R Z7117 u64 64),Z2295,Z2295⟩,(R Z3314 u96 96),Z4641⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5185 u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1320,Z6246,Z1320,Z1320⟩,⟨Z2582,(R (R Z7530 u30 30) u64 64),Z2582,Z2582⟩,Z3635⟩,⟨⟨(R u65 Z424 65),(R Z5544 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1735,(R Z6545 u30 30),Z1735,Z1735⟩,⟨(R u53 Z2817 53),(R (R (R Z7768 u30 30) u64 64) u116 116),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3840⟩,⟨⟨(R u78 Z689 78),(R (R Z5719 u39 39) u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u57 Z2089 57),(R (R Z6855 u64 64) u95 95),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u124 (R (R Z3099 u116 116) u123 123) 124),Z4420⟩,⟨⟨(R u4 Z976 4),Z5837,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2346,(R (R Z7172 u64 64) u116 116),Z2346,Z2346⟩,Z3357,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5080 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),Z5986,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2459,(R Z7306 u64 64),Z2459,Z2459⟩,Z3430⟩,⟨⟨(R u65 Z207 65),(R (R Z5369 u39 39) u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1418 u27 27) u60 60),Z6350,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R Z2691 u60 60),Z7640,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3716⟩,⟨⟨(R u4 Z555 4),Z5576,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1827 4),Z6618,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2906 u116 116),Z7834,(R Z2906 u116 116),(R Z2906 u116 116)⟩,Z3971⟩,⟨⟨(R u79 Z740 79),(R (R Z5743 u39 39) u103 103),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z2213,Z6986,Z2213,Z2213⟩,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z4520 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5137 u86 86) u102 102),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1182,(R Z6062 u30 30),Z1182,Z1182⟩,⟨Z2490,(R Z7410 u64 64),Z2490,Z2490⟩,Z3505⟩,⟨⟨(R u4 Z335 4),Z5393,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1499 u95 95),Z6426,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u117 Z2740 117),(R Z7686 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3756⟩,⟨⟨Z619,(R (R Z5671 u102 102) u106 106),Z619,Z619⟩,⟨(R u53 Z1881 53),Z6678,(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u121 Z2931 121),(R Z4188 u86 86)⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5782 u106 106),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z2243,(R Z7043 u30 30),Z2243,Z2243⟩,(R (R Z3259 u95 95) u123 123),(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5161 u86 86),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6162 u116 116),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2506,(R (R Z7485 u46 46) u64 64),Z2506,Z2506⟩,Z3593⟩,⟨⟨(R u68 Z373 68),(R Z5531 u102 102),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1680,(R Z6492 u64 64),Z1680,Z1680⟩,⟨(R u53 Z2758 53),(R Z7745 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3801⟩,⟨⟨(R u79 Z640 79),(R Z5701 u102 102),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z2053 u39 39),Z6781,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u124 (R u121 Z2974 121) 124),(R (R Z4378 u39 39) u103 103)⟩,⟨⟨Z914,Z5809,Z914,Z914⟩,⟨(R Z2320 u46 46),(R Z7131 u30 30),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3321,Z4648⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5331,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1330,(R Z6278 u46 46),Z1330,Z1330⟩,⟨(R Z2608 u116 116),(R Z7542 u46 46),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3642⟩,⟨⟨Z456,Z5551,Z456,Z456⟩,⟨(R Z1761 u102 102),(R (R Z6553 u30 30) u46 46),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2843 117),(R (R Z7786 u64 64) u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3866⟩,⟨⟨(R u78 Z693 78),(R (R Z5724 u39 39) u103 103),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u121 Z2125 121),(R (R Z6879 u46 46) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u124 (R (R Z3103 u116 116) u123 123) 124),(R Z4480 u102 102)⟩,⟨⟨(R u4 Z986 4),Z5845,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u78 Z2390 78),(R Z7234 u46 46),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3376,Z4690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5105 u86 86) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1098 u30 30),Z6002,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7352 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3446⟩,⟨⟨Z228,(R Z5376 u106 106),Z228,Z228⟩,⟨(R u124 (R u91 Z1430 91) 124),(R Z6362 u30 30),(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R u53 Z2724 53),(R (R Z7651 u30 30) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3725⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5654 u39 39) u102 102) u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1834 4),Z6634,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2911 u116 116),(R (R Z7842 u64 64) u116 116),(R Z2911 u116 116),(R Z2911 u116 116)⟩,(R (R (R Z4146 u39 39) u86 86) u103 103)⟩,⟨⟨(R u79 Z749 79),(R (R Z5749 u39 39) u103 103),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2220,(R Z7003 u95 95),Z2220,Z2220⟩,Z3205,(R (R Z4528 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5141 u39 39) u86 86) u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1205 u23 23),(R Z6086 u46 46),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2494,(R Z7440 u46 46),Z2494,Z2494⟩,Z3531⟩,⟨⟨(R u4 Z345 4),Z5399,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u78 Z1545 78),(R Z6448 u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u117 Z2744 117),(R (R Z7704 u64 64) u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3761⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5683 u102 102),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1925,(R (R Z6694 u46 46) u116 116),Z1925,Z1925⟩,(R u121 Z2939 121),(R (R Z4272 u39 39) u103 103)⟩,⟨⟨(R u65 Z840 65),Z5791,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2267 u60 60),(R Z7078 u46 46),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3292,(R Z4587 u106 106)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5168 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1280 121),(R Z6193 u30 30),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7504,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3613⟩,⟨⟨Z387,(R (R Z5535 u39 39) u103 103),Z387,Z387⟩,⟨(R u65 Z1700 65),Z6502,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2762 53),(R (R Z7755 u30 30) u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3826⟩,⟨⟨(R u78 Z681 78),(R (R (R Z5709 u39 39) u103 103) u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z6825 u46 46),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,(R u121 Z2981 121),Z4393⟩,⟨⟨(R Z941 u27 27),Z5821,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2325,(R (R Z7141 u46 46) u95 95),Z2325,Z2325⟩,Z3331,Z4656⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5352 u39 39) u102 102) u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1338,Z6302,Z1338,Z1338⟩,⟨Z2622,(R Z7556 u64 64),Z2622,Z2622⟩,Z3671⟩,⟨⟨(R u78 Z472 78),Z5557,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1787 u39 39),(R (R Z6561 u30 30) u116 116),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2865,(R (R (R Z7796 u64 64) u95 95) u116 116),Z2865,Z2865⟩,Z3875⟩,⟨⟨(R u78 Z697 78),(R (R Z5728 u39 39) u103 103),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z2151,Z6904,Z2151,Z2151⟩,(R u57 (R u53 Z3122 53) 57),(R Z4490 u102 102)⟩,⟨⟨(R u68 Z999 68),Z5856,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2404,(R Z7252 u30 30),Z2404,Z2404⟩,Z3385,Z4703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4718,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1013 68),Z5958,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u79 Z2434 79),(R Z7279 u46 46),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3417⟩,⟨⟨(R u1 Z176 1),(R Z5359 u102 102),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z6322,(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7577 u64 64),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3691⟩,⟨⟨(R Z515 u15 15),Z5564,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1813 u103 103),(R Z6570 u95 95),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2893,(R (R Z7817 u64 64) u116 116),Z2893,Z2893⟩,Z3880⟩,⟨⟨(R u78 Z702 78),(R (R Z5734 u39 39) u103 103),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z2194,(R Z6949 u30 30),Z2194,Z2194⟩,(R u121 (R u117 Z3149 117) 121),(R Z4509 u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5127 u39 39) u86 86) u102 102) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1165 87),(R Z6022 u116 116),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2483,(R Z7376 u64 64),Z2483,Z2483⟩,Z3475⟩,⟨⟨(R (R Z277 u86 86) u102 102),Z5383,(R (R Z277 u86 86) u102 102),(R (R Z277 u86 86) u102 102)⟩,⟨(R Z1469 u30 30),(R Z6386 u46 46),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u53 Z2731 53),(R Z7672 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3733⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5659 u39 39) u102 102) u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u68 Z1851 68),(R Z6652 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2920 57),(R Z4170 u86 86)⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R Z5760 u106 106),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z2233,(R Z7026 u64 64),Z2233,Z2233⟩,(R Z3232 u64 64),(R (R Z4540 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5148 u86 86) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1242 57),Z6118,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2499,(R (R Z7460 u64 64) u95 95),Z2499,Z2499⟩,Z3566⟩,⟨⟨(R u4 Z353 4),Z5414,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1614 32),Z6462,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u117 Z2751 117),(R (R Z7728 u46 46) u116 116),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3778⟩,⟨⟨(R u78 Z631 78),(R Z5689 u102 102),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1948 u46 46),(R Z6721 u30 30),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z2951 57),Z4291⟩,⟨⟨Z877,Z5798,Z877,Z877⟩,⟨(R u124 Z2285 124),(R Z7097 u30 30),(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u124 Z3302 124),Z4626⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5176 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1314 u30 30),(R Z6218 u46 46),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2560,(R Z7525 u30 30),Z2560,Z2560⟩,Z3629⟩,⟨⟨(R u65 Z418 65),(R (R Z5541 u39 39) u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1726,(R Z6537 u30 30),Z1726,Z1726⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R (R Z7765 u30 30) u46 46) u64 64),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3835⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5716 u39 39) u103 103) u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z2082 u102 102),(R (R Z6847 u30 30) u64 64),(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R u124 Z3091 124),Z4416⟩,⟨⟨(R u91 (R u87 Z961 87) 91),Z5827,(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨Z2342,(R Z7159 u46 46),Z2342,Z2342⟩,Z3352,Z4669⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4732,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5974,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u79 Z2446 79),(R (R Z7288 u46 46) u116 116),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3425⟩,⟨⟨(R u1 Z187 1),(R (R Z5365 u39 39) u103 103),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z6338,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,⟨Z2673,(R (R Z7596 u30 30) u64 64),Z2673,Z2673⟩,Z3710⟩,⟨⟨(R u4 Z548 4),Z5570,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1818,Z6606,Z1818,Z1818⟩,⟨Z2900,(R (R Z7829 u46 46) u64 64),Z2900,Z2900⟩,Z3884⟩,⟨⟨(R u79 Z735 79),(R (R Z5739 u39 39) u103 103),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z2207,Z6976,Z2207,Z2207⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z4514 u39 39) u103 103) u106 106)⟩⟩,⟨⟨⟨Z35,(R (R Z5133 u86 86) u102 102),Z35,Z35⟩,⟨(R (R u87 Z1179 87) u95 95),Z6050,(R (R u87 Z1179 87) u95 95),(R (R u87 Z1179 87) u95 95)⟩,⟨Z2487,(R Z7391 u64 64),Z2487,Z2487⟩,Z3498⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z5390,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R Z1495 u95 95),(R Z6409 u30 30),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u117 Z2737 117),(R Z7682 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3739⟩,⟨⟨(R u68 Z592 68),(R (R Z5666 u102 102) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u68 Z1862 68),(R Z6666 u116 116),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2927 57),(R Z4185 u86 86)⟩,⟨⟨(R u32 Z778 32),(R Z5773 u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z2240 u123 123),(R (R Z7036 u64 64) u116 116),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3237,(R (R Z4552 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5156 u86 86) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1268 121),Z6138,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2503,(R Z7478 u64 64),Z2503,Z2503⟩,Z3587⟩,⟨⟨(R u68 Z367 68),(R Z5525 u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z6478 u46 46),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u53 Z2755 53),(R (R (R Z7737 u30 30) u46 46) u95 95),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3793⟩,⟨⟨(R u79 Z637 79),(R Z5694 u102 102),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z2045,Z6742,Z2045,Z2045⟩,(R u57 Z2955 57),Z4310⟩,⟨⟨Z905,Z5803,Z905,Z905⟩,⟨(R Z2316 u46 46),Z7122,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3317,Z4643⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5186 u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1325,(R Z6253 u30 30),Z1325,Z1325⟩,⟨Z2585,(R (R Z7537 u95 95) u116 116),Z2585,Z2585⟩,Z3637⟩,⟨⟨Z436,(R Z5547 u106 106),Z436,Z436⟩,⟨Z1736,(R Z6546 u30 30),Z1736,Z1736⟩,⟨(R u117 Z2833 117),(R (R Z7775 u64 64) u95 95),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3841⟩,⟨⟨(R u78 Z690 78),(R (R Z5720 u39 39) u103 103),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u57 Z2095 57),(R Z6859 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u124 (R (R Z3100 u116 116) u123 123) 124),(R (R (R Z4470 u39 39) u102 102) u103 103)⟩,⟨⟨(R u4 Z980 4),Z5838,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2347,Z7191,Z2347,Z2347⟩,Z3359,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5081 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1069 117),(R Z5989 u30 30),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2461,(R Z7322 u30 30),Z2461,Z2461⟩,Z3441⟩,⟨⟨(R u65 Z208 65),(R (R Z5371 u39 39) u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u91 Z1423 91),Z6354,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2692 u60 60),(R Z7642 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3718⟩,⟨⟨(R u4 Z557 4),Z5583,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u4 Z1828 4),(R Z6622 u116 116),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2907 u116 116),(R Z7836 u64 64),(R Z2907 u116 116),(R Z2907 u116 116)⟩,(R Z4126 u86 86)⟩,⟨⟨(R u79 Z742 79),(R (R Z5745 u39 39) u103 103),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2216,(R Z6991 u64 64),Z2216,Z2216⟩,Z3197,(R (R Z4522 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R (R Z5138 u39 39) u86 86) u103 103) u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u32 Z1193 32),Z6070,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2491,Z7428,Z2491,Z2491⟩,Z3506⟩,⟨⟨(R u4 Z339 4),Z5395,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u78 Z1532 78),Z6430,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u117 Z2741 117),(R (R Z7687 u64 64) u116 116),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3758⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5673 u102 102),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u53 Z1891 53),(R Z6682 u116 116),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u121 Z2932 121),Z4258⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z5785 u106 106),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z2253,(R Z7052 u64 64),Z2253,Z2253⟩,(R (R Z3260 u95 95) u123 123),(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z5163 u86 86),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6166 u64 64),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7488 u64 64) u116 116),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3594⟩,⟨⟨(R u68 Z377 68),(R (R (R Z5532 u39 39) u103 103) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u65 Z1689 65),(R Z6493 u30 30),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2759 53),(R (R Z7747 u30 30) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3803⟩,⟨⟨(R u79 Z641 79),(R Z5704 u102 102),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z2055 u39 39),Z6787,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u124 (R u121 Z2976 121) 124),(R (R Z4380 u39 39) u103 103)⟩,⟨⟨(R Z915 u86 86),Z5810,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2321,(R Z7132 u30 30),Z2321,Z2321⟩,Z3323,Z4650⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5332,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1331,(R Z6290 u64 64),Z1331,Z1331⟩,⟨(R Z2610 u116 116),(R Z7545 u64 64),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3645⟩,⟨⟨(R Z461 u14 14),Z5552,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1762 u106 106),(R (R Z6554 u30 30) u46 46),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R Z7791 u46 46) u95 95),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,Z3868⟩,⟨⟨(R u78 Z694 78),(R (R Z5725 u39 39) u103 103),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u121 Z2126 121),(R (R Z6880 u46 46) u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3105,(R Z4485 u102 102)⟩,⟨⟨(R u4 Z987 4),Z5846,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z7237 u64 64),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3380,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5106 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1100 u30 30),Z6006,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7356 u30 30),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3469⟩,⟨⟨Z244,(R Z5378 u106 106),Z244,Z244⟩,⟨(R u124 Z1435 124),(R Z6366 u95 95),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u53 Z2725 53),(R (R Z7656 u46 46) u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3726⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5655 u39 39) u102 102) u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1836 4),(R Z6638 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2914 57),(R (R Z7845 u46 46) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R (R Z4148 u39 39) u86 86) u103 103)⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R (R Z5752 u39 39) u103 103),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z2222,(R (R Z7005 u46 46) u95 95),Z2222,Z2222⟩,Z3206,(R (R Z4530 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5142 u39 39) u86 86) u103 103),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z1215 87),(R Z6094 u116 116),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2495,(R Z7443 u64 64),Z2495,Z2495⟩,Z3533⟩,⟨⟨(R u4 Z346 4),Z5402,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1548 u86 86) u96 96),Z6450,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u117 Z2745 117),(R Z7708 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3762⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z5685 u102 102),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1928,(R (R Z6698 u46 46) u64 64),Z1928,Z1928⟩,(R u121 Z2942 121),Z4284⟩,⟨⟨(R u65 Z843 65),Z5792,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2268 u60 60),(R Z7081 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3293,(R Z4588 u106 106)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5170 u86 86),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1288,(R Z6194 u30 30),Z1288,Z1288⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7507,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3614⟩,⟨⟨(R u1 Z389 1),(R (R Z5536 u39 39) u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1703 65),(R Z6518 u46 46),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2763 53),(R (R Z7758 u30 30) u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3827⟩,⟨⟨(R u78 Z682 78),(R (R (R Z5710 u39 39) u103 103) u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R Z2078 u102 102) u103 103),(R Z6828 u64 64),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,(R u57 Z3010 57),Z4398⟩,⟨⟨(R (R Z942 u23 23) u27 27),Z5822,(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨Z2326,(R (R Z7143 u95 95) u116 116),Z2326,Z2326⟩,Z3337,Z4657⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5353 u102 102) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u91 Z1369 91),(R Z6309 u30 30),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2623,(R Z7560 u64 64),Z2623,Z2623⟩,Z3675⟩,⟨⟨(R u78 Z478 78),Z5558,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1788 u39 39),(R (R Z6562 u30 30) u116 116),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2878,Z7797,Z2878,Z2878⟩,Z3876⟩,⟨⟨(R u78 Z698 78),(R (R Z5730 u39 39) u103 103),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z2157 u46 46),(R Z6916 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4491 u102 102)⟩,⟨⟨(R u68 Z1002 68),Z5859,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2407,(R (R Z7256 u30 30) u64 64),Z2407,Z2407⟩,Z3386,Z4704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4720,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1018 u116 116),Z5962,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u79 Z2437 79),(R Z7282 u64 64),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3420⟩,⟨⟨(R u1 Z180 1),(R Z5362 u102 102),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),Z6326,(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R (R u91 Z1390 91) u95 95) u123 123)⟩,⟨(R Z2665 u123 123),(R Z7591 u30 30),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3692⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z5565,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R Z1814 u103 103),(R (R Z6594 u95 95) u116 116),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2894,(R Z7821 u116 116),Z2894,Z2894⟩,Z3881⟩,⟨⟨(R u78 Z703 78),(R (R Z5736 u39 39) u103 103),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z2195,(R Z6958 u64 64),Z2195,Z2195⟩,Z3158,(R Z4510 u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5128 u86 86) u102 102) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u87 Z1176 87) u95 95),(R Z6026 u64 64),(R (R u87 Z1176 87) u95 95),(R (R u87 Z1176 87) u95 95)⟩,⟨Z2484,(R Z7384 u46 46),Z2484,Z2484⟩,Z3477⟩,⟨⟨Z281,Z5386,Z281,Z281⟩,⟨(R Z1470 u30 30),(R Z6394 u116 116),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u53 Z2732 53),(R Z7674 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3735⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5661 u39 39) u102 102) u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u68 Z1853 68),Z6654,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2921 57),(R Z4174 u86 86)⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5763 u106 106),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z2236 u123 123),Z7028,(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R Z3233 u64 64),(R (R Z4546 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5150 u86 86) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1244 57),Z6122,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2500,(R Z7464 u46 46),Z2500,Z2500⟩,Z3568⟩,⟨⟨(R u68 Z361 68),Z5417,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1623 32),Z6466,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2752 117),(R (R Z7729 u46 46) u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3780⟩,⟨⟨(R u78 Z633 78),(R Z5691 u102 102),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1949 u46 46),(R Z6730 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z2952 57),Z4295⟩,⟨⟨Z879,Z5800,Z879,Z879⟩,⟨(R u124 Z2287 124),Z7107,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3304,Z4628⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5177 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1317,Z6222,Z1317,Z1317⟩,⟨Z2576,(R Z7528 u30 30),Z2576,Z2576⟩,Z3632⟩,⟨⟨(R u65 Z421 65),(R Z5542 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1729,(R Z6538 u30 30),Z1729,Z1729⟩,⟨(R u53 Z2807 53),(R (R Z7766 u30 30) u116 116),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3837⟩,⟨⟨(R u78 Z687 78),(R (R Z5717 u39 39) u103 103),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z2083,(R Z6850 u95 95),Z2083,Z2083⟩,(R u124 Z3094 124),Z4418⟩,⟨⟨Z970,Z5831,Z970,Z970⟩,⟨Z2344,(R Z7162 u64 64),Z2344,Z2344⟩,Z3353,Z4670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5076 u86 86) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5978,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z2448 u103 103),(R (R Z7289 u46 46) u64 64),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3427⟩,⟨⟨(R u65 Z202 65),(R (R Z5366 u39 39) u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1394,(R Z6342 u116 116),Z1394,Z1394⟩,⟨Z2679,(R (R Z7604 u64 64) u95 95),Z2679,Z2679⟩,Z3712⟩,⟨⟨(R u4 Z551 4),Z5571,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u4 Z1822 4),Z6610,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2901,(R (R Z7832 u64 64) u116 116),Z2901,Z2901⟩,Z3885⟩,⟨⟨(R u79 Z736 79),(R (R Z5741 u39 39) u103 103),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z2210,(R Z6978 u46 46),Z2210,Z2210⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z4516 u39 39) u103 103) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5134 u86 86) u102 102),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R u87 Z1180 87) u95 95),Z6054,(R (R u87 Z1180 87) u95 95),(R (R u87 Z1180 87) u95 95)⟩,⟨Z2488,(R (R Z7393 u46 46) u116 116),Z2488,Z2488⟩,Z3500⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z5391,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R Z1496 u95 95),Z6418,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u117 Z2738 117),(R (R Z7683 u46 46) u116 116),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3741⟩,⟨⟨Z599,(R (R Z5667 u102 102) u106 106),Z599,Z599⟩,⟨(R Z1865 u116 116),(R Z6670 u64 64),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u57 Z2928 57),(R Z4186 u86 86)⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5778 u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z2241 u123 123),Z7038,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3245,(R Z4555 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5157 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1270 121),Z6150,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2504,(R Z7482 u64 64),Z2504,Z2504⟩,Z3589⟩,⟨⟨(R u68 Z371 68),(R Z5526 u102 102),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1659,(R Z6486 u116 116),Z1659,Z1659⟩,⟨(R u53 Z2756 53),(R (R (R Z7740 u30 30) u64 64) u95 95),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3799⟩,⟨⟨(R u79 Z638 79),(R Z5697 u102 102),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z2046,(R Z6754 u30 30),Z2046,Z2046⟩,(R u57 Z2956 57),Z4311⟩,⟨⟨(R Z911 u86 86),Z5805,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z2318 u46 46),(R Z7124 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3318,Z4644⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5189 u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1326,(R Z6254 u30 30),Z1326,Z1326⟩,⟨Z2606,(R (R Z7538 u64 64) u95 95),Z2606,Z2606⟩,Z3639⟩,⟨⟨Z440,(R Z5549 u106 106),Z440,Z440⟩,⟨Z1738,(R Z6549 u30 30),Z1738,Z1738⟩,⟨(R u117 Z2834 117),(R (R Z7778 u46 46) u95 95),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3854⟩,⟨⟨(R u78 Z691 78),(R (R Z5721 u39 39) u103 103),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u121 Z2121 121),(R Z6870 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u124 (R Z3101 u123 123) 124),(R (R (R Z4472 u39 39) u102 102) u103 103)⟩,⟨⟨(R u4 Z982 4),Z5839,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u78 Z2378 78),(R Z7214 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3373,Z4678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5084 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,(R Z5990 u30 30),Z1082,Z1082⟩,⟨Z2463,(R Z7339 u46 46),Z2463,Z2463⟩,Z3443⟩,⟨⟨(R u65 Z212 65),(R (R Z5372 u39 39) u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z6358,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R u53 Z2721 53),(R (R Z7648 u30 30) u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3719⟩,⟨⟨(R u4 Z560 4),Z5586,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1831 4),(R Z6626 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2908 u116 116),(R (R Z7839 u46 46) u64 64),(R Z2908 u116 116),(R Z2908 u116 116)⟩,(R Z4134 u86 86)⟩,⟨⟨(R u79 Z744 79),(R (R Z5746 u39 39) u103 103),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2217,(R Z6995 u30 30),Z2217,Z2217⟩,Z3199,(R (R Z4524 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5139 u39 39) u86 86) u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u32 Z1196 32),Z6074,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2492,(R Z7430 u46 46),Z2492,Z2492⟩,Z3527⟩,⟨⟨(R u4 Z340 4),Z5396,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1533,(R Z6442 u116 116),Z1533,Z1533⟩,⟨(R u117 Z2742 117),(R (R Z7696 u30 30) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3759⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5675 u102 102),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u117 Z1914 117),(R Z6686 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2933 121),(R Z4267 u102 102)⟩,⟨⟨(R u1 Z814 1),(R Z5788 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2264,Z7071,Z2264,Z2264⟩,(R (R Z3263 u95 95) u123 123),(R Z4584 u106 106)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5164 u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6174,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7491 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3595⟩,⟨⟨(R u68 Z378 68),(R (R Z5533 u39 39) u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u65 Z1694 65),(R Z6494 u30 30),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2760 53),(R (R Z7753 u30 30) u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3806⟩,⟨⟨(R u78 Z679 78),(R Z5707 u102 102),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z2073,(R Z6789 u46 46),Z2073,Z2073⟩,(R u121 Z2977 121),(R Z4384 u106 106)⟩,⟨⟨(R Z916 u86 86),Z5817,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2322,(R (R Z7133 u30 30) u46 46),Z2322,Z2322⟩,Z3325,Z4651⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5333,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1336,Z6294,Z1336,Z1336⟩,⟨Z2611,(R Z7551 u64 64),Z2611,Z2611⟩,Z3647⟩,⟨⟨(R Z462 u14 14),Z5553,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6557 u30 30),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R (R Z7793 u46 46) u64 64) u95 95),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,Z3873⟩,⟨⟨(R u78 Z695 78),(R (R Z5726 u39 39) u103 103),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u121 Z2128 121),(R (R Z6883 u64 64) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4487 u102 102)⟩,⟨⟨(R u4 Z989 4),Z5849,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2401,(R Z7244 u46 46),Z2401,Z2401⟩,Z3382,Z4694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5107 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1101 u30 30),Z6010,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7361 u30 30) u64 64),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3470⟩,⟨⟨(R Z249 u14 14),(R Z5380 u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1447,Z6370,Z1447,Z1447⟩,⟨(R u53 Z2726 53),(R (R Z7659 u64 64) u95 95),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3727⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5656 u39 39) u102 102) u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u4 Z1837 4),Z6642,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2916 57),(R (R Z7850 u46 46) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4158 u86 86)⟩,⟨⟨(R u79 Z753 79),(R Z5755 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2224,(R (R Z7008 u64 64) u95 95),Z2224,Z2224⟩,Z3207,(R (R Z4534 u39 39) u103 103)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5144 u39 39) u86 86) u103 103),Z88,Z88⟩,⟨(R u87 Z1218 87),(R Z6098 u64 64),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2496,(R (R Z7449 u30 30) u46 46),Z2496,Z2496⟩,Z3534⟩,⟨⟨(R u4 Z347 4),Z5403,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1557 32),(R Z6453 u30 30),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u117 Z2747 117),(R Z7719 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3763⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z5686 u102 102),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1936,(R Z6706 u64 64),Z1936,Z1936⟩,(R u121 Z2943 121),Z4285⟩,⟨⟨(R u65 Z845 65),Z5794,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u124 Z2274 124),Z7083,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 Z3295 124),Z4593⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5171 u86 86),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1302,Z6202,Z1302,Z1302⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7508 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3615⟩,⟨⟨(R u1 Z392 1),(R (R Z5537 u39 39) u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1706,(R Z6526 u116 116),Z1706,Z1706⟩,⟨(R u117 Z2780 117),(R (R Z7759 u30 30) u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3829⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5712 u39 39) u103 103) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z2079 u102 102) u103 103),Z6833,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,(R u57 Z3011 57),Z4404⟩,⟨⟨(R u91 (R u87 Z948 87) 91),Z5823,(R u91 (R u87 Z948 87) 91),(R u91 (R u87 Z948 87) 91)⟩,⟨Z2328,(R (R Z7144 u64 64) u95 95),Z2328,Z2328⟩,Z3339,Z4659⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5355 u102 102),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u91 Z1370 91),(R Z6310 u30 30),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2639,(R (R Z7562 u46 46) u116 116),Z2639,Z2639⟩,Z3677⟩,⟨⟨(R Z490 u106 106),Z5559,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1789,(R (R Z6565 u30 30) u64 64),Z1789,Z1789⟩,⟨(R Z2880 u64 64),(R Z7801 u116 116),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3877⟩,⟨⟨(R u78 Z699 78),(R (R Z5731 u39 39) u103 103),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z2159 u46 46),Z6934,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 (R u117 Z3136 117) 121),(R Z4494 u102 102)⟩,⟨⟨(R u68 Z1004 68),Z5862,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2413,(R (R Z7261 u46 46) u95 95),Z2413,Z2413⟩,Z3390,Z4706⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22642 ok22642)
