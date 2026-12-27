import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s39439 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227927) (lf 1153030367398641702) (lf 90117)) (node (lf 1351717) (lf 1080976069681348684) (lf 1351717) (lf 1351717)) (node (lf 1026932878649892996) (lf 8412697184591615311930) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859779) (lf 1022407286104293408) (lf 1859779) (lf 1859779))) (node (node (lf 1646761) (lf 3260743) (lf 1646761) (lf 1646761)) (node (lf 26941055131661) (lf 1135030259721961479) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 1008919572671791182) (lf 114912724082885) (lf 114912724082885)) (node (lf 892971) (lf 107764756799556) (lf 892971) (lf 892971))) (node (node (lf 5570207763) (lf 3408241) (lf 5570207763) (lf 5570207763)) (node (lf 12550840499) (lf 8043699245025388494892) (lf 12550840499) (lf 12550840499)) (node (lf 8265082710607389065360) (lf 8855464095949909688410) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488242360368) (lf 1153022669072302092) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10403094669) (lf 837768495663366196) (lf 10403094669) (lf 10403094669)) (node (lf 32439015923739) (lf 9298086853637220974644) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825607806998102042) (lf 1022439170599796748) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072827) (lf 1153022669743390742) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1204363) (lf 3195173) (lf 936852088934760504) (lf 1204363)) (node (lf 8412490009117514285188) (lf 113258758340686) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416071) (lf 1035930176930496570) (lf 5436416071) (lf 5436416071)) (node (lf 8707908163813707907236) (lf 1022413883442593828) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 1080990363466727526) (lf 130303739076749) (lf 130303739076749)) (node (lf 61029271347279) (lf 1026933972792016974) (lf 61029271347279) (lf 61029271347279)) (node (lf 2056431) (lf 1022424880303865918) (lf 2056431) (lf 2056431))) (node (node (lf 12147925139) (lf 3473785) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 1080958476085788716) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369477) (lf 1026943868396666976) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445818464106941382832) (lf 6789140487533087719438) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 846764701211852940) (lf 1080962875541815348) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12685107373) (lf 981883683269722164) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034767) (lf 1022431474152505358) (lf 53332690034767) (lf 53332690034767)) (node (lf 14093884496544902529118) (lf 1153025968546758682) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 122887) (lf 3375413) (lf 1153035866164822072) (lf 122887)) (node (lf 3288670245) (lf 131948912214023) (lf 3288670245) (lf 3288670245)) (node (lf 14564335817) (lf 1008918473160163404) (lf 14564335817) (lf 14564335817)) (node (lf 1908841) (lf 1022435873809694758) (lf 1908841) (lf 1908841))) (node (node (lf 1216014781417381894) (lf 3539291) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 11476983951) (lf 138547391594616) (lf 11476983951) (lf 11476983951)) (node (lf 8781587041621250719886) (lf 1080983764853276756) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389501005) (lf 1022439175163199568) (lf 8389501005) (lf 8389501005))) (node (node (lf 5973155865) (lf 3506559) (lf 5973155865) (lf 5973155865)) (node (lf 4228325399) (lf 8855464070661142249516) (lf 4228325399) (lf 4228325399)) (node (lf 16577667223) (lf 1080989263351119972) (lf 16577667223) (lf 16577667223)) (node (lf 2023603) (lf 6789077440436839301140) (lf 2023603) (lf 2023603))) (node (node (lf 14966841499) (lf 102263507550266) (lf 14966841499) (lf 14966841499)) (node (lf 4228259873) (lf 1080962875072053300) (lf 4228259873) (lf 4228259873)) (node (lf 1827023) (lf 1022425976996937748) (lf 1827023) (lf 1827023)) (node (lf 3260675) (lf 1153022670414479392) (lf 3260675) (lf 3260675)))) (node (node (node (lf 598041) (lf 3408193) (lf 1153049060707205182) (lf 598041)) (node (lf 1400875) (lf 1035947770123173978) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 8486529206778466173004) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487591464) (lf 124807187726392) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5436088337) (lf 3539301) (lf 5436088337) (lf 5436088337)) (node (lf 11879686313) (lf 8412526040109193527340) (lf 11879686313) (lf 11879686313)) (node (lf 101553310987325458780586000) (lf 126451891093588) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584211023) (lf 1152999579327774732) (lf 7584211023) (lf 7584211023))) (node (node (lf 1270064576834265098) (lf 981879282806915079) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 466969) (lf 8264979113515059462196) (lf 466969) (lf 466969)) (node (lf 66526426865737) (lf 1022398488668962828) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523800679) (lf 1153022669609173012) (lf 8523800679) (lf 8523800679))) (node (node (lf 1319057) (lf 102263507845178) (lf 1319057) (lf 1319057)) (node (lf 46734412128323) (lf 8265069188806141919290) (lf 46734412128323) (lf 46734412128323)) (node (lf 17248821465) (lf 140754333909014) (lf 17248821465) (lf 17248821465)) (node (lf 3260685) (lf 1153022670682914852) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286727) (lf 3162395) (lf 972880885416919088) (lf 286727)) (node (lf 29140078370853) (lf 1135019265209892940) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 9298140900131284402234) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930430971941) (lf 1022418281220735008) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1812045835) (lf 3440973) (lf 1812045835) (lf 1812045835)) (node (lf 11068532859376786292748) (lf 123154363039840) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 112713566560397) (lf 1135020364117213262) (lf 112713566560397) (lf 112713566560397)) (node (lf 909355) (lf 114361826566224) (lf 909355) (lf 909355))) (node (node (lf 5570256915) (lf 3506545) (lf 5570256915) (lf 5570256915)) (node (lf 12550824083) (lf 9298077842039919706156) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609772716176) (lf 8855473103149164445786) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057856721) (lf 7969876222341210996748) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269901) (lf 918833285130780679) (lf 1269901) (lf 1269901)) (node (lf 11585104749883086422042) (lf 1026919677798547508) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224371956382669815962) (lf 1022398488803180558) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 208915598884972) (lf 1153030366324899862) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 1597603) (lf 3162407) (lf 7231979461982978293816) (lf 1597603)) (node (lf 1368103) (lf 113258758389838) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 9298239979323086733370) (lf 5973286981) (lf 5973286981)) (node (lf 65427989127239) (lf 1022424878559035428) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 42334217707533) (lf 3539285) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488486540) (lf 1135033558256893959) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465358) (lf 1035941172046774350) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1859755) (lf 1022425980218163268) (lf 1859755) (lf 1859755))) (node (node (lf 1253527) (lf 3375485) (lf 1253527) (lf 1253527)) (node (lf 101716973625493) (lf 8265123224305089069100) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531272257522516036) (lf 1035951068054077536) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 974899) (lf 1153022669206519822) (lf 974899) (lf 974899))) (node (node (lf 14966595739) (lf 98964099989511) (lf 14966595739) (lf 14966595739)) (node (lf 139100905971885) (lf 9298167918430513791028) (lf 139100905971885) (lf 139100905971885)) (node (lf 1576312652513886286) (lf 140752723230734) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 115457101795695841518534718) (lf 1153040262198132762) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1171591) (lf 3522869) (lf 140750240579646) (lf 1171591)) (node (lf 7046832169) (lf 9060679764) (lf 7046832169) (lf 7046832169)) (node (lf 5302231115) (lf 1135019264605585484) (lf 5302231115) (lf 5302231115)) (node (lf 57731273498665) (lf 103365904982064) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1171595) (lf 3318163) (lf 1171595) (lf 1171595)) (node (lf 1071953479747289230) (lf 8926511224) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1712209) (lf 1026943867054456916) (lf 1712209) (lf 1712209)) (node (lf 16980517101) (lf 140751448006736) (lf 16980517101) (lf 16980517101))) (node (node (lf 14563877015) (lf 8926461959) (lf 14563877015) (lf 14563877015)) (node (lf 4228177943) (lf 8855473077860397006892) (lf 4228177943) (lf 4228177943)) (node (lf 16577716375) (lf 1080990362460094566) (lf 16577716375) (lf 16577716375)) (node (lf 1859795) (lf 7969714097152671875092) (lf 1859795) (lf 1859795))) (node (node (lf 14966841487) (lf 1008908577555300357) (lf 14966841487) (lf 14966841487)) (node (lf 175926021586976) (lf 7600977394952135344186) (lf 175926021586976) (lf 175926021586976)) (node (lf 53332689952801) (lf 1044959918052671508) (lf 53332689952801) (lf 53332689952801)) (node (lf 3514795) (lf 1153030366995988512) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253511) (lf 3359043) (lf 1153043563551637572) (lf 1253511)) (node (lf 3959775243) (lf 1135026961187028999) (lf 3959775243) (lf 3959775243)) (node (lf 1679437) (lf 1026932873683042380) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 1022424879901212728) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11879456911) (lf 3178857) (lf 11879456911) (lf 11879456911)) (node (lf 16174686353) (lf 7527109346167288709164) (lf 16174686353) (lf 16174686353)) (node (lf 123709085573325) (lf 1135039055815114836) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194343) (lf 1153002877862707212) (lf 16175194343) (lf 16175194343))) (node (node (lf 1794203) (lf 1035922479140667397) (lf 1794203) (lf 1794203)) (node (lf 3825639449) (lf 918833285667848244) (lf 3825639449) (lf 3825639449)) (node (lf 12691792317210304249880) (lf 1022407284762116108) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 66528440295513) (lf 1153030366190682132) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 15100813465) (lf 1135009369000722439) (lf 15100813465) (lf 15100813465)) (node (lf 55531042054213) (lf 927843785873408058) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248821409) (lf 1022413882771505178) (lf 17248821409) (lf 17248821409)) (node (lf 3244303) (lf 7969876235535350530084) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286739) (lf 3178785) (lf 1153029268558086192) (lf 286739)) (node (lf 88253503491431971867082756) (lf 112159246762060) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893181639) (lf 8855446063959214129210) (lf 13893181639) (lf 13893181639)) (node (lf 13134568224772871192612) (lf 1022424878290599968) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 2885902347) (lf 3359055) (lf 2885902347) (lf 2885902347)) (node (lf 97318390292621) (lf 1080989263820882020) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906513101) (lf 8486484171881704013902) (lf 15906513101) (lf 15906513101)) (node (lf 614443) (lf 122058407960670) (lf 614443) (lf 614443))) (node (node (lf 7748434236364146507923) (lf 3424627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387139475112869924) (lf 8265069181109560524844) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 5704933395) (lf 1080983765390327898) (lf 5704933395) (lf 5704933395)) (node (lf 141303419314385) (lf 1153040261258608652) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1319061) (lf 98965106884660) (lf 1319061) (lf 1319061)) (node (lf 9224227824150620029098) (lf 1135006070466052148) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980336845) (lf 1022407284896333838) (lf 16980336845) (lf 16980336845)) (node (lf 208915598884972) (lf 1153049058022850582) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 172037) (lf 3244331) (lf 8191210153817619808312) (lf 172037)) (node (lf 15503532199) (lf 123154362794068) (lf 15503532199) (lf 15503532199)) (node (lf 7047159881) (lf 1135009369135480890) (lf 7047159881) (lf 7047159881)) (node (lf 131407277777095) (lf 1044959919126413348) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9887797121270329483268) (lf 3277145) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12819243179) (lf 126452897923174) (lf 12819243179) (lf 12819243179)) (node (lf 122609573945543) (lf 9298239990318203011150) (lf 122609573945543) (lf 122609573945543)) (node (lf 1941613) (lf 1044959921273897028) (lf 1941613) (lf 1941613))) (node (node (lf 2214797335) (lf 3473789) (lf 2214797335) (lf 2214797335)) (node (lf 6936804533563976614036) (lf 981879284820557868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967054547) (lf 1135030259722158176) (lf 14967054547) (lf 14967054547)) (node (lf 13651140118577370775602) (lf 1153025967741452302) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 12819112079) (lf 98964502642693) (lf 12819112079) (lf 12819112079)) (node (lf 1564735) (lf 1026919679140855860) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 1022407285298987028) (lf 123710025195727) (lf 123710025195727)) (node (lf 17249042656) (lf 7305658338692754096160) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 204807) (lf 3359035) (lf 999917877149286488) (lf 204807)) (node (lf 12416524455) (lf 138547525812308) (lf 12416524455) (lf 12416524455)) (node (lf 5302214667) (lf 8855419052257054507084) (lf 5302214667) (lf 5302214667)) (node (lf 66528037642341) (lf 1022431476434206768) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140973581) (lf 3473761) (lf 1140973581) (lf 1140973581)) (node (lf 1450033) (lf 138547391611004) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 1135030259721961556) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676941) (lf 140752723837016) (lf 15906676941) (lf 15906676941))) (node (node (lf 14563942553) (lf 918828890909671468) (lf 14563942553) (lf 14563942553)) (node (lf 11437512784544570687526) (lf 1080958477025542188) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1108007568621060246) (lf 126452293894246) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 16980549861) (lf 1153011674492731412) (lf 16980549861) (lf 16980549861))) (node (node (lf 999903581619568782) (lf 1026922978548154426) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 4765294659) (lf 8412634134196832010298) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457250336) (lf 1022408384944848918) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211529) (lf 1153049058693939232) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1253509) (lf 3195205) (lf 1153043563685855302) (lf 1253509)) (node (lf 12550774955) (lf 119855828156506) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 1035940072937799756) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 1022435875017654328) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14026940557) (lf 3309929) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 8264979109117012951084) (lf 1466419) (lf 1466419)) (node (lf 132506252353743) (lf 138546921832532) (lf 132506252353743) (lf 132506252353743)) (node (lf 1958119) (lf 1153009474932572172) (lf 1958119) (lf 1958119))) (node (node (lf 12550627475) (lf 94566926450732) (lf 12550627475) (lf 12550627475)) (node (lf 101716906541208) (lf 918833288083767348) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101272217) (lf 1022418279878557708) (lf 15101272217) (lf 15101272217)) (node (lf 1693419988264484920) (lf 1153049057888632852) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 3422855203) (lf 102263037575175) (lf 3422855203) (lf 3422855203)) (node (lf 97926681115941660810297348) (lf 1008908577555513402) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345375905) (lf 124807187480602) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178773) (lf 1153043561404153892) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3326241) (lf 1153040263674527792) (lf 1138823)) (node (lf 125906229436579) (lf 1035941170838618117) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503843527) (lf 1026922977675739194) (lf 15503843527) (lf 15503843527)) (node (lf 128108474179749) (lf 1022439171941974048) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10403045515) (lf 3244369) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511117) (lf 1135032459349426276) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707800064226900869260) (lf 981897976920883278) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056429) (lf 17181409379) (lf 2056429) (lf 2056429))) (node (node (lf 10182836929063844724740) (lf 3375481) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447603) (lf 981879282807242796) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728707) (lf 119855224127578) (lf 1728707) (lf 1728707)) (node (lf 9445818464107210014928) (lf 1153003977508569102) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12684796045) (lf 1026919680013271092) (lf 12684796045) (lf 12684796045)) (node (lf 9224227823600260169882) (lf 8486484157588052852788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2072801) (lf 103363623280654) (lf 2072801) (lf 2072801)) (node (lf 17249050813) (lf 7010591495007622332442) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 1220741) (lf 3457325) (lf 1153029269094957112) (lf 1220741)) (node (lf 2751782949) (lf 126450682986501) (lf 2751782949) (lf 2751782949)) (node (lf 15638012103) (lf 8855365009061525962828) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394278) (lf 124807187578918) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7527046280383705464964) (lf 3391835) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468647) (lf 131950321844336) (lf 16040468647) (lf 16040468647)) (node (lf 131405666967695) (lf 1135020364251758670) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194605) (lf 1022439174492110918) (lf 7584194605) (lf 7584194605))) (node (node (lf 3825410069) (lf 3383707) (lf 3825410069) (lf 3825410069)) (node (lf 9002857884217955877012) (lf 1008900882584829996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577716441) (lf 1035953266674679908) (lf 16577716441) (lf 16577716441)) (node (lf 2007251) (lf 1153040261392826382) (lf 2007251) (lf 2007251))) (node (node (lf 12819062935) (lf 918836587625283642) (lf 12819062935) (lf 12819062935)) (node (lf 8523341883) (lf 9298194940028278063156) (lf 8523341883) (lf 8523341883)) (node (lf 15101321423) (lf 1022418280415428628) (lf 15101321423) (lf 15101321423)) (node (lf 3162371) (lf 1153018272367902752) (lf 3162371) (lf 3162371)))) (node (node (node (lf 204817) (lf 3506491) (lf 1153029269497610302) (lf 204817)) (node (lf 15637749925) (lf 9060728916) (lf 15637749925) (lf 15637749925)) (node (lf 14698520779) (lf 8855446073854818779212) (lf 14698520779) (lf 14698520779)) (node (lf 66528037642313) (lf 140752723509296) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2214731789) (lf 3391845) (lf 2214731789) (lf 2214731789)) (node (lf 7583703085) (lf 7527082324569524437036) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192781) (lf 125352379449428) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906480301) (lf 140754334498910) (lf 15906480301) (lf 15906480301))) (node (node (lf 50031738707979) (lf 94566926155820) (lf 50031738707979) (lf 50031738707979)) (node (lf 11437512784544167936022) (lf 7527109350565335220276) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1777753) (lf 1135039055949430896) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 7010591491709087449108) (lf 2023543) (lf 2023543))) (node (node (lf 6509830169) (lf 1035930175722176519) (lf 6509830169) (lf 6509830169)) (node (lf 14161584323) (lf 9298077849736501100602) (lf 14161584323) (lf 14161584323)) (node (lf 15101321377) (lf 124807187447830) (lf 15101321377) (lf 15101321377)) (node (lf 3326217) (lf 846777896021721124) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384593) (lf 3342661) (lf 1153049061915164752) (lf 1384593)) (node (lf 1400971) (lf 1080987064931844192) (lf 1400971) (lf 1400971)) (node (lf 100344827885064449117683724) (lf 1135019264605880396) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909421) (lf 140749837393976) (lf 909421) (lf 909421))) (node (node (lf 7674638256168252850316) (lf 3457387) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 483379) (lf 9297996777246626889772) (lf 483379) (lf 483379)) (node (lf 132506252353741) (lf 1008926171352268890) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129454063665) (lf 1153018271025725452) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805797013) (lf 94566456066053) (lf 10805797013) (lf 10805797013)) (node (lf 12416516248) (lf 8043708256622689763380) (lf 12416516248) (lf 12416516248)) (node (lf 12765696389844703002698) (lf 1022424876948422668) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1024123) (lf 1153011674626949142) (lf 1024123) (lf 1024123))) (node (node (lf 12013838499) (lf 981896878013235276) (lf 12013838499) (lf 12013838499)) (node (lf 918844288368394372) (lf 102262635135034) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811075) (lf 1022435873004388378) (lf 811075) (lf 811075)) (node (lf 3293461) (lf 1044938478783889446) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3277079) (lf 1153035864956862502) (lf 155653)) (node (lf 29140078338083) (lf 1080976069815566412) (lf 29140078338083) (lf 29140078338083)) (node (lf 1630279) (lf 8486484160886587736122) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 1022408385615937568) (lf 1859747) (lf 1859747))) (node (node (lf 7379454317793767374980) (lf 3293511) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 24741897609229) (lf 1135030260460388448) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432139) (lf 1026933971449708622) (lf 14027432139) (lf 14027432139)) (node (lf 909411) (lf 124807724630084) (lf 909411) (lf 909411))) (node (node (lf 1812127763) (lf 3441009) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 8265060173910305767468) (lf 12148170915) (lf 12148170915)) (node (lf 8855378520966094717072) (lf 1026940569861783642) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312604388730732592) (lf 972880883000999948) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12684845205) (lf 837768490630152199) (lf 12684845205) (lf 12684845205)) (node (lf 11585104751532957909034) (lf 927840487741177908) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14967070923) (lf 1044959917515800588) (lf 14967070923) (lf 14967070923)) (node (lf 2056411) (lf 140750106050582) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597579) (lf 3227941) (lf 972880885953790008) (lf 1597579)) (node (lf 8412526037914533249156) (lf 1135020364117164039) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286983) (lf 9298194943326812946490) (lf 5973286983) (lf 5973286983)) (node (lf 9003056068993060733092) (lf 1022418281489170468) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 126451891093509) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232238784527) (lf 9298185947122674466894) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958091) (lf 1044959920871243838) (lf 1958091) (lf 1958091))) (node (node (lf 810731505810817156) (lf 3539321) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447589) (lf 94566053740588) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972369429) (lf 9298185957018279116896) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445818463007429755056) (lf 1153011674090078222) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10805797015) (lf 1080962875676033076) (lf 10805797015) (lf 10805797015)) (node (lf 139100906021037) (lf 8412724202890844700724) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701915) (lf 1022435872199081998) (lf 69825498701915) (lf 69825498701915)) (node (lf 14093884496544902529086) (lf 1153029267081691162) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 188423) (lf 3391797) (lf 1153040264211398712) (lf 188423)) (node (lf 3825541157) (lf 131950455947348) (lf 3825541157) (lf 3825541157)) (node (lf 15638077641) (lf 1035940071327039564) (lf 15638077641) (lf 15638077641)) (node (lf 62129454243941) (lf 1044959919260631078) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1216014781350232070) (lf 3162463) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 12819161231) (lf 138546787581959) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092566125297806) (lf 119854821228628) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389500973) (lf 1044959922079203408) (lf 8389500973) (lf 8389500973))) (node (node (lf 10268893333) (lf 3539327) (lf 10268893333) (lf 10268893333)) (node (lf 7986470969) (lf 1026915281094344748) (lf 7986470969) (lf 7986470969)) (node (lf 14967005335) (lf 1135032458745413732) (lf 14967005335) (lf 14967005335)) (node (lf 2056419) (lf 1153003977911222292) (lf 2056419) (lf 2056419))) (node (node (lf 12819030159) (lf 102260219002887) (lf 12819030159) (lf 12819030159)) (node (lf 3825606689) (lf 1135006070466347060) (lf 3825606689) (lf 3825606689)) (node (lf 1843297) (lf 1022431474555158548) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 140750106132512) (lf 3293443) (lf 3293443)))) (node (node (node (lf 598057) (lf 3440961) (lf 1153030369411907652) (lf 598057)) (node (lf 3020251171) (lf 1080983766396960858) (lf 3020251171) (lf 3020251171)) (node (lf 14698504387) (lf 8855464088253328293964) (lf 14698504387) (lf 14698504387)) (node (lf 108807751488355205353373736) (lf 855785090914435128) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5436219409) (lf 3359079) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 810742498980167724) (lf 11879686289) (lf 11879686289)) (node (lf 101553901283135817486237712) (lf 1135033558256894036) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735143) (lf 6051198665889813790732) (lf 8523735143) (lf 8523735143))) (node (node (lf 1269907) (lf 981879285827190828) (lf 1269907) (lf 1269907)) (node (lf 991289) (lf 837768494790950964) (lf 991289) (lf 991289)) (node (lf 66526426865689) (lf 1022399588180606988) (lf 66526426865689) (lf 66526426865689)) (node (lf 1040503) (lf 999902481302142996) (lf 1040503) (lf 1040503))) (node (node (lf 1843361) (lf 102263642062906) (lf 1843361) (lf 1843361)) (node (lf 55530505150531) (lf 8412643141396086767674) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101272225) (lf 1022405086678351898) (lf 15101272225) (lf 15101272225)) (node (lf 3326221) (lf 972880884611612708) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548871) (lf 3195163) (lf 140750106263600) (lf 548871)) (node (lf 55528357437477) (lf 1135019265344110668) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027736542807803314182) (lf 981886981804605498) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731139018789) (lf 103364831240224) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2885787659) (lf 3457357) (lf 2885787659) (lf 2885787659)) (node (lf 11068532857727317475340) (lf 1035953265466703877) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027432133) (lf 113258154065998) (lf 14027432133) (lf 14027432133)) (node (lf 811083) (lf 124808529936464) (lf 811083) (lf 811083))) (node (node (lf 10134659219) (lf 3539313) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 918828890439909420) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 1035947769116541018) (lf 1728595) (lf 1728595)) (node (lf 141303419347153) (lf 1153029266142167052) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1548443) (lf 927840488210939956) (lf 1548443) (lf 1548443)) (node (lf 94905178124557991190806554) (lf 1035926877187506228) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101288653) (lf 1022399588314824718) (lf 15101288653) (lf 15101288653)) (node (lf 208915598884972) (lf 1153035863883120662) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 7305766438277950718008) (lf 7158066364012550996100)) (node (lf 6912532515) (lf 119855827861588) (lf 6912532515) (lf 6912532515)) (node (lf 7047028805) (lf 1080966173606936634) (lf 7047028805) (lf 7047028805)) (node (lf 57731273252903) (lf 1022425978070679588) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887652990688889487364) (lf 3178841) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709974640019669132) (lf 1135033558995271782) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858300615) (lf 9298194954321929224270) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056395) (lf 1022431477776384068) (lf 2056395) (lf 2056395))) (node (node (lf 1237139) (lf 3391869) (lf 1237139) (lf 1237139)) (node (lf 134702591025301) (lf 8412697176895033917484) (lf 134702591025301) (lf 134702591025301)) (node (lf 1531272257522515988) (lf 1080987063925211232) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 811091) (lf 882808890587643918) (lf 811091) (lf 811091))) (node (node (lf 10805764239) (lf 98965107179572) (lf 10805764239) (lf 10805764239)) (node (lf 16980091061) (lf 1008905281033994292) (lf 16980091061) (lf 16980091061)) (node (lf 1576329145255452762) (lf 140754333843470) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 141304224686305) (lf 1153043560733065242) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1237127) (lf 3359031) (lf 140750643232836) (lf 1237127)) (node (lf 7046897705) (lf 138546787287045) (lf 7046897705) (lf 7046897705)) (node (lf 6107537483) (lf 112158642438220) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642343) (lf 124807187660848) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13892706443) (lf 3342687) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176731369614) (lf 8456699911) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53331750412365) (lf 1035951066443415636) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177933) (lf 140754334384208) (lf 16175177933) (lf 16175177933))) (node (node (lf 12416393365) (lf 810742499852582956) (lf 12416393365) (lf 12416393365)) (node (lf 7986470951) (lf 9298194935630231552044) (lf 7986470951) (lf 7986470951)) (node (lf 16577519767) (lf 9298240003512342544486) (lf 16577519767) (lf 16577519767)) (node (lf 1859763) (lf 1153009475469443092) (lf 1859763) (lf 1859763))) (node (node (lf 855771900466610318) (lf 1008908580038639674) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1441185969377509408) (lf 918836584202731578) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 53332287299617) (lf 140752723279892) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 1153035864554209312) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384583) (lf 3457347) (lf 1153049061109858372) (lf 1384583)) (node (lf 10994520700901422022666) (lf 1135026961925505114) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535388921925) (lf 8855473095452583051340) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789388457) (lf 1022425979412856888) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14026940559) (lf 3211625) (lf 14026940559) (lf 14026940559)) (node (lf 132503030833321) (lf 7600896322462261133356) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595533) (lf 131949851967572) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194319) (lf 1153003977374351372) (lf 16175194319) (lf 16175194319))) (node (node (lf 12550627475) (lf 1035922481221517356) (lf 12550627475) (lf 12550627475)) (node (lf 8120639541) (lf 8043699249423435006004) (lf 8120639541) (lf 8120639541)) (node (lf 12691900403601361141784) (lf 1022408384273760268) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 66528440295481) (lf 1153035863748902932) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1335331) (lf 1135009369739460666) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 9298086856935755857978) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345441489) (lf 828747000475746330) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260687) (lf 1153029267752779812) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548899) (lf 3211553) (lf 8560181059691454447664) (lf 548899)) (node (lf 88255274378863047984037892) (lf 113258758045774) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503794375) (lf 1008908579166224442) (lf 15503794375) (lf 15503794375)) (node (lf 130307766132933) (lf 1022425977802244128) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9597722763) (lf 3457359) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511141) (lf 125353252028516) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027432077) (lf 8855419053356566134862) (lf 14027432077) (lf 14027432077)) (node (lf 109412288176133264657432618) (lf 124809469460574) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1220629) (lf 3473779) (lf 1220629) (lf 1220629)) (node (lf 1387139475112869908) (lf 927836089292013612) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 6107586627) (lf 9298239996915272777818) (lf 6107586627) (lf 6107586627)) (node (lf 141303419314353) (lf 1153043559793541132) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12684894349) (lf 981883683739484212) (lf 12684894349) (lf 12684894349)) (node (lf 9224227824150620029082) (lf 98964502904884) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794253) (lf 1022408384407977998) (lf 1794253) (lf 1794253)) (node (lf 25502392428) (lf 1153009475872096282) (lf 25502392428) (lf 25502392428)))) (node (node (node (lf 303109) (lf 3375405) (lf 1153025970560024632) (lf 303109)) (node (lf 15503515811) (lf 125351037140997) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 927853679062138956) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288167) (lf 140752723410980) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11610988683) (lf 3293529) (lf 11610988683) (lf 11610988683)) (node (lf 11879669903) (lf 1135039056419192944) (lf 11879669903) (lf 11879669903)) (node (lf 131405666967751) (lf 1080977168723214414) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194661) (lf 140752723673156) (lf 7584194661) (lf 7584194661))) (node (node (lf 3825410071) (lf 3506557) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424759972) (lf 9298140892434703007788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564352199) (lf 123153759010912) (lf 14564352199) (lf 14564352199)) (node (lf 2023669) (lf 1153029266276384782) (lf 2023669) (lf 2023669))) (node (node (lf 14966595727) (lf 98964973010996) (lf 14966595727) (lf 14966595727)) (node (lf 516155) (lf 1026919679543509044) (lf 516155) (lf 516155)) (node (lf 15101321435) (lf 1022408384810631188) (lf 15101321435) (lf 15101321435)) (node (lf 141304157569248) (lf 8560036935707285307424) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 335879) (lf 3391803) (lf 140751985410136) (lf 335879)) (node (lf 15637749927) (lf 8456404997) (lf 15637749927) (lf 15637749927)) (node (lf 6107521035) (lf 981896877006602316) (lf 6107521035) (lf 6107521035)) (node (lf 62129454227529) (lf 1022435874480783408) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214731791) (lf 3490145) (lf 2214731791) (lf 2214731791)) (node (lf 3288703017) (lf 138546921832455) (lf 3288703017) (lf 3288703017)) (node (lf 62128917192783) (lf 123153758814292) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906676909) (lf 1044959923018727518) (lf 15906676909) (lf 15906676909))) (node (node (lf 14564139161) (lf 927836090164428844) (lf 14564139161) (lf 14564139161)) (node (lf 11437512784544570687510) (lf 1135001672419835948) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1108004269683425430) (lf 1135033558391292006) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16980549813) (lf 6789194534027151147028) (lf 16980549813) (lf 16980549813))) (node (node (lf 999903581619536014) (lf 1026922978682372154) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 97322144410151951708749891) (lf 8486421110491804434490) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101321433) (lf 1022413882503069718) (lf 15101321433) (lf 15101321433)) (node (lf 3227913) (lf 7231916400593078714404) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384581) (lf 3227973) (lf 1153049061244076102) (lf 1384581)) (node (lf 11611234443) (lf 1026943867054456839) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 1080976068808933452) (lf 59928551661581) (lf 59928551661581)) (node (lf 1049465172316979368) (lf 1044959920468590648) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11879587985) (lf 3342697) (lf 11879587985) (lf 11879587985)) (node (lf 434227) (lf 8412553061706957799468) (lf 434227) (lf 434227)) (node (lf 123709085573265) (lf 8412724223781565628506) (lf 123709085573265) (lf 123709085573265)) (node (lf 1958095) (lf 6789140486433576091660) (lf 1958095) (lf 1958095))) (node (node (lf 14698111123) (lf 1135001672419213317) (lf 14698111123) (lf 14698111123)) (node (lf 12416614568) (lf 9298077846437966217268) (lf 12416614568) (lf 12416614568)) (node (lf 123159866572952) (lf 103363489062924) (lf 123159866572952) (lf 123159866572952)) (node (lf 1693419988264353848) (lf 1153006177068728342) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 87650737709102135901454371) (lf 102263642112058) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 125907571876035) (lf 1026922976333430842) (lf 125907571876035) (lf 125907571876035)) (node (lf 9445746397715736690848) (lf 1022424877887946778) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3195157) (lf 1153049058962374692) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204359) (lf 3359011) (lf 1153043562209460272) (lf 1204359)) (node (lf 125906229469349) (lf 1035941173053407310) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486430125394151096454) (lf 9298185936127558189114) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705543946405) (lf 1044959918857977888) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 13624270987) (lf 3260753) (lf 13624270987) (lf 13624270987)) (node (lf 130304812916909) (lf 125353252077668) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695823) (lf 1008919574282502222) (lf 1695823) (lf 1695823)) (node (lf 1941707) (lf 17181728956) (lf 1941707) (lf 1941707))) (node (node (lf 10182981044251920580612) (lf 3408249) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101716973740197) (lf 1008900880974118956) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728659) (lf 1135026961321525338) (lf 1728659) (lf 1728659)) (node (lf 9445818464107210014896) (lf 6789122473134578204686) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1220749) (lf 1035926877187244037) (lf 1220749) (lf 1220749)) (node (lf 103916399665325) (lf 8855419039062914973748) (lf 103916399665325) (lf 103916399665325)) (node (lf 2072781) (lf 124807187382286) (lf 2072781) (lf 2072781)) (node (lf 16980549821) (lf 8191183115727181119514) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1351813) (lf 3244337) (lf 8191246182614638837816) (lf 1351813)) (node (lf 3288670247) (lf 126452897726548) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 927853681478058060) (lf 14027399365) (lf 14027399365)) (node (lf 8781695141208057757862) (lf 1022424878693253158) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1171471) (lf 3440987) (lf 1171471) (lf 1171471)) (node (lf 12819243151) (lf 131949851967495) (lf 12819243151) (lf 12819243151)) (node (lf 122609439662223) (lf 1008926169741606996) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389501029) (lf 1044959921408114758) (lf 8389501029) (lf 8389501029))) (node (node (lf 5972893717) (lf 3408255) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424645268) (lf 9298167914032467279916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967054487) (lf 9298194966416557129828) (lf 14967054487) (lf 14967054487)) (node (lf 2007219) (lf 1153043559927758862) (lf 2007219) (lf 2007219))) (node (node (lf 14966546583) (lf 927843783054671879) (lf 14966546583) (lf 14966546583)) (node (lf 1564859) (lf 1035926878798266420) (lf 1564859) (lf 1564859)) (node (lf 14967070927) (lf 103364025933844) (lf 14967070927) (lf 14967070927)) (node (lf 3187075) (lf 7010591498306157215776) (lf 3187075) (lf 3187075)))) (node (node (node (lf 335889) (lf 3522875) (lf 1153030369009254462) (lf 335889)) (node (lf 12416589993) (lf 1008926172224684122) (lf 12416589993) (lf 12416589993)) (node (lf 13758980235) (lf 1008918474770874444) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642281) (lf 140749300523056) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3288473613) (lf 3424613) (lf 3288473613) (lf 3288473613)) (node (lf 7583703081) (lf 810742496564248620) (lf 7583703081) (lf 7583703081)) (node (lf 53331750395921) (lf 1135032458745249876) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 140753059471464) (lf 1957999) (lf 1957999))) (node (node (lf 1270046982567772170) (lf 94567060373548) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1515577) (lf 7600896326860307644468) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 138546921832568) (lf 53332287332425) (lf 53332287332425)) (node (lf 8523817079) (lf 7231952420594004721684) (lf 8523817079) (lf 8523817079))) (node (node (lf 6509830161) (lf 1035930177937129530) (lf 6509830161) (lf 6509830161)) (node (lf 13624729795) (lf 918836587021303866) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179345) (lf 1022424877619511318) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178765) (lf 7231952429390097743908) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1646737) (lf 3162439) (lf 1153043564893814872) (lf 1646737)) (node (lf 12550758563) (lf 123154228772960) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386380) (lf 112158642733132) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 893027) (lf 140754334187576) (lf 893027) (lf 893027))) (node (node (lf 1204243) (lf 3506539) (lf 1204243) (lf 1204243)) (node (lf 417827) (lf 837764097147093036) (lf 417827) (lf 417827)) (node (lf 132506252353737) (lf 9298167939321234718810) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510992464) (lf 846777894411108364) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805797005) (lf 94566926499884) (lf 10805797005) (lf 10805797005)) (node (lf 101716906541208) (lf 8265069185507607035956) (lf 101716906541208) (lf 101716906541208)) (node (lf 12765696389844703002650) (lf 1022425976460066828) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1040507) (lf 7305658333195195957270) (lf 1040507) (lf 1040507))) (node (node (lf 11476983971) (lf 1026932874152804428) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 1135009369000935482) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811043) (lf 1044959918455324698) (lf 811043) (lf 811043)) (node (lf 3326229) (lf 140750106181670) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90119) (lf 3293463) (lf 7231952435987167510576) (lf 90119)) (node (lf 55528357404707) (lf 112159112495180) (lf 55528357404707) (lf 55528357404707)) (node (lf 56630151028807) (lf 8855419042361449857082) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876069) (lf 1022413883174158368) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3342663) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 123153758814213) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 1080977167783460942) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007727) (lf 108864268427334) (lf 1007727) (lf 1007727))) (node (node (lf 5570224147) (lf 3457393) (lf 5570224147) (lf 5570224147)) (node (lf 12148170899) (lf 8855355984270085161004) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906966672) (lf 9298185953719744233562) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192074417) (lf 140750105968652) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1269909) (lf 918833285130780677) (lf 1269909) (lf 1269909)) (node (lf 11585104751532957909018) (lf 981883680853753908) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14967070875) (lf 140752723214348) (lf 14967070875) (lf 14967070875)) (node (lf 2056379) (lf 1153025968278323222) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1335443) (lf 3260709) (lf 999902483718062136) (lf 1335443)) (node (lf 8412526040113556504708) (lf 1135020364855738446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028807) (lf 1035930177333149754) (lf 7047028807) (lf 7047028807)) (node (lf 9003074083391570215076) (lf 103365099675684) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 42332338626571) (lf 3473749) (lf 42332338626571) (lf 42332338626571)) (node (lf 8707709976289488486564) (lf 126452897874022) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232104501263) (lf 1026933973194670158) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958059) (lf 140750239850558) (lf 1958059) (lf 1958059))) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 1135001672419541036) (lf 103916265447573) (lf 103916265447573)) (node (lf 46734814781461) (lf 8855473106447699329120) (lf 46734814781461) (lf 46734814781461)) (node (lf 974947) (lf 1153012773601722382) (lf 974947) (lf 974947))) (node (node (lf 10805797007) (lf 98964099989509) (lf 10805797007) (lf 10805797007)) (node (lf 16980091067) (lf 8855446060660679245876) (lf 16980091067) (lf 16980091067)) (node (lf 69825498701903) (lf 1022439170734014478) (lf 69825498701903) (lf 69825498701903)) (node (lf 14093884496544902398014) (lf 1153030366593335322) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 319495) (lf 3424565) (lf 1153043562746331192) (lf 319495)) (node (lf 7046766629) (lf 8926462036) (lf 7046766629) (lf 7046766629)) (node (lf 15638143177) (lf 1080976068271833164) (lf 15638143177) (lf 15638143177)) (node (lf 66527500755045) (lf 140752723427366) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187983) (lf 3244383) (lf 1187983) (lf 1187983)) (node (lf 855780697633505422) (lf 138547525812344) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8781650092566125265038) (lf 1135026961187029076) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315497005) (lf 140751447810128) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805780631) (lf 8926167047) (lf 10805780631) (lf 10805780631)) (node (lf 3825524759) (lf 9298185928430976794668) (lf 3825524759) (lf 3825524759)) (node (lf 14161600663) (lf 125352782266468) (lf 14161600663) (lf 14161600663)) (node (lf 2056403) (lf 1153006176934510612) (lf 2056403) (lf 2056403))) (node (node (lf 14966513807) (lf 102263641767994) (lf 14966513807) (lf 14966513807)) (node (lf 175926021652528) (lf 98964503199796) (lf 175926021652528) (lf 175926021652528)) (node (lf 53332690018385) (lf 1022435872601735188) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326211) (lf 1153025968949411872) (lf 3326211) (lf 3326211)))) (node (node (node (lf 79791760605869320014184452) (lf 3522881) (lf 1153035866970128452) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 119855828107354) (lf 3959791659) (lf 3959791659)) (node (lf 14698504331) (lf 1026932873280389196) (lf 14698504331) (lf 14698504331)) (node (lf 132506789404901) (lf 1022421581366280248) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9731956877) (lf 3424615) (lf 9731956877) (lf 9731956877)) (node (lf 16174686381) (lf 9297969755648862617644) (lf 16174686381) (lf 16174686381)) (node (lf 101553901350691461298454544) (lf 126452293746772) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449927759) (lf 6789068428839538032652) (lf 7449927759) (lf 7449927759))) (node (node (lf 1269899) (lf 1026915281966759980) (lf 1269899) (lf 1269899)) (node (lf 8120639529) (lf 9297996781644673400884) (lf 8120639529) (lf 8120639529)) (node (lf 66526963769417) (lf 1022401787203895308) (lf 66526963769417) (lf 66526963769417)) (node (lf 974951) (lf 140750106034196) (lf 974951) (lf 974951))) (node (node (lf 15100813465) (lf 1135009369000722437) (lf 15100813465) (lf 15100813465)) (node (lf 55531042021443) (lf 8486430117691059191866) (lf 55531042021443) (lf 55531042021443)) (node (lf 17248821457) (lf 1022407285701640218) (lf 17248821457) (lf 17248821457)) (node (lf 3162383) (lf 140750106165284) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155659) (lf 3244315) (lf 1153025970023153712) (lf 155659)) (node (lf 55528894308389) (lf 112158642372613) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106405347334) (lf 8412724206189379584058) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13134568226422340206660) (lf 124807187529760) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 1812062219) (lf 3490125) (lf 1812062219) (lf 1812062219)) (node (lf 97318390292645) (lf 1035953267547095140) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 8265123242996786741326) (lf 130306155323589) (lf 130306155323589)) (node (lf 811051) (lf 118759873077336) (lf 811051) (lf 811051))) (node (node (lf 10403094675) (lf 3359091) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 927836086876094508) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107603027) (lf 9298194960918998990938) (lf 6107603027) (lf 6107603027)) (node (lf 141303419347121) (lf 1153030365653811212) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10805747853) (lf 98964972666932) (lf 10805747853) (lf 10805747853)) (node (lf 105016045559979) (lf 1080962874132299828) (lf 105016045559979) (lf 105016045559979)) (node (lf 16980386011) (lf 1022401787338113038) (lf 16980386011) (lf 16980386011)) (node (lf 25502392442) (lf 1153040261929697302) (lf 25502392442) (lf 25502392442)))) (node (node (node (lf 1089541) (lf 3309863) (lf 7674701319752812838968) (lf 1089541)) (node (lf 10847144904496058220550) (lf 123154228576340) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973352521) (lf 1135009369001230394) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798918) (lf 1022431475628900388) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887797105876965343236) (lf 3211609) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709976289488437388) (lf 126452293746693) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609573945547) (lf 1035941172449427534) (lf 122609573945547) (lf 122609573945547)) (node (lf 1663147) (lf 1022435875822960708) (lf 1663147) (lf 1663147))) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 8486484153190006341676) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531270608053633044) (lf 9298240000213807661152) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 811059) (lf 999902480899489806) (lf 811059) (lf 811059))) (node (node (lf 12819112087) (lf 1135006070465789957) (lf 12819112087) (lf 12819112087)) (node (lf 16980091053) (lf 8486529193584326639668) (lf 16980091053) (lf 16980091053)) (node (lf 1576329145255452750) (lf 1022401787740766228) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 141304157569248) (lf 1153049058291286042) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 1368199) (lf 3408183) (lf 140750777450566) (lf 1368199)) (node (lf 11342766245) (lf 138547391594580) (lf 11342766245) (lf 11342766245)) (node (lf 5302214723) (lf 8265123241897275113548) (lf 5302214723) (lf 5302214723)) (node (lf 62129454243913) (lf 1022421580829409328) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1695887) (lf 3375457) (lf 1695887) (lf 1695887)) (node (lf 1071961176731336846) (lf 9060728952) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62127843434573) (lf 1080987063388209236) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177901) (lf 1022439175700070488) (lf 16175177901) (lf 16175177901))) (node (node (lf 14563877013) (lf 837764097616855084) (lf 14563877013) (lf 14563877013)) (node (lf 7986274327) (lf 1035922480751755308) (lf 7986274327) (lf 7986274327)) (node (lf 1108007568621060294) (lf 1080990362862747750) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1728691) (lf 6789140490831622602772) (lf 1728691) (lf 1728691))) (node (node (lf 999887088542466190) (lf 1008908577555300359) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 175925618933792) (lf 8043699252721969889338) (lf 175925618933792) (lf 175925618933792)) (node (lf 1585320401457315920) (lf 140754333892628) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3383707) (lf 1153040262600785952) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646727) (lf 3490115) (lf 1153035867104346182) (lf 1646727)) (node (lf 1417387) (lf 119855223881733) (lf 1417387) (lf 1417387)) (node (lf 44535388921869) (lf 1035940072535146572) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080992019110461640) (lf 1022431476971077688) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10805715085) (lf 3228009) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 837764094328520748) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085573321) (lf 138546787582036) (lf 123709085573321) (lf 123709085573321)) (node (lf 1974511) (lf 6493974566855176880140) (lf 1974511) (lf 1974511))) (node (node (lf 12550627467) (lf 1080958477495304236) (lf 12550627467) (lf 12550627467)) (node (lf 8120639529) (lf 8265060178308352278580) (lf 8120639529) (lf 8120639529)) (node (lf 12691900407449987383320) (lf 1022413881831981068) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 66527500640313) (lf 1153040261795479572) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2617548835) (lf 102263037575173) (lf 2617548835) (lf 2617548835)) (node (lf 97926090784102505085681668) (lf 927843786276061242) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709622460577) (lf 1022418280818081818) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293455) (lf 1153030367264423972) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244321) (lf 1153030368069730352) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 981897977524863054) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893165251) (lf 9298167921729048674362) (lf 13893165251) (lf 13893165251)) (node (lf 134705812644037) (lf 1022431475360464928) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11476770955) (lf 3178833) (lf 11476770955) (lf 11476770955)) (node (lf 97318390243469) (lf 125352379449351) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 981897976518230094) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958125) (lf 127555966140515) (lf 1958125) (lf 1958125))) (node (node (lf 46732801122323) (lf 3539315) (lf 46732801122323) (lf 46732801122323)) (node (lf 11363446580124630417428) (lf 9298086849239174463532) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6107586579) (lf 1080983765792981082) (lf 6107586579) (lf 6107586579)) (node (lf 132506789224625) (lf 1153049057351761932) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1319053) (lf 1008905279020367877) (lf 1319053) (lf 1319053)) (node (lf 9224227824150619963546) (lf 8265123228703135580212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2072795) (lf 1022413881966198798) (lf 2072795) (lf 2072795)) (node (lf 17249050861) (lf 1153018271965249562) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 565253) (lf 3391789) (lf 7969876246530466807864) (lf 565253)) (node (lf 1035920284480454790) (lf 125353251864660) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399367) (lf 8043708269816829296716) (lf 14027399367) (lf 14027399367)) (node (lf 128108608413863) (lf 1022418281623388198) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13758472331) (lf 3342681) (lf 13758472331) (lf 13758472331)) (node (lf 12819243175) (lf 1135039056553410672) (lf 12819243175) (lf 12819243175)) (node (lf 114912858267791) (lf 1135020364117508174) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389533805) (lf 1022431477910601798) (lf 8389533805) (lf 8389533805))) (node (node (lf 5972893719) (lf 3539325) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424759956) (lf 981879285223211052) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564352151) (lf 1135030259856408672) (lf 14564352151) (lf 14564352151)) (node (lf 2056437) (lf 1153030365788028942) (lf 2056437) (lf 2056437))) (node (node (lf 14966841505) (lf 98964502642695) (lf 14966841505) (lf 14966841505)) (node (lf 8523341883) (lf 8855473082258443518004) (lf 8523341883) (lf 8523341883)) (node (lf 15101321423) (lf 1022413882368851988) (lf 15101321423) (lf 15101321423)) (node (lf 17248944352) (lf 1153012774809681952) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 598023) (lf 3440955) (lf 140752388063326) (lf 598023)) (node (lf 11879653541) (lf 8926511188) (lf 11879653541) (lf 11879653541)) (node (lf 13893214411) (lf 9298140910026889052236) (lf 13893214411) (lf 13893214411)) (node (lf 66527500738633) (lf 1044959919931719728) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473615) (lf 3514795) (lf 3288473615) (lf 3288473615)) (node (lf 62125695672361) (lf 138547525828732) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750395977) (lf 1035953265466703956) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980484301) (lf 140752387334238) (lf 16980484301) (lf 16980484301))) (node (node (lf 1269787) (lf 927836090298646572) (lf 1269787) (lf 1269787)) (node (lf 11437512781245633052694) (lf 94566456688684) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1108007568620961942) (lf 1135039055815180400) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 16443547829) (lf 7010555462912068419604) (lf 16443547829) (lf 16443547829))) (node (node (lf 999903581216882830) (lf 1035930175722176517) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 13356277955) (lf 8855355991966666555450) (lf 13356277955) (lf 13356277955)) (node (lf 15101321425) (lf 1022418280549646358) (lf 15101321425) (lf 15101321425)) (node (lf 3260681) (lf 8560081973902582349860) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646725) (lf 3260741) (lf 1153040265822011472) (lf 1646725)) (node (lf 1400995) (lf 1035951066443415557) (lf 1400995) (lf 1400995)) (node (lf 12249124497688531386436) (lf 9298239989218691383372) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1080992019110232232) (lf 140749837197368) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14027071633) (lf 3359083) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 8486340038001930223660) (lf 3959857203) (lf 3959857203)) (node (lf 132505178595473) (lf 8486511200076538052698) (lf 132505178595473) (lf 132505178595473)) (node (lf 1974385) (lf 1153011673955860492) (lf 1974385) (lf 1974385))) (node (node (lf 14698111115) (lf 1135001673023848492) (lf 14698111115) (lf 14698111115)) (node (lf 12416614552) (lf 918833288486420532) (lf 12416614552) (lf 12416614552)) (node (lf 1794139) (lf 124807187365900) (lf 1794139) (lf 1794139)) (node (lf 13872496543862660726840) (lf 6789122477532624715798) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 11208532131) (lf 927853682484691020) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 1035930175722389562) (lf 125907840311491) (lf 125907840311491)) (node (lf 827491) (lf 1022425977399590938) (lf 827491) (lf 827491)) (node (lf 3227925) (lf 1153018272770555942) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335431) (lf 3457315) (lf 1153049059767681072) (lf 1335431)) (node (lf 125906229502117) (lf 1080977169192976462) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 1026922978078392378) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229124) (lf 140752723378208) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11476885643) (lf 3342673) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577741) (lf 125353386295396) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232238784583) (lf 9298167932724164952142) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941675) (lf 17181409403) (lf 1941675) (lf 1941675))) (node (node (lf 83418980840614172431630340) (lf 3424633) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740181) (lf 1026915279752036396) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569923) (lf 8486529217773582450784) (lf 14698569923) (lf 14698569923)) (node (lf 8892402629997261095088) (lf 7674566188674247294990) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1548437) (lf 1035926879268028468) (lf 1548437) (lf 1548437)) (node (lf 12685107381) (lf 981883682867068980) (lf 12685107381) (lf 12685107381)) (node (lf 138553499271372) (lf 1022424877082640398) (lf 138553499271372) (lf 138553499271372)) (node (lf 16980484285) (lf 1153022670011826202) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1613957) (lf 3260721) (lf 1153030368606601272) (lf 1613957)) (node (lf 3825541159) (lf 131948912214021) (lf 3825541159) (lf 3825541159)) (node (lf 14564270277) (lf 9298086866831360507980) (lf 14564270277) (lf 14564270277)) (node (lf 9076843046387410583718) (lf 1022425978204897318) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1215980696489771014) (lf 3473755) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 16040583345) (lf 131950456062064) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092566125297862) (lf 1026940568519524436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315693645) (lf 140752723689542) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825475609) (lf 3441023) (lf 3825475609) (lf 3825475609)) (node (lf 4228325427) (lf 1008900882987483180) (lf 4228325427) (lf 4228325427)) (node (lf 16577667271) (lf 1035953267077333092) (lf 16577667271) (lf 16577667271)) (node (lf 2023651) (lf 1153049057485979662) (lf 2023651) (lf 2023651))) (node (node (lf 12819062927) (lf 927843786880041018) (lf 12819062927) (lf 12819062927)) (node (lf 4228325425) (lf 1080962874669400116) (lf 4228325425) (lf 4228325425)) (node (lf 1827035) (lf 124807187431444) (lf 1827035) (lf 1827035)) (node (lf 3195139) (lf 7969822190140798730272) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598033) (lf 3350935) (lf 1153035866567475262) (lf 598033)) (node (lf 15637815465) (lf 1008926172358901850) (lf 15637815465) (lf 15637815465)) (node (lf 13893198019) (lf 9298167931624653324364) (lf 13893198019) (lf 13893198019)) (node (lf 108807456308923179341512744) (lf 140754334122032) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5435957261) (lf 3457381) (lf 5435957261) (lf 5435957261)) (node (lf 7583703057) (lf 8043591158634331406380) (lf 7583703057) (lf 7583703057)) (node (lf 62127843418129) (lf 125352782102612) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211047) (lf 5903597691702104670220) (lf 7584211047) (lf 7584211047))) (node (node (lf 1270064574753816586) (lf 981879282806915077) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 466997) (lf 837768492375031860) (lf 466997) (lf 466997)) (node (lf 66526963769429) (lf 16845865059) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147495) (lf 7674674278363839266836) (lf 8121147495) (lf 8121147495))) (node (node (lf 1297089471455625232) (lf 1080966174076698682) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8338874188302428700867) (lf 927843783457488954) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345490593) (lf 1022431474689376278) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195149) (lf 7674674287159932289060) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384601) (lf 3211591) (lf 1153049062854688862) (lf 1384601)) (node (lf 12550758539) (lf 123154362990688) (lf 12550758539) (lf 12550758539)) (node (lf 12249124496039062568972) (lf 1135019264740130892) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007725) (lf 104466221916222) (lf 1007725) (lf 1007725))) (node (node (lf 1543675923) (lf 3285391) (lf 1543675923) (lf 1543675923)) (node (lf 3959840803) (lf 7600977387255553949740) (lf 3959840803) (lf 3959840803)) (node (lf 132506252353681) (lf 1008926171754922074) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510992432) (lf 7010591487311040937996) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12684894363) (lf 94566456066055) (lf 12684894363) (lf 12684894363)) (node (lf 1531963) (lf 8412643138097551884340) (lf 1531963) (lf 1531963)) (node (lf 12765696389844702937114) (lf 1022431474018287628) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1007707) (lf 1153012774138593302) (lf 1007707) (lf 1007707))) (node (node (lf 12013854883) (lf 1035940071326973957) (lf 12013854883) (lf 12013854883)) (node (lf 1026930679425286276) (lf 102263037788218) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876195) (lf 140752723329050) (lf 1876195) (lf 1876195)) (node (lf 3162391) (lf 1153025969352065062) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155655) (lf 3326231) (lf 1153022671488221232) (lf 155655)) (node (lf 55528894275619) (lf 112159246712908) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027628456416746422278) (lf 981886981401952314) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 59930430971973) (lf 828750299010629664) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1006739467) (lf 3375437) (lf 1006739467) (lf 1006739467)) (node (lf 11068532859376786292772) (lf 123153758814215) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13758980293) (lf 113257751412814) (lf 13758980293) (lf 13758980293)) (node (lf 909387) (lf 124807858847814) (lf 909387) (lf 909387))) (node (node (lf 3422773267) (lf 3482023) (lf 3422773267) (lf 3422773267)) (node (lf 12550824099) (lf 918828890037256236) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609906933904) (lf 1026940570264436826) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507191877809) (lf 1153025967607234572) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12684845197) (lf 918833288956182580) (lf 12684845197) (lf 12684845197)) (node (lf 11585104751532957843482) (lf 1008905279020630068) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14698504347) (lf 140754333827084) (lf 14698504347) (lf 14698504347)) (node (lf 2072701) (lf 1153029266813255702) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3309861) (lf 140750106329144) (lf 1597587)) (node (lf 8412526040113757855876) (lf 113258154016775) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436416069) (lf 1080966173204283450) (lf 5436416069) (lf 5436416069)) (node (lf 65428391796839) (lf 124807187562532) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 42334217674763) (lf 3490133) (lf 42334217674763) (lf 42334217674763)) (node (lf 8707655931444491223180) (lf 1135033558256893957) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929465414) (lf 8855473096552094679118) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1859787) (lf 140752723623998) (lf 1859787) (lf 1859787))) (node (node (lf 1252013892092182534) (lf 3219847) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 134702859493557) (lf 94566456393772) (lf 134702859493557) (lf 134702859493557)) (node (lf 48933972254741) (lf 1035951067651424352) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 1153018271159943182) (lf 974931) (lf 974931))) (node (node (lf 12819112091) (lf 98964972961844) (lf 12819112091) (lf 12819112091)) (node (lf 12685058221) (lf 1008905280631341108) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451407) (lf 1044959917650018318) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544365527102) (lf 1153035864151556122) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 581639) (lf 3473717) (lf 1153049060304551992) (lf 581639)) (node (lf 3825606697) (lf 8053751815) (lf 3825606697) (lf 3825606697)) (node (lf 1663051) (lf 112158239785036) (lf 1663051) (lf 1663051)) (node (lf 57731273498697) (lf 1022418282294476848) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13892722831) (lf 3277151) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176731369638) (lf 8456699909) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8781650092016033906830) (lf 119855223881812) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177957) (lf 140752723771472) (lf 16175177957) (lf 16175177957))) (node (node (lf 12416393367) (lf 126452897726469) (lf 12416393367) (lf 12416393367)) (node (lf 4228276263) (lf 1026915281496997932) (lf 4228276263) (lf 4228276263)) (node (lf 14966907031) (lf 1135032458879664228) (lf 14966907031) (lf 14966907031)) (node (lf 2056371) (lf 6789122476433113088020) (lf 2056371) (lf 2056371))) (node (node (lf 14966841495) (lf 981886982408585274) (lf 14966841495) (lf 14966841495)) (node (lf 175926021652512) (lf 1135006070600597556) (lf 175926021652512) (lf 175926021652512)) (node (lf 53332690018337) (lf 1022439171136667668) (lf 53332690018337) (lf 53332690018337)) (node (lf 3416479) (lf 1153029267484344352) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187975) (lf 3547567) (lf 1153040265016705092) (lf 1187975)) (node (lf 3959775267) (lf 1135026961187028997) (lf 3959775267) (lf 3959775267)) (node (lf 8043708269824413548682) (lf 9298185946023162839116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608659625) (lf 882806688678707256) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10805715087) (lf 3457383) (lf 10805715087) (lf 10805715087)) (node (lf 16174686377) (lf 810742499382820908) (lf 16174686377) (lf 16174686377)) (node (lf 101553901350691461164236816) (lf 131949449314388) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523735119) (lf 7231790286609372577804) (lf 8523735119) (lf 8523735119))) (node (node (lf 1532059) (lf 1026915282100977708) (lf 1532059) (lf 1532059)) (node (lf 3825639465) (lf 837768495193604148) (lf 3825639465) (lf 3825639465)) (node (lf 66526963769369) (lf 1022405085738827788) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023655) (lf 1153025968144105492) (lf 2023655) (lf 2023655))) (node (node (lf 15100813457) (lf 1135009369605242938) (lf 15100813457) (lf 15100813457)) (node (lf 46734412161093) (lf 8855364999165921312826) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101206689) (lf 1022408385213284378) (lf 15101206689) (lf 15101206689)) (node (lf 3211535) (lf 1153025969217847332) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548875) (lf 3277083) (lf 7969876242132420296752) (lf 548875)) (node (lf 55528894341157) (lf 112158642372615) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106338197510) (lf 8486511182484352008250) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13134568226422340206628) (lf 1022421579755667488) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 2885804043) (lf 3539277) (lf 2885804043) (lf 2885804043)) (node (lf 103915728511147) (lf 1035953267681312868) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724033677) (lf 8412697195586731589710) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007659) (lf 124809066807384) (lf 1007659) (lf 1007659))) (node (node (lf 10403111059) (lf 3391859) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 8043708252224643252268) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704933443) (lf 1035947769519194202) (lf 5704933443) (lf 5704933443)) (node (lf 132507057660081) (lf 1153035863212032012) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12684894357) (lf 98961684070407) (lf 12684894357) (lf 12684894357)) (node (lf 103916399648939) (lf 98964100251700) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843419) (lf 1022405085873045518) (lf 1843419) (lf 1843419)) (node (lf 208915598884972) (lf 1153043560464629782) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 106501) (lf 3326247) (lf 7969849224932702535736) (lf 106501)) (node (lf 11342766243) (lf 123151745449991) (lf 11342766243) (lf 11342766243)) (node (lf 7047094345) (lf 102263038083130) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798886) (lf 1022435873675477028) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000834017446539126980612) (lf 3227993) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879669927) (lf 126452293746695) (lf 11879669927) (lf 11879669927)) (node (lf 114912858300559) (lf 1080977168320561230) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224444023323630321834) (lf 1022439174357893188) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1677910037) (lf 3441021) (lf 1677910037) (lf 1677910037)) (node (lf 134702322458773) (lf 8855419034664868462636) (lf 134702322458773) (lf 134702322458773)) (node (lf 1531272257522401300) (lf 1080987064327864416) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 679987) (lf 140750105985038) (lf 679987) (lf 679987))) (node (node (lf 14966595735) (lf 1135006071070359604) (lf 14966595735) (lf 14966595735)) (node (lf 1135011022429913260) (lf 8855464075059188760628) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101321435) (lf 1022405086275698708) (lf 15101321435) (lf 15101321435)) (node (lf 17249042672) (lf 6789149504627947126816) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 1630343) (lf 3424567) (lf 140751448539216) (lf 1630343)) (node (lf 11879653543) (lf 138546787287047) (lf 11879653543) (lf 11879653543)) (node (lf 6107553867) (lf 8412697194487219961932) (lf 6107553867) (lf 6107553867)) (node (lf 66527500755017) (lf 1022424879364341808) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187857) (lf 3408225) (lf 1187857) (lf 1187857)) (node (lf 1071961176328683662) (lf 138546921832453) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 44535523155985) (lf 123153356161108) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980484325) (lf 1044959922616074328) (lf 16980484325) (lf 16980484325))) (node (node (lf 12416458905) (lf 837764097751072812) (lf 12416458905) (lf 12416458905)) (node (lf 11437260579666500304918) (lf 9298239971626505338924) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 999917878626533526) (lf 1135033558257041510) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 9224480056518695862450) (lf 7231862348601457147924) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 999903581619568790) (lf 1008908580172857402) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1597507) (lf 8265060181606887161914) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315872) (lf 1022405086409916438) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178761) (lf 1153043561135718432) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1187973) (lf 3178821) (lf 1153040265150922822) (lf 1187973)) (node (lf 11611234467) (lf 119855223881735) (lf 11611234467) (lf 11611234467)) (node (lf 59928820162629) (lf 9298194953222417596492) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992019110461608) (lf 972878681226281016) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11879456909) (lf 3260777) (lf 11879456909) (lf 11879456909)) (node (lf 1080961228892078224) (lf 8043618180232095678508) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595529) (lf 8456699988) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040911055) (lf 7674566187574735667212) (lf 16040911055) (lf 16040911055))) (node (node (lf 14698373275) (lf 1080958476085460999) (lf 14698373275) (lf 14698373275)) (node (lf 8120639513) (lf 8412634130898297126964) (lf 8120639513) (lf 8120639513)) (node (lf 15101272265) (lf 828739303894351884) (lf 15101272265) (lf 15101272265)) (node (lf 1693419988264484952) (lf 1153043560330412052) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2885984291) (lf 102263507894330) (lf 2885984291) (lf 2885984291)) (node (lf 97926681079912863791333380) (lf 981886979388637242) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345441441) (lf 103364428587034) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326223) (lf 1153035864822644772) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1335429) (lf 3277089) (lf 1153035865627951152) (lf 1335429)) (node (lf 99517413499043) (lf 1008919575289135182) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503777987) (lf 1008908579568877626) (lf 15503777987) (lf 15503777987)) (node (lf 134705812644005) (lf 1022435873407041568) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 13624254603) (lf 3211601) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577765) (lf 1135032458745249797) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758931085) (lf 9298140911126400680014) (lf 13758931085) (lf 13758931085)) (node (lf 1941731) (lf 127558584074344) (lf 1941731) (lf 1941731))) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387137825643986964) (lf 927836089694666796) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794259) (lf 1135026961187274842) (lf 1794259) (lf 1794259)) (node (lf 141303419117745) (lf 1153002877996924942) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1548449) (lf 1008905279020367879) (lf 1548449) (lf 1548449)) (node (lf 9224218816401005428890) (lf 8412697181293080428596) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843405) (lf 1022418280012775438) (lf 1843405) (lf 1843405)) (node (lf 141304224653501) (lf 846777895350632474) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1155205) (lf 3440941) (lf 8560172056890246201400) (lf 1155205)) (node (lf 1384489) (lf 125353386082388) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 8412643151291691417676) (lf 14564270279) (lf 14564270279)) (node (lf 9076870068535266394310) (lf 103365233893414) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13758734477) (lf 3359067) (lf 13758734477) (lf 13758734477)) (node (lf 11879637135) (lf 131949851967493) (lf 11879637135) (lf 11879637135)) (node (lf 122609573945487) (lf 113258154360910) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584194637) (lf 1022435875957178438) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214797333) (lf 3359103) (lf 2214797333) (lf 2214797333)) (node (lf 9002839869819446395028) (lf 8412724198492798189612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967054535) (lf 8855473108646722584676) (lf 14967054535) (lf 14967054535)) (node (lf 2007267) (lf 1153035863346249742) (lf 2007267) (lf 2007267))) (node (node (lf 10403111055) (lf 918836587491065914) (lf 10403111055) (lf 10403111055)) (node (lf 1040447) (lf 1035926878395613236) (lf 1040447) (lf 1040447)) (node (lf 1843423) (lf 828743701940862996) (lf 1843423) (lf 1843423)) (node (lf 141304157569248) (lf 7674638256163890004000) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 204805) (lf 3473723) (lf 140753059151976) (lf 204805)) (node (lf 12416524453) (lf 8456404999) (lf 12416524453) (lf 12416524453)) (node (lf 13758980291) (lf 981896877409255500) (lf 13758980291) (lf 13758980291)) (node (lf 66527500738601) (lf 140749300326448) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5435957263) (lf 3375461) (lf 5435957263) (lf 5435957263)) (node (lf 3288702993) (lf 6862999537914772619308) (lf 3288702993) (lf 3288702993)) (node (lf 62127843418185) (lf 1080989262411497556) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980484269) (lf 140752723886174) (lf 16980484269) (lf 16980484269))) (node (node (lf 50031738707987) (lf 94563637493765) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437512784544570589206) (lf 1135001672554086444) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1108007568218308758) (lf 131949852033136) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 138554908639412) (lf 1153018271562596372) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1318945) (lf 1035930177802911802) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 918836586618650682) (lf 13624713411) (lf 13624713411)) (node (lf 17248821471) (lf 103364160151574) (lf 17248821471) (lf 17248821471)) (node (lf 3293449) (lf 1153018272636338212) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253521) (lf 3293509) (lf 1153043564356943952) (lf 1253521)) (node (lf 1532075) (lf 1080987064797626464) (lf 1532075) (lf 1532075)) (node (lf 12248998395249496195084) (lf 1080976069211586636) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1080992018976014504) (lf 140752723574840) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 14027202705) (lf 3391851) (lf 14027202705) (lf 14027202705)) (node (lf 3557187603) (lf 837764096744439852) (lf 3557187603) (lf 3557187603)) (node (lf 132505178579145) (lf 8855446081551400173658) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913489) (lf 7674638245168773726220) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14698373275) (lf 1135001673158066220) (lf 14698373275) (lf 14698373275)) (node (lf 101716906541208) (lf 927840484922605620) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232909905947) (lf 1022421578413490188) (lf 52232909905947) (lf 52232909905947)) (node (lf 1693419987324829752) (lf 1153009475603660822) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 11476967587) (lf 112159246417996) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 1080966172667183162) (lf 125907840344261) (lf 125907840344261)) (node (lf 843875) (lf 1022431474957811738) (lf 843875) (lf 843875)) (node (lf 3277077) (lf 1153022670817132582) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 882808893406216248) (lf 1597575)) (node (lf 6641602578041397330052) (lf 1080977169327194190) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899528773) (lf 8855473085556978401338) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229092) (lf 1022408385884373028) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13624369291) (lf 3375445) (lf 13624369291) (lf 13624369291)) (node (lf 103915460010125) (lf 1080990361923141637) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523106831) (lf 1008919574685155406) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958115) (lf 17181925564) (lf 1958115) (lf 1958115))) (node (node (lf 10182981059645083369476) (lf 3449251) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103915996995749) (lf 1035922479140995116) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569875) (lf 8855464099248444571744) (lf 14698569875) (lf 14698569875)) (node (lf 9445818464107209818288) (lf 1153009475066789902) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1548429) (lf 1035926879402246196) (lf 1548429) (lf 1548429)) (node (lf 139100906021045) (lf 9298140896832749518900) (lf 139100906021045) (lf 139100906021045)) (node (lf 1826911) (lf 1022425976594284558) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 140750106083354) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1105927) (lf 3309873) (lf 8191291218610912624696) (lf 1105927)) (node (lf 7046766631) (lf 131950321729620) (lf 7046766631) (lf 7046766631)) (node (lf 15638012101) (lf 927853681880711244) (lf 15638012101) (lf 15638012101)) (node (lf 9076870067985174806694) (lf 1022431475763118118) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9961593089371192508422) (lf 3490139) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040468623) (lf 138546787581957) (lf 16040468623) (lf 16040468623)) (node (lf 8191291231262545068174) (lf 1035947767908483156) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315693613) (lf 1022435876628267088) (lf 7315693613) (lf 7315693613))) (node (node (lf 5972959257) (lf 3473791) (lf 5972959257) (lf 5972959257)) (node (lf 4228325415) (lf 8486529189186280128556) (lf 4228325415) (lf 4228325415)) (node (lf 14564253847) (lf 1080989262948466788) (lf 14564253847) (lf 14564253847)) (node (lf 2023635) (lf 5903633724897170210836) (lf 2023635) (lf 2023635))) (node (node (lf 14966546575) (lf 102260219002885) (lf 14966546575) (lf 14966546575)) (node (lf 4228325409) (lf 9298239976024551850036) (lf 4228325409) (lf 4228325409)) (node (lf 14967070927) (lf 1022424877485293588) (lf 14967070927) (lf 14967070927)) (node (lf 3227907) (lf 8560118000500578123808) (lf 3227907) (lf 3227907)))) (node (node (node (lf 335897) (lf 3375425) (lf 1153043563148984382) (lf 335897)) (node (lf 15637881001) (lf 1035947767908483077) (lf 15637881001) (lf 15637881001)) (node (lf 14698537163) (lf 1008918475173527628) (lf 14698537163) (lf 14698537163)) (node (lf 108807751456828358694338600) (lf 103366441852984) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3288604689) (lf 3506533) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914660876304) (lf 8264952087519248678956) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192777) (lf 1080990361923141716) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523751535) (lf 7674485122781442850828) (lf 8523751535) (lf 8523751535))) (node (node (lf 1270064576834265106) (lf 981879285692973100) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 8120639541) (lf 8043618184630142189620) (lf 8120639541) (lf 8120639541)) (node (lf 53332287332377) (lf 1022395190134030348) (lf 53332287332377) (lf 53332287332377)) (node (lf 991351) (lf 7969822183543728963604) (lf 991351) (lf 991351))) (node (node (lf 1319065) (lf 1080966174210916410) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 8043708259921224646714) (lf 1613893) (lf 1613893)) (node (lf 15101272273) (lf 1022435872735952918) (lf 15101272273) (lf 15101272273)) (node (lf 3244301) (lf 7969822192339821985828) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646745) (lf 3227975) (lf 1646745) (lf 1646745)) (node (lf 1417261) (lf 1135030259721961477) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531337228) (lf 981897974504915022) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 893003) (lf 124807321976894) (lf 893003) (lf 893003))) (node (node (lf 1812111379) (lf 3375473) (lf 1812111379) (lf 1812111379)) (node (lf 3959840787) (lf 918828887621337132) (lf 3959840787) (lf 3959840787)) (node (lf 8855446076609906966728) (lf 8486529214475047567450) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312605488510795824) (lf 7231952416195958210572) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1319067) (lf 94567060717612) (lf 1319067) (lf 1319067)) (node (lf 34638576050203) (lf 927840487338524724) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696388194831515674) (lf 1022435872064864268) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1007675) (lf 1153018271696814102) (lf 1007675) (lf 1007675))) (node (node (lf 8338730055520019054755) (lf 1035940073541779532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 8265123232001670463546) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892579) (lf 140754333941786) (lf 1892579) (lf 1892579)) (node (lf 3211543) (lf 1153029267886997542) (lf 3211543) (lf 3211543)))))))
set_option maxRecDepth 524288 in
private def p39439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x455e49c88b68f4f42341db87a6a29b1dec3d350bf8dce1e9a469c92b125a21823e4c779126e24ec3e687c7125222e485f47978f92234a2c3c7970776455c3d883a50d5a1e144d589a7072a0e440b8830722aa2f145bf87630dce161a3cbc78504ee059c8a6915707760e641ca874b0d5e1e5c3d8515787762f148469156a29b2f14846914d22b30eec8abc3b720bd453637687b4a1e31e141dd8398a11b09dc8468bc4a1c31e140bb9126a11b1e141dd908d21e11cfe45b87cd11fe1bfa2aac22f059d153e2aa873f0a9d42364d589a7060e0c24846914d22aa2e742d38b7ea11b1e14870908d16fd43860b3874d06120c1c1dd859f0f0a26ac4d38589173a168c5d391570056105487080cd03a217b425f51578b3e0eec4d580cb060e1bcc88584c7059e093c20c8234a2ab118422e802a8f131dec3c4910722a71dec3b086e30f4545462ff86ef08321d9c31f514f8d821e4a8a6c45f16fe45342c78ba6a29b16945e2514b84a6093430f51498af21cac34951478f9a23d434951458d9a0b9415248bf8f9222fa8a1c6c12283169c3bd878912521f3445b8937216544fe49688b8a27b119489dc463005544e622d84570055161e223877b02aa161c5ce85a70afa44de3d091358a0a22e2899c309005544c616c86fca25f190c317512d91ca24f2895c6010c0600aa894c6d50f162f0a893c5170b7a1622892c7630f41448e4989121920e222a88fc6fd223b24ac49689008f771eec3f280bea237420c47f50d78db2435a88cd0fb126d445e36f91158ef61e8a889c2d90dfd44463c283bb04ee43c2887c5fd0ea21b3c30f510d8f0a43c2885c0cd04ee0eec165508d8b3e169c5ce81772119442605b82a6a20f43b449b51058de62dfa472c91f11c90dd61ba8692a2071a4c45e890711f1440605b82aaa1ff1ad487ec7790f111e863bd87a0a1f71f343c850f9a10e2e3a87bc57908f643d645b8939110d43ce0a9837aa1e3059c1cc50ef916e43b649c8928a1d7042c09150e991fa1f52873c3d508350cee01d824d03ea088a198c3310e760cea872c7f302c3249c409415f82c200340af50e386020e42870c7410e9a153286fc5310a721d3a86ec0390296020a86dc1f504414366127824d0549435e3c282710d5d43560a9844521a5432e13690ca854300dc15084950171434e02682510105434613686d9219f116435750cd8e221422865c6f10591432602784390105431e7e886f91f95431614c82ee9043249c4104017809a005a861c24d009a07d411a4017846a005c04150c1801e00140008065080e1f3c43dc92510f51e464948790a17f15f485ec67f0f2142ee13882ab03120e5a85cc7810d9e1d443cf50b78886020a85ad09d0f2224a43e68851121a0e0c3468730a13b19ec34087310706424e488891f10a923ee44686930f9223ea0bac6f3098d05ce0b981750055423e49c88509a9342ac2e645058f8e24ea27fc4ff00f6141269bc4cb089211ea28ec51d0b11329e20a802a90a717d435f909c8a3f353428f892912561f343e38891116e24dc4678cdf10a61dec69b8c6b0b26342428690b3216e424c6534d37a16a214c3bd8d37210e34240b49093194e1b9c26587a70ba212a41d881d70176074269bc44b0892342465381692125147e28f8d4b1a9a1dec3c6486586020ce228fcd4d0a3e1d446a48d3719be15742ca859b10ca3424635907f916e14341f587cd113e14a228fc51f075a1b5c3c085c30f6a1e7a5a4c1cf0576073228fcb4920fe352c28f85951a11214e2cf908e8a3f2d2483f8d4b1a9a1dec2d1885310ca22e43e3893b0a3e0ec4854c7630f49147e43288b90f8e24ec3c0851f183e099445f87c910b222e43e3893b215118762fe861ca1630be41c150ad9002245c3f4451f8ef6147c85c50a9876a42c2550c20105a20a1a429c77b074a0eac60f8bb504ca0ed417a838310a621643e387c9127622fc3d287a70e4e2a8283fc6c31a9a41fc3e689290ef61e2a83fc5c31a9a22dc49b90ad216a423c83f90a8a173059c1c950a98f664152849d0b5215242bc684508f8b4616946848ca70f0605a4847507f9a9a42d42e1877b20fe329c37387a70f420ec439390b70f660ed476c8c1f0a3e424a83fc76320fd42de0aa81690af6342283fd0b50ef61e941d880cd20fe34240b4819703a141fe3bd87a10d0e41fa85ac59f0b7a342485985c1194d42ce3bd86e7089e1e843938578a1631dec1c183870e5205543d2859f0b4616946848ca7215f1e0c84750ad9a9a22dc43250a98ef6168c6a48cdf0eb614343d08aa18d0e15e2432c77b0b2a34242d18aa121511f2e3e58864a157420c46650a98b2a166c6848c6b089615e2853c7830a2e16ec22f8588a14b1dec852509f8ef6427c3e689292132214c3e3893b214b1e9c33c878aa14724ec850c92d10a5427e3bd8851126e0e1439487a4a13b083c308509b8996173284cc3870d021e2a84bc77b116e22e43e687c7125224ec3c486790f4142561388394a12709dc1cc50918aba1dca847c45f211b145c2c4508b8d2624ec1bac92d11ed0dce1ba807d06e542261b58772a10f1df42868578a10b217c841c939126d4206361878ea0ff15e4550c50d19bd147e3b1830715421e943d083b10db61b9c6538277019a0b3c165824f0469147628e851f005519be03b807d05dd19b633680810cdd) (ReplayFast.packedGroup 6 0x407480c876d200d48663a781112421485e354827d04f61d3c90ac5190a3600aa909cfc3209e172c82952118d521a9c050912aa41f3f0c81383c3201512ae371862e87b712ac1ed841aa41b1afc1078286a4171df43bd8d1aa413013c2a752078892132c2545205a08a0f0c7e75201a402480e2d285a3192d480664e85a719f547fe06580a0a3fb1bac22a84c2a3c701ac00e8222a1f71bac275871e90b7216c43391e292571de487d47c78f8e24aa8b1c6410e35157e3bc855e90a3458c428516d8d7645b28fdc6bb21f947e632082d10e3547de4238839920e20e28fac84f125d421e2279086a3e700e401d91f19b7a389c1878e60a3df1bac27884c4a10b42141e351ed9012056a8f5c3b70f111e363bc878ca1db0a3c357478b8dd613c438f455f8f1643b42af4893920e224a87dd0fb10a147a649a87cb078914ce299874ea3cf08a416351e1841e47828f2c2f50621478e4a19152a3c31afc2fa82f306ba183c18888dd91ba241c42351df84ca42328eec03700760b9413682a6a3b7236c48f8836a3b3210418851d785e60d741a85093a1261cc28eac2bb1d45474e11c8e42a35f46bc03251d180ca46bc05851cf8dd613c438c51cd8dd218e28e5d08f10bd22de45b8939119a17328e4d0f508e9471e1d082aaa38b241c46e51c38b7217ca3ddc0410f75030602080c08c5b1b8c31647d3922e1f4c0324819913a077442e8818a38313948c7d18f00c946460329191042146fe46d891f125d46f60a38082a37722ac3fec9250ff946e60a7919a921f24b44878730a36f149c3eac7d500c946d60ee91a3a34620028d9c8ad0fe7249c3f951b180ca02ac8d7d19f0fa11f7607e812682c305843ee44fd89fa020a8d6c049009a0b228d5c353127a213e48f884e9223247c4888730908724b442148af922e22ba8d4c8110fcb24943f251a783ba469645791a3922e20528d0c897233f249c3ee519d82a2466e0798082a33303d404151978fba249c3ff519580861ffc093519380ca084c8c8c8210fa11f563ea811b11fa1fda874c06521d222c28c7c7d3122e22628c6c049059d208e48b8822a31703ac041513385d2020a894c19f054d42f684283c4a163054c041509584ca0e1a49bc2e50dda0b2a47cd0bd210d23de0b388f587424252385c309060e44e236ac85b10ce2302349c77f077242a2053c0a716c6161e2c38bc4814f029c5ce870b0a0b16545e140a78e162f0c36b8ae304ca1b545b886c9177a1dfc358844b014e167c5e286df224a141447b40a78e162f0c3648bbd0d9e2ec43498643176e190436a80a70d2e1a544d38767178a18e431b833b0832105c2098b7f07f6169c834860b1fe11a4e3858bc30daa2dc422586d715c609943678bb10bea1b245de877f0d621a6c34a8bc50dbe1a4c47a893911fe1bec26484cd22be2dfa3d1c0f701051e3e433885a8e171c2c571877f178a1e3c4948939126e1b345de86df0ec60edc3d148e7920e239a385c77f0d6243ec38547958efe0ee4858470b978a0ee413288510efe42c2053c69d0d361a545e2877b0b0e2d8c0538b9d0f2a2ef438586cb0e1a1b245b88bc322861e3c5bf8929127224dc3b180cd09860b2c2cf83b10f491e565e2877b0d6244a449b893912521e548948937127224a48c58bb10bea24fc48388f9178a1b7c0538b9d0b0e2d8c3bd86b108961a4c1328ae30dae44ca8c5cbc50b0e2d8c36791338f1e2f0a894cbc522330edc4d2c6df11171dec3b187a28f2b44a45b840a78f2a2f0c0538ae30d9a163c3d6455f926e2144102c77b0f461ca41c140a7978a161c5b182650f1e24bc48f88a31262241c44588dd0d6226a44d28b8f22321a1c34186df0dc61b9c5de86cb0d8e2dc45d883eb08ea1834308847d01ba10bc1228205014e198447688f1122e232444c87d70f861394032855f0a52143c2888014a23324a449c8851178a161c5b1877b0d361a6488c8729071205548935119926e2f142c38b630ef60ed43d150f9a11e24a2846c77f076642c23c7c77f0d621e3a45cc0f70a12224604082ee8f9b1e143cf873b07211f1e49688ce8f4f24e444845878b0e22e43e3893b116e1f344949189178642341db90a48b0f161c87c87a70dce17045bf50f9a1f21ac48c48bc30ef64462882c7610dc61e8287cd189178609dc3c290f9220a17f42ff874b17622edc1cc86bb07621e22882c77b21f2462c5ce908d0f0a09dc88285790e4e46245e189ab134e1e3449487cd126e42cc3d387a516fe1b6c1d886af0732117423083072265462e8c48bc304ee1dec3c2918b0f4e24dc3e689290f19462e36d86e70d5e117c5bf50f984ee42343c289ab134e05ac0b7816d173a44ac87c9105888e113c88286aea3130e948c3c167230b09dc3c283bb0729460e337918184b60dea8bfc4eb0981452621f808291ef22e447b9148a2fb07740ad881110132494404517b902e45e687480648f4f1dec3d3517586e641128b7c6350ce5458e3e688328f231b2c38c4587a2ea2f0c8b78b9d0efa161c84691630b2e22dc5b887cd0d821e428bbc6df0f4145d62cc8586a2e723e434951718dda0b1a8b7c58f0b0d45b649490fca2771e143a68307061244ec2c4516b8f8e24aa8b4c4cd0dfd459e3be86c12231459613b86aea2c7165c5c78b7122c3112c843515f819a130a8aec2770742456e36c80b70551)) (q (ReplayFast.packedGroup 6 0x453485585d0a5db1fcc3ff52eb8dde1aba974c84506254b9e13b92b4a5cb1af495d52e38fc21fda970c44b08f94b7e3ad87a4a5bb05541cb52db8e4e1a1c2bc52d986ba4b5e1798352a5ab09dc88650a5928224cc85252d38dae1e7a968c75b25554b3e3778767083218da966c20f0c1d4b2e1798910a59314343ad9258a58f1ca43d452c58ea61e7a961c68121f94b0613682a8a57f09b435752bd841e0c422bdc50d0af54aee1f58610a5730e74180926ca56f087448b52b5873a438a94bc39d252d4ace180921721c54ac61b18772a55f32c420c8d4aa55b455435752aba1fa441c3d252a9a42e0e5a953c7670e9d498627484550dde4982952c7550c394a8e3458578a5431d9c31f529f85e64a6294ec21d0c3d4a6e3b38638a53317dc3b28910a52f0c041c9529584fa0e52949c8c90ee54a4640e8928a51f0b448ae528d8fa61fa2945c08100fa15ca944c2f907094a1e4248730a50b43bc2be5283829e0de2940c21d11e149fe03b8508a4670e84919527d8fe61f3a93dc21d0da6189293cd14f21de458293bc67f21f949d649e87a4a4e71bcc357527191922152937c3010e9d49b613b8396a4d710bc125918fa31e138a934c36b0625499e45f89410f49425e3ad9096a4cb45ac87e4217842e0a92931c50d24b1498620c84bca4bf0f641fc5097a12e15e433f868724bb43f488387a0a4b323e484b85791276496292dd0830af2496634387a0a4af47143065255917e15ea929c16f072d494632085590edd493e3e8886d0cb9493688390fca49707e410f5249a1fa43e41c2524787d614a423a912111493f267e58fc9093e3c7a922c5271edd490e1f6887900c9490626583eb20c948fe471891887ef1b441fb861ca47b243c49d523b84ee0b3a8e8c6cf23a142761f5909ca47345ac48d523782a615ca91ac6450ee148ce1388396a4630e741cb522f847e1f4a916c277072148ae911857ca4530bd41c25205a40a406a913c64512731af449c509da13a4582912c93b227e4582911d0ef21f923e689f916b11f148863de87e6a3a31d4430e51b98c1a45ce2949101914e237a87bc55d0b9943161f59068a177112c2bc50b584aa089a859c25d0ce142a62278578a13b14a445188baa13315743b750958d821e2249cc3eb0c1924b62fe861d0c421cd43aa82550d5e0a3410f44bf8d4612fa493d0450eda41ea492c8bf0af1247e01791d0923b1df487b49178f0a42ea48ac779216923e63bc88f88a3b1e0c28e49138cfa4272486c7792131241e2d390b2895717dc25547dd80861f72316c5f70c59241612d91b891fb1dfc84a48f3828e0dc2478c6d92201155613a855491df1dec85448ed81de43121c3c77f070d18362fa860c823300c408c42138066084a10ac03304290846019821087df00d41f743ed806a0fb21f8c03507e102be01780ae815700bc05540ad805e02b2058c02f0161049e0218126823b00c408e40bd808202f205fc041017d030e02080c2845b0114116411f8062047a08dc0310235102602384088817011c2054407808e101a207c047081d1036023840c8f4b1dec3d2462f8bee18ba41ac92d1069228649688a091b324b446c481d927220723ecc9390fb11f5e49c87d691c724e4471484b9272212a3e0c8fd0f8121d647e8874904b23f441247e191fa1f8246ac8fd11dd20f647e883c8fd723f43f5489b91fa226a440c8fd11011efe48b87be90ff245c4764873922e21ca415c9171055200648b88008feb245c3fa4867922e21fa424c8671091206e46a881a914f2354453488d91aa223246dc90722e50f4e48383d283e7241c0f948cb920e2412464c91f1239211648f88449147247c45148c3923e236a42ec85d119521e642e8878916b2174479489d90ba22d2442c85d113921c642e888490db2324478483f919220fa416c8c91059209e46488268f7b249c3de486b924e21c2405c92710151ee649287b890d324944614829924a20a2398c9150e6120c64898730903b243439843d390d60f4a40dc86d07a51f6643483d284d720c413541f3903a07ca3ebc81b03e501963ec80648fa31f5c03247cf8fa201923e2c7cf00c900563e280148f831f0400a47c38f8600523dfc7bf00291ef63de8014a43f0fac35e847d01460aac1008610a25f1b742fb912ea17f1dec85f43838efe0e0a1c5c77f07150e163bf838487131dfc1c447a98ef61ea22bec77d0af916063be85808af31df42bc457b8efa15ea2bfc77d0afd183e2fa860e8c2317d430843db809e0f6a8e6c5ff239947f627591fca1f71b2c87d48f58f0a23d247bc78511ed24de1368936a29717f48a550eb807243aa873c04f21cd442e379910aa24f1e0c89350e38f0a438a86dc24d21b50a8607882a0846b013411a441b809e106a110c03b04410e663c283988b131e0c2c441ff8c0607fa1eec60107b918fe2ff863e817300dc05c41238072048a30fc5fd0c3d188e2fe86228c7b17fc31e463b8bfe18ea31cc5ff0c7118de2ff8636843f00ec10f42278076089a111c03b0445089601d822487f700f41fd43f9807a0fe21ffc03d07fd0ff601e83fc880300f420043918f0a0e421c9c78507250e563c28394872f1e141cb50818ef24202310c5fd0c4118962fe86248f3f1e043cf520b8ef2482a8f1c03b23c5477636691dc8f731ee400a521d80ca04643f987d0a437) (q (ReplayFast.packedGroup 6 0x88a8dcc6bd07d646e2a0eceb30a4e3b42a0dce110a4e385aa0cc5fd0c020ff23e8c86d0fa1505e7688ec70b963872a0ac43b01e2123c28454138bfa17fc66e8ceb0c863392a08c93b21420e12a07ce730786395291ed23d22294dde0789376a81703c4280529d90521f128e5c257044545be3058310a1d33824700830f1b5d42be70e8e7707863962799c2e50e353c8e221871514e703dc2834a478766477c8e583c893531b7c3ad911492931d5494e4945887245ba02ac04300aa3c6230ad0e90ad10cbe369861c80ab25240238f350a7e3ce4539832f1e2e015479983d523361d5430a89a91e7901561978f1714e6011c79a853f1e72151c79d8949008a3c94293894500aa263c8578a470c0a0cec791830f270a3ca2857c04b0b8e171478f8f37028a03d404190d3049a3ca41878f2280ab149c79d800b000e014402a830b0ea604743fb87fb10ea22741f6856908d2170c2e385c51e3e3cdc2ce80f50a0205fc857432f94e6011c79a853f1e7225240228f2521d60cbc19587551e463ca48cd8f33152a3cf48b7c25322dd2a563b6860b1529466e1ea83fc94e7011c79a853f1e72151c79d8949008a3c942098439086a10cc8618f3d1e6e3ccc79185c50c16291c2938f1721d606443aa85f314e5291e005805100aa15a41f88875116126a64a480451e4a4e14794876d148e26a4293830f1e663c8c30d83fc9293011c79a853f28163c7c0a28f39008a3c940238f350096504431a8f3d082606b4798940f25063ca41de876d1e4e25248cd5411808a3c940238f351b5636a4a0681ad03fa3cc411a940f849e094479383bd1e5150362a2854b0e9d502e0228f252816503497f8f28a81b0f0c1df8f27056a3cc2a05c24f04a2502679383c31e51501e40987f3023150161288234a8073c5c1878f28a1d7050c875540183ea087a9ffc30704f60e429fec62504b218729fdc6d107ea18929fcc6d905554e662ae875b2732173a383c70f0e0e1aba9fbc04b009207529fac1770a3b44ec0bb851d073144ee3a6913a8a3b1ab413d827d0a394a4e1db88ef06c64a4c49e53f387d64efa9f8c25f029e0dea92cc50d0b4e49629cdd39b12314fbe48c87728e47083c94347218e461a5439053ed8d9613e438c53eba1fa43bc85453e9916e42a29f3d0fd27cb48e43b753d5a7aa1bea9f1c93111961bea89dc58908ca44ea922c4190ece1532870d0e102ee1ab41cc507b8ca21dba834d069248a41ea9f0c78f128644529efc8d90c1d4f761db9114a7b744543448382a7b3211446489110626148c3b953d78ee24f564648902a7a70b6414353d186d647929e7c7670c6d44c635c913087031a341c0890ea79b19943748718a79707942b885f2a7931db429453c791b620c29e2d2f522294a1e99482f3250d4f0e8e288bca7834ef423e53bf8c1a11d49dec88d11bd4eee21f8400a7730bcc40e53b786c60ecc8ef93b5a3960f12484c88d12114ece16c83c4a76309941c153af8dbe1d6c328939522294eb61689396a7571d04199539da73a24fa9d4c21d0da60a9298ed31d12794e9e328860f11b21dc29d2c6510c19236646c891aa4af495c49053a3a10644529d0c30502420cd29cfc6430c194e7646586fca50309c4940539ba1061e829ccd0ab0f414e5e10082a4a53b1b4c94e52b38f0a4aca9cad11b0df54e4e28f8d24a7230c3c108538f88aa1bcc9ba538d880e1fbe43887eea717038440c84e0a7130c1c13d8396a70f18ac1165385828e09441bb482f8c5608b42068871105d4e0e2b9807d254219d29c0c02f01ba1f12309c613091a0fea9bfc14f01ce45229bec5e10bbe1c7a41fc7550c4913164388806897f12fc262481f8fa220fc16f46538b9641ea326c23f008a00cc0f6864d045a20a440f87c50ca6084a9bdc08125f14de607b8508a6ef124c28453758db24afa9b9c8790ff54dc67b5936f81fe4cea9b6d08f26d7217c1e351938df241f2326c0330c9a190c8c953698b8e410a3ddc08d0f754d9e21287d2a6cb1a6c35682a4a6c7177c2b953618de6130a9afc82904594c860729320a6bb03f408d535b83f2088a30bc61704454d6608c800d01554d5e43387e9017d4d5641187df01554d4e30c83fca6a3122c1fc534f81fe046a9a6c12b00554d2e3f9811aa69303f408d87f1268f1ff43ee53459052207a9a1c8270ff14cf6043933ca683467c3f352ed82324bb4093533d817e4cf43f3533f82060574093880110194cf68cf80aca6770224055815d10121f6a102d083211e081299cc77f266e236c42b893f04094cde392872d266b4454999d0a307054bf622f85bf0b11329e90a92fd0a9a04ac653533184e248cc1d08301060e0aa4155932f84aa088a88fd11f21f94bae8aa92eaa65b0ce4995c25704414ca6179835d06214c9e098930b02061fa4992c801024d452601e9148a64718642005321812602e298fc5291142246a98ec8c90ee14c6e3ad8771124224648e290830c1a4c6633c9114a62f207448c531585f22452989d1bf0c194c463948382a61f052c986c32506f54c2e04680bea61310b4213900ea60f00c401a80331e9d4c162168ec2a607052c19c5301904e1f42331c7d110da198a97fc14706f14bf690a8550a25b1d848a9912d0c594bee088802aa5f301fc1bc52f78ec2454c91a92f5919224f2979c1ed04214bc614a8220a5df) (ReplayFast.packedGroup 6 0x12cc20d5535891e5342a99c303005554c60148220a6a30f549a8552f896e54b60758500aa571bac22a86cb0d5d54a6360844b08e946660a29198a4df1e14937552786d647ec91c9234aa4b0c0c1829154aa4705b40b5912aaa43112423a551f8aba1dcc3938528a23b447437f551d8c0217fc3a4873d0a9a0b3621a841a8183034c3f480c0858b0b3435282c4aa37250c8a65519927642849445517926254568e28610a73f1acc9cf55138dd218daa88c15d10121fc2a87c42707a2543624e8406a6bb04bc9ae54bda9761274a5e550ba2f25426458856caa0f0fe4a6883d7097954168cf94caaa071b1c30f5501891e02e2a7fc7d30fd202f2a7ec7e9292553ee04380d1015953e60408572a9ef0f44a6454f5893a5322993c08d01a604c4993933f0b4246d2a79c4370105529e04694a6a9e300bc07081310086537ea6f87c4a9df11a4a65416182c202b2a76c81303b953ae4388064a9d310ec24783f8a68f4d1c3e254e788d202b240bd179102e0772a72c6f509fd533604480dd235e5332a71c5e3055b05442b942a385461a7415654e1810e01748cf87f3015a0f9c08d54df8ffa049aa6ec4c508154d2e2b5934b1159536e31a8234a80f501c0ee54d9887e0ff2a6bc19b05510cbe10f832f0445535643d840aa9a7021c05e54d187aa10cc1fc54cf891e1402a66c0dd08e202b2a65c089015952f644c889710ce467ca5e94c98842101a8dac131236a049aa63c25f0105531604380d1017d530e0a98378a9830f4420354bfa15a4c2aa5ec00f01594d9e0239366a977108424e84e0a6b3467c9ac54b980ee01ec2b954b7888203d428054b587ae0feaa59c04707a2490a866c4430bca4332a58c26d0cdd0c6e18d8222a95f097c33954ad82460c74195874ea957123c991534f826e4d3a04ac095012e1abaa54c61907f5500625180be9e37038406b8f1aa6a710fc9a9424d849a5002a53c49f017d1f5601887d4897300c409d842d0fa902be0438471015d12be25784b90d5d529637984bc840b0ed41328204a9471d8c1db835d217a4452a50c3d907fd527e15982bf0d5d527607f830f0231526e14280aea93301dc03f85070d9614028d2c1dd234a15a28d9c11b236615a2a4bc23903da08529a4c12f269143960ee90e5023542de07b90b6a92b00d42149178a6a310ec9a85493811a02f2a48c3bf1cfd523e1e08e4aa91b392c1e18e60a9170264895548981a64c9aa43cdf90b9637daa40c6a929014fa628693e8a90b0ecc60b54838b9639c2a40c2ab28d20aa2a3fc6f91c2951f66d7813b1c2d451615d921088e711cc1d691451c1951ee3258cd4a8f311c406e80b0a36f01b40348572a28b1b5c39b83ad0d521d2c0ca819105560aa412a946925060cd2239c5fd0dae1cdc1d6859b0c020ffc2cc85950d5251bc3cf85ff04fe46dca3b9145055651a423981850652048474b8df11d0635d4730803508560364a36813d04961f7c3e98045007e38e415b9210a8771f7c0ec87d288e7075c3a5873703420cd40aa84729a3f0aec6ce44738bfe17f4a3b8e971b7a35d417285fd0c020ffc74182d10bfe31ac2398d1f18c2347466a84710aba3a2c747844126f1347e2fe860107fe3a0c635864b1a3e318c66b855d08e23a3c74581530e7f11042b9447398d617f42ff943b1a72340c6328d3f0a4a1b74225857f08e211cc39f5463919622f2635c5ff18d650ec1f58c7328bf190c6364c6b8ca2191463583eb19bd45162ff85fd0dae1cdc1d6879f236e51dc2cd860107fe1aa4a37874b031202cc0cd829506724514a2f8e6128c63a5c7418bb10c16389a5d8c5fd0bfe2eb45d8864b175d517e3a4874b04b60dec0348147022244aa8a2c3ad236e0a543549144a8b7516c75884271d85474ea2f91d31c6151de389866ca36f17f436b8737075a166c30083ff0b321aa4a37874b0bfe0aa415281890166066c8db941f04b20cd497cd2f90ce551ce09f81371b8946de8db9472a8eb436411a5473a8a217fc3018e971c9639846f88dbd1d06092406f8257239604dc07f842b061604643fb9179008a08d471c51b7a8a21d2c2fe86030e6e0d6c09e83350446478c19d808100fa08dc895857301f63a5c7258dbd1d0638e474780df085601148db54718fee046aa37c03b006e0aaaa36c0d928d7022405554698bfa180c9975467829a15caa32c0e301aa3682a1ac1b3059d2edea1a8bb6a8c736f41878e26a8c33a2c2e58e8ea6070dcc9818378a8bf091411f8e1ea8bb00d40198e28a8b710bc2158eaaa32307b48c85459a5ea454aa2bc0d901c235f2a2ac7d30f9e1f7c9acc7f326b1514e24b83fea8a300c401a8dbea89f1cf43a4854ca89b0ca48e5544b9d86172c7675449808a01046c954478df2207a70ccecd1c2e38642e28e149d9b3b3475f85c71d813b362e585c91d9951166e285cb1b85510e0a99441886e15caa1fc803024d50f603f808106f54ebe35993aea87717f42ff8ce7287333643218ce0a86f04d409391bb0ad150d63218bbca867036404480ab02c305840ee54318bfa17fc12f867300fe0dea8e5c5fd0c06472a692cd1f1a3a19446924d1f8c8a192c68f542fa11e2102a16ce6d1cd211c46b8542b896a106aa14c60b1c21509e0988126a84b1cf43a485ff0c02154c2a884b10835508e76d8ed10eda39daa10c36b16dd507e2fe860304b2)))) (q (q (ReplayFast.packedGroup 6 0x15fa244c26d2bb21b6413685fd24f6087424455d98bfa1b4c93d95d90e45555e16c93b698cf0facacd88d9274920fe43083c488db11b437f470d907e1c3430f4723a4f62524386c43f07f11ac635b86b318cd0f5eae887ab15a22b546ad83bb2b4e482c68d850d2be62f1c1eb82e50e1a1c4c5ab875f02ce43c439d83072aae187c39143d79ab6346c90583bb0dda09dc56a8ad105960b1c064816721e20e5439d874b060e0c243af802b07422f1c28686ed04ee1e145ab824d0d621abc1eb86250e47351c2fa8722abe70eec97350cf8d96433a358c6b10d961b1c63e8d47041e0fac4708610a5971d7c96555f18ece4732af7c44908f957b607780b8abd71b1446d446787ae119a8b4c6e122d101de03c807706f157a61b1835d1785579e3288d4eabbb0facaee95e38a1a578aaf2d1c52242487a9d3c6b3274d578e225857eabc3021c05593412989577e4258918abbb4f0c30855db88aa457aaecc3d70d5d238647088492651575e1eb83feabab096c1bc55d38f96248aae8c5990f5d573e10c802aab6b4ff4ada83f8ab9b0f5c1fc50e38776438aae5c065110a1382ae4c36306ba2f12ae3c04f082e00aaae2c3a50f5d570e12e82eeab83192c69e55bf8a1a15faadec04b0092074aaddc0f705dd56e612686330c3d452e8a58234ab6f01348c655b5a7fa020421f821f0c3d56ce0b38394ab631ae414455af8efa143448755ad86f20cdaad5c2cf2b5303a417755a782ee16cc28e55a58b72568e06681d0a7fb18949fe821ea2bf1bcc8af50f184ee43c29d5c6cd0e3d09be39993aa842f09bc10b55a187660edc5fe50e384ee438a063c0c7097d567e3b19083211e4454344908ca49347ec494908f21061aec92483870e521a2488a559d8d76183aacdc6510cf944f63a68305227a1622accc9430f9624f44278361078e04c41a955978eb6218442f9595a2d6420cac9d31921f90d3e1e391b5069d19f63af867cab2300ec039803900e20de4198528588964a148fd558fa6060ccaac6c1672b170c0491955898ca2561e98e89a8ab0b50f412f8676a73b1b7c35989a90ca24e72abcc7672af1560e10793b1285e4f42ac0c6df05b2528aabfc20f04ca4f4aabed0fd1252423c1da8763211a1a2427e557b84da1b3435755798de2033420c92450c7e131c28d823322a955de3289572a65f1b649fc932f055148ae225922aa7af4f5c37e557582d21622926c6bf0ca255cc46c92cc89fb493488a44fb89f613f29d8c2f5276151ee328947aaae70d7c3af8770a70711149c152eb8bfe4baa653c5c1194d4aa63c292a8a1171dec845488b8d6a222aa55c4412955538609b94e0a97b0374a5e534b82764d2aa59c41f296552b60a594aca5271d6c94950e5826e4392417c425105d485e3c29216923b112c48e53758ec64dd2139c3a704e54c9e0819326a36b040c8da54f18eb64972347c10329e10e063478380a66f1a0c99b533185f24cc2a86c4232a1946660259198a93b04e4a4e54a781ae529aa4dc0db2935500606b9400aae304d409340af81ae02baab7c131286555b609b811aaad3034499e537f84be4dfa9c3c23f270d4e461219390a79716dc9e552358eba48d23ecc5f90fb107ce2fd81f28faf17ec3eb43d38bf20f4a40dc5f9103555660779558aa8f10e4aa3553f84b254fa309c4430c2512ce21c84b28c2f096430b431b84ae0c6aab1c25f21e552a621f94a8a9b7094ca6d54b78bda52da979c23925e54e9635993a4a9031a5ca4053cd8d8e4f32978c25525e112ae3b084aa8fbb04bc3ee462d8ec218b2476c25b11d901560208054a33710cc8cd5533887a506293dc75524f50f6e21a83daa1cf10cc87350db8076436a9f0c6f3019a0b3a9bac3b927c21e52998c265251f0ee41c152818cca1ed2845c5f72116454a8d9c3052a65245e89c870b02d60e5a445d24d111519f61b1877089134dd424482a68973558cab48bf1074219f425c8b872502245a33ed5632ad22fc43588cc90d7a310405b8167266112e66698ccf06d6558cab48bf10cfe19e43588a2f0eb60edc88a893f127a24ec4a19121119244fc3e587710ee61904218928f19a21d442cd85950c3e18746208cbb04020f7c25c83cb027e19f439782f10afe0554919467d908a19f433d8911062a14548d944b9908a0e84138867f0cfa19ec35882d104920aa4051818908ee48cc07182f112220c5428a84b8a51f19e4ab1956917e20edc667875b222a250c3e5836b0d82310494783c4aad704ec8d952c185ca4b029fdc1e103be020a139c755043a23c49fd827304de00ac1828121067155a633c8cd3076a333c3ad911512764284340908ca58b0ea4962491786021ac462089170d7a08746645567a9a218daab2c5a70af9558e58d86c30d8a33442cd8c40aac31b541c4555f8afa44d43d453358cf21a0499a555d888a15ca858c25b2161556e1fd80230171556612a829505dd555e12a821eaaab243c42683508c7b1d9c31e5553808604d43e95551843e4a94110554f847e182caa6c1ed0425552e2e0854eaa93101c00780beaa8f18d420d55458dd61c74aa1c69b0985550637984c0a64710fc991553f8c32088aa9ec1410fa554ee366871caa7300d443987d300160fb2a9bc6a50d5a131aa80c6950d4a0a9285bc0f12a01027e12e90b6813b027c04e86ae8c6311a4a6844b38c62) (q (ReplayFast.packedGroup 6 0x2d52b34c381069e597e2868e06a8ab228c3bc85f512720fac48887690a514c56b3986cd07020d3c3c68929211e24c489091c5074e4c5463d9669211a098490f8d4505ca4ea298ac3812ce61e3449788c90dda0b942f296072a75381e1d99314869f165c1a74deb809e4854a0681109b6f09c4172915a94db051c8c0434f9bd657241b983810ef2170c3c6892f125223248ab834f18f6315c5ba875f2c721dcc3458e5f0ac6078cadf819f1c0e05846b7434f870237ac3c6892f1192211449891212b920dcc1a787790b861b046db8d1914da29bc5d0875f0cfa58e4179932903c61dcc3458e070626091494b852701b211f26dbc3810d821e3449788c9108a228c49891212b920dcc3bc85c30a1a589c6db8c2f13e22d9c3af867d2c720bcc99481e30ee6381c1898245252e149c06c92e0a52f1584b3b4db787620e043c6892922ae578c0aa88f522c2167c286892f108a59cc3bc8db715922d545e281e321e2074417993290dda1d04183830901924a641078d511a8a1994b2f4db787620e043c6892922ae578c0aa892f0a1a2324ae483730ef2170c3af87730ac617a413b92d5072a0bc40cf819d122236dc7038d6f22fb03fc04480d922f9479e17890f09bd70d3c1d891e71bd64b9c5ed51e787624b9c6054deb87021b043c689350f9624a48ab892f1192228c498912106160ec4b3985c30a1a578c0aa9297185e0d8c3af867d0ee6190421886ed0ac651542f28deb079a479c970852d254b02a4a0351e787be0fac60e86c7254937ae89091c505a21c743638c1d25760fac14292e0869f59ecae483810ef2170c3c6892f125224d442791570f960f1c1e280df069e31ec62b8b750ebe58e4179868b06a646d4adf434fab920e043c689350f960f141e3892922ae24bc464884f0b860d3c61789ed181645ecaf1434fab920dcc1c0878d126a1f2c1e383c501be24bc42787790b860d3c68c8ba10ebe58e417983531cbe46d40c58dea869f0e043c689350f960f1c1e280df05a224a48ab892f1192213c45196730b861434af1962722f62f14179834f0dda09dc1dd91e6a2f7037c3af87710ee646d421882490ac60d5c0ee804522f559f6a68861cacf70e042e195f3185e27c44f68bdb0d820d8c3af90fd125e24d4b3cc8c90f9659e433e54558c821b0428689ed13e20c2c57d8949183a0fac32b92e12a5214b406e9454acf30f1c1e287730862037c12496778ac6205ab3ac3630cfa0f1432082d10e3959ce1c087870f5d59c6353874eacdf10c4a85566787ce599a89ec3032279576e2dc95daacdb46cc3a7566b827e50cab34c6912119599e26b8474accb1a343968382acc71ee43ed5661a6520f1410082d1054d597eae38636a34310bc8d0565d885e205a8d0c0dd234202b2918c3012461596e3208938acb30faca9056578c820f7c30e55db89d2576ab2ac35d2765594e1009328aca30eecad247bb81ae13843dd8894ac9f038440b55f987d657e2b26c3c5079210bc12580e1027a205ab25c44911b5592616f883d1005591e1ae8312ac8b080416882610549590e026804f0c7d5906494908f125e232442783630ebe0be41eb908d0ee60d4c1348563267d4c563af9314ac7f58e4b1ec92f0f1957d628695f4ac731d7cb1c563b889611eab1cc2f327b158de06684beac6b05bcac551a1a3421382317c6dd0c961d74317563396b625245f153b3a102234c9d956318da61882b16c551045204941ab529d86a60d5c17d8045253a08b226ec4dd01b21bfc343847a918f00d4017847e918b231c462962d22f158be05f91a9a3520772b16d553008a0d5ab15c81103b9058604480d902c158a607f8118a80f03fc09b9406ac4f00c401a852cac3f192c3ae8770ac3b16b4434889487030e04ae887ab1ab5582e2669520ac0b117c8af5101a2021842afcc52d25c2044c05181a0aadf0fac2fa844b0d6e471489088db12721bdc23a43818b2e0e02944c1130a5503e606280f8a18343040564913a3be49c433e43818b320e021ebc3b325110e061eb960b2c3a244cb0f962507ae582cb0e87af1226587c63e85e50b860b4417a836b2c0a1d7c1d995f904fe1b341e386ed0e3a190433e89211236246489090a11086212c846928906260d4c340869107021494ab7847ca7bf1f0440149138f5e17941eb960b2c3a163c68d89130a1a1ebc3bf83630ebe0be41d993b7078a2d5c43183a712220b9472453bda77a4b82489cc7d0b86244c5ab82d727bd588643485aca7bf0d8c3af82f90766477c42a8859211e213c45f885f06a65884af149138a1a0e9c36682d10ebe0be41d989130dda09b4a9d82a5275219041008d4727be19f2b12c36b076657e41e256058ebe0dcc17a836b0efe2d5c1d791df1cbe5812b11c6e5228d58868da83c6ac3f2f1c3d58bc0ac3b30c43d58c2aac3700a41fa93fca3ef099414391f727a10e1e2bf8691070d58463709610ac331a441c456178de6117c35753a587d64e92b0ac07f2c2701f433b5611899a1beab07c26d22b55586ab095e2a76b4ed49d8560d8de24a6aafdd5fb10aa15fc3458910ac171bd4ae85609abf6578ab03c6410cf958169ec8854ac0717dc3ae95aeac0319044a455ff84c2236aafec117062557ee3bf88bb118224443c7868d071557e63af82f506d61dfc431886127b24284346908cabef10f41fc55f5889e) (ReplayFast.packedGroup 6 0x5ade84793b0ad570fcc2ba967bacf6453ab53c35b07d6230c45192bb127208043b68331022614bab3cd43d204d597e1c68bcf18ba2c0caffd08127bf24a496ed08f23bd39ee092855087e739ec1f983a507e6059c8c283f2a44b1b8c845517ba44a1e9273dc38d0b393036499914e974b58e44974b2982ce0eec47a49cd8dd231324e4c50d0efa24bc494891122ae0bc496e95e287e75adc1db83f28e4705f40e943f396522ffcb5b83f316c21c8c34186df0dc645ec608472396c20dac4e689c90eb6445449e967912850fce1f983ab17490fce9ef8b291cf62bc45d2838d179e2ffcb5b83f316c20dac39186df0dc61b9c6088c0f17c24f04967866518191c8e5e7850d0eb61dec88a9137127a169c4648be10ee219049678c0f0bee5aaa1f9c6d70f020e345e7875b0ea61e7c3da83f30db609b49e095d918190fce5e7844b0ef6445489b893f0b3e169c5f086eb2ace3034391927b12920fcc3889506aacf44848e285f50d7a57fc90f4e7bad6e0edc73d53df876e5ada89bd13722c145ee607876705e65a9a73dcba52d6e2ca473d87b5182242e416c939d181939ee5948bff071a2f3cb5b8e7b0dc61b9c6078be106c6323460683eb2d0e4c6a73dc38d179e27243ad9115127a24ec4a1884f119244fc3e595e306c645ea5d2cb29071a2f3cb5b8c152d761b0487e89311252471484183b70f1226a46078c11259e1904332893918192ca6b5b875b076a4f6473d8b2907562e92594d6b716522e9267bc5f90bf64f7a594d65f165133d61f58ba2991b19949674c4d8cca559c30e4b29a7b20ed45ca8753189a42e43cf8cf30d921b5c67b96e1165131369ec8b95189a1ed46468b290f021bb417293c1091233ca646c26512264dd432086e30dce33d49678c8ca7831af41f586c90f021bb417292bf04da111c9b282a90402028c9e092baadc30b649ce4c4d871a3134b2fc50d076a1d6cb704cfb8ece5a9a5d2d6b7076a1d6cb2f8ba519f55b8617c873099f733ecb6cc6c12af9597e1c68c5d2cbe3132b5bcc1719fa1434542838d18be1d7c1d982f92c120be41d983630ebe5a944268861123645ea93ac8bf22c139ee5b08b95174b0be452dc50d0e610e362cd85932dc20edc52d836306e61ec481396d9074239d473c838d15be58fc59d438dadb2296c1b183730f62409c819838d2dc239ec73b92752a562e945d495811a592e9652d837306c61ec473a93b3174949d6b70875b14b60dcc1b187b11cea39e4b718ba92d6e58e493a56e38eb6296c1b983630f6239d473c90812d7a24bc373963916f55b8652d837306c61ec473a8e79175634d467e875f05e61434488963cadb3164c3d896e12db2305ab70ca5b2dc24f645d4965f17295b8669a965f19f95b7e0bb90f0adbb169c84356dba52e4ac252dd5f314b55b5e3739114a547244489f92a2ad4f14341b1875b0ef656bcaaa891b04525a9c33e47318ef61cc252dc59314b55b1e99a957c94b7296c2cd87b12dae5b1cb6ccc152d760d8c1db95970f1a0f1449482d1210643ec88c8c10ad8f14342cd83b52cbe29fc540923f262e0be41b183b50eb61dec91f959f2aaa217c1e283c704765b1a52dd6d717fe0ed42cd8a5b19f55b5e60b83b30b3634d4b2f96d5ac821e32b69c6b922255a963bf90a12d495b4622a84eb22bd5b3e36f86b509f95b361d6969cad971e0c37690d0ad9344d485456c781be4a5a9ecc3b50eb61dec1b582f5247e4f64b62c8552d891cc691f873112221e3cb62c93d27b54cde8a99603127548fe34693368957191491a923f09555b0ead7893aa2cb1bb48b256bb97fe305cb5d96c18b4e2f82b5fd0532096149c7b256bd8d8613f2b5dcbff182a4b2460b56b9887e5062b5bd2011a695ad60b18110aaf71bb4abd56b3887a15cab58c7390aad5abe2e0915eac4717dc2279622ad5b43ec15d91fcad574b2c5b056a9a7b224ba5d2c77906c658fc5d24a5bac82296ab53c6412399296e52d8a5d210247ec594827319e55a96b32890e9cdf39bcb4a56a38cca1c72b50c3a72d394c7e98f92b0ad3f13ac22a8498ad3b0b94b074401887610028bdc3c722f60f12b4dcc150f1a5a6691c92b0ad2f0d8c1d992b112461f2c1e355fb8efe1d7c1d982f92bf60f5a938c3d724e24ac2b4ad69125615a4e100826d11e1584eaae84452c255a4648c93b98ebe4ee298bc77f05f21d7c98b92b0a57f1b5c23992bead1f10f420048fb91f654828cac15702b214341d982f90ebe4ac448d8919114256bc42596270a5617e42fd835106a601148ca53dfa7be049a8cac7bd025e4652b45c7510d9e18929d2c55d274a1944b4591c50e4e24843b7568d91924ac2b04c50d2c1122de26585a1116e4582ae7c03d0076189210cc5fd04311c36ae7870c843349bc180851925521c340b6821924295a2e1f5917327495a262d09086ad0f190496756858546066c19852b18ebe4ac284ec50d213950f6a1e9236ad07157494b434f8b1e0d3ab40c16f257159fe840914f16150d3e2cb834ea62b217400a43818bee1b9422788da869f0e041a7878d262a3464b3dc3b32c814f2649c83eb279159ce363871d15432a8430f5657acae14a2b34c64518e14c561c09673069e1e344978929211e211498a9669178a477c9948b550d9a0804b3bc26d05ca0a9c0cf82a4a62b0e041a7878d1252423c98a966923be))) (q (ReplayFast.packedGroup 6 0xd7cab9831306220d4c1a8823f03da2e34b8c87dd100a084e4168827045a48d41094b8d87720be43af96c5109e2b6c1af835104522324ab98845062208043208a970d92597c5c683ad163a48d4af88b1e971b099410793750dc657c466a4adb8ebe0ee417c96c51192213c54b8adb171a0ea4b8c8b2106c619f41a8961f0c8208a4b068b1eae331d7c1dc82f90e62142cb6288c9152e099499893750f1e1b7c37186e71286337c64286932562167c2ac9244971b1d7c5c683630cfa0d44b0f86410452581eb068b8a95b70eac56d4b778b4632fc63f9607259d2b6e56d93310f1e250c349908f10be09949ba86db2e3209fc36483b905f21d7cb6288c9152e2ddc5c2967509e2168c5c34adb87562a5c1d68adaae331d7c1dc82f90e62142c54b83ab26621e3c4a186930b3e09fc5bb845f2dcd5c462d18692a75f13649d7568d8ebe0ee417c96c51192213c4228a9706be55cc189877306a603f4218956a96ef2ddcb888ada952f0ee43af82f92e165a341b1959f0e625b1442f89190a1a213c1e383c525620d4c1a8823b01be1574021971914ce4a5a4d6c033135a18444a48a96ae330ee4acf891925621574b8bc58f07195c562ae838ca137169484d568d87721d7c17c8599071a1574b4696c4a2c70b948b157138832155ab88c2650dce4dd2b87c5a509a61732b82c2652e094a8620c92a0ae1b1b9c2d387a8ae171d7cb84c2f92d8f0ee4b63570784da0b22b82c6df26e95c0e34d86a30e350a5e14682970d5d5c06374863aadff100c25352618b6a4982b7ec1552b495bee0b1812b039d0bee2fd82fb10394b5e1af92d6adf31b1c386c7550e1954062869500adef1bcc95f52a78bfe4a9a9e7c6f1279d5bd6100965eade31ba43b386650c6d5a1600d96f0925724ac1c14c9d8dd2327210ec21d2d095406a80867b0d0613f2b79c8450621571eae3863eade301a409156ef84b64372b76d13f0a1a15fc34595aea52317d494891faadd710541ee55b98e6656e2b3ec6c70cca59f2974d2e9125d5b6e2b98552a54f145c95356c384ca4dd2b3ed67d0c7518be325875f11ca2324317833f0ee15aee364875113995a9e3b385bd0a2e155c2a686372d3704a4aae567ba7724fba64ec6c7193958e6221850091171b7c445562582d2429aaf5c26d275156ce34992a3127a1a0c48850f984ca420487c8382ab470e94ad95599889257aaac9cea52d8555e60bb85bd0a3954063bc890f122224ec4979592a90b1d6c8bb52b38ea60e7c95952a38efa1e8449e92a3127550be2ff866d1db54f1e17a8265041e0e24a178316a66b167c3d25315922222ec2bc52518d7a4aec49c82010c82540438d523f8ef617dc37193c6a3d71d4c1d5879e9a3b13bc0414c9d8cca1c6a62ec5bf2b452f86363861c96c31b341534af1a106423c9ed4a85a59e494492249cba27e45ac93b95be932f1544a218556932b194468e45ab85ea4a4487e43f38e6e17f486d8332871b0fcc2ca89cb06c61ec41b9838d15e20e84813450f98ba32742668d2c871b5aec2878c170ef6272c5b082f30ebe0dcc1b5838d179e30543d8914f1cea5aa2287c3f315e22f84239878304da1b5cb0b948513960d8c1b9899527b22a1c54283ad2c4a0b443af82f527b21dfc2ba8e5f054a58e410088550b7a4a1c1c190250a1e14441338269262a16aa4cad1eb13960d8c3bf8995132e2eac5bd875b2b3e48fc17c86e708925b14488885f12324cd488a93390a1e14441e283c70cfa4ac4acc826704d21ee406f82490ac21f125f0d1eb290a272c57883f30f625b942de957927b22f8469a563581aa524aabcc9cb07e615d41c68b6d2cf62ea28f5c9cb071a317c9ec8b6c9a471b4c13686ed05ca1c7c38d82a90cd2502a5f0c36b0a2e5b9c356869b229e24bc49a88450f964f441e2820105a244a24e5c3f30b2a2bc41f996352d4e348c4e789cb182a5a6c60b86c10ab21d7c1db91eb255613f4607859f0dce55e45f04d239a4652161da94849a470e341f98af1074e1ec4b53878302d209b489386a308c657641ff8d2307d6412ab53c38d2d4e2f3aaebd5d729421622b53c3b32d4d5b5e06981dc9a470fcc2ba96d51a455a9e1f98575071a3174b6a8bcea13f0ed484f567f8d7a5a9ab2fc7510c3d59061028832974b08041884af1ad76597c1f987b115e20ebc1b9836302de39d473c8ba5175234d41db875f2c72429c49e96d719392e9657883730f620d8c73c8e752cbe0ebc5d283b706c60dcc3d883bb20652e961b1838d2cfe2e945d54af187e605a4b2f839d15e2590460a8a7f150234d41da83632b3e4edc42f891905ae0b4cb6d83c6ac83597c1ce8af1210259041db965f073a2bc484096410eb61b0c1f984fd0dce429c5f0d57d17c159061f98575182e5214b2056e98dce5af2b55c6c52d552bc61f98575071a2bc4581967b16751c36ae7870c863f0c7c3a75665a14259941ba56e783161622b2fc3f30b2a597c1f987b12d025b961b996e386c6409ab6cc0cd083205d2b55c6e708924ce2b2fd6bb2cbe1d6c1f9838d2d562f3c5788c150d8a453c49490830a2e5a6c1db91eb11de1564b5e8c0f0b3e49143738be0ad57597c1c696ab16065b6459d56ab871a5b8c13283f32d564dd40b486e7214e3272b71cc5d2dc31b0cabe565f87e61654b2f56bb8b2a0fcab2fd65f07e615d460b967b1a69) (q (ReplayFast.packedGroup 6 0x414349859f07721d7c88a86db13522ccc8ef8855109e293a402c3b90ebe041488a86e72e16589464447f99a5a168c689467b8b3e338c6748c8909b713c420c963687f72364b8f435999a2168c662421385ca54ea082c93d04262324082822bae7a04262cc838c820b084c2cc82130b3624f442783b905f21d7c1b1835104520d4c49d90a123be04141ac913f1192165458c895716362bfcb8e85a3089615f428a851302b219f49588641026a049cb0687ff04562c7a082c2130b3224f4464867b0ebe101449e88c9020a084c36b91eb0b321ed4084884f07720be41b1867d06a2190411483fb199248d4af88cca87f724f44648213020a16542cc86d723d61ed43af8405021224fc2cd8363256219f4320884f07720be41a882290ff208fc1a9813508621bd4185827f06b225043cb893b214247143bf85a32b66557c289851502b2049c40287ff1006209c43692f307f648d426d95f118850fee11f8a3307f51fe665e92352be232fa084c9490c821c4c3b8835b0439041649e88c9109e24ec1dc875f05f204141b1867d06a2190411487f902124f6499b95af0bea58345d641098ff224f4464867d109e0ee417c875f06c60d4411f822906a64ac409a84310c820d644a187cb127642844228109171248d4b034109a4520f141e387310626042406f87d48ff324f4464867d0c82213c1dc82f90ebe0d8c1a8810506e6084c36b8845080a1d4485c859b2cbe18742cc820129a21ed4188867b0c8208a4b8083b9170e2e2c2d1862b205640ec13686ed05ca07241644105927a232442783b90ebe0be41b1867d06a2190411487f912e604149ec8b972b3648d4b8c8b9a820b24f4464827f2aee04124b9c7f9127a232433e864106c6084c36b884505f2597c2cc820106222e14b9e8b948ff31654109467bae7a0e3226dc6bd0c2252540ed84da87f708ac32e4213ae16084a1e5c3d507f5084e1e582f90ebe0ee449e884f06b224ec85088c9127e47141b191df06a60d44114821306161fe4ad7867d25621a3433d85f90bf619042b1838b02b2055c09387ff0f7a00d44d689728ff32c941b1867d0c82252466d959b246a33a4af88ce2842724f442783b905f21d7c1b1835104520f2c4648213266e4f6433e972f1771084e3fc821317211fe61e5893b214224f4464884f07721d7c17c972d0ff20d8c8ef8351164a08a433e864106c62524b069091246a338a109c93b214224f4464884f108a0ee43af82f906be4ec4ab9835306a21dcc218823f026a15a445988ad0fe64d7410983148ff3170c3d883cb0b4624f442783b90ebe0be41b987f906c60d4c82281c1036a3e747e081db15b50f2e49d90a1127a232442783b90ebe0be41e5836323be0d445998229198a4f6433e8b9f0c822524682959b246a5ce468943cb8796163c1c68cd08eeb06d4a1a43cb8b861ec449d90a1127a23241dc82f907961dd41b191df2b3619f45a58d130c823cce36686ed1e651dd649d90a123be1dfc17c893d0ebe17d4488850b11920ee42de81690b26162434d86a32e7a170c3d88c49164a4ebc33e916319d10f2e2e187b112861f2c49d90a1127a232449f88cb080a0ee43af91751a0a0d8c8ef8b332bb257ac4a482d105ca19041e58d130eea172c36f8700abb30dcc81351758b2624f449d90a1119242448ef9174a1231d7c66d8363212145d628b87830b7a05a485385890d5a1a8cb9e85c30f622c9464483632bb216948ba573d8aba4ac2b9dc6eb09815ce6af88d0c96972324427875f246a0d443b88b4b04525cbab9bc4d30dfd5cd626c86b70dfd5cce36f86faae63134c63a44db89b61742b51c6e92d45565648d959512314ab637592ac86b301140218358ac971b04b25572f8c825832115c22b0f795cb63af9726ae57170492257298efe099435c88daae4f0be43bf85a30a1a56caabbccbd2aee2e12b92c8c92d8930de26984d9186d5c8e2d290beadef1e04b7b52a184524a82b64d70d0b4e5b22aafc38b0d121a44aaf567d8dd259f2b90d3212bda1184261571f8d7a183a962c6d725895c6e379971a95b7040c819904503923ca4a138a97a15a524a3fcc37306c640ca202d71f080a1fe456d970b152e0e9c5c8571f880a5c2c56d8a9716491016202970b0b862b6c54b826526624dd43c786db0dc61b9c4a186930b463224b8f8cc48ff30ee417c875f2d8a23244278845152e0d7cab9831306220d4c1a8823f04261fe49ae421383da084ab8fcce32d4f1064b53568d88621f4a527c75f05f2344c1b193b7019a13c41a882d1098608a493e48e586c60d4a327c4030c59101656d8a972d1a5c2c668840519d21b7c9ba8265074e2c92202cadb152e1d7c17c970b1496293c1dc96c511ca213c37a86ed06c6567c1a9835110be08a41e283c705a208ec09880df2e3e2c9416f881f04da20ec164882b019a3224373937504ce08b4202864f0c595c7e1dc83632b3e217c1e282d105f21d7cb62884f06a208a456d8a972e161bb4132933126ea1e3c373894319124b7c278859f22be033493ec6ad0591047693e811cad1b2b6c54b875f2d1a5c245c8571d8b4642eab8dc0cd05915c66af88b98971b058c015478b8d921eac3c541058ebe0ee417c87312d8a232442783632b3e19f41a9835110be08fc08283c5078e509c06f964895b70ee417c875f2d8a2324427884515b6) (ReplayFast.packedGroup 6 0x15642938b76a52f170c5698acf06c61d7c73c8e75250e5a54104819f032e165c7808fc118fa02a494b53258a1a163c68d502395aa2b441b1838d1cf239d42ae96950a1a346c1dd957882130424b728c8d869e1ec24e4c9c9229d04260018109230e2d9a084d32506e60424b7187b5071a5cf448d855d05e60d8c00190230b2a461c60588b72c062fb46468c24a0471574234937f07d6407cb479022a6ff461c60e532586e60d8c1a7902682130dcc992810905e60d8c3af85c32e7a246c89f859b0b2a315cad796032d1217d473a8c71187e31a464687b4a64b166c5ba53178f82203c0ad5273a4e61602385c6cb21e21d2c3859164a5db420410792c3ade624ba939c15524611e4627586eb0f21494613b9272981b22fc6065195a32a24a2666d59d237e47ea596c429085a54a2468c8d10b992a860d882c890771b1c64e86651541025e3658ccc8007025c92886f5020a0be43af83b306c64a84aff92c324e22134430891b06a60d441e2867d047610c459683c70262037c16f881f1076000c99252c3abfe04141c58b27259a4b0c66e52cd84da0b941d393a8a5870d8c1d9810505f20e2c3af91fb125e213c46483510cfa48d411486412be2339295fc44b11b54a9e887824d0c7149469288096a5434ac448d9271a14245ac961908ca4a3041417c838b0ebe33ac1d983630d6a43f4497884f11920d44b0f867d04525cbc67251f98bfa50ba1f9c74b07e546563be9622a2cb1e148b250d18f0643428bac6d12c3545a63c19616a19f1e0c86750918d8e5a8a81dc783254d348e365969e997b1e0495f46b18d6a1ac2489c5bf2c09212e35f92cc863701249bf41f983f20c6a2b3c6410c8a18dc6a94097820a40ec8488097071604141b18567164e348c9db89130dda1b248fc4567875a4b14aec430580f219da04bc38b020a0be41b183b322c61eac3648cd3012e2e4c1828b271226477cac1864110aa33744228cbc860b04141c5809717261b241d983630f020eb4239826d05ca55ec15282a9088e080405193d1108e210442288492242423c4318923211a0f1c95886810b9611ea04bc6c90dda0ecc1b1838b020a295c3af82f907561654663844b012e2c9c9db891323be1b1416882d705a6190442b885510b2423c38e9121109e232445f885f09920d4c95883c708ea159c2e394952176200c28a8126812f1d4c36486ed14b229543c0875f08e609b4172957b08ce0a941548217012e337410080a3242a1af41fd8ce50ece1d3c18295252b8e322c1148d3706a2212c44343fb8c8a0fec91a51638b321ed2848c38b19e140ee1c5810518960e2c082859b19e140ae09b87d49a470e2c0828ceb2aae2c9a684c6bd189912263b396ba88cf1bb417284888137026c2334cfb88821402666c4f90e3d330612c8330997b5bd418844dd81be137258fc55d121e2c7a655c6cf2b9d31361f58c4c994724c48908c4c91b3191491388d92131324637796a698ab03340ba48fb889223ea626c4cb2a412e2636e864b171130d646785cc97731b8426986fa975b1b7437d4b9b8d9e1d442ae88a31192296a5cac3df0c8247425c4d3d521312dde23a8b4b899217ca596c75f008a010c4da835f06a92c7e40e891b113e296eb2b9098946704bc4b9440582d207321c5c38b080925ce07e92ec8717163c2cc838b07660414b6a8d1a900b1adc8b4438b871614341d983630ebe0be4b52884d10c20d4c1e383c501be46d4afd4405871a0e2c17c875f07660d8cb9e891910960d4c48d90a10aba5a5c9388383026209a499f438bae7a246c2ae83630ebe0be48ca96ec820b04142cc838a820b25cc40281050d26167c1dc875f222a1b6c341915305f20e34b96855d080a28cc1b1973d262e246c48c850b2142212c8ef835306a204941148a5b15b71d9cb894a5b965a0334527c26d05ca0b22519c40512e60e34b96880507160ee408289a90f6a4f6451992c5173510160828973071a5cb4402838b07721d7c88a86e70db6454c4d48405192632449ec973d0d921d9c5bc891b0ea6166c8508c4d186a477c64793c1161d25ce1c5859912e528ce40283b9020a454c4d48d09165e5a1c489497392e620141dc875f020a445437386db22a61a4c17c8363149e332c3b38419259e18fc3208229146619f2527c75f0b4632fc3b384190c7e08a45bb8a33abbe0d424d6ccc10b4633324b9c38b0b322014082869307721d7c88a86e712af31fc2d18c80900b16541c5d70b071620141dc875f020a445437386db0d06454c4d482f906c625cc4d68a4f1466296c4ab4a4f87720be43bf8d131a961434950955494670be41dc81051352454c3af91150d061b9c402838b135a25cc27883630db619e42028a330d9a1d7c13682e5054a54ecb5182010c8219f4490891b238a56bc3078d0494670ee417c877f1a1a143413682e52aaa08a4b8d49ad992e32ac67d8cb092e70ee408289a90d26454c402838b0b3e0e3490087f92e5a5cf40668d0d124247f464692cf238a3154b2d8d0487175c2c2c78805020a1a4c2cf83b90ebe445437386830d1226a420282f90f620e34b9e855d1242246c98b91c52142142c1c591df02aa162434d845f08b232c461e8b1505ca348c9288ca2900b5c2c082869307721d7c88a86e722a626a433d8105077226a440286930b3e10143d892010ff24124b56859c92af))))) (q (q (q (ReplayFast.packedGroup 6 0x1cec8ab9083222a1a1cb6f8d032b7e4e660aa90f0a56b272466d875518323514930c7632e11272e1a787b6939327243aa8cdd020a57cc5f949c993961d6c4e4942f07192a1639c8a84a49f117c2c449c9abe62722868c3bb256927264e5875b0eaa27242cf93991252420c3d086e70b6a50d24e4c9cb0eb6336c3aa9261286a1b9c4e4892921064f5488a49c993961d6c66d875524c250d492c89c90de21cdc8a79081249e0e2c868526193961d6c66d89c90eaa1ce49309245259e493c2ac864127ca453aa3dc15527d950e6b7e93eca86b0e2c5f150a5a59e5cacb4d8ada93971d5485283bb13954fb660695e2a63b076c08c87f10fee20248bc800502b931a68f687f0989f1b2c8b249cb8eaa4b9c85249c9989e4c741c68cdb0eaa429469e85f706c61d7c1a782772d0248c41ce8d0702aa272c48d867d2c3e19046a086ed27da27246344c4f989e0eec1d893b722a624ec8b5939899ff0d8cacb83c6989f4c741c683b7286a336c3aa8cff127645ac8a7858f0b2e313a67fd1530b1e33faa1ac38b0eb6336c93185a70eaa1ceca1a91530f1224ec36089cb02aa43c45e895db17c550d6973822ea7ab1d6c92c83b50b1e300298ed3d519b6157498e875d0eaa50bca1a50d19802434457954359a825cf448d916b229e420463496a1168d50be66d93e7ae7a0edcaca53d599b61d5439d8d3d0eb62f4c67f838b2dbe08ba9dbc38b045d4e663c68cdaa63b1d7435a864b27cd4b2628696c8a4cf1b9c2d387a099b71d543a98d4319b6499c1dd838b1835499e3aa87531a86336c1c592e71835493e1c58bd0a3fb1d6c98e9484a14b0e2c60e4d1d99ae339c3228cde984b51eca1c4c2399d233b43288cda9843192c3218d42983f0a0c23e47d18fa21982607d16127864b92601d167214a1e9445f87272e392fd607982ee97cb127c7c549d98886531a4eac36b0ee11e2e16c880489a305a497e422f845e303c6128c210f16134460185a717ea4b2493345558eb61e82268c22f0b1e303a117cc2518421e2c11785a50eb61e8449d913f09a2155460144d189a2165461144d1984230943c585a5045e27644ea875b0f4224f449d8941119245ac3cb8bf50aba4e6484c87730b9a5c3c8fd80e1049604f4268924e8f172f943c5962518052f4e2d1926295eb0bcc487478b97ea2f942e0822f17a61e2c6128c0f08aa14343b183b70b4623e488a8c23127e24ec465913f0af219fc06696f722be47f457a84c92226307a5e9cc2517a62fd468e8c0f076e08bc3b19115127645ac8a792678b32308a68ec22f184a1d8c653c5a3226d23e62d1914d11f224ea5c6c75b222a441c8a749db888212fa4ebc76327b91e2eaed8be48aab5a245fa422f845e307c36f8c24845f329c1178169180508be6538155184a1b9c5f280cd0b821b6c34389d713b62e3413a822f0f160edc9ea8c0f09e2078c25f81d3082204a42aa478b8ec61b9c5f280cd0d0e0ec415a93d5181e13c43c595451846190461095950cf908be5c68275045e329c0aa8c250dce2f9406685c10db61a1c4eb89db2e360b3c17483b10ec64f5460784f1098612fc34d841101064f2c3d58c231842565caca9674971b08bc6538155184a1b9c5f280cd0db61a1c11a87631a3a13c46078b8d0b460b3c2be83b124cd34766538c250dce2f9406685c10db6275c4ed84c302c64552117cca702aa30943738be5019a170436d868713ae276c1738d1d09e2303c5c6971b059608bc1d893b718064f562d1857d227e24ec47753b7819a170422f8173082a05d25c6cc250dce2f9406685c113ae276c13c82752a6e10545c64ca7984a1b9c5f285c10db6329c11b8d1d099213c49db8c0e9a3b0b9c06684c32a8a1ab4129971a994f30943738be50b8203344ed89d723fa2f4c65381cd1a3a10449ea81e101054f5606685c1039a30943b183b7214e300c0f28c0f0b4645ec5fa4d1d8b82552c25f844102a213d40414ca7984a1b9c5f280cd0b82275c4ed8129194e12fc27a8d1c994f04a40928c250dce2f942e080cd0ec6276c4eb86db076e1044653808309860ba435695452e3619041148c2106c619f4aef83568aab155489982ca994f14fc61286e717ca10442a58129019a1b6c4eb89db099213c427a8c0f010608dc17393b7037215541658279194d4ede61287630dce2f9406685c123fa2f4c343867913b227548538c030b460edc3d2893f12762504890913f0f2e58ec23a90bb0afa17442e680d9011210a428a813f23da1f129d7c71d0e421b243d85191847246429d4c0d9102d4dfe21e803d009203a48585325a0323d5c2939010a54b3f1c7e685271e95495e91a864524ad4a5e0848b92a3c30f04819411d827603fc08e502381de0bba115c6cb0e3a1c6c27c87b08213000c084902304560e945b34e7992720fac9de4b1f8a1a14a2115d02302120dcc0018b1f0c820e941d68afb1cf24ca44248923045539e6100820f221e307258fc2f306c6000c3af867d123644fc1d283ad15f6478460e87510d9e0e942cc859b03161e642ca838d17b63e7473c8e7518162c7c2bb9160a0473234084837306c6000c81187791cea4a5cb1f8b66a52f0d8c73a87792c7e0e841b18ae7210224bc464973d071a062c0cf819d032e165c7ce8f011ec23f049528b74a04732340848373000630c45e383a116ae408c992929696ef) (q (ReplayFast.packedGroup 6 0x31ec91f84d11a314ad63e89273a3f62722929c44b0dce5b74ab388bc983f1a4460f44db93921f44aa292b50fa249cc92989c90d760d1c26d8c1322822fa427885b5019a12fc20c9311876e454c11744dba56a49cc39c8763076e23bcb869153222a167c34384db1936429469344db8fa20d1c4e4873b21e205548fd892922ae56fc64384db19c14ad695a9253258f57cc60352b5a4a65a042c78c12a4e7494caf98c2ea4a727243e886bb24e6494c95a8cef069e346428690fd126224bc49491211146455c963859f0b7242a465b52c78a1a078c2cb8c7b08960fac8708b770a514aee8a687a50d124c4295ac7d12aae2722929c7d113921aec92952738fa2272435d858f24a755f4699523fa3f624bc4518931224214341f592792a5217142944adb95b65a6c96748fb87d61af447d47d18ea61f446ad512f87be348a870c50d07d614b26dbc7390e6616dc2ab4ac38b7212fa3e8c3470fa21d4c4e48db72be630b456190e10b26345a870ccb50dce1dec2fa844f076a324449f88db0d7e5a845a94c918b4e42fa561c3470fa22afe275891388aa5aba3e8c7530fa2244c65a85a70b4a324468b49138fa2167c4e4875318f21af467683eb2be630b46db83470bea1ce406689131a2e143422585a31a6213c425f876305f2106491f8d4e9227244c87047d18ea631e44e486bd19da0fac6db8ac3157e0d1c37a85f50e721f4468b858f21c1244e2788912a24b1dec373844911b6215c49f92c70705438663c877b1a62134465a86e711f7132c47d47d18896143435e83eb0ef617d46079161213a22f445d91c52242236c451893908fa11d4371852d048a10bc06e813b0fa136de3a98db716a60994af98c2c9b6f0e9c1a3875305ca1b346768db71a2e1a0413089c9054a0aa410080a320fa456c63c507d87d64ef49724db78ea636dc616839d0ea636dc616873b04c2494a6dbc6890d021d4c676834713921cdc39a826516a65b2cabd82e518f21d8c1dc8db726ca080495d93a311ad36de3a98265074e2d4a316c77b05f2424c3ca4347a56a18b467386df068e1d8c4e4875319da1aec27e4347a56a18b41a38cc3076236dc1da8bf89b6f1cec870462d9b6e18b495a8347076e222c6884db78b2641f46db9625195d36de4e4912f0ea6170c3d68db720fa167c3aa9125187613fc1f584d920ca05a4aeb51258e724492897d07d1b6e167c39c858f1936449622f9574a0fb4ad46db85a50c5a41f44e492730b26163c62d507d8b1e34aa316cdb7068e1d4c68b862d1923163c698462d93921d4c6aa86b3068e345c2cf92b50e72170c2d28cb525fa3244acb81771a9e30b4316893f11cf0ee48a9462d8dbe1ce439988e7119618b437d84030992155c0db84be9b6f4ad44e487531b6e56bc892959b2b6631e4897907d196956ce2c99124a0fb1d4c3d689c90eaa3244acb85bb0cda41f2892d2b51b6e1b7c4e486b3068e1d4c68b87931252420c89255af8ea60d1c2c78d172b374ad46db86df139255148925435a2d647ea892d125256949ce35983eb286a453a897c6df0d660facb058887210644926dbcdb7068e163c6884db793921d4c6aa86bb256a1e4c49490831b6e552c6574db79a564ad43a98d5513921aec3c989292106441428f8347192234421a3d2b51b6e49cc1a38ce71a561d8c5e94347a56a36dc93989c90d761dec39c959b0b3e168c2d38c9b199e143485291fb1a4e24c43b0878911ce4a441a3912eab374ad493989c923f624a4841876322ed49ce6db92b513921d4c6768d551a621acc36f85a3239231e49398cb5089e134cb4488bd117e224c4658941094e2ee488284030c824f3c6a751c98d660fac225916109b247229ccc7632e4d49ce95a8db70ea634c42d18d550dbe2724676873b0e6e1cd49c78b532b2e44c448088ff227e08142bd9399185936de4e487531b6e355467687af24e616d4acb959b2bb631e2acdc50d13921d5439c873307d646e42ac92450a9a19b48cd906aab2f190432192cf1a9d36de95a87530f5e49cc4e486bb2b2e47ec49490830b6a566c88c892f114624c4890850d18e60fac225852d1b6e14a2acdd5db24e5565e95a8ce72abf0edc44555558ec65b22939c75313924ad49399555076a557c65a95778b4e42fc49d913f2db9557e4e492b52aaf1aecabe5555876a33b464385a7217e551688391faa4e74ad43a9927319da321c8a18597188d49ce95a877b139217d43a9850d2a8a355465a8c2d0d661b842d3844f2aaa24fc49d88db227e09849395555a56a552e1db90beaa8b1aec8a091fb195e548649494c7a1064462a4ac6df22994fae28693eaa86b448cb0553e585f24a6295ac9c90ea6355c3d78d5b0d6647ec49888cb27aa2d5495a93e51aa250be3218baca7cb355c3a987af1ab657cc61793d516aa4ad413689c923f624a4847893111961acc67787550e661bc484686890dfe1bec16886410c6e466c1d3915b20960fac63d53d58ea6356caf995ff185d4ad63a98d5b139247ec4949157125e228c4989121256a32dc26684d318f6165c69952b5899227243598cef0e6e1cd44898d190a1a4e3c63d83eb09b24584225852d0a5234cc2cf8db783c62dda69fc50d0b424faa66dc50d2bf1272695a87551392336c6a283b7111634fc9ea8929229e0e748408c651b6e2d0a9eac763076e4ad43aa89c919b2) (ReplayFast.packedGroup 6 0x14448cd86410c8a354c4e483270ea633c427c8c7d0d7a13c465c84c92cb2222442788a307d61ccc8e6822915a22b541a387390ebe08c427d8363097214a481c8559028e17542a844b9864e1d4c67887390e661cbc28683551a3604942d784b88a2319143288d591aa61ba42b3435793921aec1a391fb12624484626838d0b1e0d1c4e486bb23f624c4890965908920fac23e80dd238a4b9401989390cae195449788c911460c9c1858e7b0ab214a429787270a1a14441ab8a6f243939ee4e486bb068e47ec49891212cb21324626838d064e1d4c64685b70be60d1c26581e30719308e2ac92b0950b47ec33dc92f11925cf22d4c32718960d1caf9835987162f6a1abc5630ee604e42974327868e0d5c1ac832718460d5c193859f0ea61ce42d4867b1cf62a141a3835702ee1d4c92d4e7ba5fa162422c8c3c8cf70d1c1ac83570eb6163c9f3838c8b530d1c1ab857506b20c9c4e486bd07d619ec8a78931238a24e497286550cae00cc3ad93e70b5119ee33d83570ea61cec54296df17d5308e2d2971684d744848e286bb0bea0fac224964b12724b9423e81ef183e195c0458211104609aa554c105045d2a1639c84d106ad28c61f5852f20ce04e429f89731f0d28b60828bde8c9f04146044357868e04143a983570c9e57cc60448e3876e516433e464f86ae57cc1a38359064e168c1c685a70a1a167c4e487530e721ccc5f595db17b228b41178645244e46e446b855911c6193c2a64a2d8e724b3c92286410ab246e21abc34706b21d6c4e4873b145a47ec494915721060d5c87881552b7e1a1c9ee4357868e27248fd892f119247f4322822f0e661bc41a389c923f624bc464884f0eb60c9c2cf87390c8218e41db8363256208a42ac8e7b06ad28b61a3875b139257cc8fd892f1252232484183b70cfa44548a986410dce08bc9678bde92af1b7c3ad8931125e24a446588c921061bf43b883bd135123168df914e8b53453c4949083125e2324427893122421d6c1db8363256244542b186870dce11d423e85a901ba2312493c6db2ce91f461db96e8897315c42a844ab820a2fc21acc3270b3e12ac1ac87d1146228b425c83b1076a4fd45f844b98fa212ac1a3875b06b21d4c66884b9064e167c4e487392d022fc427e92490dce05549278c808fa30c9c2d283590e765b7c3e8867b17b91f468bd835989560c9c3a9835924e624bc46484ab068e0c9c4e487390fa2168c2d38c81247e2a1466547d189560d1c19389c90e7232ec2d28957247e2a1465f44ab876e0d1c0828927139212ac35d83470eb657ccaca87890fa208ba493c9c909561aec1a3875b076e19ec49395f317b919ee082834689570d1c19387530e7612ac64485a7198a5b7c0828bfa89571d4c1a383270eb6272424d8105076e0d8c5fd958904ee0eec33d93e1045212aa493c6e709f90c9e19383468ac30a2c06d82868657038c06e8288864f43ec83d8469068e1d6c4e487530e721ccc6118105076e0d8c94992df2b121564b8a85610ac624f42c588c9246a19f432b832b045e352c6868aa9154e13e42db850d0aa20c9c81f9031038606b478d96c9231d0c9e19390e286570d1c1db92df127a232433e8641109e308c94997150ab20d8c3ad87550ea61ce439985b70a9a15448cd812506ae08a48e687af124e0cac8345267a4ce24ec89f908682e711640b9912698470d1c3ad8c23076e1e92611d07b18460d1c4e4875312861f2c95586410c8a338c374822b05a24abe1db836307894aae49e88c923fb19f41a34c23868e1d543a98c2319d20d8c8fe525b820a2faa92bd15724b544d6b44913524cd45ee39c84d0a0f70d1c87d907b068e04143ad89c90ea61cec3998bfb076e0d8c96f9589127a24ec674884f119244fc33e92350c82338c8e6822906a21cbcb6f810517f63124662844b0b0205541ce926ca0f7495c95583470eb627243a987390e660edc1b1929325be56242ac9715127a41ec42788c90cfa48d432092b522f64abc63752b58e721ccc68692afa39a16dcb165257a5560d1c082875b13921d4c39c8733255e2f641db836325264b7c35e83eb18ce495c2ac9715127a4c6c614822f0b66213c320962d23994abe39d96dea5570d1c87dc9c90eb61aec1db92aaa14b05541d895a4a0f70d1c3ad89c90ea61ce43998d1319d231d484e91370ab21b8c37385b7255e1532542c6450cf91f462da8a848c1b1d6ca4292f520f5136e1db88ee868f1f444e484db0c1a47ec494908f210657cc87d83470b4644ba1a3c7d1139247ec49495f321f6420c39c834709a2136c30685c30e72170485283b522a6342a1a3c7d11392136c30691fb1252420c1a38c950b4a552a1a3c7530fa2136c30689c923f657cc87d83470dda24c489091c50b861aec39c81690b2616f42c4869b088e4ad49638c3b07d624e423a864109921ec438c52c79252420c2d283b5217d4ad63e889c909b6183435d8c870dce16943b1925ca1f71ce44e487d109b618348fd892921062fe43b183b717a623bc87d85a517d148fe2e090a4a25f0ed495d50fb89a24b1a306c4db13921f4435d8cef256a24c4494912122ae183465b8c4d2d1231ec2c98d188c1b4ad449891c5068e4f545aa84db0fa2170c4e486bb0ea61cdc39a923f2a561ec427586eb0d9a1c6487d8641052244bc306523f89b61f4467789c90e72))) (q (ReplayFast.packedGroup 6 0x355c1db8d5711de2b46883878c955f355c1ca85991aaa29ec9308c2694fb1b8c13286c5211529ee6ab83bb231257cc5de83b706ba1ebc1b990328b5f2ef41b985ae94df11549b04a31908a5b12513c2f5125523ee06287830d4e1194b3645898f0659c42c44395872a33e447d85951a6118562868910872b333c30a8d330b4e326c2cf88fb1a621e0453e8a7b072a349c3b396d908321bbc91f869b0d5a18fc28d823325d50e566998a270bee1b8c1ca8c1305f2143469983b50efe48f2065c4610196131a30ac615199d289e3b18d328c2b23ec6988615117e45842cd8c5a88ff1cac392872d122911de23f867f08ed27262ff85fd0ce52486360963a91f70e5460988fb0d0219e49ba8d3291f734cc1ca957d1825157e13283b50abd1e461dc89a48c2b1e4469889330c2a43fc69547918c2a1ed469986151a56237c1ca8c130efe1e441328b390dae0eb43cf8ccf0b3642e42ca873918b6348467c92531272326c321923f1a4d1e46699879110b20e549478c128f230e5417c8c128c2b23ec6988791199e0eb4366894110b2237c1ca8c1304da0b94b6682a518b608049728d21259a34cc5d383b50c2a0bd49ed48fb92661e32462c6bd21f91e463c88b388f871b248f5479190b20e548ef8c128e6b22fc4a088c10f1e44ba183c259044109ee183827b07310e560b3827707760e5439a83a50f611cd60b390f106022e9c1ae837307761cd4819475584a24c0a3a9c0c506720cd412b92828e6b0edc6994637889e559230ac7590ec25aec69345af86ba409a2d4c6f50f69160639787272d8d159e062803b00720cda25cc0c500e600ec01c80712b59104e2fa88fa87a70e2c6144347808a4642193c103286d05ce36c910881f31cbc2c040c5864e03e40b98c4b13921d4c67880c5068e0e9c8fd8931238a5a4cace4347864e03e45938347064e031407c875319e219f491c908082e705cc48d916b064e1d4c07c914f19e10d5e07f931c86ab1b3496042af92724714490855d21321c9c8dc422b8d764c4c8fd41f1833e12620f3c8c5127103e607c89c902e650d448d4173818a47f207cc327068e1d4c288873b222103161a389c90ca20c9c0628173045631dc3228d4d19d61904967835719650316193830b13920d1c0b982af04561e442d4873514aa1ccc37486410c6e590c8e683550826031405181f1250a168466985af0ace08c427d808303ce03e20f8c30b13920d1c1938173055e08ac3c885a90e6a1cec0aa84b8818b0abc11589c9068e0c9c0b987910b52112c35d91fb1262448423d84c906161cd41aa8d3719a61ccc37486410c6e104c0f8860b14aa590c8e687550e7616bc2b3953b21b612e40aa8231250a0de404184a306c603147904355939208ac1a3832702e60abc3c885a906161cd432092cf19150a0e17d931683e305cc4e4834723f624bc46492b1139205cc35d82af04560d1c19387910b5247ec4989121089611f4a9480dd125e213c185873514ae294c39986e90c8218dc20191cd0452195c32886550eda1da40f8872f259e322c2658615026a0d520f8c6bb23f624c4890844b08fa54a406e91c50c2224a48ab87790bea0f4c2bc857f25221714044810703e21f0c3df88271132084414184e48e6b1aec3bc86570caa19042fa850d07d6453c9f68931125e24a48e291211146455c97294552a524b8487085292c4e458408380dd011204ec39a81190fee4b3c3f08a2701560a0e25082832b311e4632b86450caa0c2c6388aaf155a339439ac3eb0a1a1aec8a793ed126224bc8e2912111465154a9492e121c214a408380dd02764872157c22b139205cc35d83470c8a0c9c39c82af18e2343c67283eb0e6a34a43c98931125e448445188c9189a547c656967f08be16ecb73473593920d1c3228327055e163c68742af8c824b3c15787350b1e05cc11585a9064e0d5c64c4735855e0c9c2c78cc6855f0c9c3a982af198e1ec40b9822b0b520c9c8a78929211e1ccc37486410c6e1ba432092cf08261cd43668b272d02477c5fe47358e321c6c07b8500855f1d5439986e90c8218dc8cd822b0b5227240b986bb068e0c2c1f5838d2e2a1e4c49788a31192547c51887530f6108ae2c989c902e60d1c32286510c820c9c2cb822b272633ac68a8d2f23f624a48ab9689259e32ca115c5970b2627240b986bb068e191432083270ea61ec43c88a6f045633946948d3f195908ae2cb86410ea61ec436587370e6a1ccc37491cd04561c6415784830d5d29be6638a8519f916be1938a550e6619048e6824f0dd2590c31b84132266159e2db87390e6615c40948550897343c40018bfc82e71d4c25c87b102e514461c58c3082e70d1c193875319e212e4b8a838d139219446ac86451aa61ba432081731a364b3c65c85a12d1242748ab85a9119a1b2c38c84c921ed05ce19387530e7205cc2688cb882e70d1c193875319e212e41c687550e662724288919b0ca2356432086451aa647343748417082605cc38c86cb248231f20b9c49b068e0c9c3a98cf12e2a27243aa873702e633c438d86cd0d9652645ab90db18fa502c2b983eb1e12403c1428fe882e7126c5688ad501ee140486781fb02e512e6399875313920d1c1938cf10c8a354c28886511ab20d3c32091cd09721c841278ad115aa104c9e59132897327241938753068e19446ac87550e66) (q (ReplayFast.packedGroup 6 0x1a5c75e91e927dd36c63058e2f0a4e36c28f4d1e90e9617f4301873706e61ec4239932d1b9247a43d8837302960ca40cd95d524424c4a8f4cdc91a4e504c3d591e8a8273af46e48d2725f21a7c34b93ef8e3657540a592c7231717f42ff918b19b93af669392f90d3e1a5c0a993ef1d7a4fde0a9869f0d2e17acaea871ca7df054ca7c8378a61b054c69392f90d3e1a5c75ed5d50e353956722862b1d79372669392f90d3e1a5c76d8dc902a60de4aea80810e3a38c62f585729bf7548c8784dc9a61a4be474b92f904a2390c022825b1caa095c71882371d623b3c21480350bfa4fbc0ce8dc90a4e3374593820f05ae0a1408e8d83030e37ea9f7d2f91d9e3b6c75886a90d2e096c12b82a725f24fbc0cc8dc8a7df11cc1ad93f6a61b4be49f7814b261a3a5a9f7d2f927de3b3c76d8eb106b637249fbc527258233c29f7d2f91db61d2c2fe86030e6e11cc110879926054f9e5fe8f1b800633ba693c6030bfa3c6c12b822108e64be469387af1db5349e30185fd1e36095c110847323960c8c6938e9a9e373c6c8b187af1e354f8e1d58372a7c3506c6d753dd9db63acc3058e329e374be42fe8edb1d6638cc3058f1b1a8143de87b8e529a5f35046978bc0a2671aa43a59132a7b70ecc4f752f98bfe097c2fe92f886b3312c1ac8c7a93931114aae807d13914f562229360a77b1a7c34b871b0e3e42bc9d1c25f1a1d4d8612e89c8a63b17f42ff921d168d4c6e2fe86031a6548862ff85fd0c02166c910918b07fe0fac7415313a6261e64713531388e617f45a393130f3235d2989c2850f32392a960c5fd0bfe323496052fd9aea3a0c2388e8aa5f751dc74d52cd8bfa18042cb83fea58333746728cef258247ea963d41d1b954b0691c9234a56b359c70282851c0125ee4bf897b2a4537b66f48ded0786378a955c75d2a4d4a3e1a78b26a50b1d24354874b0d2e180c30082a7033202cc0c392faa4e702cc15552538e2639da927c36b2859063e3a58737075e063c19b52499c8e388c1428d709c43090c1238e20a48338d43158e6aa47b387c3058e3aa46317241e451d78d2e1a7c8eb5227aa460e62910d66918f546de32086970d3e46dc38d521d96aa19145a651d78e3617f48eb51fd887650628f4c5fd236e475e6468cdca36f17fc646918b99ca1914677517fa3d247ea8bdd2d5075d44cea918396a25350a47005109a8c23832883c6a90d2e0b941534d479a8e083c5ab50fb861e38ba656c6dd0dc232b287bcdb50a4e393a871c07500da1cf43a4874b0e861cdc0c8817f24313fa62fe85ff0cda34ae7f48d2a9cb338cc72c82851b09433e7198e77061e372a845c73d0e921d2c3a18737035a069c90c507b8bfa17fc03d80790ce141c61a78cf09e4317fc790500fa81e386a7f4c5ff1db63c8678d86510c86354278dc5fd0bfe57046a24f098df2396273dc74b0e6e0cdc2fe85ff1db638cc73b8dcb061e2eea6dbc10b2421355ea468e0c9a9b17f430182931a6709541104d319c3651fc7024d2f841e2d42695c5fd0bfe34ac3368d2e9a5734ac6988d57061617f46a0860308e62d44112820f1c460dac2d74d2b978234cc6958d2f0756355a697c5fd1a8217fc6978d4c9aaf1ecc6aac34f19d534c62fe8d410bfe35346988d570bfa35042ff8d4d0b5e19146aa84730756460a6abc5fd1a8217fc6a68d330cda16bc32285fd1a821aa434b8d5723962f04718820f22522d426abc3ab1aab1ebc8fc4d338bfa35042ff8d4d1a6316bc322866d1d2d043e087948a9a5f16bc3228eda9a5717f42ff866c9a4f1ecc1a794129a4352e4688c4410a0d33e667c83949a1f110c4e44bbb978a2ecc3228bba99f30e3466944fb888213ec2b94ce78882462a667c6b5228132be1c6839498b71a54aa14c13887e541a608c75b0b465c5492b93ee93bf5c543b949d3a5d243f22c6c6c10c964f8c8a744e989d2316c4e789c513be26f44e9858d138d277e62d89cf1822013c02489de93a7278c60989f30dce169c89b859b137113a662d89cf1822013c02489eb13a613a44de858b13c627144e38c1324b227ca274c4e9097d274e4f589f313a6316c4e780491822013c4de89df8bbe12fa4e9c9d313be26e4608806700da126c2668503199e32bc83b4ccfa286271c62d89cf1822012402585ef080932be027804919373cdc252906c93a727cc4dc8049009e304462d89cf23de26f400f804b00da15648a189c71b6e145c4f189c507f2155c609914f0ece24c4497822f238a2324913876f13a631ce3208be098e341dc838849f1e75316e2e191b6989b44141174c278dd6013c024845522fd304e3ad89f2982316dc8db45558dce1552256c6eb0d3612b438c49578d6a255c87e4ba78ec60edc8eb48d98eba236255cc04b009e155a50fca1f143a00aa53bcba70b3e29dc1dd8ab894ef2e9c0bb859f18224fdc9fa90a7143a16942c78a7698230eec5d34bbda44202fa5d3cc2b0b1e30442d2962517cd2ce60b49126957330ac55e8ab927e92abe043962e94f70f048244693809e53ca2d7c69314f6309a0b7cb391a22165455785c30f6e1a4c6138271167234440b79231074216ba349c6931672165468846939aaa1e3449490831aae1a4c59c8d110a2e355c55785a509a232ba59ccaaf1672355c2d1859b19ce31cc8b088bf1282136a59ccaaf1672168c6ab4b399aaa) (ReplayFast.packedGroup 6 0x42c895907b038606e40508e111b3a37cc978813d1a3e524ca2e928c9bb33acc6ec83451bb5347e0698d1e831f41ec708835b1fd20d146ed8dbf1c520c3c0f6813928a208f40228ea306c63acc6ec87c5232220a413f822d031e3ac43158ea90a7e151c7568eaf0b8e542a6ecc5fd0bfe10743308dd91d6119863308425201f14fc7544fe98e961cdc6a6833528d13c8620e936128b53a8e7908e4f1fd238448078d9d01a23a8a83dc345067e376c0d68ea0a01f0aec19f8ea09fd30efc0698d1f1d413c8606f80db1d4f3844751cd791cf7064c7414dd984ba1c4c3384d47826e0462695d31b04fe02aa54dc3c31c9d26ce06980df1b2925ee354869724e50fcea488e608723094c68743578c8a190c2d7410d821a0ec434f86a92b6e04344bd93db07620e441ab869f0d5217fc1d98b6706ba39841f989b3058e0b2c72390c307824a140d58e0892f704341d886a90e9644321c8c391021a0ec434f86a90bfe25ec86182c726360b943d78fe8936717f460e839118621aec2ff822f05a20b9461586430dba447a4bdc3570e961cdc19b8567021a0ec434f86a913660134732897b059526ce1ab874b0e6e0cdc2b3810d07621a7c35482cf009225ee09080c922550fce57d85fd183a0d5c301822522522d9a1c8c4731a560e441d58d2b06ae1d2c1f989b31bf62d9a1f9c60308e617f41128d2b07e61aa43a5810d07620e641ab8a9b23d225ea54dc5fd153637ea1f9c3570bfa30748f48afa872304341d883570d521d2c2fe86030722307457d83f3044a47a45b343f38d3e1aa43a5873707e60ccc98d82c69a570ecc0864aa19b720f0c6da418f8e263762086caa11e42351c086818f1fd20b946a683570e961cdc1d783370306066409085671d4e34ac8a24d47831e04345508d4d06ae351c73d80391bf5351e086936100ea37ea0c7c10d15420b44790818f1d460f14430916b0f5e0d5c6a68e230bfa1c4c1728e73263a0e7473f90811a8d3a8e550818f06ba41ea732c5ff0c06093c11a4dfb9bf6013434f86a9077646346fd418f9cca0d3c08682d11e4217f47518b9319e2063c66e4ea39e421ebc550810d1a9a0d5c3a58737066e159c732834f1e421c4c1728d2b0242060c0cc921123164752732cf210f6134ae56a89f32bfe25fa0c7c35d22fd04367908aa106ae1a7c3a486a90e96180c30091ad021a26cc6958ea31cca063c16481bd036203240e190af0056044464681211725063e1ab85ff218636dc807818f035a4a1283dc39d1cfd399608686a90d3e46b43a58357136637ee3a58dfa9a573c8469549b38ace26ca695c6411a5639943d7410d821a3c841858d2b06ae57243d78e731ccb46dc8eb4d2b8d3e1a5c38d8d2a821b190475183bb1cc9026601c86030c020264086802a9d471a7c35482c71b6e3a8a732c30b1e422a841d7835d0d521a7c8d683570d2e3994739941f1b6e0a9c164803703864a12838cc8d19dd3c8655083ab15420d5cae48f2120e21e640cb90aea0e311cc2fe8b470bfe2d341ab8603044a388c8388d2f0c863764739507186ae494c2398357263a39ca790c5fd08e60d5c30182252b9239fc7328aa123d23c84838907b05a20eec9da8c1ca0f71a7c34b87990e3541c62fe8a9d1536180c239822506ae1a7c3a486a90e9618046db907124920b240498199030e00ac0e18110a0e30d5c9294f218bfa11cc1ab8603044a388c69782d91c8e37641ab8f211ce539fe94b8bc49bb341ecae14db78bfe180c129823495430d5c7308e7f1b6e1cdc23983570d3e1aa43a595c906660fcc98d8aa11aad36de1ab8e6120e236dc6ec91f3226537661ab8dd91cc241c44d991329bb31d2c35483971cc241c42b395229b6f488486c8dd906ae398483881b9035a070c6f88d571c1a366c04682b501a638e405e87e9104636dc5e38b6728d2389caff92f29b6f1d2c2fe86030e6e159c199833525e236da86cd22106ae3984354874b0d2e17fc3018737068a38e411a90c321b20ccc5738bc72bfe2d9a910c35706ba3982838c04b009a41c20b2c165225547a61ae9129841e388a838cdd9068a38e2288c51119e1395672a8eb486af0d5c9bd94189d7b3af4218842f1d7d3af69828ece9cab3b0c3158e3e9c5711a41ff4dc980da50626d8ce551db534a635d8d27aa2e47ea1abcebd06ae0c8c8e543579d7a34a48f485fd06ae3af466e87991919198621584311d590d5e75e8661261e47a46e48647247a3af4330930f06ae38ac315930d0bfe354c1ad92c08cc33724323923d1d7a349c97c869f0d2e17fc12d871b0cc238ac3158ce5069e0dcc3d88d51073e000c1174d29864a0dca330c69f0d2e4be4693825b0e3a1c6c0408dc90c8e48f475e922106ae0c9487594248c8f17fc301940486af4be46938ebd23d24884a288dc90dea17fc022823f06ae33946d8834f1b7e3ab469484310aba04ec33088b5032e01940ed912886af47a41ad930d06ae4b048384357a3d21d2497c8d271d7a48846e4930d0c8e08fc1ad869f0d4e1a5c989859d0aea5b9c0c5819722524cb403f8081086a0dc438e830b073a0b441ab8c171a6a0ecc8bf4357a8e65144a43835728894cb62ff86010b76106a989c6a70d2e17fc30081f1086a13ac20d530d8f323af2910d3f7288547a68f4930d258d38ae754860b1c5547a68c58dc89d7b372469392f90d3e)))) (q (q (ReplayFast.packedGroup 6 0x4eca29803104fe10bc35486971ace0aa406e93591a3e0adc7014e8784be4372714c0490e921d2c0b281ab02212ede2ff8bb71761384639e8749036606ac2ab4d9d8d3e17f434b85ff0cda4d8438f4d79800e38447148007283210ec2ff849b21ce35e46ce86010bfa01b41ff80bb000e064401e873d0e921d2c3a1873702ca06bc90c8111016a44aa741c3b90219393e1d382209c5317fc24d90e71c26127c7274e11800e17f47148e112336384a0b2c16302c938460038dbf1c22064c7434e558bfa466c75a4e29800e38a472781912d7247f4761842508061a7c05d86a91caa3a0c73282ce9d0702ec34f86a9059539566e186a70d3e02ec2608e83056a39542ff8a1b007a06548454e8380623b0c02080bb1ca2519412495331d7e04ec3e987df105b17f430083ff08d2125ca7d8d7c8fdb20b43f64e3b8bfa17fc71d4e69884654f2727d1fd1c2938ee38a90b29c53001c71480d70bfa18041ff8469092e4cf46b34e29800e0654708c0bb02fe1aa435380a1007a180c300941900da4d348714df38bfa18041ff4ddb9db63c247634dbf8bfa466a6dbd0ad0fb917762ee8ec69b3b3b0424f8eb89af3128c2528eb49a574d040554d2581b246d254dc73d0e92012c02785528ce3040c09344bb89760e522b4c71726f112ee2fe85ff1a49088e085912a831f1c443364099809202620c3c14d0e7d001e0038dbf033a3a0a008d19f28d500262b497150ad9001e00381871cd2044c12382431c9e3fa471440078446061c7348139000e376c07e80111af2063c08c8ea70011063e0c38e690bfa180c185830f1c523a0c14f82248023001c6ed80fd0086088c75581871cd204e408980310bfa180c06e800902320c2c1878e291fd2507c1128e4f1d62516c00840098086061c734813900621fdc8bc945b068a36dc71d4007830e39a400487f7000e38a4a4e907b1be5001e1118eab031e19c40c38e690272001c6ce80090fee044c3a5873709760c2c19a811901fe062c6f944bb830e044c7f48e4f008239a409c80310bfa180ca0f82251d62004613f9446800f088c755818f00121fdc338804b030e39a409c80310bfa180c25d8e4f000e38a401d810f1be603fc08c830b0676507c1128e831c763ac413f829f1a3e35e48cf8660800f00243fb84bb1c9e088c755818f0ce2012c0c38e69027200c4187949d023237cc0038011021e1f3c01b88211af20a1410844bb830e39a40898fe91c5252740db8df2831f061c73480e301ae393c6ce818f097500261118ea7001112ee15b8e3a8013088c7558671030e39a409c80310d3e1a5c8bc8047008a01047548e3b1b3a002421b84391d5a3ac415b876d1c9e1c7437c85ae801300c41118eab0ce2061c734813922f201046ce80471d52002400288250fc2226c08985ff0c02106c29f849b09763ab475785c509ca2a6c9c880ab1c5235e47f48195033e355a54dc0411b3a011471d82d9056e393a338c42d0842403c7564223830e39a409c81130e961cdc6958df301fe088c185833702323fa43f88e4f0fca19c4b1a8d9c8ce3061c089874b0e6e088c19b8fe91c9e39a41e183bd1c2206c47504223830e39a43388e11153619c470881871cd244a41118d9ca2530efc15d8ea0844719c47088d2b1be603fc0c38e690272088c08c87f10fca39ee06994928ce3061c7348671031e399471d46718ce238a46958df301fe061c7348139044604643fb87e11c9e39ec6bc82850cc119c66958df301fe061c7348139044604643fb87e1022617f43018fe9044a393c13f86611af20a7c74146618112036c05542239a5637cc0c38e690ce204e408980310e7a1d243a587430bfa17fc30186010e6e0c3c7148e8300763fa4111941f23c6089419d829f1c9e0204758827f1c7635e406d804528d61f7c3e993670cc23aa4a1592189a573a0c69581871cd20efc1e18ea11c9e0ad40c78e3a8ce317f42ff82370496091c7588e4f0e2a110c33850d98d7a4efa0c3c18720f7062c7414eb384924d9a751c087015534ae0be8e10830f3acc7518e1120f6467c6f98d2b1af203fc0c387f30d3e1a9c08c8059027604bca658ead1bb614ec23494b70a7e03342634eb3a0f6467c6f98d2b1af243647598e4ea1b3036c8a2946a9d673a8c708830b029e4602751cdf31a5635e40c3907b233e51b413f91451c9e096c07b82ef0e2e3aca695ce7b1be603fc83d87f31c2204dc08c830b06e5061e01886471c7601147538d2b1c9e08ec8948e11026e3aac75190d90fa61fa440f827f228a3a0c6bc86a70d2e07c40c393211be6524c6ce51458bfa180c13f8285265638a2695cd2b22523842695d1451b3a45fc6bc808720f6191c71d8ea7008a4364755919f006204dc6958e2929f608e43e988150fd202fc26581dca2ff45146ce86471c763a9c02290d9006217f430192f11c5208e474181871be602340c98e11026e53fa6a3c0ff1a8d45163238e3b05763a841a48dd91bb544a60cb8e829d4f3aac06e80e11d4d436620e90d8a0f7191c83d8ddb0ffe1f7286cc5fd0bfe436283dd07b1bb2393a88fc7e7221b0344a69507ba0f63a8434f86a905a2070c16450d9a95e516a83dc3b10d3e1aa46ec82c69d4717f42ff86f50df219b47584dd9828e575268fc045047e1f3a0c7cdd9031e00e411e80450d4e1aa42fe8603068a0cfc6ed8ea10096) (q (ReplayFast.packedGroup 6 0x17fc0c743ff81b24d3c97194ca844703fc8724193884245e2006c42522f1001e0039533000e5ae400391fd0326075c2fe8603001a088c11b84e11d9e0ffc12491cb0442394c191847325e225ec1aa85c30f6e505a270c0070bfa1804a29822309c208fc273800d000e47f40c98d711c7e172c4164d718c8e00324bdc5fd0c0608846a68355259a12ea416c05f00b608dc2fe86031b6635ac8e991cb04420c2c13f935929d91386006822309c2472c1918e9689cf088c006944d09c3191c8e943ff9d9e09147174223801a001c8fe8ebd032600f42fe860109c23afc76780e1105a35c4a29944d28320ffc6bf818500f602042348df90d1e532c6ef87e3044622140ce897b09ce1bd437c82ef1ca535c62708e551d6e20b40c9800723fa3afc0708ecf28e6371401893671c7920b600385fd233600341ad882d1c5a13846bf8193000e47f475f80e11d7a38a46f984691ae237e4a1d94ca9ae3001c8fe819303165182270c19309c2076c0c984e1001a001c8fe8ebd1caa38a46b8813f0bfa18046c680310f9e467c1ff800723fa064c2e58ecd027e11a424b8d7d1c1e53ec0df8da09b1b064c27085cb001a001c8fe8ebd1caa38a409f835b0bfa1804a2983ff1bee38b46be84691b0354143e744e1800e17f43008e2b000e47f40c985fd0c02372400391fd1d7a00346b88e5509c238a40c9813f06b639ac4168e2d1b021f3c032919f110a532c6c68dc1030a37d26c6d1fd1b5a5134a0c8df7030a01ec04084e7093e37946c686f50df237a417782b704fe19346f34dad9b8636b424f849d1b1206fc6e34d819c52064c09f835b1c5a0194442889d1b0139ae00391fd1d7a003472a8e29032604fc01887d31c7b205471e4d81832604fc00391fd1afa35eca5d8d811b0a175c0044e3d83ba064a270ce29032604fc1ad800723fa17f430083ff092e515c71687cf00ca467c44284e11d6a43046be4e2d806200cc0178e2d1ac138a63238e009b93514ca2b4d71800e17f48cd8193000e47f476180e1289604fc75e8ebb008e20b46c1802f102d20b67548006801b001c2fe8601105a00346b894531b0536fe07f87d49ae3001c416800d032647f42fe860107fe125c6bf8d7d1ae21db42e58597072920b635485fd0d2e17fc3018237105a09241258245047e391c7118e3504423534a3a482d846e17fc3018e73047a08d4721400d905a064c6e4800723fa3af40068ecf1d8639cc0c980d9005e001c2fe860128320ffc8cd807b010211a475d80471cd2247c44c940f04fe139c37a82ee801b001c8fe800d1cda20b40c980d9005e372475e8dbf1cd6011c9b388990bfa1804a0c83ff00f60204234891f09ce09fc16c86f505de391a006c82d032603640178dc9000e17f4300800d1c5237141ff919b08d23adc9b387df1c7937de6e181851bed38a63b68395259a001a006c82d0326372400391fd1d7a36fc006876d259a0e52006c00d1d6d20b60c98dc9000e47f475e85fd289638a4a22882d1ce200348cd8eb6801b092c0c980d9005e001c02393670fbe00bc3e787f30bfa180c300941907fe020423480ad123e003413f8119044243ea416c193000e47f4a2580d9005e1cf46e4803d0e92172c736824b1c1e395475a93670fbe20b4a0c8da100da043c2a94e559b7e001a707c193000e47f406c94871caa022401785fd0c024d9c3ef8e0e9c53064c06c802f1b92001c8fe85fd0c020ffc8cd8469030a521c04480ad0fbe38a49b38eb70b963ad2714ce290496520a71ec0ad29f602246d180991bf138b66b4944d1ae138a612582451cda513471642238096088a709c0df01b235b2701c13f0262377a700c047008a38f26f9cdf3000d372609f8d79827a39c2698d1a929252ede665864519912ed61ca838d170d17c62f88bb18e2e1eda192c7990f6d064e19280070326064469843578bfe2ec45db83570ca22ed2698c049007a180c3008e29019200aa0c9c3251af2064c003496f825644aa0c9c1911b9200f439e87490e961d0c39b81651b36064c90c812b24210c966bc80070bfa18046c794d923fa386c7098e01048a00cc024803d0bfe180c70a842f12de54cc70b83251c0a3a840718d311046554c6e7810b2256024c95a94051c064bcc18590ea9a6302646f187df0bfa1804a2983ff1ace11a4044949a864b38542fe8601064a0374a298d66864b384c15b8e0312de0264024803d0c0618041928d67012600ac0858d30864b380c0228de31c3638542178e01048a00cc2fe860101120c943e7919f1c1f539c1ff4325aa66385c0a081351c12373c87583251c1925be70d8e15085e36bc7548d6701ba25bc7078139027638249bf8e169c1f384c70082b71c06011470d8245006600f42fe86010f9e467c7078de31c56532a707c2b71c0601240878d319b9e0d2415d8e0e92df38547548d6701ba36bc70d842f1c2638041228033009200f434f86a90d2e34c438e92b5054e25bc753810f1b9e04bc2fe86011c56247a753c96f1ace36bc6f1946b0fbe1f4c09d8ea69d5318042fe94529d4f54cc70b4ea19c12386c3b68ea69c27386c7508e09049647f470a842f0bfa180c30095331c2e05043b68ea725e24c6c6b3827f07fe466c06e84691c26011c48f4ea78d3e1a5c698871d0b5d3a8670d91fd1c2a17f4301860104ae472ca26822106160c8c6d795331c2e) (ReplayFast.packedGroup 6 0x357c4a64975995627bc01b803b1332252c4c3826d23ba1b6415383a313420b444ee898087530e6c0b789ef2b220e7c1d4810512990e6e0b7806f13de00dc01d803d158228244ba826d23ba4fe436c82a715660b444db89af24f60e6c54c89e713bb0ed49ce416f82de2b045268d6902de277425c89ae93bb05bc4dbc06f14122b045268071007200f4039830b06d60dec4ee8f612072149473a89b693bb165c3d849b793de1dec293969482df01bc0b789dd00e601c44db830b06f6083c01d89fb06d63f624fdc03b06d6363a4dbc9b713bb166c502462d8ec618b24dbc9b72b2227448c38980936f27bc2cd8987073e04144db49d1820a27ba0b7ccab00de166c4fd40758b3215ca037ca551b2632ac0378a9323122742037c9ef006e00ec037807512e209b48ee816f1a721b5c15383a90dbe0b44a5189a680eb01bc6c983eb00e601c41bc803b007a01d46bb89a7041e3f6a03ac03900763652037cd9307d601cc038837900de01d44ee827f05de0d8c633c037007600f47ed8eff050a40124eec38b18ce27741d1896c80eb364c1f5807300e20de401e807506c640e43d585732e2a40d26cac3ab0661364e65589ef00e200ec0398763148a28d408289c1097226341bb835f076e562451f91dd12b2083c7ec8d8f8f323f826b7cd5f12e129565268ac113de1d6c3bd8071007200dc01e80731ad212e44d7837714aa364c6c78eff1dca35bc29285272cf5364e03880750ae65c543d890429b1f29345608d6909722954039807106ee26bc6c789ef0ef6364c6ca84710072365c7ae85e51ec1365e29285271cdd3656560877b007200f47ad90351cce148c80f93b90742217c4ba8285255d364e01e85e10bbe364681c84712081363e5608a4d00e200e401d803d00e601d46b484b906ee29546c78f4d1fb6149c2388fdf26c63f726c7c071006e00ec039837714aa3bca6c6c35f05e60c4225cc3010971362e1078ccc943b426c855855492a728748ee89529b131c9c8bb4d838b4a1b9c92e4d7f8bea2442548d1dd152135f6360922a9af711c4a7d4d7786c60d744d34d7180e200e401e80751ec240e482285272086174c2b94d6b827a3d7a6b4c38b13cd27461c589d11956279a1d1c3a31a712b2648c8525103929564d7835f158127be52a8ac913de04226b2c4472ded34ae04380d11a56534a4f7cac90972000c18089ee9ac748e43bb4d6187d6214a655c7511955216e42d93b09abf0eb469cc26d0dae51ba546c04d00921ab435182ce92f703ac4bd43cb88660f2a4d9c171061243c24bdc435096a140a4b9d391268652724b7c64111db4b3c117482da0ae561481347758d7a4fca2f7c00707be4b1a2eec10516b913863ad95950ee1106e258896e821f043c04c841b033e383220dc195021f043c20d873d0e9220b42a9441b821e138406880dd013238546d0873d0e9206cc2a8410f8d4e043c20d85dd0a6e457a2eec41b09c2034406e810f1b42026470a869f0d4e06cc25e441b821e138406e80db1ca203446d080991c2a106c04094c309c2037406d8e5101a2368415b8e3f1bba0d14736441b856e17fc300841b0e7a1a7c3a486a90eea155a087c4e101b603442ee85ef1b2a25ec08745ef89c203442ee85ef12f611040278d8b11da365c73283451b2523b60a88059019e096c86e8d8912e60dc618583708bdf39942f78e111b1635f46c945ef84b64a0a2eec4410bba138406d80d10132033c6c78e050bde12dc28387171c3917be4bd873d0e92155a2eec4e101a2037404c85dd0bde1cf43a485ed0bb6363c4bd85568bdf38542f78ec68bbb138406e80990e7a1d242a985510b6a25bc2ee8e14905b10d4a1244e18132359c0cb8d74821f1cf43a481b30aad026602e800701b2034c270882d28ae357c27382b71b0635ac4bd8d7b07a218ac0878d6301323594081840b098a509a04cc00712f635ec1e880991ac20e66a6e87dc821f036441684e128ae139c6c180d31abe0adc6b5897b1af618ac4768049021e0e62476c0070bfa17fc01d8a8d0c1635a21ccc0d9105a13840698d5f056e35aca2b84e71b0625ec6bd862b0d521d2c2ff82bb1aee0e64741822e905b0384416819f1d1520b62708e6501a620b46b889b31b3e001c27084e71b4e180c2fe92f11b22182c6c9862b1a72096c30185fd25e21d2c39b8da90e2e23b49814d399b46369c2fe85ff1b2e1db469c4d7181a620b44d98d9f000e13842738da70c0617f49788d910c1600dc06785ff088235c46c58e651b2618ac54790b11afb0d146cb4d718882001c069882d1366367c1e884e109ce369c30185fd25e23644305803700ba033c02581492162020c6cb824f1b2618ac66488830815332602e805b104e21b4a4b835f0cbd26ce27080d3105a1cf43a4843512de12c44d985510bbe4ddc38b8da89367034c270882d000e139c6d386030bfa4bc46c8860b12de12c46d2853f1b46171c6d18da7000e26cc293819b1b1126ce2fe85ff199213c46128cd692f712d44b7482d905a012401b809302c644aa416c049006e024c895882d0e921d2c0cd811092df17fc30082cc905b024c024803712dd139e2218e3a89c3037c4d98e1309c204940248037012644ac3a4874b09ce39340de81110332392a273d48f09ce06646da44e7824a1d243a581132d6913866e9819f291e070c726418f8bfa))) (q (ReplayFast.packedGroup 6 0x57ba23bc02f006a37a44fe86c108ee377452f44779472117c6f489fd0d8223e454f86eb005e00cc01a803121fa24c449791c5224220e445188450c2211dc23e852d15161324348872f05160c5c2dd8969133612f4a68927a9bd337a42c98a5e9bd328e42869627114658f26efc50d2c4e2294890802f006a1b049704a75806600d430848f991f227f48a78931224223e44fe8de914be00bc01a847709b2163c53a48f9806a001c37a8deb045e23e452f87830d6a377c9c789689bbf00bc0198dde9bd700d400387851bd624c49c7908112d137ae8e284550d6a00d400380330c222a2c3688a989bd31ad401780351bb93796890893121f9377e132828b107224c484048f9953e1ad4017803511f227f46eec44b21fa448c23e48f9953e2ab436f95db14ea0ed447c8a389ba7040c0ad416581b608ec8d78660805b00b40b24ce7805a339a6e4c02d1bf5371e016913289f700b427d48fb805a23ea6e2c02d27f51a4e01686928a3b00b428e470b805a1c2a6e1c02d2559370601693f49b6b00b4abc4dad805a4aca6d4c02d1bd5086601682189b4700b4ad34d97805a44f26cac02d2331245e01689169b2700b4a924273805a09ca6c7c02d2365360601690b0813f00b404f4d77805a44ea6b8c02d25d535be01692a89ad300b490a4d5f805a485a69cc02d243134c601692109a4700b48ce4905805a2412684c02d22a932ae016913898d700b48954c67805a434a62ac02d21a90b2e01690c8805700b40154083805a020a0f2cf05050a3f920e9d6912ae5005e37584f10b6e032c8af80cd0d5a0b2c16791ef05ce0ba4208801703ca04a40e94c1f8bea2bd23d1c02d08821e8a608c5c31821137635b84dc8327011c0c946158efa1852601c0471cd10d1e019834697131af4b2c4ac98d02307a255c38d09552b062d18c0291cb1d7c4724ab38d7e55fa065c5c101952a663c2925095271af473c4a918d7a41f252ac6bd2bb9003e097800e949b107ca60427988c209e2432c0c510c9146628c96ea948b03149374a3f818a4e82199c0c506650ce60628338866b031419a4757818a1d5a30bc0c50c2d1d763ae8b88946b1de4948421d874e08724e6c6c71399282635c93d2940b1df4ab74a018eb6561a4fdc75b2b1127be1db959e93cf00d4a5949e198d6001a417c23f105d2776016844504ba4672292d4010b9246a2007c0fd0231001623895390fbe02b4002800f0a490f661ec94d8832703840c949d988e225324e8c12f01fa25b4a1f49c19f860efc81349b7805a1aa491349af88be55024d3c7672c85268622a9540933b01a4027804b00da1ccc39c96da93331a5434d84c0932704fc09e8772931b45849e18938866f031419b498ba34e00224c3c02d13b126060178d8092eb034c111497181a634c24b6c7eb110255224b5c3d1083e0fc24b2c427006a038409e87ce92bf0534b59495981b20384787495380f601e433a4951805a027c38a866e8257033437983bb2475032e01686f30ece106431f8c55019608cc8aa92150256155a2b4c4410ad1253606c94ca92970df466e820f1296210484795a12761252e9e88cee92234ec41b5936c916b22d47e283bd1f8122d61e191e084f309e48ff4865873e219232ec8590f1e22fc49a92770afd1646016804b2379159e91195be8a4b00d42388427248512e618783cc8753342487a96888747113c881968887371d6c3b9426b85e635fa01cc3eb007105be49f88cb2e6501ce1db82d9217a4462038c6df0df901be2d187352e3900f636f9130807342048df8852806f446c88c402d93de01bc0b78037005a00e408289c109722634840820f06be0bcc961403982de0d8c0b7802d00de27bc8fd892f11921dec3ad80370bea00ec30287870ee248d43b9864100722444178803d0ace1d5c4ce903b259e264c92c898a807b01c40398378807301c401c803d00e6148c29083791eb500ee840835f05e65aa2016c9ef00de05bc01b9081126a1f2c49788c9109e1b0c3ad802d07520d8c1db867d25624abc3c483c7086204fc12482d70cba4a7445a804300c900de03789ef2abe00dc4f7816f007600f44b6826b0736259431086410cca238c4b5439b80de1aec2fa8037074627bc0b7875b0ef60e2c1b1894d0972252c17996a921f909ae01b896d074627bc037816f0ef61b1c365839b12a2453c0f38931125e1904322884f12d64b3cb06895304520e2c3738ba704d500de1d1806f02de1e1c038803d00e647743d783a9006e1b643698a0107360fac1bc8363207100de8ee83a913de01bc3c387af04da0e8c0b7875b0ef600dc01d82a705a214941cd91fb126a1f2c957452580e200e401d803d00e6188493d864106f626841b58f610ee239d481c8fe1061a2b221d4c9ef00de05bc3ad86df0d6a0edc27e43a382de01bc4f7803b007a25648ee8a3f12ae1904328963114690e6e548896482df27bc0378a4502de25c484089350f9624bc42286c30ef601c403983790ec655f41db89e12d7a12e434189a71aee0bcc18983c512220b442928c6682df01bc8ee85af0d6a43f48ee85af2a4227ba037c16f073635bc037816f07360ea44ba807300e20dec4f7875b19560dac4c083a312ca261c4a8816f12da25641cd89ef006e00f42c8895f1a46254c2d391351ae21eac657498786d627bc3ad83b72b1126061cd816f13a2) (q (ReplayFast.packedGroup 6 0x3ebc7d94ea39e1e3a8c79b4fb19e2a51e483540e9809203a27aacf951df227648084f1d9f823f1c7d88f931f9604e481d4ef79dee41e4212906c9def10bc21090729ddb3c9cab48ef89dbf3b7c06c80e11ded3b7e77680dd1f6d05d668481749dbb3b7c78e80dd01ae3b7278eceef01a23c7276fc0d901c2034c76f4f539eaa3d4a858cf731f163c64a538f889eab0efc7aa4f41827a04c47a050ad8092039404150ab81a63cda4cac64b132930de7ef8651186d1c0e12a825b066d1c0638186790e012c0e8038fb9077e403257ecf271f723d5c4ba8f9491bb237458184d315f9426e37896429b8341041e18fca92cb123ca5446618fbe198248fc2851b810036023800c90eb0b6448f43ed8fe62592005c137269e36fc3fb800b10ea0fb2845c1031002509a842c04300624d1a83fc7fd0fb941f6234859ca0f728b464a40a1814200aa833cdab1a56361a81dc427299940d634b86a7093140a624f94a70fde2932807c0dd0f8a1f4c3f287df298a132c0564321818a0c843a74fbf852a57b27d8c047008a3ec27d7c23f04963eba7d9cfb3047a3efa4b5d37312d54016ab884c508193fae94a802a9fc314346084e0f8a1a383a7efc5af09b2134c61d4d6386d6358c87e4fdd894a2742756cead1f5531662e48f0e988b30e46228c592d1231427d6c421093a27427afcf1108e2419a7aecf27093e405279acc710946127479a4f5b9dc2127c7864f4f9e2e127c7b44005884e00120f2c1e52015214613291df10a228227a6ce11254501ce1b180729e1310ec2844c1f8b46136c3b18c1f12752e5635b88cb224211d45ca86fa9e07053c07a8986863f031418f4ce78092339a77fc43104961db4a854ef3820610b41938ee5ae2a38b2767c24b006204e49b34ecd827604fc0a08f4689831a9c34f84c09d8303c421d94ce9d7b04fc8d241f98c3207e41ec874e9d7303ac0248153130d3ade2e5966a9d6b21c43f14eb181ee1c542218502857307d415c804d087e186486d8297195652d2757c0fd284d16ae3bc85aa846b083c90691db25c907f60fe82349d5b3e9c2e48f929d57172c7d348dd89b22372074c0e901053aa622a86ef09813a9e46685ce9d430bcc3b192a29d07013412980828803412c200904e9cc741fcaf144f39a925252276c4f309da020a329c65320ed23762668b1090a74af446e88529b83182c2904dad9f2a3e9c37c8fac9b470a14781494b97262c9c4a58bfc968f3cdc8868f0e968b17242e39074968706dc0d04b4189b230aa59fc69d0d2a56da59bc22916571d8c1a84b1d8bbe33ea579c2f316bd2b861798b5c92cf0bcc5b345219b822bcc1dd85208c7b1d6c4ea430386060882290c521168a2d1c31e8ae124c22bcc179835d076e1d8c1b990330f62259c59595011639259e4b38da28a4314845a0863d15c20d745a383b70b2a2cac58e87a906e62cdc3d590328c7b4b9c5a38af3020a2d0a290cb430a422d1c1db888b168914865a38763076e445c49e88c9020a2bcc33e864125620d8c7418b3f109e24ec3bd8967163a1d9c6d68ae106e62e9c1798e630452243c31e8521233640a2741cb47222e24f4464961e9b8337045a14e79874a4e2247dc2f507051f1e23188fa8ba317443e390fc9b830e2c58e47918b7e37021c9d5190f2105c61848171072539d61af875f0ee539be35b84d90e0539b632881d29cd7143422583eb25ca303c73488df0b8a223423a4e6987d645cc9724e678b322cf2236c6df04ca0b641da82051bba4ce447f846c9cab01fc93f4e539de23f1c2388fca9c9b096412f8336975b1adc26c8bac9c7f1b148894e3dac862a926bfc2f51afd2f863328be09c770ed488a90a3245138be01780db22f138b609a856d237655c2715c0dd299538a61db908509b528762d28a1c872f0e5c9c4874b0612370a709c0e10ee61dbc4c9926a9c231a1c34193149c1f37a42d192549bf737a42d192749bf316948a64df78b4637a43d2914d117e4b6a6fac031026e037c3e24df3819a07323d4c7631bd222fc2d1877b0a1a15e4343868b0f522bd449d4deb886a12d4a964de98b46250447743858e5e0e126f2c3a50b39377613286df05b25904ad84d2987965284b47854c955b0e346404a5b8aba296a553c09501712a8e2218508953f18cc86144578efa4afa1fbc0f71e460fdc28343dd88ae0f7213ec6d10f0a1abc86b827d22ea00aa545c02f006600d40188ee3092e3d3a52fc43b0a0528e61da8ad1222928668b5878c93fb0edcb64499b805e00cc01a8feb2ab23c2a4b4c3b722a5251e93e95408a5f00d401897150a5d11de4a38a5f08ee16545534947928e08bc55681051545251e23b8aa7074a25a436b8a391336166c50c89fd128e1af4545499b88ee2a9c4cd8a9f0b3627f254fc477154e25a451c850d2c4e22a4424889f22ae09c41d280330062578c0aa839705e22a8c1b5831492d325a423b8aa70b3627f43628a39143311dc553802f006a166c4fe844b08fa222445188f8928f0c0495b48f98a1a589a23bca3911f2266c23b89690d8600bc0199081126220e4145826104ca434411748f988ee25a401980350062420449788a3108a0c5c397852c88ef251c0198035006211dc4fe8a391a522a2c139899b0f1a24bc45188452c4e1cbc18b447788ee28643608de511f129d635d91fb237e29d247cc02f006a) (ReplayFast.packedGroup 6 0x410482e833f2005075637a80db088229cc9bc845503aa1c8c2b942b185620af43574723adee19ba0eac6f501b6110453987b7234e1704066872303a91ede37a80db088229cc24d937908d21edc39f866f05760a649c78d872ad236aa5a3c6b5223a43fa556c1f10b39036e0cb80da93b73dac5a38db71f151e76210839881b7062c06d46758d321aac24c40dba026036a2abc395071a310206dc19f01b50c9688987e50ffa42c409387dd02063d1206dcf79064a1114a33955d0aae054c09686f51f723d2c7e08ef11eee1f74123804301b6200c2348e2f1caa135c6e64557864a55740a98f79088a519c37a85570b8234844ed879c8aaf1bd419284452aba01f433a876702a604b4b098f7928ce34444ed8e5522fe155c20c879d8dea036c6e684d9099a2ab47a945579dc6037c8b985570a2e16743ce83ab075a036c6e68625049a135c26c8f7b1935344637a8325088a3de4a338f7f1f2a3be47ab8d112366405a4edc3252aba054c2228f7928ce276a7bcd69b06493dc604685249eb30f4420f840a9e8f3e94a658f0c9ddb468c7574edf9e863e047c38f791efa109c7ac4dff8b920772688cd110399276e23480db9bfe276c7dc8ef101b637024edc9db23260f0c78090c71f3937fe7b885371bfd326e0ee881710260b6c64d4dff9dbe37346e08dff03923bb416c91549bff22d47a38dff1efd3dc67778edf1b9a370490285c903ba204440987fd233e3dc48608f569ee31f747b98e2b1dd53b3e68494a49bff3be48d98f949b9b3c3c7c58fcb202e462c7d34dc19e963bc47c991af1eed36b62d093e893b73dfc8cd8ef890eb361c6ff8dcd23663782192c32506ef1bd4690844129c6062c06689da864b21d437a8325033e3e4402585350a8214ec0a4819d0a7e5acc2b980811ee244ac0c581971b5a0eac1bb8f711fd604dc864802f234a438c2388dc09b5b065c7f58137031636b407f90c901123b7c895802f0b3a15d4b7391a521c605743e38471101a0ddc83c90411d9e41b243ac19f20d614fc809853b033a44ac234819710ea3faa835c19f1f23404c864818b032e3e42809c6f506493cf678a907320d63cf4526808726ad21d677b8f71026e432476f91b710ea405c89985c9202546de83c90730b9252f243ac2490df241b40238874a34b3b7c8648dad02c225342e487df202e41e483682db26cd431e8c590c6a3373e54863c6f50206509c3ff919f129a11a486384ff01d6126c8d2518b8206509c3ff919f05b251b27c8cfeb1b5a462c7c881310206049c3ff919f233651b28c5cf9102623494081918b024d46ce69287dd231713648c551af8fba465ca6551a98206509a8d3c1490e7d4696a448f26800b0374002452581c21492557c137155d35ae09b8d6a87031df41c0496785f2259a8cec13f0ce111b635b846ca2771ad45dc44c1898244ea855c247215536a611c954c8ad317ac2b449b78e9626da28cc45d0a31336e35e8cda84330e7410c4025804a36a208ec0310239260606c8980955f0364557458d8dba163248bc6ad122d466e16c90168a6712fc29984c3009e364a8ccc5390a8207328c9c3c31f01276e2e089db039946460a6955ca31b170425f853f0399462e8cb894ca10b04bc842517fa4be53442ab5175839614ec0e851738e665ac24edc5c1025214fc4ed857289570e542558cf89ddb405c7ae8eeca2ab50241e18d2b1e0145168068f7f0682401a89ec1b9160722d45814d1181d603346884533897e14cc89dc6a70d3e130a871d06b21c6404289ccf1f2ad23bc2809d013271544ce80b849d202944ae83b91932035446e79d95691e253cd60018afa98c3318479a42e3a22e446c03842e185c60b84041430384aa0c0c11351299df20f0c7804f35a8be3192281c4410a05326e8cf8f5498e33cd464d8c709f5b035c7d65123884a38ba281c0eb0a0543d687a9000a22704dc0988f42a20704dc09e8f60a1b7204486d83ae9fa33f4461b8fcaa1f7034c06c8ee0a1eb0d147c4431986320eba876cd2b1e6d3ed67e08f77068a3ed2871c6f920c9436e1be91eca1ab435480e50d78e6e1d2c3a48d389f233e447bf86f91f1543567fa862b2029434e1a4834520653fe611e8ff8a1933be478a86f91e1d3dc67ab8f710df23daa863c4410a1137066e09016a1833d2c1e18f609fd7431c7dc47b78dea1eda7edc5850b390c962f083248663092c7ed430386060cd20b8d3ff02e23faa181c303066104463a58749022142f66c78334a16710f4ae65013884210bc8094fdf853643b27bac25d01d1130629b84c0865b0cb415341fd849e07f27a0d0c326c93186328864b18c13bbe7a08eee9eb30c3c1a34d3d8bea17dc69e4cad8dbe32b27a9cfdf07290a061408d2a9e8f3d647a94c219842579c69d4dbf826e36fa79fd46904aa0a4c925874e9dcf1b3c9fe4ee3806200d40178ee6865f0cbc9ad90b29dbf3b7c7714eef9eea3cfc0998f469dbf037c76f4ee39dbe038c06d8eee98d700c4019802f1dc504460888c6a9ef7010c7bd4f5987860f047ac4f41826e3d02859c6030e9d42ae121824b1fa940de0b6802a9fb740dc1228fda9ef7011c0228f7a968b013412780828ca72d14329469d8d3a09d413695509f8f41041df905c9ad73b346b54c378dea30dc4cac99507293ede04394009f6703848554f75827204dc0978f749f5f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40da869cffd21a63e128aac43b0a0140de249940a98f331e463e4171a06e05c289cc75b278a1dca7dacfb5181544ce11f800ca25716bc0848ceaa24b1bb4173937c9fe7090c1258ff2a23b071c581511bab923ebc7a492c9202543ee8fc90cf06ad43be87d8f171de1438e7bd8b64a1bb16942d18c949d973b2c7884a2d8b4a168c51650c98dd6316c38f50c79a32168465b4db78b26449c8538db72c725c0a7fcc24b1ff13f6612582451fb143062a890c10e9a35ba2a9c74d0aa5430639987390aa1404e1ae8363171d3fc67d78f490b4e57227a4c35d20251d5e7f88b9c8c37186c3ab4d6b9ad63b347a450b3971e2f145b1939917391c2e3858bec9e933ef409c813d1e9142c6124966e95bf2b9c56f85a315b941ce1db87632356275a835c34f172540d62e58ef287a70f4c674501f885a15b277dcefb08e2407a809c36316fd15562aa96dc88c705dc23150098eb60dac17a83b515e24daa753d2571d4d2e2e9db8b8a9fe32e141c58b5e997f0e2c65f4feb8c16197a7f1c4cb2e613f7e210918e9fa3012402789949f5f3ebc1b18b9c9f5f0dac7d74fc7869e322a7dac38b1a313ec60828cc29f5f0d745ce4555917e25042aa4d55889e112c5e4494587163252486c105160d1eae0828c3a81f3169c07c42c98f56355207cc44f01f109d613a82c88e6b345c0828d1a8cbb0b94a9d9707212225122c0d601183903e639a80f91e990e162c083b50cba243487783849f2304146814f7d89925bfa23fc47f22493dee0828bc29b9304146764c4fa4b632d2385ccb70716322a1c3c10519510e161c2838688cb37241dd8c4f151a1c2a231cdc913660eec8b2827b08ca118c546802a9ef3093cadd4f538dda0b949d54f4d876a50448a64f478f1e24d487f4f3d938241224f7c9ef06ba4daa78ec69b0d461c62261c6a10d56130a256c4ad2e753c5e87d80d11e3d3bde38782b09ddf001c1ef90349dc71d2c98d83389a671c5c78446538ca634ca755ceab1f253b2e77885cb1e1d194e3298eca9a67194c7e6466b8cd619a404141f783ee34ca770c43b2b993b7e7c985c71f553b7621f8e82954703dc38a8aa29d973f3c2e28fca823304ec08c4ebb81fe5444b144a7b94f6402a6d1c0ff2a22351a579c4230ad90c0e17c8af2852f0a5c1814d3b9fc6368c80444ef89de13d486e44598fea046a1fbc45908be13fa182c3f709fd05be0b7949480f701ec18242938d860a4a164c233059131be6718c6f25ca34ea63ccbd9020a31e2756c75b27361dc2608c50d06d63042751c2f52d4935fe3bf8d7e943b157450e455f8d6a1b7c2af4e2fa2d6453a714d16b21012066216881909c937360758cfa9b8304141c58cea9b6b0eec6da4db78d361a8c38f44bb897647e2690c00707be38cc72290cf27ba525a688c003181532b62d780031855326e0828bcc99035b045ff4c6b861e0a1456c4c59a842319261bc69f0d2e367438c4a738b4629ca610c75b076a0bd4b92908894fb4ec485192de94e714347a649fd8262040c4a69197024d266e22284410e39265637584c68c9f345c3278d1a92e71104a9748cd800e10ac20f8eba8a2314446ad48918ec60edc179950090eb1e3ca8d438f8092013c25f42ed86120e3c6e142e9889629f2173c2e705d2020a175c2eb05da020a3e3d10b19011ede0b3870a8e471d8c4fe463fa4c22f7228ec581076a168c6fb8735127615e48b59276890f1e3449491572106241a209c35d1c510dde92b88cc86630edc3d442938d7614820eac6e7082502c6058829308e60752149c0b10d4e1a5c1bb800707be07c42fe85ff0dea1ecc763829323f1036e2cd87b2816302c406d86f5075a07aa192d4fb268244320eac0db0dea07aa058c0b1019a0752149c99509b231820eac18b016207540cb918c83d719bca5c88910ae502c605881d501b60c9402482bb057e0adc06486f50f66036c0cb818b033a167428b85bd224e14745a496fb0d36118c8598541029214fc01587c70c7e07ac9c184ab2baa0ebc756827f052618847e889731f8d0c9605881d50dea1ecc06d82d1032e062c0cf859d1dba45d48cc85170b7a29cc1dd8ab916921a6c3e390b3029214fc1d78c9b18e20a4c1708cad088a188479e8c37168e3082058c6f50f66067c0ce818b01b6065c05886f503aa0adc15f83250e4614ec29b93830f6e04b4337815304fe0a6c14983a11f6a12ac1988487293e21d476543319f6a25646358ef71ef611a419847b79dee3dec0cf819d0316065c23486f50ae65acc040899b2b5209fc14983a7074250f47da8eef12b212ac198cfc709a63b7c19887dd1ece0d047b043318ffe200c8cf888122f23d1c7d894f706611c8e0ea80b1064a036c0cf819d0316065c02486f52df6073c0a4853f057e0adc2b9955d2baa0204ad483a109561c8cb598ead052609fc4cd86751fbe32ac0f587b712e717247b7904512e63fc24edc73b018a45ea192c2bb01b502c637a87b303aa065c0cf8edd031645d40ce846918b214ec29b8dc1064a444c40887f10fb607747a380b104fe0eec4ed83af09a60c2c6888ee92ad23c5a688ca332c523dca058cea3016210842698ee91dd627447704c5983aa065c0c59175033e11a40e6853f18e244e488d83bb0956172462c95691e6d326e15e82b50c7d3106853859c94e7145cb7347b79de23d2c7d78f1c8e47) (ReplayFast.packedGroup 6 0x1eb62fe85ff27aa51dca0b8caf145e372a002c18b033e04840ce80b30c8e0dcc1d38d6d000a1ec42eac25b0d3e1aa434b87192b5500163238d4d0bfa17fc9ea947723260012142c473050a1e7a197c0f708823602110c73d0e8614ec8c741358a7634e2090c121026a066c0ce81910442355c239832e844304840ce81911aae052c12f8378826b04840c881210166001c1ef869f0d521a5c301813503360aa41109467010211144cd95510f5a36ba110c1351aae02cc090813503360884354869705520cbea26891e84431aa434b819b055206142fe8603060e08841c8816484431a5c2fe85ff0cda1a7c3d8871e826b0674090c9e1026a11cc09080b30e9617f4301832f2516088419c943d1aad0cbe09a812101661e641d5943d215d08963a585fd0c0637c4112413581661ec474d8135016604843d8819f1b5e4a2c197413581662724090c9e1026a355c09081350baa1d2c2398e210c030ce41b945d588e62a52090c6010d3e1a5c2ea812113c305fc0ca8e328e371e643d84135826a1e64300c0b30f6104d634f8697026a175638d8c24826b065c090c5ff0bfa4ef433640b3824202cc2f28e9a8243067409a80b30bca139c09085df0baa1a5c8e7951c826b02cc09a85e5068f067474d4135816617942f393bd0243177c2f28c2481670484777869f0166178400385fd0d2e17fc09a93d50e323b6c7638d8513c211c4631413582421a7c05985e10bc61a5c9be8e9b215e17fc2fe8346824302cc2f0819f1d3504763a5833721f502ce05985e9032e3a6a059c11d033a02cc0c285c30c06180409a8121005603246984aa1a89a355a08ec597016604746b3800707be1d2c55083351fd247c474792fd1b7a149c5b44aa18b3202cc08e8d671aea366c2eb87af06aa1cf43a48ee31541366e34f86970e32309600383df258e30948fc4d758bfa17fc33683551529359e354869705521d2c2fe86031ace0cd41128c6a9acf1aa434b82a90d3e2a5438e8e211bb52a563a585fd0c060c1c4bac3392861047608e8d4d0316464c05985990b86001c3a585fd0bfe25d4a3b8d75066e1ebc17283af136e0ad47008a951b36359a54ac0070bfa01147218e351c3e2a547204d9b8132464c8d14d758bfe17f408e80b3031625d4a3b8d4d23263afc2e180070c8e474c1b9830b1aea359e70a8e711acd35d604c8d75008a36cca038de69aeb02648cd4d6d84b61cf43a4874b0e861cdc97f82bb1a712a86536855092eb353434f874b0d2e25d419b8aa11a3b1c6487d4aa19a9a367421c8de292eb35348c98e02823b062c05985990d3e1a5c4ba85d71aea34747028ebf2332373c550874b066e43a408e4aa19bda381475f800707be2a8471c90f71ca235b4238800a9aeb25d434f86971aea3472612c5fd0bfe30926bac5fd0bfe52bc21c944e9a3b1c743d74c25984a34724bac69f0bfa1a5c2ff871f1aea0d1e3368323864636ba059c5971d7e170c0cf819b0312366c4ba874b0bfa180c978833904fe02cc0888a6d23e20fcc15a83469b37165c0cf819b0312170c6cd8975a64225d26f8ce210669366e354869701660a940888d5704ae4bfa4bac0071c1a3a3c6de8df11b36149c4ba4c3780fe30dc3374e038c8e001600383df258e00126d3ce1b1d863b4c2928da69bb73bbc00383df0bfa17fc97e8e171d2e318e6308c62868f380c7068099068d34762fe85ff1a3900160038ec71b0a38240024d758d3e17f434b85ff0e3e19b46ed94230b5d31ae3a5833529023bbc00383df1c9636f47138d7525fa31ac7304e4f9dde1672719c73d0e8606cc0d790d69c2f001c713860b1d2d3806700824b047e38d2700ce73047a390a6fec0071d1635d44ec8df087db001c1ef86a70d2e12647f48cf5031214fc6f88e0d1b7a39847138e971d163f644c783ec87e70fcc7064cf5816a06240884c418bbe310458e4b6d800e17f45c38cf516d90cbe00383df0e7a1d243a185fd0c061cdc727832e9b7304dc09e8db89bc7263c6e5c0071c3a3b1c7198dcb1bfa39dc12183ed87da52726d7c6a90d2e0a9c00383df0bfa45fa6cfce1d1b9636fc6fe498f9b3e0adc700411d9c2e36bc6f1918d131e0472738d18d000938e67028ebf000e0f7c6f683c31b7239c4a1685270015247e48f8e4a850b096c38b95ba82cb001c01a8e8f1be2380c6ba8e271c9638e42148285008a0592191c00707be1cf43a487430bfa1cdc12b8323065d247e00385fd1aea389c48f8e969c8f001c1ef86a70d2e391a711d15b0b39388600383df0d2e180c12b95509c0b026470a80e31c0904d68758135000e0f7c70692fd1aea05846f84e099c6608e47224e039c1a04fc74743479c4e0d1c71c4dcf9b9e38841208e22826b380c09a4d799c1235e470b51a39d7e466e0038035102d367e02380411b3d46662fe8603283e0e9c1834ebf800e109c2148ebea32751cca3e518f8576435a8c6c00707be4f82723c799155938260a0813f1c11373e7108e46826b385c09a8dce9ba301140218dd0928f1bcc4a3518b80da019c2844bb7872a0e345db517fa7ba3964290517b8d3e1a5c8bd871a9bab375470481331b9d3756098813d1ba945ee9d1871e9fbf3cd45aa4ea9893e3f7a33bc395071a33e41da8bf085970ecc617407b8cda01ec33b82cb08863aa26e4cdc917f545ce36393fc9d573aac7d44435886a)) (q (ReplayFast.packedGroup 6 0x2914117432d8d9a09b4172832d06a90c8e615914117cd0c1e5548d52854f30bc8a08be8851b37045fb4285845e0e2c6724275848a3faa112c4ad097d08861c78ece8433028c78b41f781ee34ca0f8c0d12bc1061e2ef818683d71bc413a418f89023b820b2c28d03ed04d68b3917708961c9c606857882430104807411d818a0862088c77d183d043e09f898a80771de401d409981324a8a086c031207502ce3c2839681331a14708408588464012016c60b151d001ea6a87c4800b0014003806900da15cc54d8004800f001439e8749157200142e98a9a800b1cf43a4874b0d2e1cdc0598005000e00b40ce81850322371c2c480990f3e166c706822108e63a4c04285c91d15021608685ff010902660028007032200b40598099030e2ec42738111021e096c277951c8223044425d4099800e066c04c410fa84604441ca402d800e0644003802d0336043a016c02d08e6001c00280b30d2e17fc39b810d2322166c2ca819d1b8e1e7c0c78e19010b0e541c6867717e2155c65d8b1b05d2332a016c00703220214003802d021f067455086a90d2e0aa448f4085805a02640c7808481331d2c39b8749000a1cf400381850b1202cc7274085805a1aa434b8007033a0aa430185fd060e17fc336818501661a7c38f8391030e0592016c19b000f001405986970e6e001c042802d08e64c6c0ca859b0b2a065c6e3879f1dc604748f882210f5a043474985a30ead00b604280070132043c0cb811d1fd23a6c2f8802c823b4dec482410f81320214003800501661cf43a4874b0e6e139c777817f0b121672042c0850d521a5c04c82a9044a0214354869701320aa4003874b0bfa180c1838339021e063c9f88c6a821f02143a586a90d2e026415486030bfa0c1c19c85ff0cda001c00280b30e7a1d2439b917b02fe16240904099832a001a042c197000d00b677781f0800f021401680b3000a043c09a800707be1a9c3a4874b0bfa35340f583372dce02643cc8ed7021a4f748678ba30b462e5a04cc6a7000a1d24b73810f1a9a1d2c0f58337023a02cc09a83af136e0ad404c82211c8d026600380351c3a3b6c7228d21013236e421588211a3d07ae08e810f1a9a02cc0028085026a062c6b6864723a64f8c00387b10baa387476d8e45065e026421580450bde367a09ac73d0e924f549b084390a9904760878d4d010a02cc09a81eb0442441c08e41eb816611cc35380050e925b9c00383df0d2e2ab209ac10f000a02cc39e8749074e29b44cb41119dae38742e38ed0810b043c00280b30e7a1d243a586970e6e067c0c48589026a0a9c042871709261e7c2ce4085821e17f430192f1033e04448f880b3000a04d43a581eb0672001c1ef8f21050a166c99095ed176a0fcc04282b51c0251247068007006a02646dc87c50fca02f46d285c91b410a160598005021e17f430192f1033e07ac0c4811123e21d2c39b87490e7a162419c859d176a0fb470c41118e961cdc3a480050e7a06242c4819f021e02cc0888493050a1672088c0b3000a043c0cf8189026a17f430192f103d61d2c19c85ff14da460467a8111025a054c99080851c322edc6d342a78bfa180c97881eb0e960ce415391f106ae3a5a153c5fd0c064bc43a58339230504d63a587370e92001439e81890b1202cc08785fd0c064bc40cf86a908e623c42ce410f8d521a5c09a810f054e0aa4112c225123d0a9e0878d57021e04d400280b30e7a1d24354874b0e6e06242c482a7068e0892153c10f0e961802087c0b30e36043a09ac1350646180c2fe86a90d2e0aa418382a6864704d400280b30e7a1d24354874b0bfa180c39b81890b120c8c183834788e6388a191c135054f355c3a58974826b043c0c7800501661a9c3a496e71c8d043e74d810f033e0c8c857410f8166001408786a70e921d2c9d18d0f1c9a0964b73819f02431aa434b82a71dae433c72c8ade821f1a7c34b871f09763b5c76385c91c3900160878121000a02cc11083470269088638b8bb108e6166c45c41359d361304002812101661cf43a4874b0e861cdc0cf818b044211cc2cd841b12e604d220dc8b90dea3fa4273841b119a263ca118d79000e00d41ef8e1d1cee3b6c9ee80991fe6198a110c18b033e13040908fe90e960cdc4cd83af136e088409084c11fd21d2c19b800707be39dc9639012933713040908fe905ca0472260c121000a13044cd82858d2e1cdc142499b816604840028bb11d3613060028121016606749f18647065e3534273841b000e0f7c2fe85ff17624f749638db119a90016002810f832a06440bf8e32800b04844cd847326361d2c00289c9066617fc2fe86970e6e1e7ca3b800707be3c84260819b030a43ac7068e651c0237440878007006a37543e7919f1bf91306090899b08e64c6c00289c90bfe17f434b87370f3e51dc2ca859b1b8e02cc1f982b5005a04343a5833323e20fcc1d88b6d0bfe4c8474b91090a6e1304859875b1716446c92049c9800a1cdc4cd812108e64c6c3a5825b260500b601681a09337001405987b11d3507c600383df0e9617f41998e1725fa316473041eb8bfa17fc97d4005824202cc00383df0d3e1a9c34b819f03e200142398799075630dc8c087ad282e557438c81ea8f5b001c1ef839516da493c2ab4005824202cc002819d1a9a062c3d687b10e960cdc34f86971a39) (q (ReplayFast.packedGroup 6 0x98407d95e5139a3512191c7ad2be616241ac870b1fbe453c9f58931125e24a42cf91211192423c2f991df099230bca948b8907be1c0c60e42098b3232343d6858f2416165c1918b292b920dcc2cc8c8d0b2e162428685c3021231ec5638acb196e2f145aa844b05e6274c84093eb022e24c4497859f2242228c42285f316ee0c4426485291f7a082449083e727510c8e646850d06b21c2c360914f27d624c4497859f224217cc2648b890646259c08492991a8a03ec1728c9c864757241b983af204d0a9e01d858f0507331c7da8d19020f059c95c810880770edc08381670076163c2cb85c3054e1d6caca82830776461c59482312572067c1b9911b090e3bf48178fbb0ee22c3461980a908623af217dd6bd15fd0a0e3ad8282854f1d8c1418c47228608c4643428382ce479ca80403b8b2e163c0838283076e2ca43ad832321fa24a484191150d061b9c01d823118fd00ee0b38231161e00ec95c8b788507314c8a78763076e24a484191150dce3254118c1672ca1041e10c858f0b2e0bec0838231076e0a0c3a4914f1252420c1f081050aa10a0e001875b2a02565436682f3050613c437582e5019a1c74561864108061974896822e85071d6c92c858d1aaa0e448a7867d074e24c4320826d238a448490f9632846308c41d88937019a16343609261054d08c614192610a1a18745eb86c10461041e2cb858f0432166490582fb020e11fc141841b1252420c19583e1a2a6000c4864283a4c22fe2083c2fb0b86188c083828306570ec400b428389e2106c494908322ae143484b859f0eb6454ca8091150e5a0bc433c86872b7e05546f982830b5603348af8ac30d56032c5c580c50bfd0a0e8a9890c820f0edc2c686c10aaa106c49788a311f224d43e5892921062324498883922421d6c37a91150d12041c00189bb15d619f41b192b1065610bc1e2856305a64702083d3ed0eb65404083850d2a5224841f08089000626ec14146238c4613c42dc80cd22be111c20d892922ae420cadf815503a20ec48a9890d0ec60be4a8046238b1a450c357441ba102453c39e42fb85f60edc21c875b0c4619e437392d121fa24242cf8929126a420c3e5841a8443146c1198220883713c41db84390eb656540668c5b0835188e88a8a39127638bc5e6461daaaa2fa223fc551020a0ee45918c87188e1b0c13285a708fd15465e5914317b90e464488b5a86471b0c3608b008433028419182190b1e166432742198b32028410c83230721105e17c850d082d086619180a10b32165c2e18511076e1b7c3d78c791b92235422586b70b3e169c2f98c4f0992033402a8763222e24fc89088cb118e11ec37f86fb1c7e07c410c82db1e723c7cb41813f2161105e751835d2c1221341a98155024a37ca191c0a10b1e16641918d1b1a26059c59492b9166656045cf4323814216641918ce90a1a35640b387232ca232c2191c1670142166419186df082e143487892b92ca21d343a082f10b6e1544092872320e60d745c0441782ce2ca495c8b252b022e42191c16719e24ae4142c1091ab502862c780a1050a3454191926118090c8e2c7859718a2059c8a789292106275c373965119250a16050858f050a557c1f642fba4c22fba142c58f0b2e557c0b38c57229e24c446583bb1652569459a878b193102862cc87af014103ee9db8d508143165c05080fb195a0a149308bd4850b1b0493083b7064608c63c4890c81f702842e1837d02ce16bc8c392b9033a067c1b98d6b06c6247a050c58f0b32482c2cb89272abe1ad41ac93e71bbe49e48a793ed0b3e24c449485f32242232c84784c9124254a41f080a102ae02241c591df211a2b2c34482670dfe1efc33040a1a7ce0d648a78931224249e42cf85f3099254a41f083df27da248404480a3125e23240aa89290a1a377c39b8c2f13e21d7c33e828502120bec32086f1279e4a6c06293170c4618744bd8417046208cc07d869d0d360282493c5c306fa059c8c392b92ca206740cf83731ad6247cae48ccf1e91247e7b08f9d1e0245f47e0485d8b5a21743f1490d819608ba484c94517bd23b63af92d691ab458445f8941292923361d08b0a91733ec45f747ad89e2470a3d5c6410c9623b23a7cd251df116363a4850d0e9615542c6474b8e4630ea3a4cbcb0e87000c623473d921a2ba239bccad185e1cdc60e428d851a16ba39bc44b07d619444c690d90b3e2d2a38fc6b70d7a335a38dc90908f51c5e6a2870780063072381c1090cfa031463946af97d25b84589458d8f562f22142c58d050900160028ef6864300141904297800a0a5a176c00505d90ac600282b0863f001418f42b9800a0ae20fcc00503f11aa60028aa684fb001413e46a7800a2a6234fc0051b851a5e0029164804b0014012409d800a0272342c005271d19de00291688cdb0014abd4663800a291204ac005012912be00284ae8c8f0014a4f4603800a52b2300c0050e0d17fe002940c8bfb001486f45f1800a1aba2f7c0050e9d175688c8b048b131b0c3608b0a8aab169c2aa44ef8b4e499a273c3d10815130648c8e1289771b7c3718d4a895b587427244738e0656a221cd261180d106e1db892713ad0fce841835687db344468c42138dda084a1cbc8d52a110e461e985ae86ab213c464835486af49849884171a7fe05c21aac8e5064e4ac21a3c0051732) (ReplayFast.packedGroup 6 0x407477c834903ca242480d81c7038207247bf8f951e4e24342188425091d243606c823700f202041fa87c50d1e26043f2901708d2531424d85009213401c3d68fb91df2036412b8fd7006601e4040807d18ce3fd4022825f203a08dc40c9019118f0fd4945484d9efe42147ab41e59f720184098813f026e3dfc80c8f57038e06e40e1901b1f2a14fc793901521aa07942528eb50819206609f84310b8e205a3f6c1bf20350d268068079010201f46338ff50fda0d247bf47ed846e01e4040807d18ce097c12b8fd71fea07b401987ad1f723be480687ed1e4e06dc7ca8819027e04dc80c8f5703ca1f7c415822d0a7e43520f2cef928da06740f24819846e01e4040807d18ce097c12b8fd71fea07b401987ad1f7240343f68f27036e3e540e2901b01b240741fa8819102a1f7c0ee894d0b8e17242349019202e033467d4819808a1f4c9b38431202a14fc80c47ed81b23fd4022901d010e02f43f4882b045a0d2486a8f7f0a7e406409f968c8f8f06747ab47afa696191427347ad832e402a39ec3b707d91cb608585410a6a180a37dc4431d050fd61fa81e31f710036125800c87eb16643968f7f0b860fd40db8f950df63d5c09b80ff0e7a067c77c80d9011250cca0381dd04fe0c2c86d473d8e5a3dfc1fa81c314f51bee3968f7f07ea070c33cc19d14f50fd60eb872d1efe012c79383f51f2a1eb433c873d202d19e60cd8ef90e5a3dfc875819d011a19e42e9901b0a4a128c09e81f10df6401a33cc4c91df2075c3968f7f0096170c80c8219027e3adc39081610cf207923d6cf2707ea3e5406981d70b2e170c7ab8afd026e077440887e526161eb480b84a31eba406ca6885d326491eb63968f7f00961cf62ef803a87eb1cb47bf818b07e91cde09b8f708e5b078c39690170bbe3ee409885c30e6e3d5c75787fd10225b5c793804900751cde0c2819b0e9e3e52396c72d03c63ee407085c3236a1cd60c28f948e5b078c7dc80e10262170c38ec6ab1ead1c0ea6890108333066453d46fb86520792357c42d021d1aae77681dc8d5341fc408469d81c2034c80b8ce71e4d1a0e0a985d32ab919e6234847126464042161c2c31fe919862168421091f406429b901487eb06e453d4309891e10ecae68e5d01e2123c21d866d0d521b1caad416b82d60e840b39388860b3c4c77885c71e2105ae182830902d648ca182c3a1122e457436c8785060a0ac447a4305816e0e84138932f0b2e245c8ae86d90f0a05b4015969d0d0a0ac41fa922d09321cec182465d8cba136c49d86610aea42848ef8b07127a213c3b183b50b8619e45b888fb25b248a4209867d84d2076499f4679874e16543d885bd20a919866299399188d19762d185a518a6589461d464f81c25972090c087008203640178121102d188e222808304be330230ecf25068a3c62166c4b1059917964c9836f078d175e2208e308bab1784b5945ab809648222c6c12525b11606657856399a616045c3856317e209dc1dd88f72b462c6c6688763076e5af41f086e705a21f1a2c0c5632be62fc22b1c37d0955154636b94d6880711b42014337833a0cda246c665239a0934a81447f81a603842544461a01656a48118f2f064a3c1222ec2d90e7a462416c86f5161243fc49490830ba9106e1d28417a2c642e2201c6df0d7209946ee82d911fa28241e286ff0792090c217813d13010f9e3ad96ce87c30d74a5183c50cf20e46932886086ab14342d18ea686571d6c96f92f521310c9e3748665254d0c8e9749080854f1fb48864285891a12042f8420981ae127c4b641cf848a3f920b1cd17071630220afc0c52b1d00ee2cc803b02be058caf9851082c7166401d815f050a33c20afc03b0b32057c0b195f31b91058e01d859902be163c66282190b862e44179835d1b9233b41b9816702c6175c2f281cf0b4e08c464441cf876e4a4c96f8f9b207e24f4216835482c7170c3d68f9d2086322437385a71d5a41cc218832682bf00ec10c815f041257cc2cc8597039e16e427880c5076e31e4066915f01962b0c355846108ba364c2ff8df302aa058c0c581852bc65be419c88bd117e08048e2894122a631ba0e7c50d2be6073a104c15f0a1a00ec10c86f50b2e16642e183730412175c2f2832307760edc39195e9054d0c8e2868c79039e032c87183b70ec60bcc20b8c2d266e08ba153cfbb205e40b409f80e11031082628687630b1e16643d681cf07760edc1b9911b2065073e3918c4e82bf00ec2c785990c9e059c95c803b0b32163c10c8d1706c6193c0b38735076e0dcc5cf82f302be175c2f283bb046240c481681cf192e1284092907282bf0d8c3d68f9d1f82325c0af86e7101a422c839403b843200ec153820906464f9c0b392b927ce059c2eb8cef0b2e312c36090fd125e232433e864106c6163c2cc920b20d60dcc19583a1204a397c7cb857725950cae2cb8c4b0d8243f4497884505e60c441008599164e4bb466e86c70c3e0eec4ed9186864700ec1048cef0b2e312c36090fd125e232449882a7256244845968cef06c64f9c2e181670b6e17cc264892106463f0495c83728647036475e42098b3200ec64682a70432165c10483232b1a0e9c062850d06b2112c360832b1c0e43f49f68931125e055489088a31192336c2c0867c86570d6436086cd059630bc17c914f122a24ac49887590eca)))) (q (q (ReplayFast.packedGroup 6 0xc242c783948613170c2ca87b085871154353427986020e7c9364257848e092c37e4095812a09e20b8c0cd0b820eec4d993ff02e210540ba424d917a24fc48341e58f021b2434f41a78dbe0ed42019130833318641ec832082430484794806900d60de20c1c96b02350486026804b0c390436194824c80fb01149174079a71a4c2a005c3f50f5a3ee403c8f27001640642478ef901b2048480b807d1f2a06fc80d85c7021a37ac24590110852043a086c00b203201e4793807d1f2a06fc80d87ad1f72171c2478ef901b20fd4086901480fb01e479387ad1f72123c77c807d1016002c80c81a71efe040c044815b1a4a171c80d81c907664032090c00b203210b43d68fb90b96123c77c80d903c901f60d38f7f0f5a3ee43ff807d0fba46a41848f5680fb1eb47dc8ef901b2204c0059019034e3dfc09880791e4e07742e3901b037e07247ca81212019002e3d68fb9034e3dfc03c8f270306002c80b85c9203606fc0e48f95201a01f477c812181120ecc6e98121101901f63d68fb900f23c9c0c1800b202e172480d81c9033e29ea005c7ad00f23c9c0058ce7029a054c8038b031eae01e479381bd1f2a069c7bf87ad1f721f7451987ff06160c3c8cf900b1fae01f412683451fe9060e0d38f7f00f23c9c0058183202e339c0a99007068240341a282c283071eb47dc81a71efe04c4070871d0f5a3ee407081a71efe04c403c8f2707ea060c80d81bf0392257c0ee8813233e06647aa418380f23c9c3d68fb904ae3e540de818284af05343d68fb9034e3dfc3a781a71efe01e479387ad1f72002c07290ad0d2610f480a90112a1e13148d441a780f23c9c3d681c3034e3d5c33c8fb883cb0fd408741a780f23c9c0e2901b0f5a3ee41fa8113034e038406c90171df2095c0f29019264a171c2b141e58f5a3ee400581490d39069e0d380791e4e1eb47dc8137038a406c0e1800b03ba2c0c2e385c9028e40646739016834f1eb47dc8137022601e479381c5203606dc7ca83f5102620543f988af269e069c80c93250b8e5c54579901529a211a424b81611df1069e03c8f27036e3e543d68fb90fe64d3c0e2901b00160fd40a48ce7202e1724657407980f23e540c5900a8307060c53d417d81fa55b2090c7ad21163ee203cc7ad1f7239ec3f4880100f246a47bf407d84fe0a7ca368ef880f301f403c87ad1f7239ec3f487f51eae04dcb14830b02424e1458141218f5a3ee47ab813712e20fd40e3901b0e6e171c80b91a7203101e63d68fb91cf61f9c40587e90fea023405d800b1fea0b1403e8f57026e03fcb14897102ba0c2c03c8f7f038e23cc80d90070b46572203cc7ad1f723d5c09b87e90fea58a43f3880b01fe4d3c0ae850d1cb6395c1a68079250d0436211810e80fb067480540798fce202c3f487f50f5a3ee472d8e571eae04dc07f934f2c5252740ad815d0a1a2bd41d9883e801701e4495807d1eae079446390190282002c7ca81a7037207040de8fb91efe406c79385c701a61aaa03ec00b0e6901e60058f9502fa402a005c8c700f211a40f2835b046e40640a0807d1efe1eb47dc810d00163be2086c7ad1f7205842e3891e801711a424984970336405c80893251eae0384984800a80fb01e423481e520321eb47dc8121233e253477c807d06b60fd41a28ff504a6486c1ca8493021904863d68fb90ffe4672086c349202d01e603e81e506b608dc03c808107ea1eb47dc813d02423be4086901b09aa37ac80b85c902c211c438144d59f720364044802f07ea01547938525202e140424d94c50fd21f9c90787d3033a4d447ab901101fe5382086c10d02423be43d68fb900fa08dc1fa8deb038a405c7bf86610d1d04363d68fb902423be401781e5027a01f41ad80551e4e0434486911d1efd043679380551f72483c0ce8f57021a126c2589569155e135480b410d846e01e404083f50a02405c086842f202240741e5866721cd04860f287ad126e3ee203ec909124e3e543f6901503ca0d6c11b807d00f202040eb89731df20484793866b202e108434789151efd19ae040806b00f201f411b81e5202a1fb44938f9512e63be40908f2701b2011c1fa8509109a407412c866b1fae1f1c211841f20325a3c80847c781b200bc09e81d706b645e490787f7293a1f1a426c1e503ae0d6c11b8425241e2c0c0ce81c31099048606c802f027a04844b6901682431084090496d808e0fd4280849b26161fa43e98c0312d924de0eb893692e7075c0f2893786b6067c9074927924e40540c48937121125b620f90192d66404249bcef912da406c0e0893692db3dfc49b81bd1e4e1294a6287e910023abc0c28f56926f075c495c1e506b62c0a493c1e506b61eb489e491fa23a406a48bc047006a107c40b491583862c0a3f6c7ed12131eb47dc47ed92123be42349015008e079411b807d01020fd409e80d90fda405c2459011083e279c4c08f95030a15cc99247ed81b200bc80a8047084226049c08f950fca2454ae594c50b921fb47934915a02a3d7424e87ec921340540f2835b0926125c80b90110f5a3ee409e80e112123d7424e901b039207148a24909808e109c01a82370f8a21eca7b41e583ca123e0cf900a869317242e5901b0a6e4062184c1811f29095e1fa8ec1282a1bac18441e5a00e1eb47dc82571fae00cc03c808100fa319c7fa804504be) (q (ReplayFast.packedGroup 6 0x4f34b428f67006204bc03e84e31d52225c11d8239233e002c7f394fb043e0a54783407d809e416c0258f850842012409080d71fba417c37a807d0fd2226498584e51f422b042c2909514c101f6360804b1f0a04bc018804d1ffa00fc3e9807d047a13843c48aa48303035c2718895112e1f948cf930b29f63e840c08f068247007c03691e31fce048c1fe9058824701347fe82390066013c82d80490242012c7c2803f07a2048cb428f6685d311c40cd8f068247108406b812f00ca3aa443890950811023e01680750dea0594034804f009a00fc00d801f0092012c036812105d21b248f584c70246478c1fe9307097a3e1482e8ffd20b63d9c7f3905901ae108407e812f03da08e41e887d500ca1f3c75487bd10e211ac1f5846f011e10249128a9c897b0ba4364804f00922a3434b973b137a0ed451442e98092013c19b8a24805b059425e802d05d113b60248121009e012c27644bd80ea059425e44ed97ca3e2225ec049009e31c42db80490242013c25e8c710b7a1bb47a98a8d167e0cb434b89a704c213b454483b5139d13b62768a7112fe2ac43619195210113b627683b5138d13b68a086c30a3a253a25ed05d093e416a03ac16500ea0124027859f097e31c42768a25097a284c2d5859f0092012c2cb858f0bc627d450a947b039912f62cf84bc89db013c024859f18e212fc09080690036012c03686c923d6284c0918a210b3215ccb8a8f8d20ea41bc7d68f6c85d30ba4562434980920484027804d2002127c8014075809e05940248075044a28a46388121009606d40e08fc91f6616dc1a4849f1f163e9c54b91a8869301a4027804b00da3e248368fa5206a15cc83742e980920484034804f00d60de41b18348844b17041c7407582ca01d41d8838f184e012402782250c825cec22f82e909d9154e5328a0722ce44143d287591c7913b62768ac51492299493c8a0689db4b7c3ad893d1276232489f876f09da154c4fb91671455154e2da971489db282c535916114a10ba6024804f044a2664026806b00da131c8a8867280eb0ec4174802d1442284c96f893b227e166c2ca89f522c22852016c1650d9247ac26391e300da007c1fe801b00d2048c0248121009e013401f804b005a035c24f8f4f1f1240048318fed025e03f421382390faa149c03a906e805b198401644c7a3d6007400f90b90ea20eb42cd95b4805b007c03683fd23c641947f7804f20da0124090804d00d601b4339907909da00b2174c16500920484026804b05d2131c2a9849f1f160d148014553809e013402590f489db127c3159002898f01240908069009e01ac1bc8349a082127c81e42e98762288451292df127645ac8408f5312a90596276834909da18743d884ed098e199c1748164866f2a34b9d416582ca0cb602680490dda0b3a0b2c06900da15cc19b859f0f3201a403685730d4a0124356806b06f21b24026801d003e166c1fc82c50e2624b40b2832d0cee56841db8108866f4b54027804b0e82154a174c4c709da199c2cf83b105d20cdc33bc06d009e013400f867714b22644809875b0f4a24f446489d50c82166cb8083f91476474491a8a368cef04243ad87a5127a2324335c36313bd0cde1d2806900d60c041bc8335030a4ae2174c4ed098e199c3cc86790d9216542cd858100d201b42b9859f00d619dc0cd82e906f20cb6027804b04de154c19b42e9803e01b41fc83b1003a01ac376832d134e5544320866b14b227dc51d89c512b60ba451546798cce131c3cc801b00d2048c33bc067009a006402486ed036a07040d0859b149e02e2335c32b071627ca30ec61d0ccf13b43da461d958a187455286618dd2269a30ecacd09da0e543b0861d1442292489a859514c9187656686e30ec213b41ca804f0092309cb9d8a0708be29946538a4889db16dc263c4bd0bc216aa202c0490096078c20244bd809e012c034806d08ab15cc2a742c1869e2962129c6c119461e4a119c6e12e6d07ae2d090a8818f031c56d92cf2aba146c8a887670dde590c0f584bd046634220f5c51b0e8a4b3c8a887670dde590c12987090e2a0b044ca81eb1a110b0616084ae84a71d1496791510dde585472a84550da2131c16085f0818f4b3c222915104a61d9c37796430ae213b406380828bdf0d8c1ae83088b0f0ecc9da4525818a363c2f7450584ca3d1c1c144d58bc200ea19bc3370665123e3708449099a12a2201c6c10dce16948a7893107eb44844498d371a56481a184c403173a0fd41848bc308062e74225859b16e1100e184850487eb0fd41ca8b8f0a1a2f142d1892507ea0e542c38b63076a37a21fac3090b322f0a1a0c50d0896491a184cbc50b0e49845b140a7978a09dc1ca8309014e0fd42ca83a50f9a2e741d8834087eb0e545e1918707422b8c1fa8b9d0b464204494908309b50fd65e18277014e19dc5bf86e707e90d062cd834087eb26ac4eb893b22d6453c5b8816b21022b8a1a0cb8f1bf62dc2184cbc508060fd45b8834116c60c245ce848f1786450c5bf81670f62078cb28448f86820e945b143f587ea16bc1a08b6313561eda1fac3f508070d048c38b6287eb1bd41a095c516c50d3642b893f25750d061a08bc3069a16641ca434d86122e741a68b71178a0ed46fd8b8e87b3168c45e893f1b1215e21a6c3410b362f0a1a4c7870f610d069308bc48613) (ReplayFast.packedGroup 6 0x462c034806d0ae616042ca83b7009e012c03e86770b3e153a03ec0a70f52299203dcd490f410136026801b076e2b1403e8105077627aa026c01b24c2013203ac1050611013600d83b700d601a403a837b00361ec4027804d00f60c243ad85ef111656547fb903d0ee2268c320862b2e02267a03dc01b00921ec4090806b00d201d41bd803f00961e34494893521061f2c03d89e3077601f203dc36b25be3e747c09327078d01d603a807b0032019c026804900da0ec4167832d011d01ee03d86ed0032019c036808f8de6141a03dc075007e006c00c91ad05a22ec4047807b024649844bb41238ec6012402591df148e1e3c0eb8943266a0732047c04902420064033806d04fe0b9469585090a0e02dc6c3868480f701ec4f5801b0032019c027804d00d6253c1778e290e2a24ecb80835680eb09b403a407d80d20134025806b0f620de4869407580f6006c03e807513d501f603e826100f6006c1ab893b214238a43ca894e80fb1a944d3407b807e4ae203ac105158900fe03a85b702ce05a403a859f02aa006c03d807d007e271c84f8a6a807f167c01f89eb0f92136a01fc3b51bd222fc2e0803e80fb29744e78385150501ee03a801900ce01b42e0859b0a0101d60bf804f0096059c03a84e90a9d01d6ade816902aa01a4027804b00da01d42cc845480eb006c00c804f009601d403d85df0a9d00fe31b803e80f70ec41c28a831c1e294203ad26114d500fe1c28a248037006c160801b003200fc55887b5009e01343889700807f2b34544801b00321ec43da871114b2007c036803f153a47442cd83f8807f1914157859b1421006e00d8599003616dc56a803f14b2006c024804b080a0734538815527da165c508403f83c6006a016c6bd0681006e544802d15aa0064264803f00ea2ac400d8abd0d6a29643ae8acc8037006c0168019159a29c454484c914b21674b8a84eb1b5a28a203ac04f009a01d4332970080eb0064033804d00da4544283403f9512006c538802d15aa00642648069009e0134024806b153a1aec8fd89311252232c8ab907d14222964b448a29184e2af4a178ab10dde01ec31d402d803629c400c84c900ce013c026801f00da166c2808a1123160fe452c844b0d92131c54e83eb0eea3ffc831862b22a22ac200dc01b0b76006c22f801900ce01b47e885930a11006e00c806700da164c2804019809e01240b28019044a28a463885bd02ca00b40278049003208945148c710b3e01f4544801b09a613b40c0827f024229c46958f0f016e284435b891d0a1a066c9a48f6a803301f40b2802d0036013c024829f0032268401f8075011e285450b851d165226f2047c01902ca00b400d829f007e01d405b804908d2087c09040758d6a019c03582ef0246002c16c914112c500fe00c8165005a006c033806b007e02dc177800b05b2166c4bb403f8092013c00c89a108d20594090859b0471006603e8165005a006c00c803f044a04d40478a0b0dae282c1d68074807f006414f807d02ca00b400d86b5058a04d41c786f3007e167c1d892d10aa504d609a89f4858b0a7c0b2802d0036333c04789f8853f05940278049053e0b142de8c70858b013c0248593135e27d214fc07d02ca00b400d804f009211a400c808f135e04d635b86df009e013450b84d9200641b409a82d1006e1bfa09ac6df009a012486582c514360ec48a9862b2729023e0b2802d003600dc4028165005a013c0248c710b3e006c266834909da11a400c827f0d6e048402682d105ba0b141d881b5292a3f2449f8d2b0262232c047904f2c220a7c05cc64d1fdd00660b2802d003601240908067009e013400c806b05de02e400582d9128e2554695808e80fb0594016801b00ce013c026804900d6165c03e813505de060400582d908ba251c4aa914305d2258a09ac165005a165c00d813500f90ba62d98404826b163c09a804f0092284452c8a7124f2167c25f8c71145104d62c7813505d21d9c84d41358dbe163c3b08a39026a2ca44e341358d6a450419b813524c627da19bc04f0092167c25f89bd03c60eecade42e9809e01244ff8a61026a450c2cf84bf143501f600d82e90b32163c56a8a0b14a229ac19b82d100f90cde027804d0092432c4a38aab144a1d84277407d8dbe01f4512880511fe420c4eb407d871e01f401f859f14d60ec446a8a5085d3006c033806b05de002c16c859912ed08e6512821f864a023a0c0c06700d60bbc4bf82d90015048e033804f009201ac177800b05b226844aa408f809e01247ad8f0e80fb16c41c7401b80fa2ad42cc822514f201f455a8abd0036006400e801f143e1b9c2d2859514c6166c5018a430ec644da03ecabd009e006c00c801d003e01241128a1f18e2121c2de8a6280eb26743cf403f809e01245469540805b01d4016803f009e012419b8a29151a2cfc34b83b5137900fe0168075009e012401f8337145100fe01680750dea0594027801f009201b4090905d20b6108401f8f67030211a417483f920b100fe03e830b00ea059482e804f20b61084024812101ae01347fe804b1f0a023c01686f5007e00c47ee812f001e417c3f887f70fca226c89991792616138c830823b1f4211a4360800b25a21c142c2855280fb01d40b2905d009e416c21080490242035c0268ffd00963e14047802d0dea00fc00e806b0246))) (q (ReplayFast.packedGroup 6 0x232c23d973501460b44154826108ae1cac3928098842f16042cd865c83ab0c8c05985810dea0eb41a887b51a06166c0ea84d907d61002038c59501661b7c1d686d7042e0c8c1a985f50d66194422e83f5127e471446584570c1e591403843f5ab4226a21a9c21706a204145f9421781660eb436b835106a602cc1d68599042d0d4e3ad86df06a61acc328810516be0dac13693a7275a4f5a1a9cc0127b22e5a1a8c0b30dea0eb420b42178eb61b7c37a85810f6a5c547f08ca70b46166c85c860d18b102ce2cc80b30b0107962cc858083ab19745eb40b383aa0eb42ca80b3042e079473f859b2b1a0fb41ac93e70a1a0cac9e08d448657170cb8a870707d64c7a18ad687055d07960f2830b042e04246a283150b3631ea18ac3ad2781085e1d686d70f02079418a84671cfe085c0848d18862b1d443748be1197a0b940c79090842f0c2c286877d021235443b285f705ca4a1c136939683cb2ca49f340b383aa16540598217076a07941d686d706560c5418487a91f5e09b41728763054a08041bd4315875a1e042cd865d1bf6119c18a432b876a4b7c4a08797065619042e197150b9a132437682e5275d0c569e08d02842f07942d185a5128a0eb4375826d197a0b940658f412e3502ce2ca81d5075a1b5c10b85a30b4a0c5460380b319290c561db81e50b865c54594907b06c644e437180cb045d085e0ea859503ca170c10b8b29180e5c54949424d8eb64b7c97a89de842f07542ca81e5075a1b5c286821711ee166c05983b11bf61d2c1b18fe0842f07542ca81e5075a085c1db8dfb043b166c5eb42178a1a1dec2e1875b2e2a15547f0925706aa006c539835b06d6227c48c83bf05e214bc2958dfb0226384c19a898283cb0eb419181e5042e0fd410e958d0b460eb413f87810dda32f4172846726ca2fcc10086bd06c60fec126822f01962f7210ec5a3075a1bb45948cbd05ca4d941008b5d15c20dacad092df127a211442783152692239210bc1e516522fe20f2c3232d9a000c172874308d60c2c1da8df7127a213c6f488bf2e3a1cbc39385a303ca0d6c1a98351146608a41d686ed04da45c4b83855103923d8a0f2c6d7075a085c2d1827f043a28fc66c86bd049a321c13681e488d70ed46f488bf2e3a1c9c1d683090dda32f417293650402404c1bd43f5ad3a0bea059c16704e202ca0eac5c3075a166c23781d509560bec67584bd1bd222fcb8e872b07ea11ac38f44bd87620ed447b8bf687eb112c6758a41147a1df42e1827f2e3a15f428587270a2614540aa84bd0ab2093464285c12e564e4c88286e3127e236c0489185019a2fdc1338f2d0f7a1f9c061424d8dce0fd412644bd99d612f464284cb0dce01ea25ec4bd0196337a25ec5c102aa33ac88286e3128201ec3cb84c90b9e075c0668df3097e14fc82844ab83aa11bc2cd85c30b2a14342559161098d12ae25581d508de166c45f84d518ee12f46f444d58b864274b8a85ae895707541d684aa898f15e46b28c44897b0ec41da88f717a912ae2e185af0f6a4b1485c8baf182235020eac5c30b2a0eb40ea8d0108d71ed485c41d58b86165468a84bd075a166c628832308de1b5c23581d50956324a0eac77b03a912f61d883b511ee3012255c5950b36314419183ad0b821ed496990b90e66340469490c488df11bc2d185c30b2a169464983ad0b3631444d685af0f6a4b4c85c87391a0248fc46c939288df170c3da92c5225511ae13086890d224534af2893e88bb166c17dcc4b08ba310c3b086e3076e1d2413b83bb1652568c17d445d98961d0c5e58c470eb60edc13b80cb077630ccad188f70dce0bee17d8c4888ab0314180806921a11016ae887b487fb1d6c1da82f506d64024610958315e20dec09f885f123208341e289d501be195440f438f889613645ca4385820a2c8a191ccc71172461c1d28cc5073a2e141d08b1919860bcc1ae90810ebe0c8c497884f26924b641db8cc686f70bd41da8a3123c9031e2da8419018d0de60a4829e803300642924377803213521a4c0190c4505c600c817082d700640b541e580320792050c01901410d0600c91248433006410c403b803200ea197c019065d0cde00c8f02865b006486042ef803236d2176c0192ddd0bae00c82ec85cf006417342e980320baa170c01905c10b1600c90bc858300643c84175803205d2059c019016509f600c827c802f006400b429f80321e8a065c019019509e600c89dc84e700644a842398032261a112c0191d0d087e00c84fa830300646e2416580321a7a0afc0192df104d600c870c823b006408e41238032365a090c01904e5029e00c8d80813f006404f408f803235da041c019229101f600c8d7080db00646b7406b803235a2034c0191abd019e00c8d22809f0064482404d80323422025c019195500ae00c802a80930064041403fa69223b200fd699210100767c68f770b963e2a00dc3770b99006600d85b70092006400d803f009e012c2a785ed0399006e00d801d020a292400e837d0956006c026859b0b2a00741dc81050cba37ec532401d803601342cd85950032462c01f83b7003a158c4e28a2b0b46292413c8676803b006c026859b0b2a0edc00e89cf137237ec4e3401d809a00642cd918b0d92007c03683f9007e019c00e806b074a01a48f583012b16057c866955080d3006c02680190b36) (q (ReplayFast.packedGroup 6 0x21146bf82d586221dac63d42a984ca0bd410786bf0a1a1f4c3ef82a9051620dc41988451afe423c18882c986864ec2154c0a9015908d632a8c7a8153022422982a8807318140f3894b0a1a014c0f783eb046a170c164820f007235845488e6911be00bc05488a7067616646188ad305ea3bfc42942c983ce2bec302894b07162d5211ac641046a2cf41d48b17259e487211ac6bd041e39ac11a8c1683cf079c63d81091895079e0f781e7164e462467882ab841e4204131c92f108a4ca20f3c05303de079c13185f52bc6295473188bb11460aac870426383ce07bc029897912fa08445ab86bd04c639ac733426387d6143435e844b0bea098c23e88891146438429482ab861a18543b48b5484c705544bc897d04222d5c1d283eb0d7a112c30285f50146098c01684750ab2222444388a322ae43848b08113061a167c0d086150b321d6459e832d1a520ea40d581f11e55098e044820d06fa10bc06e80ab0fbe1f6c3e9880906d2045c19d88a910920c4c17b815a84230fac35e844b21fa4fb4498892f238a448445192e508fa54a419d820d011210bc06e91b083cf07bc10788e11ac1014e10880530d6607bc0f388d71252212c585822b80e243f463e41e7842207bc625850d03cd089e1b4811713a50846029821115262634225877501ba136449c88d722ae578c266822710ba51aa113c21103de014c926850d131a46e4225877509b210b449c88df114e0cec266856d2c4222aa108c05303de181408a821119ca33c49558cee841716d410542118c0a045467886b321fa24c446596110196322a105c0c72489014e0f7805305f61af41058cf11b1643f449891c52b3a08046758b270d9a59da105c0530c0a04568c480711295014e08a805303de166463e86bb041631ec87e836b125e274c464872913a9082e0f78c7d0d76082c293822a8417358c63d411580a614340f7811500e22c2c42588d703cf31ec2fa877d2771045608a8c7d0a1a47ec666892f11462324295830f0eee31ea08ad71518f5014e28681ef0bea1df422583eb0d7a2a4c4c6893923721dd446b88df085a17148ab88a72bc6438419d8089022a014c543820b11620022029c1ef1272237c45390e1022a2a4c46b91572bc602241f5850d0676230c497898d2372112c3ba85c5085a037401786bd0bea1df402981e721021664569820b2382203c10841e79272237c4538a9311ae455caf1850d067626348dc844b0eea171421680dd005e51ac3ef87d303ca079c569405383de24e446f88a721c2045454988d722ae578c04483eb0a1a26348dc844b0eea171421680dd005e1af42fa877d00a6082c407822728d61f7c3f1888509ca128424e815b228e206c13387be844f1df42fa850d08960fac35e8a93131a07bc3ba893911ae237c8dc842d0b8a229c8ab95e30112438408a80530416203c06e82110b8a10b42564211a2ae578c225877d05a9082e06e802f11361f8427280ab094212748a3881b04c61f020f7c6050bea1df45ba89b513622e4c22583eb0d7a143415585c3059207bc549893923721dd406e88d711be15642169157114e578c870833b011203fcb1487f10fee202444d87e122f202ac11b827f0416089c10884e505ab12840ad8265228d084613f82370dea0b5410c8bf51faa4eec7e941ef96ea0aac0f78931229e16645e341ef8c822e4c35e83eb0896471489092e508ea4b8412280dd085e08440458ac926aa07ba108cb9307d61af489092e1089611d406e84c90592170c4d889b50bea115c50286db09422f048e08211178e0cec451892f21f90cee28683eb21c204ec29442c98d7a2e4c1f5844b136226d42fa9161131a427460788bd117622fc320824508624484451893308ea4b8487084c901ba04ec3e7882103de115c50286db178208448fd8bc684230b24364871883df07bc564821085572e4c1558b7517560ea45c1850d0c0a46e432092cf17750aae5c99715061108d613282f507d6358411a885311ae0ef4b5b42a98a1a099417a838910b222fc2bf40998896026201fc03f24d109860388b30843b1d8c3bd8a73067a3f82059d1010a5101c636b80710b3247ac2d480b282df16d42a64071965216640b780710b2a08741a88d06843b02cc2ca832319fa166c62b93a51a3105be1a8816f00e2042422e816f03ca170c03880b30dea0eb43da821d172633741b58651105908769d2870682df05bc03883511a8905be0f2807101660eb436b87810c0a1acc0b7821d04020cec30788c312062ee41308e6b175a321c8a88ce084c302cc35987810dae0eb403881e502de0874100860f1186240c30282612c1e31ea130c0b317720cec16886fd0dba166c61d915118d9087613680b3075a1b5c47882ab054a028c1688c7b0896136438d8e6e82df1acc184826d043a080415582a502de028c168844b09b211ec444888f11461f2c67784d9239200b487085c70971087632186410d6618146778e6b02de0cecb068c612c1e1a141688ca9042f5a24a31823282df09b44788c7a81331adc36f85a309b237ec6f484f325de02640b741d5924a37a204cc8bf111a04fc218856b03b615f4b1d8011802222b2038c59500e2026460381e517f202cc10e85a30dbe112c8e483d9071e306204cc0710612165405986df075a1b5c17a85990b0207542d1821708961adc26c83d92242) (ReplayFast.packedGroup 6 0x9ac01c8bc705e62d5c61882c9257902b60598bc6815714344949157015a24bc42280ab022a2c5c05b811704020b941368b60822f05ac5f6835d23c90456286892922ae02b449788452d122cf4059c0b705ca09b4b298b60815b2eac0f58b82815724bc494908f22ae211428680ad2d1257d45d58155041e11940558c16815b24bc494908f108a14345c1820f00722fb4055cd7f27620d0c8f240a98efa0e8a045c1151cfe02a40168011015630c461586b301162bec6c58651185d022e61880b7015a2fb42cb87b3011502b669f8597182d02ae008816b1cfe00b405582ab16a202b45aa40ab9cfe3564016850d0bea1df405540ad8a1a17d43be8e6c815739b46ad40a9815600b400880b3015a02a206dc0cb169902b616c80da8153004401680ab015202b45e381158b360042056c0ab015a036e1be8fde815b004401680ab01660df42868ab3106e228c2cb8469022a036c05641158b360eba059c60508d22f045a88d2f15762adc35f80b323ee16ba059c2f50166030e95e92dd108102ce16b82d30d7e0ef41b493b10552215c1f495148153181435d90fd126220e40548bc116a234bc17a826525da43e41de82868153165c1be86bb21fa24a4847892f114629d43c383af0a1a11a43d980ad05b60b6416e8ae712fa2cf417a8d3f044e02a458b8159019a3cbc19280c31e0a1fa424987d309be413a056c6050016118485a825d04b63f9482b90270ca2182c296830f061102ae008802d01561aec2cb80ad1a7e33e2056c01101561aec2cb80710f6602dc04586d904da43f44978845126a1f2c0298b82815701c41be8510811709fc24d808a815358642b3408b8d0a03346c381f11b5500b601693e680a70ecc1ae9660805b2e4c8c48cf1005a0aac593403982ce1192016c16b002300b417d801117fa00e402981ef05e6462467886bd0896295c1ae89d3118a24c44978929126a448442291570f960c448b781f30402083423e8475085e03740458ceb0df240ac1e6408b814609c436691c6805b07bc016850d07d6014c01c808b015214a429683a104e201c4225877d015a19443b480ab238a579497286cd061a28d46ac40ad807201c46ad81ef005a014c01c808b015223e413f8acb042102ae2fa82f3106102a61d0827100e20fac35e844b0a1a19042fa877d114a227c45191c5224257948ab892f25ca4b8434a95e30402028c0aa82a3246623d41788741103a0ad431c8765229e354a045c02d03de00e403880111862014c4f6827f13e20842016c03900a607bc016860b0c0e01c463e826321f900b601c805303de00b4451892f04561aec08a402d80e231f435d8d2700e231f435d850d0a5a14a42fa830d21fa24bc0548614802300e402980110c1200b4494822b005a24a444f888700a6004430581ef041a182401982f5007209fc302844b229e02b428692e1067614a423a80dd086202cc3e7919f28d602ac0459560816701c4569402d80a6004430581ef040e1824019803904fe18148ab80b3089600b452b8117015a453c6be90bb1262055c0ac851303cd045e0168a5703de014c01c80110166423c30582070c1200cc17a827f0c0a17d43be8117103a144c28a8577015a112c17a914f071224c413481e7a2421efc23a847d0fbe0374055411794ae112c8ab8727015a453c2bf893102ae0564890847508fa10bc06e823528d500b60f381ef00a600e400880b322ae578c0ac815705ea17d43be850d103a4584225860b040e1824019827f022e00b4294842f114a228c890892f25c2453c06e946b15a608d63ef88670f7e1f6424e86290819045e0f7805305ea0044304860b007202cc8ab91610bea1df4286881d03ce112c3b4811708ea4484498914f1ab5045e029843103de0044106803305ea08d408b833b028222a44248312846b17142b688ab10d216b42678acb2a15079e0388038816701c42fa8c4b0a1a182c3048c7d21fa24bc451852905ea1df4286881d01531da463d401183de0bd401c80530bea1df4054868103ce0044625850d103a01c463e90fd125e211416a401183ce455c054826704d21a4434081ef05ea00e413f80530c0a004452b8a53015a453c498892f238a2114308831706220f8c09c80b303e7040407f857e81671f04a3840118bea1df428683eb1cd629549728a91103a02cc46f8769111a229c23a833b01ba004480f40a98c0a02a428682fb046a24a40f942358152143417d86bd14a6295c28a851303de0bd4302908f015a289c87e8389125e056442291e5062e04e408d87f10f720cfc3eb40a983de0bd42fa877d03ce02a440e41e78072181446b892903ce4b940f9d14f0159079e8b6811580e231f2054c1ef05ea00e484780a900e231f435d838321fa24bc1a1884523c902a63ac80530c0a17d43be844b0d7a451c31380a9015a0fac73592e51522303c73488df0862223423a80dd0dee128425640ad822a33c2054c6bd0efa17d422591470db607bc8ab82f500a619048a7857f14ea24c4497815702b2471442292e50c220c5c1888a5719ca0f8c09c811b0c721fc411481f30f7100e602981ef0c0a17d43be81e71296143401c8a0f141a2c2c5ed86bf041e0bd4132823505ee48342b0828b04920aa405480ad022e1f7c18b93c7108e21040ab91c5211e207430893b107ca1efc1a587d685ef0bd4107850d106e))))) (q (q (q (ReplayFast.packedGroup 6 0xfc40198def1d32001c2f0955d1b760e3474a90eb04ea0c8471240458bd63a62019c0011d02107c2fb84e710ce382c0db8d99094a0302003c46900a217ec2fc815501fe1ef4b6b81dd00b202946cc80cf1d1235cc99080711881000602d8e490002068c0dc80068003016c72480011d2206bc0e38007808a382a000cdef00023a240038e8d085a17140198e8500ce06ac6cc84a30c621eea033cdef00023a240038e8d0b8a10b402d8e4901c60144705803b00ce070c6cc84a3011a02fc3f488af0011019e0228e488067000474480071d1a1714216805b1c92038c02885f92a1a127443d80791156366400481ab007500060008e8d000f05242ea8e98800310ec0f08001006200bc6dd8d73028603c4024400180023a54218805b1c9209240f080671c16037c21d80071d0a151c7488129009203ac6cc8041103100060338e0b00b639246ae816b000238dc0f78e850066001c12382411cbe38940fa8617153e07e2019cd5d0bee00c4019847703e636ec712863300520664a9f4007808e037c02885f90bee001a0f9c033005e38944b28d7283df0f54259861303dd000611d800082d7016c72480671c16037c0288d5d00c6108c74283d50a8e12cc3098e910b8e07bc71b816b105258aa0f7d4db0c6a07ec1ed85f083c3016c72480671c16078474a825f02ed078611b8431000238dc12881778786397a000c0df00a200046cc81c3008b0f0473e4001808a17ec2fb822d105220ac3e287e9000202f207bc08d0f71019e21d8d9501ea068c6f78237028a016c72485fb0bee06ac6cc80d529261fa4415887f045a38dc1288edd1cbe078474a405b80ce10ec07b80611cbe016c7058145168a38dc19f81ad1cf9016e03380611cbe10ec0418e8d00b6170c74c848b03ed020e07b814906f2027c5a2820c80c3096c0f9405b80ce10ec03081d700b605dc21880831d2905de2ac8051028300ec004408386b636ec03380511aba018c2118e8507aa184c0418e2503de208440996d7031e191c6cc408387aa12cc30c94a909020a5a02dc55900ce10ec0308dbb1aba22cc455882710da21ec0f08e95013e1c5402d8063084607bc7428e2507aa12cca5494b10509016e6dd81d700ce17e42fb81770816016c06c8e8503de35cc1ea89651c49018607b805102860bb404f8049168a397c74a823704aa38dc71280611d1a1db4218839703c1019e03380831c163a2474685cb085a03840a041779d1a382c0a0c03b021d020e0338e0b1bb2397c7448149087a050474a825d1eea020c6cc80ef1ae617e429d853f1d223a147db87ef29e905060a480e1049605dc7128255009203bc6b9802f028105de12580330281019e6ec8e5f040e3a3421e827900ce05dc106ce951ff2095471b8e2500c300cc2fb85f500c205046648882840f03cc0a28dd91cbe3a242fd85f7040e2d140248e37046e097474a81e126be23a2103c5f9087e10cc74a8e8503c223a443d950d035e3a420f9c43b01ee16420f8c429036907be2fd85f5061e08520f0c5f70bea1db412584310cbd06d62fc85f50a4e0fc20bbc24f00cd050629f8e85008e0144030842529d504ce1df8e5e823f038406f8e891c92093c14f40618bf217dc29f8e85084a102a02fc23b047e392413c8e9480b303846ff405180a2382c0988dd7026e36ec09e8e5f027e3a346ae872c80a301440d18dd7025e05e46dd405180b201842fc8def00a2397c0a081331d1a375c0d78e91035614fc6cc8e8500af129403c40519bde06446dd812f1bae04ec74680ff00b2015c028806100be04b42fd85f90bee17d41b9830b035e06ac0f081e31d2236641a4808d1d2a1ef43dc87c10fce23ac3f8880f2616197c08f815d0b420e320b5c5fb0bee08b205cc2e509fe09fc0388b290b021ecc05c81ef02d630ac5f38403185105ae03882e504fe07c46ac8cb10dce169426583b520ee41748a682b5057606d40e0893b20063cdc0b58fcb1f4e428414a8e7b02ee3fbc3f488fb10464bca0f8c2e503e2498465941f1a29e24c489086c104fe132c69b80a302d60aec0f841ef80e231d463b8c3917aa0ed437385a515a2453205ccb2900e20b440f780b9126224a449a88cb2106423c3e581f317922f6435a823283e707cc35a8233187e1b7c1da912f24621bfa0f9c1e718fa30f41da8df8817307bc594807105ca09fc16881f321fe079c63e8c3d076a16947f1905d229a41dc15a82bb036a24fc801816b1f96232c14a81d903b602e438041f3a1fe2f620f7cb2900e207cc48088ff22d61e9c0f78207229e2faa103d16b165201c426c827f209e0a640b580bb091e169487f8c3083df01c40f9890122d6081c26c8ec51d921adc0f7905d041a11241ba837f209e062c7d3420d8d6e0ed487e8cb8840f1adc87e81e683e7136459482d1100a5cd436f8bed03de07c61d9905c83df136413f82bb02d60a6482741e78dbe1b8465c417784fe0dfc827905d05320aec0b5d0ed1e1d00b60168cdc82b3112437086b72242224c46588db08f6481c140823282af0da40ec83c6811f05dc04741178da20b0a08ad301042902ce0818e2c815b46d483940ab876a0dac500408b876a0994b5540118022165c008808b157e00442cd802d0116004405580ad23f632e2056c011005a022c05591fb005a022c28680110efa2f1c69a81eb11762304422878f015a) (q (ReplayFast.packedGroup 6 0x201c3ee4023800e3a0402295351d0a53a4011805f1d2a1094019405f808a001c74090b704fe03c40208dbb0002375ca558e2500be20943fb800f061e397c0a9823880bf01046dd85fb0bea36a49c88e3718aa397a020c05f029a0104022405f808a001c74080011bae3a349a88e85084600cc0c888711c16201c8d4805e80b74d4c01382b8808b011400ac031005e00546dd40459d12019470580e10002375c02880451d22172402d86ab1b75016e0c2805a808b01140df805a808b016c0008dd71b3206146dd80fd008a021c0c48d7280b737bc03380891ae600046eb8e89000e3a0424b819b29a236ec02d8e8480cf00046eb8103008617ec2fc87bd0f82204c40780651c1600046eb81031d120144345872b0d1a01640ad815d211a1b542bc406580ca37bc0ca8d73005e02240008dd702060112032c0011bae05e46dd80fd0062010c2fd85f90fba1ffc3de817b1ae6021c0d28d9880b717e42fb879c808b00046eb804300a233da01ac5fb0bf22ef2004c0071d020144438889d00660024742859729a100ce2fc85f70815001e2fc85f5000e00cc746842903e20fbc6dd805b00663a3400381f11b7600046eb85f7030a37bc0818191008a3a1401d8034808b55c42628f58806b011400380331d1a07c46dd85f90bea10a41f784690002375c0c28def020600d402185fb1bd610d46cc8d73011a018e3de911e808b001c0198e8d03e236ec2fc85f508520fbc23481911c1600046eb81851bde040c2fb849b010a3a146f594891b3100ce0198e89088201147058151010501160198e89008a00cc744844100c648dc72f406380663a246ae80630922120c1e183bf1c920ac473e406380663a241e180631c9100ce00385f90bea109c1f784711ae600cc0c48dee8067001c2fc85f5084e0fbc0198dbb08e235cc0ca8e0b0002375c07085f90bee0e648da8e850b9214dc7484033800e17e42fa814d00663a5421583ef0082016a031c5691d31017e0c28dee806700cc0c38e888083175c74c40338bea17e4003803300820fba02dce89008311c400a403380c6109c20f8e891d0a00cc0338e0a8067053404f8e490066366475c81768067053422280011bae01042fd85f701e235cc0198e37054e08b2019c635006613d44a94033aa8e00a4a6d400790de21e43f287fb000e1074214842708563a347448e95006636ec02d80eb01e236648868d7280b700046eb814d00830894741805a806700046eb800f06160d74ab18e5e800f001c70580011bae00cc74680af1b76053402f80df01c2047c7248e891c6e0cbc020405f815e36ec01a887900663a340008dd700860144032823700be392412382411cbe389419490f280bf00046eb804300a221e401a8065046e00cc74680af1b760534435829f1d1202946cc80e9088a3a5468f805e814b00cc74680af1b76053443987df10de21ec01a80a51d0a029c0778d7b1ae502962fc85f7014902be43787fd00021f746eb40a5893e102202fc2b71c6d00ce0038e0b10f21fec0008dd7006636ec07e85272ad900ce43780350002375c02185fb0bf206146f781030f72022400ac19b1ae5001e43780350066001c7468527002a36ea003c06710e61f7c43c886f006a00046eb804300a217ec2fc80a51d12001c06780f301ce03b40328e491b3235cc02f8247048202bc0438e371cbe389413f87b9021a03f46dd4007814a3a240a8806710de21ec01a80a71d0a543c0038e90814f21e443b80011bae010c02885f70bea10dc349823700ca035c0718d991c923dd45a280a704aa3a5471b8e5f19923892052c1510882020e2f6857280cf00046eb8429084e10ac7468e891d2a054407a86fb066e016e71b8041868a397a019c8790ff600046eb803326ba36ea019c86f006a00560008dd7008617ec2fc818d02f235cc6f7808902061ee2003c0011bae010c2fd85f9035206cc6f78d99020603da000c0011b760644003400180023a042fc8035000e068c6f780ff0356366402085fb011a1ee443781f11d1a005443885f70a7e3d647424007806636ec00385c31c16000474085f90bee17d4094805b1d2217242e38e891d1a3a6429f8e85008e107c273887d10f621ac1f784690ad255747248e95049237d202dc0331b76000474080510bea14ec0dd85471d1a37bc742852701fe060a019ce0b00023a042fb80331d2214ec0e281bb0a8e3a346cc8def1d0a10a406984e710ce53f2019c1430216001c2e18e0b00023a0401a80511aba17dc2e485c71d123a34220853f0a8214d4742860321d655740cd8047083e139c72f83211ae621ec04190ab01b21f12003c05b1bde06e40dd8e7d1d22001c6dd806700663a12003c05b1bde06dc6cc80011d02001c74684291c1601440da886b10265b5a02dc0011d02001c74684291c16016c6dd8527036a4dcc9a7405b80023a040038e8d085201442fb805b1b32070c73e80671d0a139c43d88ab0281019e7058d5d21d603142ff831d0265016e02d8e9100023a040038e8d0852382c01a80511aba17ec2fc85f50082034c875830b018a015c742854b0a8a17fc190831d1c4a397c121811480b7000474080071d1a10a402885f70b6e151c0048e85115621ec27340078292382c0008e81006a35742fc85f70bea14ec29a85410a7e3a447428047083e139c43e888310f621ac436881107de) (ReplayFast.packedGroup 6 0x19c7e14045855a016c7cf8057209e3f0c0708059008a27040e0904880bb1084104404580ae413c0098f8300123d9407e812f0062010c0a98683008a14dc82b904d024e200c8bc8209046e092479780e92015016602b904f00263e0c0048f65025e4154354805880b73f0c0048f6500ae413c07080131f0603f40978031024e28cc8da88030616172482a8537209a064c1b3967880af004c7c180090882015c7cf805b03ae068481b849309360174a448f2e80b711041568fc280af05fc02b4023a9f6008a02bcfc300ae016c0c48f0480b711a40098f8300123d9407e812f024e1ffc8cf8e9f29f63cbc2418491037a191c53d405780ae05a42ce40578b36004c7c180091eca03f409784410ae6054409387fd1466054c8138fc32172132401880431d3e10040c48f0501b2483c1b380150f8a10ac82b4035891600d4280402fa0a6004c7c1810320aa128ca5f9570801306440098f831f8606147cf80090b8601048da40099f86015c0c28f9f00263e0c82981310086066c782802f01b202242c09213001246a499f87ff100615d48cf9179129a51b411b846904fe0b4c2ce900b217256ec55187c320ae42d40e7405780ae174c2c08fc300263e0c0c28f9f0206015c29b904d0ab2167c09891a90ffe200c0cd919f101622047828089129a51b499f815b08d21b142ba82650b3a42e4b47904b149a3d644ec838111a1015e7e1905500ae004c7c18fc3008246d40c28f9e809f3f0c020c0e100b6413a009c04f20aa004c7e1804120a6171c0314041829201040098fc3009e415403185c90e7e413a031c5810083004c7e180411eca04dc027809f0be614fc826904f0b86108403180131f86013c82a805927162044234887b29ee53248258047879e57da020c09f209e013c00985f30a7e413421080470a6a15047e180e10b863a7c085860321d6066c81383211e0a01947f2802f0081027e00980878bbe00ea032c0131f863a7c09e8137204e1cb47b2406380ca018c2ef801300760192031c01300ca013c82a904f0be612740314065810e126c0098fc3009e41542c085c90b8e413c8298441206e01945a18f2e80b73a7c06f80d901a6402c7828f2f00b60172049c0e10d5d021e0438013012600ec2c040938026013c82a8e9f0a7e41342528f2f03861cb479e408780263f0c027905500af17242e3904f030e414a009c19103c6004c02b804f010e414c7b2904f085a41542e280ff195e55aa02bc01320a6013c07a81e303463e7c0d581911eca020c09d80ff0ac6046c3fa8067009e41540d580571e5d021e0d18f9e81075afc0c7843b09163c2428094d11329015e04687e9101a53142d0815c8027020c2208d9503463e7c29f8145009e41540d581ad1e5e4124032801303223d92009cf2f011a03d4220904d00ae002c06a80bd00261fa421287f520ae0cdc12c9027293a3f9202bc25b168a409c19f8ffa802700c4797808d046e011c05f80570fd2004c3e98139204e097c1289057105e3fea041c1a31f3e14fc826804f20aa413c21081ab1e5e035ca53902900ae1f9c82583cf233e065478294ef2bed019e0ca8f0480cb013c82a84a500c714fc826404f835e013a030c3c300150146813824300a23f92027c04f028e01947b2853b20a6151c8268423008e3f0c09f80630376071c2db8f9f2092043c07f83c12426402c030809f20965afc82b81831b7e195c9a540658a92150c74f810b0c06013a031c0d3038a3cba027c1c71e7900262148431084600242e3904b20ae413482a848b079612c41668aa3193a13fa01ac05d1e0a12d482680430206049c401804f204e126c25a904d0206049c4018881149a412c0d8904900c62a8c82b8425080e0f3c01a4063877a002a027c337009e415c00582492245017603180cd26421b344bd904d00ba002c04982a11fca09040728a5f0a0613fc033904a80c74c84136805d0016039474f82a5095e018c825806520ae3ccc124897b0a0613fc8268067a0a6170c0f18fc301be04fc48b406580ba002c072844304b258e40c090ad0b863f0c09680df07860774813881302a6052c0a387f31eca5afc0be8f8280c710ec52f8f330cda1864a5a405da64209fc04980e51d3e3efc148829d1fca12bc75882e5056e415c52f897b1ff6412c82681ed2a9e4d149c3405b890a12543234051a04e3a7c11e824704963fec805805b20ad011691b85db209e108429b904c8083090c40b403588760fe2019c17f1f3d008e0d28f2e802b09cc55186851e4500262118429209a0f54825400784b21864a9893528003001c2e180231d1a00046eb80411b7603f4ab887fd1022201c02881e31c16077402e8008800f00046eb80411b7603f40118e8d2ae21ffc0038e81008a17dc00a849b010a3a1401a95351ae500562fc85fb0002375c0208dbb01fa005402187bd000e3a04022843b1d8235cc0438d99091654b2011c033008236ec0328e0b004635cc06c80011bae01442e186aa8067011401980631b32001c740848b1b99019601980071d02011424594b68067019474280011bae01046dd85f90bee126c019840e80c717e42fd80011bae01046dd80fd002a010c0118d73010e018a032c0071d024d44022405f8566180201ac0011bae01046dd80fd002a0114021849b096a366406880870069008e0208dbb0002375c011803390e2))) (q (ReplayFast.packedGroup 6 0x27419881e5013a006c184821d1bf5027673f801b03ca029c286877d013a1b2401f80711a8a1d4406f8d510bee4a7c3b28855250e477c10080f901ee1a5a04ec03f013a16ba061c3a502e1027604e82d9002204640749189183902760f2801b013a043c8c48b66813b1bd401f841b021e30ba04ac6cf0239006e8c4809d003616642ab83ab06b202cc07a401b8b32155c184898513122d64b8a8b750a1a168c1da875b012a3f8400d83551c1e37741b6836f09be260204ec599195e047c28680c30b320e9404e40c3807e049c63680c3022231ea093c03f18f61b8c2d18ea0823f047c01f80f4823f166465740c3807e0c2c03880c318c904660088bb2822b2d045ed410f84ca0b64846885110ae0804465910f0c8239ba086c0891b45042e2ca8c0a8207462460340af89a612a425380af29f9040607f8c69023503f682f8fcf0782002a07ccb67007e30ba07bc61f0c4a19a4ae640df8ea21b3c06f40f597ae03ce32e8c7a81e32d9c5ad8b59143a2d72077c2650efe1b8426982d92da61ae4480890b214220d4b3287cb11fa0e0cad88449089a11441e482ff05fa598c4a6408f811e5b7a076c6f5013903ae26c858081d30d742c340a98bee1b9405440e787724cc485188ee81bf0c9cadc967c81871d9c193403f81861d6c038836b007e0bd49ec900918420ed41bd8af10e620804420885f12320c4c1e289d50202037c12486412ada439488787f70b8e20f453e82df13f6148201fd189018616542cc80e701d20dac17983b709b6093449e8845109e00fa074ca2d1901039e061836b0b320bcc1db80cb045e1b8c8a980c120e624f4b8a9349108a49a2061c36b0b32030c068875f13bd034678d80e68187462406880031236210c06183df114216542cc8c0b17fa5c5458f40c381860dac5d2968a81a30dac2cc872905ea039c4ef82f501a2039e8c48bfc81a3246c450872f01861d44038830b0b325c5429483df1dce259c0b38e788187165418580ab005b042401640ab815646246038c01181616645ff836b0eb601c457783b706064af442088451092420c431892309b60f1c2e39088815702ac06882f51f5e030a068c0ab0b3233cc68180d11222341c61085c714f903461da8d06815703441308071166a25844ae83fd0ca202aa072c5af08da314a01ec2d90dbe24fc4a188cb0f965b4cb26803c81c70f241e286fd0dfe04f412b864e81bb163c59840d791c608ba06ac3b510b503460388520819f17642e9821881830edc1b19138817f1b9c07c40bd869e0bea059d715004502be1198eb31771008e3ad85a3004614347f082f124ae0d6c19a889f2511029e1078034814b326c629409f872a437486340458de6011204ac75b0b46170c28691352e2a3f8492b835500360efc04a409d8f6a0022035c301018a0ccc3aa81ff02da01aa04acdfb0981024e17493aa810b3ba41878ef481071b2c24c40819b921442033c4710a5101962db85f280c7078c10c405b8bbe179c10c4059875e002202bc38515d901463b187d0809f0ee41c9404b8e8e0baa024c31f1e7d011604e809480870edc1f0404183c608c201ac6bd1cd500ce2f48376805f031429940258f36276a011c77d14e50086025827c80270084012400f860e353a006c3b70a210026007804f001e033c00680131f0600247b2812f26925afc0bf81951f3e3c1406e80d1209e3cbc2f3843b0069003e006905300263e0c0048f6501fa008c0178f2f001e413c909817f032a3e7c78295710ffe200c8cf87eb1c56132ca62400f805e008c2e1800d20a6004c7c180091eca010401980230b86003c264800d20a600247b296bf0a4e10ec760848b0a02100407a90b91fb60682019c02f1e5e004c7c180091eca126c019804313a24132021c02f0046170c006905300263e0c0048f650962010682a85c71f8603d404193488067008c006905300123d9400980331f0500be0069053004600bc82a85c5209e03ac2e38fc300263e0c0048f6501fa04bc01880432ae21ffc40187f3008a45e402096bf0235010621d8040808b003482980131f0600247b280fd025e156c08d40338ab64d22017c023001a00cc0174041846e01440a78048806703ac25b85c3001a00247b280131f064d24b5f848b22a900be0d992128047003482980131f0600247b280fd025e00c474e8001001e148c011904d084600bc3fa88af2aa604642b682f303a64ee41b2824523b100be0048f6500263e0c0978815113200bc0ee8fc2805f00348298023209a108c0048f65001e004c7c180fd005e413c2f38ee4805f00cc006905300263e0c01785d91de500be0069053004641342118009001e5afc0098f831eca03f4097803100864154017849d01663cbc2729571010a200c325917920ae0c6c0284023801a414c0048f65001e5afc0098f8329a211a42458497209e3c14216804500ae3e7c02087df00450106006905300263e0c0048f65025e00c44579553008215b202bc0fd2996465cab840458012003400796bf20a65344245904f1f86165c0494041846e0d949419026801b00340228fc30082170c0098f8300123d9409786aa808b078c006400f80123d9400993491f05003602b80131f0600247b2804500fe020421b8445209a1f7482b904f00263e0c0048f65025e00c43ff88030fe60164006902706e2003a02cc0e101ba) (q (ReplayFast.packedGroup 6 0xfc5eb807317a202cc5e78a8505f501ce5eb80b302de2ba436180d7018a2f6c0de8763076e420403987892d7a24c45ea822f0d121b6c41c86652ce620ec278817682df035c0598bdb129219044ab88e317aa199411740d797b602cc3b180d717aa1ad436f84fd076e2f6a06bc16f15d207045e78b59016606f45ed86eb09e2010c168953b2122190406b416f83822f3c5ac80b3037a4204497884511923634ab98e75040219042ac81cf17aa1b1ca8186210e661ce4a68816e839f1eac0de41c196b20d7c5ed80b30ec6170c0e08ae9210224bc46489df05f507060e08bd50166557c5ed41c185f62f6c05981bd0ec62f4c5e6878308be19b20decbdb0ec62f240e0822f037a2f3c2d29105127a232417d866b17ad06f617d8bc917b61d8c0599259037907065e481c117aa02cc5ed86e70ec6073c5e785a51b061e8433f86bb0d8624fc5e88ae911261994b788f7d0425073e0598bdb0ec6163c5e6925905f507065ed86e70ec602cc35a925d1b06169c5e781bd8b1e2f320dcc2f32c8d06de0bb8008836b0be407a41b38ef24a7a000c00107a502060008080801f000400741b18002079a0d7c001139506b60008c4e82c700040b141a9800212ea0d2c00120e1068e0008c788337000462041998002186a0cac0011ef5063e0008510831b0004287418980020c620c3c0010ff1061600086b083030004af4417f8002480a0bec001240105ee000920a82f30004511417780021ec20bac0010f6505c60008ad282db0004534416b8002299a0afc001159d05760008bea82a300045c0414f8002350a0a5c00116a5051e0008cb4828b00046164143800234b20a0c001150104fe0008a7e827b00045b24139800227a209ac00113c904ce0008d1682630004604412f80023432096c001177d049e0008cf0823f00045d4411d800234d208cc001182904460008d5a821f0004618410b800232c2081c001197103ee0008c7c81f300046ac40f780022d5a07ac001185103ce0008c9681e3000468940e980020eba072c001173d037e0008ae481ab00042ce40d1800230f2063c00118e9030e0008b72816700045ec40ab80022c22054c0011665029e0008b14814b000459d409d80022be204ac001169d022e0008d0480ef000460d4075800233a2038c00119c501be0008b9080db0004592406b80022fea034c001191101660008a4a808b0c2402283090bba0004184807516ca1d6c02c8caf0b1e078c3ab925916b6015c11780692bb62d62034c6c127da42943c44059800201d45b283090eb62f4c3ab85170b2613440784057818e00ea022cb6707162e4a01fc4f10416454420c85b504410036000800c806b000402c401b85ea5b1a000c5990b0200fc1be801b000201c402b8035003600fc1da8de9117e168c00080710a1a37ec6fb857912761a4485088fb008a166c56c40458b32166c1d580b301e500fe01a801b000201c42cc918915ee00fc56b83ab01662bb201ac01b000201c42ca8b31007e2b741d58035230e2bba01ac0710b2a0414598402984660b74057402786d257f200dc00100e22d5401f8ae70756461c79a400180020344000859b05f61654000918900360c8c0138bf92b421d6c01389bf1386168c6f48df7117e24f44a190bb109e23243e5872f0a2a1794957929311ca0b4c16b856529bd009e13283b500de37dc3979332803700042cc856280273e3c2fe801c8003166c2cc8caf0026006c01383ab0b32000485c87b5091200a4b8a8035021608bc37180c0806b00041d590b90b321ed42448029006a16541f686e3197d00d61328001075642e42cc87b5091200a436780c50b2a0fb41db8cbf0ec608148a9889f123224ec52d90a10e5e0e0a014c595180e346468586e32d8500062ca802904ca0004393872f07da0edc7c880a501165b141c1894511861e3c49c89430c82454c9678cbf1a1500a66038bcd1802302c50e88d9055e25bc5ef40018756165413280010c5a0fb2013c0130b3232bcaf9801b8b2a006c5b58ba10612165450e8b7901861d5a00dc01b0b2a00fc05581030b2a00fc8b184891a16035468c401b8b2a00fc05590b9074a301c00d80e51a31006e2ca803f23be1e3c4a180ab0912342c4738d1880270274af980270eb21d0400d81e5013a029c2cc80df0a1a03ec1d585f70052080486180350e2e42e410d87b500d25c545cd88b711761c2caf18155019a1e0436780450b325c54062973d263e246c1ef88a123a2146429587110e26057c0898013128d01a63628c2f04ca0be48ef80a92ac2215c38585c1019a055441c828705a25c6ca9b84110a9606046f940298b320eac3ac87410a1a1df4137833900ee4dec0cd946705da34ecb8a806b185d009e00d81e5013a029c06f850d0efa009c69e8029006a080403480fb065630bc3b2806b85f2424c8ef4069818a0e7c180866300d201ac03640299a8a115438340278036079404e80a701be025407d85990d9e14343c08027185e5c5498f88b707be1c2c28c804501d1009e362826501521c2c2e080cd008a03a40138029082a05d2074c0190a3604d206fc01b03ca027405380df0a1a16542cc83ab01d230bc8ef8859117e42ec065809e81d31664b8a88b70e160c549678707250242e206fd2b902aa0614af188651176080446480350ece0254b9e8d44814f0edc6fd409d83ca) (ReplayFast.packedGroup 6 0x26e01e89a4812b1ad426985a10ba1008e2ae802280fb18fc034402f898600ba03ac3b713dd0146202800880970edc67f40018002012c642807d00820142000c09500ea01f40258b210002012c00483a117ee018c2d7855925410256ae8807c80eb012c67586e700ea169c00086c329e216ba03ec075009600042b18ceb0b46121c50c8c851276441404a407580960c8c177805180960a32026c50d0365012e025804d06fa32b2026d2610001012e026815500021e34494915700a201d4841804b0b8601f495c912b0b4616946498969012b032c9c9407da1064ae426d912a80eb012c0008c05185614340f580a101962f9a026c04d00a329dc000878d1252420c17784db18550136000804b009a1e3449490831a2a01442d28c93019625a428f405189b63452026c00127da1434025804d0f0a1e3449491570af607acadf859f0b46111c63b8cb32216457c09586851ef10136000804b0f1a24a48ab857b0b4630aa025c5810b1e012c0f1804d195a000424392610f1a2f9c494805707e501360b38001009643c4af982f122560edc3b195008097000468a9261180a012c5948b2e809700049308c0500a201046494001800203e40ba800900ea0ec403e80f50002050c026804b01e206d4b88876301ce5b1449d8095109e42841d383d7211a04b43448413174e4b64a5181db02c646a203ac5af0002050c026804b01e2101404d905f01f217043ad80750215026e03e80f5076a03e203ec0010286012c078807d0b8203e4085876300eb44d403a407d80021ed4026915901f1000620285b701f216bc0009159009b012c078804d0216169c07c404d809603e40c385af03c6015c10c81a90ab20302025c5bd0096145c268810b0b1e050c2c980c7099613fc067404b8a2e03e42c781430b4a134408540438276149c08d87f110f6060c21487ae8073010c8c38b292be600e40b390f1077609ec0258373030201342e181e3006606740cf803b1f3a3f048818f012d1e177c6c88160809b0bbc01c80d48087059c1dd827b0136013401682ef230e2ca4af9803902ce43c41dd827b00960bc413b807d01a2010c5bc805115b903460688b9680fb01f406e80d189b60d7406840dd96de450c5be407daa8a136a026c02d230e2ca4af9803902ce43c41dd827b00960bc413b859f00fa013406e811700870edc1ae804323f60b444979171109e2cda08bc5a71122320a06ec167077609ec2cf804d005a0bbc8c38b292be600e4878804b01ba14840288c8e81bb0eec03e802d04ee03748b88229174e47d48fd40dd85a2010a026c27713661e14026816480fb167c0168b29230e57cc01c816721e20eec13d804b05260bbc3a6874104ee26cc3c2837d01ba2b741db878900a20d1c5bc807d009b442c026870f22bd037601682ef230e2ca4af9803902ce43c41dd827b0096169c04d8b7d21e20bc41dd827b01361d8c1db8a3506e63fc42bb8f98805b2ca40b390f105de0a0c1dd827b2be600e48c3804b005a00aa04dc27713661e140b2910b019a17043878c5a81230224048828880971d0439d83bb0dda09dc8b9848d0d8e452c23186970096026c16740d1876e24f44a1884f0f962cac1e2822905a245c2064c4d909a60342015c11105de3464010839502ee00241d08b55210224bc42286c3073a0c240b3837d06e6572417981b91f3a4bb40cb819f1a8a3f0478081d90112040469f8de5022e32da008ccef0222163c68c878d1252455c286892f005632dc84381e3034a002401d95ff0ade15c45aa83a71fe200441b98d4500b61b4c1a0402b82221de406593e51aa100860108b55074200cc004402184fe0694004839d13660eec08880970b862b2c563837d061242040b381e3125e24d4878827b06e6572442287cb0e760bc499481b9160622d47ce83cd257a080c08980ff220635144b8940301920afc0158021079e4c8498b80891e01033e0ba90768143168c50c851d12763132033c96913ae342c37380cb1929016e202800900b644ac1ce8cac80b743fc49788a3080a00240678405208a06740cf818b032e3d847808f9d1f82440c02d858101624da202dcfc101b2170c2c7805b014205841118283208215642868066812f025c0e7809716a21ad44bc897d03c6170c7ef95f3077601045738b1706ba43fc3708931125e232c42288c90372044c5aa83730ebe4ac44ea88b51f823b3432d86592c9e1bfa04bc0dd251e025a06ec1c10ec603740e9926100822bda0e9cb1324b22c8a06ec0dd03831e3449a87cb125e23241b192b1076e0f1c2ac81d70075025e2db809716aa07049308af68383025c5aa83b70b1e0eec598905f0b4e005c58940978dda07040e995d3012d07063af8363076e3f7c0ee892f119207043b941dda1fa00e42c440978ebe0d8c0e983c512362464168916b2106025c87e93190b11074e3af83630ee61dc42ac86410076075c0e984f919fe0f1c2c4839083a71c8416883cd11a61e320e7c1af164d07060f18559007506f62b8856f05c103867e6907501c2194c0c5819d033e3aac7b68f11038225343ed81bd0fca0074a4981c51e71070623494d11ebd06f609b87df100219c20b7c6b72ccd058e11d964881af058c19140b3919620e416c86910d0e113c22995b12da64684898407397b602ccaaf807317a206f45ed8bd517ae0d8c1db92f7045e)))) (q (q (ReplayFast.packedGroup 6 0x1b8402c83b5009a158c2d29723069a3d3449d89431126232c85087cb11f6055c3408691005101361da85c30b1e0c8c22785a7017e324449e884f076a0d34449876300ea4b6423f91b4800700fc020806f024e1b7c00181e30b72015c03887612b0201b4594806b05ea0ed471d96c502aa213c066858d0399000e026827f0b52158c01f81270dbe01040378b2900d60bd41da80cd016e00b41ae9375000601d402780990cfa41ca026c5a9008200fc015806c808300fc0558080807f43fc4949083223200fc87f89311196010404786b5050601440d28d3f00120e9c026878b005a165c6574051807e02ac9f3403faabe023c14180410d6a01440d28d3f001200ac02683a1007e259c0268bab0172305a028c041011e557c141844f21fe24a48ab892f108a24c446586b51726295c0dc80510ac608cc89d85a10212025416e82db0afa10c46df4051aabe00feae48373007d013604b8b3c8083023c020955f05050106058955f0192013402895db005a01040f180552872016a026ce7f01961ad487e892f0082036c5fe804d045d036e00180108193557c06480b11f8e0024015809707421c2a064d55f21fe24a484780b12be63f1c5f68009074e477c04b40abab1a02aa058c6b521fa24a484180ed0b5202c4594839d222200ac88c8b17221604d409540b18d6a43f44949083223216a406d803501da00ac35a858121fa24c489080c917da033405b802d022a248469580b10b823ce40cb8f3b0b8e3c7a06dc0c901da0e9caaf8bed0d6a43f449780cb01c608bc3178c2e819316a4047837d0192036c0158035019a035405bc0b720ce1a1206dc0c901da1ad41d385810a3a43f449780e7164e14343bc82f92532036a073c6b527be43f2064c0ed01920e9c0738c9f0abe2c42073c0ed01920e9c35a851d21fa4f7c58b40c981922dec28e8b8281930bd42d4837d006a023c05cc26d07660d7487f89350f9624bc4228311078a0804168817301a9023e2c785a9011e03b41d38055061605a42ba8593032e067c0ce80b901923174a7240c99f4e3f2c787810d1ed502e62c9802d0b1e03aa047c58f0b2600b4075858f01da16a4047827f02d215d405c82dd033e06740648fa726e23c3a064c58f02c22ce205ecedf1f5102e6005828f05362d1c2c9858f0f061b6c2f8845f0171023e047810b0069023e2c781690aea16a4076802b011e16fc2c98197033e0674016878d29ca23744988f0f1f963dac7d39121119613749b740ab80aa4b9a039c449089603ca016c0ab01f602f42c780ab019201cc01681430b52039a0a1c0c900e65a0405e40e7819201cc05580090056233205ec143015602f407380c900e602ac1ce83a116ea2c2cb2a8038817b032403980ab07624b9c47b8b0b005a02f4015414381560324039814307624b9c47b8b0b005a16a401541438156317c3c689350f9624a48ab892f109e211462b814316ea0d740dc83c502ce30fc0f596890e4e4d2496c416785a20324885807282870324039839d036d0326055800318f502ae0648039076e222c05540c980e6498405540c3a9ca032482e40ab834600e40d18b2901565604af980c280f716dc06a400f801e063c3b081ad0dce169403d40c98192050a0afc197036d05160cf81b6827305dc0634135819607f2084c6b524ca16842698c34820305dc82f40e7817a0022070c16901a9024622584788057038413f82d90016039c8c0803506fa17bc0b38f9d076e00ac084812702121d7c2f782d90d724204498892f126a20e442288c90f960f344c98091020206e473f40e184fe0b6400580e7230200d41dd85ef2065026e087809d026a04e436f83b7007a275a02dc5c300b62bb44e18bfd137e568404d405b81c2157c02d8b2281c3568459382d900aa38a443083c903ae042c00580090a0a0bc42db818b033a06340e8405581c201541d883bb1116038e57d93b306c630ba017c0cd0de612fc29e802e81c3015408583bb01c202741d886b905b21d8c171864100160af415a929b045e192c0a240e18776043a02ac3b1035e038c2d4816f0016039c15d8055036213240e780f702be0474077800909b2291c08180fb03ae172c4d0944101c1073eb8281b2838311b41928ddc8367132405284d309b2029c05585c114dd06c60da81b1036506d61be818e83631b7c35c86ff040a23fa0b8c0f7014a01b40548dfb015505be0d782d90365038e0da82d9036a099435c85c3035e0ec40e0817102be477c4288a4710ae423c89088391196217c14483c501b20d8412180e301f6205c26b81270dfe1a1c0b740e38b86162caed828302be05c40d8810304ca1ae43bf844f2cca218448080e283835c140dac1af0367000c0a541af86fa06bc7ef83b105f214120d7c3b11115016e1da83e680a30e9c37a8050807f1bd402d4001807e0002016c02d000100e601c80008353084c00041158dea045202fc05f0001020e04180008127024c00040638dea018a0d2c6f5035d063637a8472830f3d4c0004183a19200020c0cdb7000105d6a89800082cb3c740004163ada20002002c0050001058637a83f682871bd40c6412d85ce000200bc0170001046e10f8000822f2734000410b8dea101207cc6eb000103d6366800081e31b2c00040e78dea19ba06ec4eb000103462788000819f13dc00040c78e320002060c7210001) (q (ReplayFast.packedGroup 6 0x120c02f943d2251001e00a80070016057c0bb8581001e16f406a8469036e062c0cf80131dd227f47a24013a6921f743ff80190916004c2938fa9009a3c4200ccecb009a3aaa009cfa3009a3c2a007c0070016057c0bb8f4b0b0216f49a487dd01aa4a943ff84690916125c8cf8ecb1f9653ec7158f1f037e3e4a003c00b02be05dc0038f4b14660c2ca1e85ef1f81001e2de85310a7214dc0058177000603549458013004a003c01b8031000e00640cc80c1005601240db4037816a067c24b83dd058a17ba003c003003200c40c38006806304948898a8b006200240c580371ed23dac7a28f510842090c347403794661f74187836710063fbc0c98fec80633ba40428a328033000c07883dd093219d422d80190bdd003e0bb85392516004c01285370ab216040078f2300c1003e264859f000605d42f785cd119e45acaf9878d001d004e001868302a6046c00940258b7a0354234800b024a05dc889853702be000c7b0903d0fba1ffc8cf802500fe00c482090371e020134a7d8f9d037e3ca2018c7dd10061ffc02e8f29037e07247ce9033009a27040cf8f00804b1f7440188810ffe21ac018928b2d6615ccaae811b20721074823904107a23d640c9864907dd004e00195d50181002e0098177001600547a1401d82ca020a005c01d02ee071c0db819d1ece0f0400581292baa0efc7b0401d82ee057c7a58015833a06da009c015002605dc0e2815f1e3e071c01b812907820efc00595d51e51004e2de814502ee005478c81c91f0a044c0af8f7700863dcc2c08eeb03420efc7c080130fbe1fd46a3830b287a03547c680470039004e00a81771e32057c7bb80d90392010c7b98de10b3e000c2c0946d299609fc2348039004a0624009937b2a5d013604480ff233e1fcc405946d1a8e056c13f830b06fa00d2021c1bb037e3c6200ac0150083062c0db4015836e01040cf80bb02be45d40af81770b3e000c00a8f931f8a3bc47e680ff027616f401c800d0e7a443419287e924f2116200ac15f0176072c0bb80151f420f0400581292baa0efc7ce401582ee02ec0af90ef0006160407f804d1b0e3c1c7888ecb0782002c00a8f150a8e04a47868043025a10ec785404d81fe023409b8177000601342ba933b1d7609fc18580390069013603d8469064901060db815f02ee000c2c081c71eee3dcc0cf8eeb00823e3400e80470b7a01ea023c46909160ffc2938f868083034c0e385bd0a6e3e240238f8b08820102023c49f084240a4ab480791f0e11a402340419bc2035491b8483000a01847c04029861600a201fc191032e048c3a9403daaba33ec09c403782ee3cc200fc01f161d00ae34c86a1018d00a613f8034804f03e499097210305008e01c8003800600a4013810b001606f40314003804632bc00140298052009c594803f031d00a601b858f02f6009c594826d00520b44001803f005604c409e91190ec60bcc286893d1276243c94c884f045e2e9c37882292e0e0b1cb8d81c902ba042c2d38ed4805700a401f819500ea0be416e802307861b7c0154037804e2ca401482dd004600fc08e8119023e1b7c17c835d00ea00ae056804e805300fc055818f005224f488c40299186009c1d380ab05a2000c01f95eb005201dc1c5814e8053009c1d382d12c1e00b4011800307d624e4972939f0df2080415180a30052078c6574029815600fc01383a72c1e063caf58185005a008c0018caf0b1e00a488c893f2242024402b812e805301cc23c94c7110d009e0858027005244641da8023007e00ac09f8141007a0292015c93f00aa0ed475286df0046000c01f858f005600dc23680b32e5100de1c5814a80570ed4011803f02d605b401e80a8805300fc0118003013602ac1dd911105e200ac052858f22321d8c1db95930151009e01f80f7004e043c055802a804f00fc0da4023807e00a41be818f0052170c001803f076a0134020817d292a24ec89f90a100b6008cb4480270d021adc35988fb005a022c09080e4804f000c01483b50b86013401f804102fa525449d913f0b5224fc02d80232d12428449e88451196224c36f877f04660b44013960f006d009e11982dd02d60e9c02880e505ea009c05792288047170c0be83b501e601a402c8151074e008c0a3405b876a170c0be949512861f2c49d90a1227e24fc465883900d60b6435c81a700b605e2035c0a72d1202a2020c04d00520ed42e185a9007e010402a80cd1e6207040b881b31a5641742498f068083010402685c301a901360b490a7007e00a4026837d0359013601483b50efe170c2d485a5217e24fc2d28593006f134c2e1802d29ca3b140ac40298b8616a401f8029021e00dc2c98b39005a117c0b084d902ba16942c19076806f00fc014810f000604c428680370e46057201bc029007e04c401b827f021e170c2d48041019a00b4225804c806f00fc014810f013a00dc35c82d90dbe5b4cb9a8233099200b4489815c8053170c2d48003007e02ac1dd8b29005200ac07b83b70f5202a42c982c1018501a628685a303a9016e10b816b02da03bc05440598d0e1a4417a83b510ea0e0a028c691089e23ec072404d8d6e04c408c85a309b20f6489085c12c7634ac79d404184fe0334aed85a9016d00a609e8b290056037a001c03f0082000c0378069005201ac0938b292b0201b2014c12705ea) (ReplayFast.packedGroup 5 0x362b88004800f000c01c8005061600cc008800d000e00d2008c0050bce021a007cbe3194a0414650400d800a003400780210021003e3b18005001a163c013800f0046006c5f48c0724b22fe2007c005001a163c013830b006604cc0a385a7000a16dc007400d804e190401580150c7a24648418023001a00543ad91150dce06b2015c75f0c82275450c891a804f0014001830b005600b401980d101f216d41b985ef1826078c9e5806500721114049802701d23bec810402b8b2e0012014c597005900662e1800480170e1c117400582ee0014b12802b004600a40058581000a10e406580188057002c01180290006002461782cb05f243e47ef80f5074e0c243c69271125e067c430884504da014a014c1b7032e00142e08005001600a43c6892f1192308c001858101aa0374329400b801600ac0148581002a003c2d180318046035a017c00300720032015c0052be600a42c085c1001a000caf9801501ae168c6f488bf02c600b48b08080805358940024025802a0204abb81ac803f078c068801d8b7200bc01d401380265b845f44019800600e40504015824e063c083811080272cc48a18b1280230044617400b8b820012003c0030351001600581770026001c00280e11f56022406a81771f5615d4007830b007e3f3c6d180151edd0016009800b000e00140bb80a30006006400e81df025205347e78f8f1ede1f7400487ff031601347d5401daaba5acc00e401982ee16040af8652800b11a4009800b000e05dc00180cf0906122c00280250322007c7c781ab003100960bb848b0006033c23480251f1e04a4014812d01f900a60e18018804b05dc00a801f9ede41a49a4400582ee3b6400194e3246e3f3c82283bf020200149024019864a3cea007c373001d004e00985810032027c14185a10206322c33d878c8033004c005800702ee000c2c085750b2605a401680190072063c38593e704a606dc1ef8197033a4a9405e80d90b8e02247b68da300524dba00cc169224e1a8c34d85932972060401e81df003d004e00381770006004ca5c80190b2605a4893818103361a6c3518165007a09e400fc1291691006600985590b02027c0bf85a50b4628b4594801e8027160400c81b70b46002c0038177004a004c2e3804a804b160400c85a5000600e49308be880271d6c00940198b4a000c01c81ac80271e344978197033a062c4648fcd017a3db4844810c8017002c0a2817702be3bc2005c00702ee16040eb800b028a3c4c77583050b92052439f8f0e801f17bc822400b808204940eb800702ee000c2c081cd036e06740cf8f131dd20c146c385c914663c3c18594b9163a))) (q (ReplayFast.packedGroup 3 0x1400780010016078c2cb802d050600240cf8006801f000401193e6800f0014003801900ca15648a7892f11464fb428685290a560f7c010400b80660012000c0050052000c0038039008a001400180390d8243f449490830002009c24383b722a624bc46488a31262471423481e3018a00cc004801b00fa002c1d385590a1a1d9c08b801307364f240074001800a000c00083b1002d00060028003000e000436090fd1252420c8a9801f061200e45c5401f8006007c00240278006001436090fd1252420c1db80270002008c1ab402780ce000c5c680390dce41ea010ce5312b2501a006c005001a07a400dc03b0009) (q (ReplayFast.packedGroup 1 0x1c068801500460edc0124007800600140f180330046001c032856f001a03e40498035000a078c00e4007800200c40018001007200bc01240018022) (ReplayFast.packedGroup 0 0x142c780010046035c00180050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39439 : (runProg 6 (evenMask 217) (s39439,get4 s39439 0) p39439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z232 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h30 h32 h46 h58 h64 h78 h79 h87 h91 h96 h106 h107 h110 h124 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39439 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3425,(R Z7617 u64 64),(R u1 Z4 1)⟩,⟨Z864,Z4498,Z864,Z864⟩,⟨(R Z1764 u106 106),Z5560,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6294,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3647,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1079,Z4667,Z1079,Z1079⟩,⟨Z1951,(R Z5710 u106 106),Z1951,Z1951⟩,⟨(R u53 Z2725 53),(R Z6537 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3827,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1268 121),Z5130,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2078,Z5824,Z2078,Z2078⟩,⟨(R Z2884 u64 64),(R Z6838 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4258,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1464,Z5371,Z1464,Z1464⟩,⟨Z2321,Z6018,Z2321,Z2321⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7247 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,(R Z7691 u30 30),(R u65 Z28 65)⟩,⟨Z913,(R Z4544 u124 124),Z913,Z913⟩,⟨(R u4 Z1825 4),(R Z5578 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2609,Z6354,Z2609,Z2609⟩⟩,⟨⟨Z225,Z3708,Z225,Z225⟩,⟨Z1121,Z4696,Z1121,Z1121⟩,⟨Z1985,(R Z5740 u124 124),Z1985,Z1985⟩,⟨(R u117 Z2743 117),Z6570,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3862,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1322,(R Z5153 u106 106),Z1322,Z1322⟩,⟨Z2138,(R Z5840 u124 124),Z2138,Z2138⟩,⟨Z2910,Z6948,Z2910,Z2910⟩⟩,⟨⟨(R u78 Z699 78),Z4298,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u78 Z1534 78),(R Z5396 u127 127),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2403,Z6078,Z2403,Z2403⟩,⟨(R Z3232 u64 64),(R Z7369 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3563,(R Z7722 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),(R Z4575 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1862 68),(R Z5665 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2666,Z6430,Z2666,Z2666⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3741,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u87 Z1167 87),(R Z4722 u124 124),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2026,(R Z5764 u106 106),Z2026,Z2026⟩,⟨(R u53 Z2761 53),Z6662,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3885,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u27 Z1347 27),Z5179,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R u107 Z2225 107),(R Z5859 u127 127),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 Z2938 121),Z7042,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4382 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 Z1614 32),(R Z5414 u127 127),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u107 (R u79 Z2445 79) 107),Z6142,(R u107 (R u79 Z2445 79) 107),(R u107 (R u79 Z2445 79) 107)⟩,⟨Z3323,(R Z7443 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3615,(R Z7796 u64 64),(R u4 Z156 4)⟩,⟨Z1023,Z4632,Z1023,Z1023⟩,⟨(R u117 Z1913 117),Z5693,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2691,(R Z6494 u30 30),Z2691,Z2691⟩⟩,⟨⟨(R u4 Z352 4),Z3783,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u87 Z1209 87),Z5082,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2052,(R (R Z5780 u106 106) u124 124),Z2052,Z2052⟩,⟨(R u53 Z2809 53),(R Z6730 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4159,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z5333,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨Z2256,Z5958,Z2256,Z2256⟩,⟨(R u57 Z3010 57),(R Z7127 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4410 u124 124),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1717,Z5535,Z1717,Z1717⟩,⟨(R u110 Z2492 110),(R Z6232 u64 64),(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨Z3376,(R Z7521 u64 64),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3441,(R Z7647 u30 30),(R u1 Z10 1)⟩,⟨Z875,Z4506,Z875,Z875⟩,⟨Z1788,Z5564,Z1788,Z1788⟩,⟨Z2573,Z6306,Z2573,Z2573⟩⟩,⟨⟨(R u1 Z180 1),Z3674,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1100 u30 30),(R Z4672 u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1957,(R Z5715 u106 106),Z1957,Z1957⟩,⟨(R u53 Z2729 53),(R Z6545 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3831,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1280 121),Z5136,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2082,Z5828,Z2082,Z2082⟩,⟨Z2897,Z6858,Z2897,Z2897⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z4267,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R Z1472 u30 30),(R Z5376 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2347,Z6030,Z2347,Z2347⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z7277 u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3498,Z7697,(R u65 Z33 65)⟩,⟨Z917,(R Z4552 u127 127),Z917,Z917⟩,⟨(R u4 Z1833 4),Z5582,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2621,Z6370,Z2621,Z2621⟩⟩,⟨⟨Z244,Z3715,Z244,Z244⟩,⟨Z1126,Z4703,Z1126,Z1126⟩,⟨Z2001,(R Z5744 u124 124),Z2001,Z2001⟩,⟨(R u117 Z2748 117),Z6602,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u107 (R u79 Z526 79) 107),Z3873,(R u107 (R u79 Z526 79) 107),(R u107 (R u79 Z526 79) 107)⟩,⟨Z1328,Z5165,Z1328,Z1328⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5846 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2922 57),(R Z6991 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4303 u124 124),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1544,Z5401,Z1544,Z1544⟩,⟨(R (R Z2423 u15 15) u43 43),(R Z6098 u64 64),(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,⟨Z3237,(R Z7391 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3570,(R (R Z7740 u30 30) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4580 u106 106) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1874 53),(R Z5670 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2670,(R Z6453 u30 30),Z2670,Z2670⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z3756,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u87 Z1178 87),(R (R Z4726 u124 124) u127 127),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2030,(R Z5768 u106 106),Z2030,Z2030⟩,⟨(R u117 Z2781 117),(R Z6671 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z3963 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u27 Z1358 27),Z5183,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u107 Z2234 107),(R Z5863 u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 Z2942 121),Z7077,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z751 79),Z4393,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5521,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2463,Z6162,Z2463,Z2463⟩,⟨Z3337,(R Z7473 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3621,(R Z7816 u64 64),(R u68 Z161 68)⟩,⟨(R u53 Z1043 53),Z4643,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1924,(R Z5697 u127 127),Z1924,Z1924⟩,⟨Z2704,Z6502,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z366 68),Z3793,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u87 Z1218 87),Z5103,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2058,(R Z5784 u106 106),Z2058,Z2058⟩,⟨(R u117 Z2833 117),(R Z6747 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4169,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u32 Z1406 32),(R Z5353 u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2264 u43 43),Z5974,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3060,(R Z7157 u64 64),Z3060,Z3060⟩⟩,⟨⟨(R u78 Z797 78),Z4415,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1726,(R Z5539 u124 124),Z1726,Z1726⟩,⟨(R u110 Z2496 110),Z6246,(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨Z3385,Z7541,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3469,(R Z7666 u64 64),(R u1 Z15 1)⟩,⟨Z885,(R Z4512 u127 127),Z885,Z885⟩,⟨(R u107 Z1796 107),Z5568,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2585 u58 58),Z6318,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u1 Z192 1),Z3680,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1105,Z4678,Z1105,Z1105⟩,⟨(R u110 Z1964 110),Z5727,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u53 Z2735 53),(R Z6557 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z436,Z3837,Z436,Z436⟩,⟨(R (R Z1310 u30 30) u58 58),Z5141,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u57 Z2093 57),(R Z5832 u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2902,(R Z6877 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4276 u106 106),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1495,(R Z5380 u106 106),Z1495,Z1495⟩,⟨(R u110 Z2382 110),Z6046,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R (R (R Z3183 u30 30) u46 46) u58 58),(R Z7292 u64 64),(R (R (R Z3183 u30 30) u46 46) u58 58),(R (R (R Z3183 u30 30) u46 46) u58 58)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3521,Z7702,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z950 87),(R Z4564 u106 106),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u4 Z1838 4),(R Z5586 u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2645,Z6394,Z2645,Z2645⟩⟩,⟨⟨(R Z254 u14 14),Z3729,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u87 Z1157 87),(R Z4708 u127 127),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2008,Z5748,Z2008,Z2008⟩,⟨Z2753,Z6622,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z551 4),Z3877,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1335,(R Z5169 u124 124),Z1335,Z1335⟩,⟨(R u107 Z2216 107),(R Z5850 u124 124),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R u57 Z2929 57) u58 58),(R Z7008 u64 64),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4309 u127 127),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1553,(R Z5405 u124 124),Z1553,Z1553⟩,⟨Z2429,Z6114,Z2429,Z2429⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),Z7416,(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3589,(R Z7760 u30 30),(R u4 Z145 4)⟩,⟨(R u68 Z1004 68),(R Z4584 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1887 53),Z5683,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2677,Z6470,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z335 4),Z3761,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1182,(R Z4730 u127 127),Z1182,Z1182⟩,⟨Z2035,(R Z5772 u106 106),Z2035,Z2035⟩,⟨(R u117 Z2785 117),(R Z6686 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4142,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u27 Z1363 27),(R Z5189 u127 127),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u107 Z2238 107),(R (R Z5867 u124 124) u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u121 Z2977 121),(R Z7094 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z755 79),Z4398,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u1 Z1663 1),Z5526,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6182,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3352,(R Z7488 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3633,(R Z7831 u64 64),(R u68 Z165 68)⟩,⟨(R u117 Z1058 117),(R Z4648 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,(R Z5701 u127 127),Z1937,Z1937⟩,⟨Z2715,Z6514,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z373 68),Z3799,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1235,Z5108,Z1235,Z1235⟩,⟨Z2064,(R (R Z5788 u106 106) u127 127),Z2064,Z2064⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z6792 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4178 u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5360 u124 124),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u107 Z2275 107),Z5986,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z7172 u64 64),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4419 u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1736,(R Z5544 u106 106),Z1736,Z1736⟩,⟨Z2500,(R Z6254 u30 30),Z2500,Z2500⟩,⟨Z3412,(R Z7565 u64 64),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3475,(R Z7681 u64 64),(R u65 Z24 65)⟩,⟨Z899,Z4533,Z899,Z899⟩,⟨(R u107 Z1808 107),(R Z5574 u124 124),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2602,Z6338,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z212 65),Z3691,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1116,Z4686,Z1116,Z1116⟩,⟨Z1973,(R Z5731 u127 127),Z1973,Z1973⟩,⟨(R u117 Z2739 117),(R (R Z6565 u30 30) u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3858,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1315,(R Z5149 u106 106),Z1315,Z1315⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5836 u124 124) u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2906,(R Z6916 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u78 Z695 78),Z4290,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1499,Z5392,Z1499,Z1499⟩,⟨(R u110 (R u78 Z2390 78) 110),(R Z6061 u30 30),(R u110 (R u78 Z2390 78) 110),(R u110 (R u78 Z2390 78) 110)⟩,⟨(R u110 Z3200 110),Z7344,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3531,(R Z7711 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),(R Z4569 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1854 68),Z5659,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2661,(R Z6410 u30 30),Z2661,Z2661⟩⟩,⟨⟨Z277,Z3735,Z277,Z277⟩,⟨(R u87 Z1162 87),(R Z4718 u127 127),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2013,(R Z5752 u127 127),Z2013,Z2013⟩,⟨(R u53 Z2757 53),Z6642,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3881,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1339,(R Z5175 u124 124),Z1339,Z1339⟩,⟨(R u107 Z2221 107),(R Z5854 u124 124),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 Z2933 121),(R Z7030 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z743 79),Z4376,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u27 Z1566 27),Z5410,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u79 Z2436 79),Z6126,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3317,(R Z7433 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3595,(R Z7775 u64 64),(R u4 Z152 4)⟩,⟨(R u68 Z1012 68),(R (R Z4588 u106 106) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1905 117),Z5689,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2683,(R Z6490 u64 64),Z2683,Z2683⟩⟩,⟨⟨(R u4 Z345 4),Z3776,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1197 32),Z5076,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2044,(R (R Z5776 u106 106) u124 124),Z2044,Z2044⟩,⟨(R u117 Z2789 117),(R Z6708 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z619,(R Z4150 u106 106),Z619,Z619⟩,⟨(R u27 Z1367 27),Z5328,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2242,(R Z5871 u127 127),Z2242,Z2242⟩,⟨Z2999,Z7119,Z2999,Z2999⟩⟩,⟨⟨(R u32 Z777 32),Z4403,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1694 65),Z5530,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u110 Z2484 110),(R Z6194 u30 30),(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3359,(R Z7512 u30 30),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3641,(R Z7842 u64 64),(R u68 Z169 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4660,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1947,(R Z5705 u124 124),Z1947,Z1947⟩,⟨(R u53 Z2721 53),(R Z6531 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z384,Z3806,Z384,Z384⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5113,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2070,(R Z5820 u124 124),Z2070,Z2070⟩,⟨Z2878,(R Z6828 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z679 78),(R Z4185 u127 127),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5365,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2316 u46 46),Z5998,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7214 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4484,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1760 u106 106),(R (R Z5548 u106 106) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6274,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3418,(R Z7595 u30 30),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,(R Z7622 u64 64),(R u1 Z5 1)⟩,⟨Z869,Z4500,Z869,Z869⟩,⟨Z1765,Z5561,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6298,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3649,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1082,Z4668,Z1082,Z1082⟩,⟨(R u110 Z1952 110),(R Z5711 u106 106),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u53 Z2726 53),(R Z6538 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3828,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z5131,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2079,(R Z5825 u124 124),Z2079,Z2079⟩,⟨(R Z2885 u64 64),(R Z6843 u30 30),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),Z4259,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1469 u30 30),(R Z5372 u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u110 Z2323 110),Z6022,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7256 u30 30) u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R Z7692 u30 30),(R u65 Z30 65)⟩,⟨Z914,Z4547,Z914,Z914⟩,⟨(R u4 Z1827 4),Z5579,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2610,Z6358,Z2610,Z2610⟩⟩,⟨⟨Z228,Z3710,Z228,Z228⟩,⟨Z1123,(R Z4697 u124 124),Z1123,Z1123⟩,⟨Z1986,Z5741,Z1986,Z1986⟩,⟨(R u117 Z2744 117),Z6594,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3864,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1325,(R (R Z5154 u106 106) u124 124),Z1325,Z1325⟩,⟨Z2140,Z5841,Z2140,Z2140⟩,⟨Z2911,(R Z6958 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u79 Z732 79),Z4300,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1535,Z5397,Z1535,Z1535⟩,⟨Z2404,Z6082,Z2404,Z2404⟩,⟨(R Z3233 u64 64),(R Z7376 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3564,(R Z7726 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),(R Z4576 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1863 68),(R Z5667 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2667,Z6442,Z2667,Z2667⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z3750,(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨(R u87 Z1172 87),(R Z4723 u124 124),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2027,(R (R Z5765 u106 106) u124 124),Z2027,Z2027⟩,⟨(R u53 Z2762 53),Z6666,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3886,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u27 Z1348 27),(R Z5180 u124 124),(R u27 Z1348 27),(R u27 Z1348 27)⟩,⟨(R u107 Z2228 107),(R Z5860 u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 Z2939 121),(R Z7052 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4383 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1623 32),(R Z5415 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2454,Z6146,Z2454,Z2454⟩,⟨Z3325,(R (R Z7452 u30 30) u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3616,(R Z7802 u64 64),(R u4 Z157 4)⟩,⟨(R u53 Z1030 53),Z4636,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1914 117),Z5694,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2692,Z6497,Z2692,Z2692⟩⟩,⟨⟨(R u4 Z353 4),Z3784,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u87 Z1211 87),(R Z5085 u124 124),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2053,(R Z5781 u106 106),Z2053,Z2053⟩,⟨(R u53 Z2817 53),Z6734,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4160,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u32 (R u27 Z1401 27) 32),(R Z5337 u124 124),(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨Z2258,Z5962,Z2258,Z2258⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7134 u30 30),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z4412 u124 124),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1718,Z5536,Z1718,Z1718⟩,⟨(R u110 Z2493 110),Z6234,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3380,(R Z7526 u30 30),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3443,(R (R Z7651 u30 30) u64 64),(R u1 Z11 1)⟩,⟨Z877,Z4508,Z877,Z877⟩,⟨(R Z1789 u43 43),(R Z5565 u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2576,(R Z6309 u30 30),Z2576,Z2576⟩⟩,⟨⟨(R u1 Z181 1),Z3675,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1101 u30 30),Z4673,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u110 Z1961 110),(R (R Z5716 u106 106) u127 127),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u53 Z2731 53),(R Z6546 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3832,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R Z5137 u127 127),Z1288,Z1288⟩,⟨Z2083,(R Z5829 u124 124),Z2083,Z2083⟩,⟨Z2899,(R Z6862 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z4270,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1473,(R Z5377 u106 106),Z1473,Z1473⟩,⟨(R u110 Z2376 110),Z6034,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z7282 u64 64),(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,Z7698,(R u65 Z34 65)⟩,⟨(R u27 Z932 27),(R Z4560 u106 106),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R u4 Z1834 4),(R Z5583 u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2623,Z6374,Z2623,Z2623⟩⟩,⟨⟨(R Z249 u14 14),Z3725,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1127,Z4704,Z1127,Z1127⟩,⟨Z2004,Z5745,Z2004,Z2004⟩,⟨(R u117 Z2749 117),Z6606,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u107 (R u79 Z532 79) 107),Z3874,(R u107 (R u79 Z532 79) 107),(R u107 (R u79 Z532 79) 107)⟩,⟨Z1330,Z5166,Z1330,Z1330⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5847 u124 124),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2926 57),(R Z6993 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4304 u124 124),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u78 Z1545 78),(R Z5402 u127 127),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2424 u15 15) u43 43),(R Z6100 u64 64),(R (R Z2424 u15 15) u43 43),(R (R Z2424 u15 15) u43 43)⟩,⟨Z3304,(R Z7396 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3572,(R (R Z7747 u30 30) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z990 4),(R Z4581 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1879 53),(R (R Z5671 u106 106) u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2671,(R Z6454 u30 30),Z2671,Z2671⟩⟩,⟨⟨(R u79 Z322 79),Z3757,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u87 Z1179 87),(R (R Z4727 u124 124) u127 127),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2032,(R Z5769 u106 106),Z2032,Z2032⟩,⟨(R u117 Z2782 117),(R Z6672 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4126,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u27 Z1359 27),Z5185,(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨(R u107 Z2235 107),Z5864,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u121 Z2943 121),(R Z7081 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z752 79),Z4394,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5522 u106 106),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2472,(R Z6166 u64 64),Z2472,Z2472⟩,⟨Z3339,(R Z7478 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3627,(R Z7817 u64 64),(R u68 Z162 68)⟩,⟨(R Z1044 u23 23),Z4644,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1925,Z5698,Z1925,Z1925⟩,⟨Z2705,Z6506,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z367 68),Z3794,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1221,Z5104,Z1221,Z1221⟩,⟨Z2059,(R (R Z5785 u106 106) u127 127),Z2059,Z2059⟩,⟨(R u117 Z2835 117),(R Z6763 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4170,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1407 32),Z5355,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2266 u43 43),Z5978,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3061,(R Z7162 u64 64),Z3061,Z3061⟩⟩,⟨⟨Z811,Z4416,Z811,Z811⟩,⟨Z1729,Z5540,Z1729,Z1729⟩,⟨Z2497,Z6249,Z2497,Z2497⟩,⟨Z3386,(R Z7545 u64 64),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3470,Z7671,(R u1 Z17 1)⟩,⟨Z887,(R Z4516 u106 106),Z887,Z887⟩,⟨(R u107 Z1799 107),(R Z5569 u124 124),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2598,Z6322,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z202 65),Z3684,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1113,(R Z4682 u124 124),Z1113,Z1113⟩,⟨(R u110 Z1965 110),Z5728,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u53 Z2736 53),(R Z6558 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z440,Z3839,Z440,Z440⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5145 u124 124),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u57 Z2100 57),Z5833,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2903,(R Z6882 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u78 Z692 78),Z4282,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1496,(R (R Z5381 u106 106) u127 127),Z1496,Z1496⟩,⟨(R u110 (R u78 Z2383 78) 110),Z6050,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),(R Z7306 u64 64),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3527,(R Z7704 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z956 87),(R Z4565 u106 106),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u68 Z1848 68),(R Z5653 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2648,(R Z6398 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u78 Z262 78),Z3730,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1158 87),Z4714,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2009,(R Z5749 u127 127),Z2009,Z2009⟩,⟨(R u53 Z2754 53),(R Z6626 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3878,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1336,Z5170,Z1336,Z1336⟩,⟨(R u107 Z2217 107),(R (R Z5851 u124 124) u127 127),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 Z2930 121),(R Z7015 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4310 u127 127),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z5407 u127 127),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R u79 Z2431 79),Z6118,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R (R Z3314 u96 96) u127 127),Z7421,(R (R Z3314 u96 96) u127 127),(R (R Z3314 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3591,(R (R Z7762 u30 30) u64 64),(R u4 Z146 4)⟩,⟨(R u68 Z1006 68),(R (R Z4585 u106 106) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1891 53),(R Z5684 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2678,Z6474,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z339 4),Z3762,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1193 32),(R Z4731 u127 127),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2038,(R (R Z5773 u106 106) u127 127),Z2038,Z2038⟩,⟨(R u117 Z2786 117),Z6702,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4146,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u27 Z1364 27),(R Z5190 u124 124),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u107 Z2239 107),(R Z5868 u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u121 Z2979 121),Z7107,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z756 79),Z4400,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1680,Z5527,Z1680,Z1680⟩,⟨(R u110 Z2481 110),Z6186,(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3353,Z7504,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3635,(R Z7832 u64 64),(R u68 Z166 68)⟩,⟨(R u117 Z1059 117),Z4651,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1943,(R Z5702 u124 124),Z1943,Z1943⟩,⟨(R Z2716 u124 124),Z6526,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z377 68),Z3800,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5109,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2065,Z5817,Z2065,Z2065⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6795,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u79 Z638 79),Z4181,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5361,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5989 u30 30),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R Z3075 u58 58) u64 64),(R Z7187 u64 64),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨Z833,(R Z4420 u127 127),Z833,Z833⟩,⟨Z1741,(R Z5545 u106 106),Z1741,Z1741⟩,⟨Z2505,Z6262,Z2505,Z2505⟩,⟨Z3413,(R Z7566 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3477,(R Z7686 u64 64),(R u65 Z25 65)⟩,⟨Z905,Z4536,Z905,Z905⟩,⟨Z1814,Z5575,Z1814,Z1814⟩,⟨Z2606,Z6342,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z214 65),Z3692,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1117,(R Z4690 u127 127),Z1117,Z1117⟩,⟨Z1977,(R Z5735 u124 124),Z1977,Z1977⟩,⟨(R u117 Z2740 117),(R (R Z6566 u30 30) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3859,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1316,(R Z5150 u106 106),Z1316,Z1316⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5837 u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z2907,Z6935,Z2907,Z2907⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z4293,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1531,Z5393,Z1531,Z1531⟩,⟨(R u110 (R u78 Z2394 78) 110),(R Z6062 u30 30),(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨(R u110 Z3203 110),Z7350,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3547,Z7715,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),(R Z4572 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1857 68),(R Z5660 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2662,Z6418,Z2662,Z2662⟩⟩,⟨⟨Z281,Z3737,Z281,Z281⟩,⟨(R u87 Z1163 87),(R Z4719 u127 127),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2021,(R Z5761 u106 106),Z2021,Z2021⟩,⟨(R u53 Z2758 53),Z6646,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3882,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1340,Z5176,Z1340,Z1340⟩,⟨(R u107 Z2222 107),Z5855,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 Z2934 121),(R Z7035 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z744 79),Z4379,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R Z5411 u127 127),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨(R u107 Z2438 107),(R Z6129 u30 30),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3318,Z7435,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3596,(R Z7781 u64 64),(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),Z4622,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1907 117),(R Z5690 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2684,(R Z6491 u64 64),Z2684,Z2684⟩⟩,⟨⟨(R u4 Z346 4),Z3778,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1200 32),(R Z5078 u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2045,(R Z5777 u106 106),Z2045,Z2045⟩,⟨Z2806,(R Z6710 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4152 u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1394,Z5329,Z1394,Z1394⟩,⟨Z2253,(R (R Z5872 u124 124) u127 127),Z2253,Z2253⟩,⟨(R u57 Z3000 57),Z7120,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u32 Z778 32),Z4404,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u65 Z1698 65),(R Z5531 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2485,Z6202,Z2485,Z2485⟩,⟨Z3372,Z7514,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3642,(R Z7847 u64 64),(R u68 Z170 68)⟩,⟨(R u117 Z1067 117),(R Z4662 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1948 u46 46),(R (R Z5706 u124 124) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2722 53),(R Z6532 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z387,Z3808,Z387,Z387⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5114 u127 127),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2073,Z5821,Z2073,Z2073⟩,⟨(R Z2880 u64 64),(R Z6829 u30 30),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4186 u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5366,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2318 u46 46),Z6002,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7220,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4490,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,(R Z5549 u106 106),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6286,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3420,(R (R Z7596 u30 30) u64 64),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3428,Z7635,(R u1 Z8 1)⟩,⟨Z871,(R Z4502 u124 124),Z871,Z871⟩,⟨Z1771,Z5562,Z1771,Z1771⟩,⟨Z2560,Z6302,Z2560,Z2560⟩⟩,⟨⟨Z175,Z3651,Z175,Z175⟩,⟨Z1088,(R Z4669 u127 127),Z1088,Z1088⟩,⟨Z1954,(R Z5713 u106 106),Z1954,Z1954⟩,⟨(R u53 Z2727 53),(R Z6541 u30 30),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z402 1),Z3829,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1271 121),Z5134,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2080,Z5826,Z2080,Z2080⟩,⟨Z2892,(R (R Z6847 u30 30) u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z4265,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R Z1470 u30 30),(R Z5374 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u110 Z2325 110),(R Z6026 u64 64),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7264 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R Z7694 u30 30),(R u65 Z31 65)⟩,⟨Z915,Z4548,Z915,Z915⟩,⟨(R u4 Z1828 4),(R Z5580 u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2611,(R Z6361 u30 30),Z2611,Z2611⟩⟩,⟨⟨Z232,Z3712,Z232,Z232⟩,⟨Z1124,(R Z4700 u124 124),Z1124,Z1124⟩,⟨Z1995,(R Z5742 u127 127),Z1995,Z1995⟩,⟨(R u117 Z2745 117),(R Z6597 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z493,Z3866,Z493,Z493⟩,⟨Z1326,(R Z5155 u106 106),Z1326,Z1326⟩,⟨Z2145,Z5843,Z2145,Z2145⟩,⟨(R u57 Z2920 57),(R Z6970 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4301 u124 124),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u78 Z1536 78),Z5399,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2409,Z6090,Z2409,Z2409⟩,⟨(R Z3234 u64 64),(R Z7382 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3566,(R Z7731 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4578 u106 106) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1864 68),(R Z5668 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2668,(R Z6446 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z3753,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u87 Z1176 87),(R Z4724 u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2028,(R Z5766 u106 106),Z2028,Z2028⟩,⟨(R u53 Z2763 53),(R Z6669 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z3935 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u27 Z1349 27),Z5181,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R u107 Z2230 107),(R (R Z5861 u124 124) u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 Z2940 121),(R Z7067 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4384 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5416 u124 124) u127 127),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2459,Z6150,Z2459,Z2459⟩,⟨Z3327,(R Z7460 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3619,(R Z7807 u64 64),(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),(R Z4640 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1917 117),(R Z5695 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2693,Z6498,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z361 68),Z3787,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u87 Z1212 87),Z5086,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2055,(R (R Z5782 u106 106) u127 127),Z2055,Z2055⟩,⟨(R u53 Z2818 53),Z6737,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4166,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u27 Z1403 27),Z5338,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2259,Z5966,Z2259,Z2259⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7136 u30 30) u64 64),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u79 Z791 79),Z4413,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1720,Z5537,Z1720,Z1720⟩,⟨(R u110 Z2494 110),Z6238,(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨Z3382,(R (R Z7530 u30 30) u64 64),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3445,(R Z7659 u64 64),(R u1 Z12 1)⟩,⟨Z879,(R Z4509 u127 127),Z879,Z879⟩,⟨(R Z1790 u43 43),Z5566,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2581 u58 58),(R Z6310 u30 30),(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u1 Z186 1),Z3677,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1103,Z4674,Z1103,Z1103⟩,⟨Z1962,Z5725,Z1962,Z1962⟩,⟨(R u53 Z2732 53),(R Z6549 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3833,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1296,(R Z5138 u106 106),Z1296,Z1296⟩,⟨(R u57 Z2089 57),Z5830,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2900,(R Z6868 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u78 Z689 78),(R Z4274 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1475,(R Z5378 u106 106),Z1475,Z1475⟩,⟨(R u110 Z2377 110),Z6038,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),(R Z7286 u64 64),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3505,Z7699,Z35⟩,⟨(R Z940 u23 23),(R Z4562 u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u4 Z1836 4),(R Z5584 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2634,Z6378,Z2634,Z2634⟩⟩,⟨⟨(R Z250 u14 14),Z3726,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1128,(R Z4705 u127 127),Z1128,Z1128⟩,⟨Z2005,(R Z5746 u127 127),Z2005,Z2005⟩,⟨(R u117 Z2751 117),Z6610,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z546,Z3875,Z546,Z546⟩,⟨Z1331,Z5167,Z1331,Z1331⟩,⟨(R (R Z2161 u46 46) u58 58),Z5848,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z2927 57),(R Z6998 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z737 79),Z4305,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u78 Z1546 78),Z5403,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2426 u15 15) u43 43),Z6106,(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7397 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3574,(R (R Z7753 u30 30) u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),(R Z4582 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1883 53),Z5680,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2672,Z6458,Z2672,Z2672⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z3758,(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u87 Z1180 87),(R (R Z4728 u124 124) u127 127),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2033,(R Z5770 u106 106),Z2033,Z2033⟩,⟨(R u117 Z2783 117),Z6678,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4134,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u27 Z1361 27),(R Z5186 u127 127),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2236 107),(R Z5865 u127 127),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 Z2944 121),Z7084,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z753 79),Z4395,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5524,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6168 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3341,(R Z7482 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3629,(R Z7822 u64 64),(R u68 Z163 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4645 u127 127),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1928,(R Z5699 u124 124),Z1928,Z1928⟩,⟨(R Z2713 u124 124),Z6510,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u68 Z371 68),Z3795,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1224,(R Z5105 u106 106),Z1224,Z1224⟩,⟨Z2061,(R (R Z5786 u106 106) u124 124),Z2061,Z2061⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6781,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u78 Z633 78),Z4174,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1412 32),Z5356,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2267 u43 43),Z5982,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3072,(R Z7166 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u1 Z814 1),(R Z4417 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1734,(R Z5541 u127 127),Z1734,Z1734⟩,⟨Z2498,Z6250,Z2498,Z2498⟩,⟨Z3388,(R Z7551 u64 64),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3471,(R Z7672 u64 64),(R u1 Z18 1)⟩,⟨Z888,Z4524,Z888,Z888⟩,⟨(R u107 Z1802 107),Z5570,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2600,Z6326,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z207 65),Z3689,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1114,(R Z4683 u124 124),Z1114,Z1114⟩,⟨Z1966,(R Z5729 u124 124),Z1966,Z1966⟩,⟨(R u117 Z2737 117),(R Z6561 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z450,Z3841,Z450,Z450⟩,⟨(R Z1312 u58 58),Z5146,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u57 Z2102 57),(R Z5834 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2904,(R Z6883 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4285,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1497,Z5390,Z1497,Z1497⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6054,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨(R u110 Z3198 110),(R Z7342 u64 64),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3528,Z7707,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z967 u91 91),(R Z4566 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1851 68),Z5655,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2649,Z6406,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z263 78),Z3732,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u87 Z1160 87),Z4716,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2010,(R Z5750 u124 124),Z2010,Z2010⟩,⟨(R u53 Z2755 53),Z6630,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3879,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1337,(R Z5171 u127 127),Z1337,Z1337⟩,⟨(R u107 Z2219 107),(R Z5852 u127 127),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z2931 121),(R Z7021 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z741 79),(R Z4311 u127 127),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u32 Z1557 32),Z5408,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u107 Z2432 107),Z6122,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨(R (R (R Z3315 u96 96) u124 124) u127 127),(R Z7422 u64 64),(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R (R Z3315 u96 96) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3593,(R (R Z7767 u30 30) u64 64),(R u4 Z147 4)⟩,⟨(R u68 Z1008 68),(R (R Z4586 u106 106) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1900 117),Z5685,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2680,Z6486,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z340 4),Z3763,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1195,(R Z4732 u127 127),Z1195,Z1195⟩,⟨Z2041,(R Z5774 u106 106),Z2041,Z2041⟩,⟨(R u117 Z2787 117),(R Z6705 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z599,Z4148,Z599,Z599⟩,⟨(R u27 Z1365 27),(R (R Z5191 u124 124) u127 127),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2240 107),(R Z5869 u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u121 Z2981 121),Z7109,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z757 79),Z4401,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u65 Z1689 65),Z5528,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u110 Z2482 110),Z6190,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3355,Z7510,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3637,(R Z7836 u64 64),(R u68 Z167 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4653,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z1945 u46 46),Z5703,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2717 u124 124),(R Z6529 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z378 68),Z3801,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),Z5110,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2066,Z5818,Z2066,Z2066⟩,⟨Z2859,(R Z6805 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z640 79),Z4182,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5362 u127 127),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2295,(R Z5990 u30 30),Z2295,Z2295⟩,⟨(R Z3077 u64 64),Z7191,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4472,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,(R Z5546 u106 106),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6266,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3415,(R Z7577 u64 64),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3483,(R Z7687 u64 64),(R u65 Z26 65)⟩,⟨Z908,Z4538,Z908,Z908⟩,⟨Z1818,(R Z5576 u127 127),Z1818,Z1818⟩,⟨Z2607,(R Z6346 u64 64),Z2607,Z2607⟩⟩,⟨⟨(R u65 Z218 65),Z3696,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1118,(R Z4692 u127 127),Z1118,Z1118⟩,⟨Z1982,Z5736,Z1982,Z1982⟩,⟨(R u117 Z2741 117),(R (R Z6567 u30 30) u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z464,Z3860,Z464,Z464⟩,⟨Z1317,(R Z5151 u106 106),Z1317,Z1317⟩,⟨(R u121 Z2126 121),Z5838,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2908,Z6940,Z2908,Z2908⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4294,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u78 Z1532 78),(R Z5394 u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u110 (R Z2395 u106 106) 110),Z6070,(R u110 (R Z2395 u106 106) 110),(R u110 (R Z2395 u106 106) 110)⟩,⟨(R u110 Z3204 110),(R Z7352 u64 64),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3548,(R Z7717 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),(R Z4573 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1859 68),Z5661,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2663,Z6422,Z2663,Z2663⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3738,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u87 Z1164 87),(R Z4720 u127 127),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2024,(R Z5762 u106 106),Z2024,Z2024⟩,⟨(R u53 Z2759 53),(R Z6650 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3883,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u27 Z1342 27),(R Z5177 u127 127),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨(R u107 Z2223 107),(R Z5856 u127 127),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z2936 121),(R Z7036 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4380,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 Z1611 32),(R Z5412 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u107 (R u79 Z2440 79) 107),(R Z6130 u30 30),(R u107 (R u79 Z2440 79) 107),(R u107 (R u79 Z2440 79) 107)⟩,⟨Z3319,Z7439,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3613,(R Z7786 u64 64),(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),Z4624,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1909 117),Z5691,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2689,(R Z6492 u64 64),Z2689,Z2689⟩⟩,⟨⟨(R u4 Z347 4),Z3780,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1202 32),Z5080,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2046,(R (R Z5778 u106 106) u127 127),Z2046,Z2046⟩,⟨(R u53 Z2807 53),Z6716,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4157,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R Z5330 u106 106),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨Z2254,(R Z5914 u30 30),Z2254,Z2254⟩,⟨(R u57 Z3001 57),Z7122,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4406,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1706,(R Z5532 u106 106),Z1706,Z1706⟩,⟨Z2490,Z6210,Z2490,Z2490⟩,⟨Z3373,Z7516,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3644,(R Z7852 u64 64),(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),(R Z4664 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1949 u46 46),(R Z5707 u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2723 53),(R Z6533 u30 30),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3823,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),Z5127,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2076,(R Z5822 u127 127),Z2076,Z2076⟩,⟨(R Z2881 u64 64),Z6830,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4187 u127 127),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1447,Z5367,Z1447,Z1447⟩,⟨(R Z2319 u46 46),Z6006,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7226 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4493,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u106 106),(R (R Z5550 u106 106) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6290 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3422,(R Z7604 u64 64),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3430,(R Z7642 u64 64),(R u1 Z9 1)⟩,⟨Z873,(R Z4504 u124 124),Z873,Z873⟩,⟨(R Z1787 u43 43),(R Z5563 u124 124),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2572,Z6305,Z2572,Z2572⟩⟩,⟨⟨(R u1 Z176 1),Z3671,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1098 u30 30),(R Z4671 u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u110 Z1955 110),(R (R Z5714 u106 106) u124 124),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u53 Z2728 53),(R Z6542 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3830,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1279 121),(R Z5135 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2081,(R Z5827 u127 127),Z2081,Z2081⟩,⟨Z2895,(R Z6855 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u78 Z686 78),Z4266,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1471 u30 30),(R Z5375 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u110 Z2330 110),(R Z6028 u64 64),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3158,(R Z7271 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R (R Z7696 u30 30) u64 64),(R u65 Z32 65)⟩,⟨Z916,(R Z4551 u127 127),Z916,Z916⟩,⟨(R u4 Z1831 4),(R Z5581 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2618,(R Z6362 u30 30),Z2618,Z2618⟩⟩,⟨⟨Z238,Z3713,Z238,Z238⟩,⟨Z1125,Z4701,Z1125,Z1125⟩,⟨Z1998,Z5743,Z1998,Z1998⟩,⟨(R u117 Z2747 117),(R Z6598 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z3868,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1327,(R (R Z5156 u106 106) u127 127),Z1327,Z1327⟩,⟨Z2151,(R Z5844 u124 124),Z2151,Z2151⟩,⟨(R u57 Z2921 57),(R Z6981 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4302 u124 124),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u78 Z1543 78),(R Z5400 u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2415,Z6094,Z2415,Z2415⟩,⟨(R Z3235 u64 64),(R Z7387 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3568,(R Z7732 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4579 u106 106) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1871,(R (R Z5669 u106 106) u124 124),Z1871,Z1871⟩,⟨Z2669,Z6450,Z2669,Z2669⟩⟩,⟨⟨(R u79 Z316 79),Z3754,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u87 Z1177 87),(R (R Z4725 u124 124) u127 127),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2029,(R (R Z5767 u106 106) u127 127),Z2029,Z2029⟩,⟨(R u117 Z2780 117),(R Z6670 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3954,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u27 Z1352 27),(R Z5182 u127 127),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u107 Z2233 107),(R Z5862 u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 Z2941 121),Z7071,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z750 79),Z4392,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5417 u127 127),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2461,Z6158,Z2461,Z2461⟩,⟨Z3331,(R Z7467 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3620,(R Z7811 u64 64),(R u68 Z160 68)⟩,⟨(R u53 Z1041 53),Z4641,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1919,Z5696,Z1919,Z1919⟩,⟨Z2696,Z6501,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z365 68),Z3789,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u87 Z1215 87),(R Z5087 u127 127),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2056,(R (R Z5783 u106 106) u124 124),Z2056,Z2056⟩,⟨(R u53 Z2820 53),Z6740,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4168,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u32 Z1405 32),(R Z5339 u127 127),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2261,Z5970,Z2261,Z2261⟩,⟨(R u121 (R u107 Z3039 107) 121),(R Z7144 u64 64),(R u121 (R u107 Z3039 107) 121),(R u121 (R u107 Z3039 107) 121)⟩⟩,⟨⟨(R u79 Z793 79),Z4414,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1723,Z5538,Z1723,Z1723⟩,⟨(R u110 Z2495 110),Z6242,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3384,(R Z7538 u64 64),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3446,Z7662,(R u1 Z14 1)⟩,⟨Z882,(R Z4511 u127 127),Z882,Z882⟩,⟨(R Z1791 u43 43),Z5567,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2582 u58 58),Z6314,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u1 Z187 1),Z3679,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1104,Z4676,Z1104,Z1104⟩,⟨Z1963,Z5726,Z1963,Z1963⟩,⟨(R u53 Z2734 53),(R Z6550 u30 30),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3835,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,Z5140,Z1302,Z1302⟩,⟨(R u57 Z2091 57),(R Z5831 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2901,(R Z6873 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z690 78),(R Z4275 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1478,(R (R Z5379 u106 106) u124 124),Z1478,Z1478⟩,⟨(R u110 (R u78 Z2378 78) 110),Z6042,(R u110 (R u78 Z2378 78) 110),(R u110 (R u78 Z2378 78) 110)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7291 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3506,Z7700,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z944 87),(R Z4563 u106 106),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u4 Z1837 4),(R (R Z5585 u124 124) u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2635,Z6382,Z2635,Z2635⟩⟩,⟨⟨Z251,Z3727,Z251,Z251⟩,⟨(R u87 Z1156 87),(R Z4707 u127 127),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2007,(R Z5747 u124 124),Z2007,Z2007⟩,⟨(R u117 Z2752 117),Z6618,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3876,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1334,Z5168,Z1334,Z1334⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5849 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z2928 57),(R (R Z7000 u30 30) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z738 79),Z4306,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R Z1548 u96 96),Z5404,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u107 Z2428 107),Z6110,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u127 127),Z7412,(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R (R Z3312 u96 96) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3575,(R (R Z7758 u30 30) u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4583 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1885 53),Z5681,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2674,Z6462,Z2674,Z2674⟩⟩,⟨⟨Z334,Z3759,Z334,Z334⟩,⟨(R u87 Z1181 87),(R Z4729 u127 127),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2034,(R (R Z5771 u106 106) u124 124),Z2034,Z2034⟩,⟨(R u117 Z2784 117),Z6682,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4136,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u27 Z1362 27),Z5188,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2237 107),(R Z5866 u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u121 Z2945 121),Z7087,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z754 79),Z4396,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1659,Z5525,Z1659,Z1659⟩,⟨(R (R Z2477 u46 46) u64 64),Z6174,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3351,(R Z7487 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3632,(R Z7826 u64 64),(R u68 Z164 68)⟩,⟨(R u117 Z1056 117),(R Z4647 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1936,Z5700,Z1936,Z1936⟩,⟨(R Z2714 u124 124),Z6513,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u68 Z372 68),Z3797,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1234 u96 96),Z5107,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2062,(R (R (R Z5787 u106 106) u124 124) u127 127),Z2062,Z2062⟩,⟨(R u117 Z2844 117),Z6787,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z635 78),Z4175,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1413 32),Z5357,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u107 Z2273 107),Z5985,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7171 u64 64),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4418 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1735,(R Z5543 u106 106),Z1735,Z1735⟩,⟨Z2499,(R Z6253 u30 30),Z2499,Z2499⟩,⟨Z3390,(R Z7556 u64 64),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3472,(R Z7677 u64 64),(R u65 Z22 65)⟩,⟨Z895,Z4528,Z895,Z895⟩,⟨(R u107 Z1805 107),(R Z5571 u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2601,Z6330,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z208 65),Z3690,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1115,Z4685,Z1115,Z1115⟩,⟨(R u110 Z1968 110),Z5730,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u117 Z2738 117),(R Z6562 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z456,Z3854,Z456,Z456⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5147 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5835 u124 124),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2905,(R Z6900 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z4287,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1498,Z5391,Z1498,Z1498⟩,⟨(R u110 (R u78 Z2389 78) 110),Z6058,(R u110 (R u78 Z2389 78) 110),(R u110 (R u78 Z2389 78) 110)⟩,⟨Z3199,(R Z7343 u30 30),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3530,Z7710,(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,(R Z4568 u106 106),Z970,Z970⟩,⟨(R u68 Z1853 68),Z5657,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2660,(R Z6409 u30 30),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z274 78),Z3733,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u87 Z1161 87),(R Z4717 u127 127),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2012,(R (R Z5751 u124 124) u127 127),Z2012,Z2012⟩,⟨(R u53 Z2756 53),Z6634,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3880,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1338,Z5172,Z1338,Z1338⟩,⟨(R u107 Z2220 107),Z5853,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z2932 121),(R Z7026 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4374,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z5409 u124 124),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R u107 (R u79 Z2434 79) 107),Z6125,(R u107 (R u79 Z2434 79) 107),(R u107 (R u79 Z2434 79) 107)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7428,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3594,(R (R Z7768 u30 30) u64 64),(R u4 Z149 4)⟩,⟨(R u68 Z1010 68),(R (R Z4587 u106 106) u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1903 117),(R Z5686 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2681,(R Z6489 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z341 4),Z3775,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1196 32),Z5074,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2042,(R Z5775 u106 106),Z2042,Z2042⟩,⟨(R u117 Z2788 117),(R Z6706 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z618,(R Z4149 u106 106),Z618,Z618⟩,⟨(R u27 Z1366 27),(R Z5192 u127 127),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u107 Z2241 107),(R (R Z5870 u124 124) u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7117 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z758,Z4402,Z758,Z758⟩,⟨(R u65 Z1692 65),(R Z5529 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u110 Z2483 110),(R Z6193 u30 30),(R u110 Z2483 110),(R u110 Z2483 110)⟩,⟨Z3357,(R Z7511 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3639,(R Z7841 u64 64),(R u68 Z168 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4658,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z1946 u46 46),(R Z5704 u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2718 u124 124),(R Z6530 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z379 68),Z3803,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1245 57),(R Z5112 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2068,Z5819,Z2068,Z2068⟩,⟨Z2865,Z6823,Z2865,Z2865⟩⟩,⟨⟨(R u79 Z641 79),Z4184,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5363 u106 106),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2308,Z5994,Z2308,Z2308⟩,⟨(R (R Z3078 u58 58) u64 64),(R Z7201 u64 64),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4476 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,(R Z5547 u106 106),Z1750,Z1750⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6270,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3417,(R Z7587 u64 64),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R Z7689 u30 30),(R u65 Z27 65)⟩,⟨Z911,Z4540,Z911,Z911⟩,⟨(R u4 Z1822 4),Z5577,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2608,Z6350,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z219 65),Z3707,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1119,Z4693,Z1119,Z1119⟩,⟨Z1984,(R Z5737 u127 127),Z1984,Z1984⟩,⟨(R u117 Z2742 117),(R (R Z6568 u30 30) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z465 u14 14),Z3861,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1319,(R Z5152 u106 106),Z1319,Z1319⟩,⟨(R u121 Z2128 121),Z5839,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2909,(R Z6945 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4296,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1533,Z5395,Z1533,Z1533⟩,⟨Z2401,Z6074,Z2401,Z2401⟩,⟨Z3206,(R (R Z7361 u30 30) u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z88,Z3550,Z7720,Z88⟩,⟨(R u4 Z980 4),(R Z4574 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1860 68),(R Z5662 u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2665,Z6426,Z2665,Z2665⟩⟩,⟨⟨(R Z303 u15 15),Z3739,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u87 Z1165 87),(R Z4721 u124 124),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2025,(R Z5763 u106 106),Z2025,Z2025⟩,⟨(R u53 Z2760 53),Z6654,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3884,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u27 Z1346 27),Z5178,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R u107 Z2224 107),(R Z5857 u124 124),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 Z2937 121),Z7038,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4381 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u32 Z1612 32),Z5413,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u79 Z2442 79),Z6138,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3321,Z7442,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3614,(R Z7795 u64 64),(R u4 Z155 4)⟩,⟨(R u68 Z1016 68),Z4629,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1911 117),(R Z5692 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2690,(R Z6493 u30 30),Z2690,Z2690⟩⟩,⟨⟨(R u4 Z351 4),Z3782,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1205 u23 23),Z5081,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2047,(R Z5779 u106 106),Z2047,Z2047⟩,⟨(R u53 Z2808 53),Z6725,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4158,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u27 Z1398 27),Z5332,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2255,Z5954,Z2255,Z2255⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7123,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4408,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1712,Z5534,Z1712,Z1712⟩,⟨(R u110 Z2491 110),Z6214,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3375,Z7517,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3645,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1076,Z4665,Z1076,Z1076⟩,⟨(R Z1950 u46 46),(R Z5709 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2724 53),(R Z6534 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3826,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),(R Z5128 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2077,Z5823,Z2077,Z2077⟩,⟨(R Z2883 u64 64),Z6831,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4188 u127 127),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1461,(R Z5370 u124 124),Z1461,Z1461⟩,⟨(R Z2320 u46 46),Z6010,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7237 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z859,Z4496,Z859,Z859⟩,⟨(R Z1763 u106 106),Z5559,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6292 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3424,(R Z7611 u64 64),Z3424,Z3424⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39439 ok39439)
