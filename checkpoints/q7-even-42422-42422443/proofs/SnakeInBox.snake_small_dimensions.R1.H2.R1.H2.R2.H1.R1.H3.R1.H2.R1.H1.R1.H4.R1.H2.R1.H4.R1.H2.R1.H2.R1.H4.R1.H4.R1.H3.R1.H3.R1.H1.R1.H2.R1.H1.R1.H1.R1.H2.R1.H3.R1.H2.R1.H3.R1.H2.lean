import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s31905 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441021) (lf 114360350015526) (lf 155653)) (node (lf 29140078338083) (lf 9298086841542593069086) (lf 29140078338083) (lf 29140078338083)) (node (lf 12249124497688531337228) (lf 9298122896727891165262) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389501005) (lf 990888684574605326) (lf 8389501005) (lf 8389501005))) (node (node (lf 9597722763) (lf 139647037456428) (lf 13959299134) (lf 9597722763)) (node (lf 90673421184014633310388236) (lf 1144027563506122796) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1008921229322158224) (lf 1022401787874983958) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986798679) (lf 990895282047123476) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 963872583899070522) (lf 10403094675) (lf 10403094675)) (node (lf 1515673) (lf 9371981913024715604014) (lf 1515673) (lf 1515673)) (node (lf 23220338762) (lf 1802339) (lf 23220338762) (lf 23220338762)) (node (lf 3162391) (lf 14765178902) (lf 3162391) (lf 3162391))) (node (node (lf 4093911067) (lf 1144039658134208517) (lf 4093911067) (lf 4093911067)) (node (lf 125907840311491) (lf 1144027563506122806) (lf 125907840311491) (lf 125907840311491)) (node (lf 1062977070778040484) (lf 828739301411323916) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3539277) (lf 7969822190140798730272) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1204363) (lf 783713199668314117) (lf 108863462883376) (lf 1204363)) (node (lf 127005338443943) (lf 95661135872044) (lf 127005338443943) (lf 127005338443943)) (node (lf 8707854109071898132620) (lf 9298194958719975735382) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735087) (lf 7674728318260832927758) (lf 8523735087) (lf 8523735087))) (node (node (lf 112159649513604) (lf 1135002771930857477) (lf 14899789894) (lf 112159649513604)) (node (lf 97318524477583) (lf 837765192095268910) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832836757) (lf 16845586458) (lf 14832836757) (lf 14832836757)) (node (lf 135255501242552) (lf 14899380244) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 84023517546404981246148614) (lf 963882479503720524) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126002723126591642) (lf 1035930175722176564) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140202699579599) (lf 6493920523659648335884) (lf 140202699579599) (lf 140202699579599)) (node (lf 3277089) (lf 6936714446720102334490) (lf 3277089) (lf 3277089))) (node (node (lf 34636831121431) (lf 1035914782559272990) (lf 34636831121431) (lf 34636831121431)) (node (lf 118211393151171) (lf 7896125300132025040954) (lf 118211393151171) (lf 118211393151171)) (node (lf 8781695141208057757862) (lf 108861046964236) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391835) (lf 990900780410650656) (lf 3391835) (lf 3391835)))) (node (node (node (lf 188423) (lf 1035914784774340638) (lf 999907981276004408) (lf 188423)) (node (lf 7046832169) (lf 126450682724396) (lf 7046832169) (lf 7046832169)) (node (lf 122609439695047) (lf 1130488178260787212) (lf 122609439695047) (lf 122609439695047)) (node (lf 1657385143260282928) (lf 7674539170375017906196) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 6420178585566483398790) (lf 123154228576308) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3691421747) (lf 1144009971319881774) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881991) (lf 936845486160740400) (lf 122610110881991) (lf 122610110881991)) (node (lf 2089087) (lf 6936714444521079078934) (lf 2089087) (lf 2089087))) (node (node (lf 5972893717) (lf 1026933973664432206) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705591) (lf 1035945568885194804) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025212121) (lf 6125012663782550487052) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424565) (lf 891797393312825370) (lf 3424565) (lf 3424565))) (node (node (lf 122606218076303) (lf 927828389891833886) (lf 122606218076303) (lf 122606218076303)) (node (lf 7047028805) (lf 9371909862027747311674) (lf 7047028805) (lf 7047028805)) (node (lf 893003) (lf 5682272792713718054926) (lf 893003) (lf 893003)) (node (lf 3359079) (lf 7674674287159932289060) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1646727) (lf 102263507337260) (lf 108864268189756) (lf 1646727)) (node (lf 3020251147) (lf 1026922976333217836) (lf 3020251147) (lf 3020251147)) (node (lf 6510223439) (lf 936826794463068174) (lf 6510223439) (lf 6510223439)) (node (lf 2023635) (lf 87970862596116) (lf 2023635) (lf 2023635))) (node (node (lf 9731956877) (lf 117653515976709) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930791) (lf 7896134300734210031662) (lf 34638441930791) (lf 34638441930791)) (node (lf 1549291054346977352) (lf 1859646) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3326211) (lf 999902481436082198) (lf 3326211) (lf 3326211))) (node (node (lf 3959676955) (lf 1135024762163740679) (lf 3959676955) (lf 3959676955)) (node (lf 12349472928) (lf 1026922976333217846) (lf 12349472928) (lf 12349472928)) (node (lf 827491) (lf 7969714092754625363980) (lf 827491) (lf 827491)) (node (lf 3309887) (lf 122060555894810) (lf 3309887) (lf 3309887))) (node (node (lf 10805829777) (lf 7600896314765679738910) (lf 10805829777) (lf 10805829777)) (node (lf 630859) (lf 8265105227498765598796) (lf 630859) (lf 630859)) (node (lf 1958091) (lf 720654009865863182) (lf 1958091) (lf 1958091)) (node (lf 3482023) (lf 7674638259462424887334) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286731) (lf 3359103) (lf 127554489745446) (lf 286731)) (node (lf 88255274414891845003001860) (lf 8486466131094915432478) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121510062301381) (lf 9371954909019137376334) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676941) (lf 7674674275065304383502) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403045515) (lf 837765192095219717) (lf 1802302) (lf 10403045515)) (node (lf 1433647) (lf 1135024762163740716) (lf 1433647) (lf 1433647)) (node (lf 680003) (lf 1044959918186889238) (lf 680003) (lf 680003)) (node (lf 2023655) (lf 936830091722735636) (lf 2023655) (lf 2023655))) (node (node (lf 12013723795) (lf 1035930177802911802) (lf 12013723795) (lf 12013723795)) (node (lf 11584834534455804051498) (lf 113254932594740) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 190221015138330) (lf 2056414) (lf 190221015138330) (lf 190221015138330)) (node (lf 3293463) (lf 6125039693076896153626) (lf 3293463) (lf 3293463))) (node (node (lf 2214764557) (lf 1144040757645852677) (lf 2214764557) (lf 2214764557)) (node (lf 15369576645) (lf 1135024762163740726) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 846753699920838668) (lf 1892455) (lf 1892455)) (node (lf 3457359) (lf 990895282852429856) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597587) (lf 86870478716958) (lf 14765391920) (lf 1597587)) (node (lf 1035920284480454790) (lf 963865983540641836) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535523106831) (lf 9298185957018279116896) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 14899331086) (lf 16040911023) (lf 16040911023))) (node (node (lf 81604190059559036492267526) (lf 1144009971790233646) (lf 14899871824) (lf 81604190059559036492267526)) (node (lf 1071953480082866342) (lf 1008901980485484590) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 120960776290452) (lf 15235022880) (lf 120960776290452) (lf 120960776290452)) (node (lf 2056379) (lf 693636810148102166) (lf 2056379) (lf 2056379))) (node (node (lf 711652314142883974) (lf 1026932874152804428) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 68723570860085) (lf 963882476215304244) (lf 68723570860085) (lf 68723570860085)) (node (lf 1144037465621446862) (lf 7674512144379207122956) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3309863) (lf 6789149501329412243482) (lf 3309863) (lf 3309863))) (node (node (lf 34636696870927) (lf 783713200205316126) (lf 34636696870927) (lf 34636696870927)) (node (lf 7896134315035445444742) (lf 9298077849736501100602) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047274597) (lf 118756651761676) (lf 7047274597) (lf 7047274597)) (node (lf 3539291) (lf 990906277968871456) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1237127) (lf 1134993976576671774) (lf 118759604551736) (lf 1237127)) (node (lf 12416524455) (lf 112155286749228) (lf 12416524455) (lf 12416524455)) (node (lf 122609439662223) (lf 1022420478901846028) (lf 122609439662223) (lf 122609439662223)) (node (lf 958563) (lf 84672327663636) (lf 958563) (lf 958563))) (node (node (lf 7600842271574514024582) (lf 126450682724357) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12550824083) (lf 8264979110216524578862) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631495) (lf 1022424879901212728) (lf 122609976631495) (lf 122609976631495)) (node (lf 210015244632126) (lf 7674593214670058078230) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 10268893333) (lf 1135020364721520718) (lf 10268893333) (lf 10268893333)) (node (lf 34638307647519) (lf 1035951066443415604) (lf 34638307647519) (lf 34638307647519)) (node (lf 123710025179297) (lf 693631312589963276) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424567) (lf 122056125956122) (lf 3424567) (lf 3424567))) (node (node (lf 999887088878043286) (lf 1134993975837884446) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 13490512069) (lf 9371954898024021098554) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 675618013592076302) (lf 909355) (lf 909355)) (node (lf 3506535) (lf 103365099356196) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1646725) (lf 112155286667271) (lf 122060556173372) (lf 1646725)) (node (lf 12550791339) (lf 927853678659469356) (lf 12550791339) (lf 12550791339)) (node (lf 6510223377) (lf 1022401787740766228) (lf 6510223377) (lf 6510223377)) (node (lf 2056371) (lf 90169885884436) (lf 2056371) (lf 2056371))) (node (node (lf 10805715085) (lf 125353251864630) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 9298086850338686091310) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549291054346862616) (lf 1022431477910601798) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3178761) (lf 122055857520662) (lf 3178761) (lf 3178761))) (node (node (lf 483355) (lf 1144031961552699399) (lf 483355) (lf 483355)) (node (lf 5570601027) (lf 927853678659469366) (lf 5570601027) (lf 5570601027)) (node (lf 1859779) (lf 6789140486433576091660) (lf 1859779) (lf 1859779)) (node (lf 3227973) (lf 6493992592248802672672) (lf 3227973) (lf 3227973))) (node (node (lf 15100813457) (lf 9297996769550045495326) (lf 15100813457) (lf 15100813457)) (node (lf 13758980291) (lf 9371909871923351961676) (lf 13758980291) (lf 13758980291)) (node (lf 2056395) (lf 999887087736193038) (lf 2056395) (lf 2056395)) (node (lf 3391859) (lf 101166210285606) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 103365904662576) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 9298167906335885885470) (lf 125355399856260) (lf 125355399856260)) (node (lf 121510062301325) (lf 9371981930616901648462) (lf 121510062301325) (lf 121510062301325)) (node (lf 909415) (lf 999902480899211278) (lf 909415) (lf 909415))) (node (node (lf 13624369291) (lf 927837185984806917) (lf 114362363281476) (lf 13624369291)) (node (lf 26941189316623) (lf 1135030259721961516) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728659) (lf 1022420479841370138) (lf 1728659) (lf 1728659)) (node (lf 16577781975) (lf 9932619796) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 1135009369739460666) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584834533905444192282) (lf 126450682740788) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16980353229) (lf 6493893502061884063756) (lf 16980353229) (lf 16980353229)) (node (lf 3440925) (lf 720660606935629850) (lf 3440925) (lf 3440925))) (node (node (lf 1279055281669750804) (lf 783713199668428830) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 56630687899719) (lf 1135030259721961526) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563297027211302) (lf 891789696731430924) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424599) (lf 972865486348337184) (lf 3424599) (lf 3424599)))) (node (node (node (lf 172037) (lf 918821194462494750) (lf 990895284463042616) (lf 172037)) (node (lf 2751782949) (lf 1144009971319816236) (lf 2751782949) (lf 2751782949)) (node (lf 12322920480632667160590) (lf 9372081019704308629600) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1144045712428351662) (lf 7674521155976508391444) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 87420906365067) (lf 102263507337268) (lf 1818844) (lf 87420906365067)) (node (lf 1071952929991475342) (lf 837765192095285294) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761367) (lf 1022431475628900388) (lf 1761367) (lf 1761367)) (node (lf 208915598835772) (lf 6051252714582900473878) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 963857191810515078) (lf 1135019265209892940) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074925) (lf 1135019264605519924) (lf 4094074925) (lf 4094074925)) (node (lf 9371954918370892693662) (lf 81373255860236) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3457325) (lf 828746997992718362) (lf 3457325) (lf 3457325))) (node (node (lf 88521357615255) (lf 7895990176750040891422) (lf 88521357615255) (lf 88521357615255)) (node (lf 8486466157489704943750) (lf 8412643141396086767674) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257893) (lf 127552744914956) (lf 15638257893) (lf 15638257893)) (node (lf 3473761) (lf 14765260832) (lf 3473761) (lf 3473761)))) (node (node (node (lf 204805) (lf 1144001175831429150) (lf 936852081955291196) (lf 204805)) (node (lf 15637749925) (lf 125351036895276) (lf 15637749925) (lf 15637749925)) (node (lf 8781587041621250719886) (lf 1022435872064864268) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974931) (lf 6789122476433113088020) (lf 974931) (lf 974931))) (node (node (lf 3288473615) (lf 139646432870405) (lf 3288473615) (lf 3288473615)) (node (lf 31339638464533) (lf 9371783754641110941742) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 1130522266342981692) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204511772894) (lf 7674638250666331865110) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 10805780629) (lf 1144027564110495822) (lf 10805780629) (lf 10805780629)) (node (lf 11732412989545260630046) (lf 1144039658134208564) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123709890896033) (lf 84671790792716) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277113) (lf 107762474844186) (lf 3277113) (lf 3277113))) (node (node (lf 1318945) (lf 927828389891850270) (lf 1318945) (lf 1318945)) (node (lf 14027399365) (lf 9371981919621785370682) (lf 14027399365) (lf 14027399365)) (node (lf 13355938164704931299370) (lf 999881590177972238) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3457387) (lf 108862657576996) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1384601) (lf 123151745122309) (lf 14899707964) (lf 1384601)) (node (lf 837765199679471754) (lf 1035940071326973996) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123709085573321) (lf 1022413882368851988) (lf 123709085573321) (lf 123709085573321)) (node (lf 1126035161941164210) (lf 91269397528596) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14027071633) (lf 139646432886789) (lf 14027071633) (lf 14027071633)) (node (lf 1515577) (lf 9298122879135705120814) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 124809469624400) (lf 14564384921) (lf 14564384921)) (node (lf 3293449) (lf 7674737329858134196246) (lf 3293449) (lf 3293449))) (node (node (lf 837756402512576650) (lf 1135030260326170720) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14161600707) (lf 1035940071326974006) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 7674584201973245181964) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211591) (lf 90170691190816) (lf 3211591) (lf 3211591))) (node (node (lf 11208532131) (lf 8265060166213724373022) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 9371954907919625748556) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 8560027918612425900046) (lf 1941613) (lf 1941613)) (node (lf 3539315) (lf 120957419634726) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1597573) (lf 138547525812229) (lf 11811668016) (lf 1597573)) (node (lf 56628540137507) (lf 9298194927933650157598) (lf 56628540137507) (lf 56628540137507)) (node (lf 130306960629901) (lf 9298167937122211463254) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735143) (lf 120955809021966) (lf 8523735143) (lf 8523735143))) (node (node (lf 5167521805) (lf 1008901983103090734) (lf 114362497499206) (lf 5167521805)) (node (lf 91277957943850287122169870) (lf 1144039658134208556) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564352197) (lf 1022431474957811738) (lf 14564352197) (lf 14564352197)) (node (lf 15638143161) (lf 114359142055956) (lf 15638143161) (lf 15638143161))) (node (node (lf 1237015) (lf 927853682484691020) (lf 1237015) (lf 1237015)) (node (lf 1126003273486450858) (lf 927843783054671924) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123710025162911) (lf 999877191997177868) (lf 123710025162911) (lf 123710025162911)) (node (lf 3408159) (lf 7969714100451206758426) (lf 3408159) (lf 3408159))) (node (node (lf 18144022454295) (lf 918821190502809630) (lf 18144022454295) (lf 18144022454295)) (node (lf 98531217821732469624815622) (lf 1144039658134208566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608413863) (lf 122055186432012) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227993) (lf 999906880153747488) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1220741) (lf 963857190736281630) (lf 122058139222072) (lf 1220741)) (node (lf 3288670245) (lf 113254932578348) (lf 3288670245) (lf 3288670245)) (node (lf 131405666967751) (lf 9372081023002843512934) (lf 131405666967751) (lf 131405666967751)) (node (lf 7047094321) (lf 6493947549655459119124) (lf 7047094321) (lf 7047094321))) (node (node (lf 113811198713999) (lf 113258623778868) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879702697) (lf 1008901980485500974) (lf 11879702697) (lf 11879702697)) (node (lf 47834326425623) (lf 936839988602601510) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105000063196) (lf 7674566193072293806102) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 3825410071) (lf 963883579015348302) (lf 3825410071) (lf 3825410071)) (node (lf 16980091067) (lf 1035941170838618164) (lf 16980091067) (lf 16980091067)) (node (lf 193520556769360) (lf 675616914080448524) (lf 193520556769360) (lf 193520556769360)) (node (lf 3457327) (lf 846761396502233114) (lf 3457327) (lf 3457327))) (node (node (lf 122606352326807) (lf 9371729702649489375262) (lf 122606352326807) (lf 122606352326807)) (node (lf 5973286983) (lf 8265105217603160948794) (lf 5973286983) (lf 5973286983)) (node (lf 15638241449) (lf 7305577264003856629774) (lf 15638241449) (lf 15638241449)) (node (lf 3391845) (lf 7674593222366639472676) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79791760605869320014184452) (lf 8925904940) (lf 12616974396) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 918836583665713196) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1022398488803180558) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 7674566191972782178324) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 112155286749189) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337380) (lf 8412634127599762243630) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061472918) (lf 114355853721662) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195139) (lf 999900282412793878) (lf 3195139) (lf 3195139))) (node (node (lf 14563942553) (lf 1026938371710943318) (lf 14563942553) (lf 14563942553)) (node (lf 12416589985) (lf 918836583665713206) (lf 12416589985) (lf 12416589985)) (node (lf 1013431976714764448) (lf 6789122472035066576908) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440955) (lf 8560226083593100328986) (lf 3440955) (lf 3440955))) (node (node (lf 6509830169) (lf 1035914782559354910) (lf 6509830169) (lf 6509830169)) (node (lf 15638077641) (lf 8412643151291691417676) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 990876589946519566) (lf 1941707) (lf 1941707)) (node (lf 3375473) (lf 14765293604) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1138699) (lf 138546786959365) (lf 122059078811710) (lf 1138699)) (node (lf 33538393350157) (lf 1008919572671741996) (lf 33538393350157) (lf 33538393350157)) (node (lf 1008921229322191048) (lf 1022435872601735188) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023543) (lf 828743699457835028) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 918836583665713159) (lf 1543675923) (lf 1543675923)) (node (lf 11511025036863824265240) (lf 9371954891426951331886) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1777865) (lf 1044959922616074328) (lf 1777865) (lf 1777865)) (node (lf 3260687) (lf 999913476552523798) (lf 3260687) (lf 3260687))) (node (node (lf 102264984453258) (lf 1035953265466703877) (lf 102264984453258) (lf 102264984453258)) (node (lf 11953940559313576148996) (lf 1008919572671742006) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130307766132933) (lf 7674593209172499939340) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391821) (lf 91270202834976) (lf 3391821) (lf 3391821))) (node (node (lf 12013854883) (lf 9371864810638310735902) (lf 12013854883) (lf 12013854883)) (node (lf 12249124497688531386436) (lf 9371981929517390020684) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 892973) (lf 8560036925811680657422) (lf 892973) (lf 892973)) (node (lf 3219847) (lf 7674737338654227218470) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 122060555993126) (lf 548869)) (node (lf 55528357404707) (lf 9371873817837565493278) (lf 55528357404707) (lf 55528357404707)) (node (lf 121510062301387) (lf 9371909873022863589454) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389500973) (lf 999895883829346318) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403029131) (lf 95666437521454) (lf 122060286918718) (lf 10403029131)) (node (lf 90673421238059478307651596) (lf 1008923970718318636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1008921229187940496) (lf 1130506870629826582) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986798647) (lf 999902481301864468) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 1008908580172857402) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 9372080992216517935150) (lf 1531963) (lf 1531963)) (node (lf 23220338714) (lf 1859804) (lf 23220338714) (lf 23220338714)) (node (lf 3211543) (lf 14899396630) (lf 3211543) (lf 3211543))) (node (node (lf 1812111373) (lf 1144039658604183652) (lf 1812111373) (lf 1812111373)) (node (lf 15369543875) (lf 1008923970718318646) (lf 15369543875) (lf 15369543875)) (node (lf 8707908163813707907236) (lf 7674674273965792755724) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3359055) (lf 999900283083882528) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1335435) (lf 783713205641134110) (lf 999913478297354288) (lf 1335435)) (node (lf 127005338427555) (lf 837765192095219756) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707854107422429315212) (lf 9371981935014948159574) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449731119) (lf 114358739402766) (lf 7449731119) (lf 7449731119))) (node (node (lf 112159850864772) (lf 1135002772535476270) (lf 118761215164496) (lf 112159850864772)) (node (lf 131403519221927) (lf 918829986595897390) (lf 131403519221927) (lf 131403519221927)) (node (lf 14564237461) (lf 1022420480244023328) (lf 14564237461) (lf 14564237461)) (node (lf 15571026104) (lf 127553281785876) (lf 15571026104) (lf 15571026104))) (node (node (lf 84023517546408279848181766) (lf 1008918475643289676) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1548349) (lf 1135009369000722484) (lf 1548349) (lf 1548349)) (node (lf 122609976598687) (lf 6789068428839538032652) (lf 122609976598687) (lf 122609976598687)) (node (lf 3195173) (lf 738675005445144602) (lf 3195173) (lf 3195173))) (node (node (lf 34636831121423) (lf 1134993975837818910) (lf 34636831121423) (lf 34636831121423)) (node (lf 127007486173379) (lf 8265060181606887161914) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076843046387410583718) (lf 990906276626694156) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440987) (lf 999907979665391648) (lf 3440987) (lf 3440987)))) (node (node (node (lf 319495) (lf 1134993975837704197) (lf 999913478834225208) (lf 319495)) (node (lf 7046897705) (lf 138546787024940) (lf 7046897705) (lf 7046897705)) (node (lf 113813078204559) (lf 1022405085738827788) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657385142991847472) (lf 990876590349172756) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 7600770206283894702214) (lf 123154362794036) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3959857203) (lf 7527109347266800336942) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881943) (lf 1022431476434206768) (lf 122610110881943) (lf 122610110881943)) (node (lf 210015244697710) (lf 7674584207470803320854) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 3825475609) (lf 1035941170838618117) (lf 3825475609) (lf 3825475609)) (node (lf 34638576082975) (lf 1135024762163740724) (lf 34638576082975) (lf 34638576082975)) (node (lf 123710025212113) (lf 6493947545257412608012) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473717) (lf 936833390257618970) (lf 3473717) (lf 3473717))) (node (node (lf 122606218043535) (lf 963857187447668766) (lf 122606218043535) (lf 122606218043535)) (node (lf 5973352521) (lf 8412724206189379584058) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 5903633721598635327502) (lf 892971) (lf 892971)) (node (lf 3408231) (lf 101166076067876) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1187973) (lf 102263641554988) (lf 990906279847919676) (lf 1187973)) (node (lf 3959808043) (lf 1035930175722176556) (lf 3959808043) (lf 3959808043)) (node (lf 5436465169) (lf 1022431474152505358) (lf 5436465169) (lf 5436465169)) (node (lf 2023603) (lf 6936714443421567451156) (lf 2023603) (lf 2023603))) (node (node (lf 10805715087) (lf 117656670355510) (lf 10805715087) (lf 10805715087)) (node (lf 34638441930775) (lf 8265069182209072152622) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691792317210438467608) (lf 2056254) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3416479) (lf 103364159832086) (lf 3416479) (lf 3416479))) (node (node (lf 253979) (lf 1135024762902249558) (lf 253979) (lf 253979)) (node (lf 103366442483872) (lf 1035930175722176566) (lf 103366442483872) (lf 103366442483872)) (node (lf 843875) (lf 990879888347234316) (lf 843875) (lf 843875)) (node (lf 3350935) (lf 14765211674) (lf 3350935) (lf 3350935))) (node (node (lf 123705863954577) (lf 8264979101420431556638) (lf 123705863954577) (lf 123705863954577)) (node (lf 647243) (lf 8412679180088710447180) (lf 647243) (lf 647243)) (node (lf 1958059) (lf 7674566188674247294990) (lf 1958059) (lf 1958059)) (node (lf 3506545) (lf 990888686185218086) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 548875) (lf 3383707) (lf 7674674293757002055728) (lf 548875)) (node (lf 92370051022980) (lf 9298122870339612098590) (lf 92370051022980) (lf 92370051022980)) (node (lf 130306155323589) (lf 9298185947122674466894) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484301) (lf 999900281875922958) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476787339) (lf 837765197128482862) (lf 1818686) (lf 11476787339)) (node (lf 26941189349415) (lf 1144031961552699436) (lf 26941189349415) (lf 26941189349415)) (node (lf 679955) (lf 16845553686) (lf 679955) (lf 679955)) (node (lf 2023639) (lf 972858889278570516) (lf 2023639) (lf 2023639))) (node (node (lf 14161207443) (lf 1035930177937129530) (lf 14161207443) (lf 14161207443)) (node (lf 11584834534455804051482) (lf 117653515976756) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101305037) (lf 15571116136) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 6493974574551758274586) (lf 3326231) (lf 3326231))) (node (node (lf 4093911061) (lf 1144052852273938437) (lf 4093911061) (lf 4093911061)) (node (lf 15369609413) (lf 1144031961552699446) (lf 15369609413) (lf 15369609413)) (node (lf 57731273252903) (lf 990895281510252556) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490127) (lf 999902482107170848) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1597603) (lf 86865042718725) (lf 14899609648) (lf 1597603)) (node (lf 1035923583082487942) (lf 1008901980485435436) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12322920481182758551622) (lf 9371972933313251541088) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114718415) (lf 5903633724897170210836) (lf 17114718415) (lf 17114718415))) (node (node (lf 81605370651179753903570950) (lf 1144009971319816199) (lf 127557308317776) (lf 81605370651179753903570950)) (node (lf 8781442908838841073806) (lf 1026916379263402030) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 118761350267028) (lf 16845635616) (lf 118761350267028) (lf 118761350267028)) (node (lf 2072701) (lf 990876590483390486) (lf 2072701) (lf 2072701))) (node (node (lf 7895918115861830975622) (lf 1035940071326973957) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094124077) (lf 1008918473160097844) (lf 4094124077) (lf 4094124077)) (node (lf 1008928926440472734) (lf 990873291277369356) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375405) (lf 747682204699901978) (lf 3375405) (lf 3375405))) (node (node (lf 34636696838159) (lf 6862972508620426952734) (lf 34636696838159) (lf 34636696838159)) (node (lf 8486430125394151096454) (lf 9371864826031473524794) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498665) (lf 122060555780108) (lf 57731273498665) (lf 57731273498665)) (node (lf 3318163) (lf 114359947362336) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 1144001175226662917) (lf 122060556140600) (lf 1368199)) (node (lf 15637749927) (lf 113254932594732) (lf 15637749927) (lf 15637749927)) (node (lf 131406606491791) (lf 1130506869958737932) (lf 131406606491791) (lf 131406606491791)) (node (lf 958547) (lf 6051252713483388846100) (lf 958547) (lf 958547))) (node (node (lf 1187857) (lf 126452763508788) (lf 1187857) (lf 1187857)) (node (lf 102266595197074) (lf 8412553062806469427246) (lf 102266595197074) (lf 102266595197074)) (node (lf 122609976631447) (lf 1022431476971077688) (lf 122609976631447) (lf 122609976631447)) (node (lf 1720444884563640382) (lf 999890386807996438) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805780631) (lf 1135020364855738446) (lf 10805780631) (lf 10805780631)) (node (lf 69823216672815) (lf 1135030259721961524) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025113761) (lf 7674539165976971395084) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473719) (lf 1044919782925123610) (lf 3473719) (lf 3473719))) (node (node (lf 999887088878043278) (lf 1144001175226843166) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 14027399367) (lf 9298185936127558189114) (lf 14027399367) (lf 14027399367)) (node (lf 811083) (lf 7305586271203111387150) (lf 811083) (lf 811083)) (node (lf 3309929) (lf 936838887815757860) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1253521) (lf 113254932512773) (lf 1044956072446328892) (lf 1253521)) (node (lf 11745452171) (lf 963882476215304236) (lf 11745452171) (lf 11745452171)) (node (lf 101553310987325458780586000) (lf 1130488178797658132) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 6789149498030877360148) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 138546787041285) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855654) (lf 9371873826633658515502) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272279) (lf 1044959921408114758) (lf 15101272279) (lf 15101272279)) (node (lf 3211529) (lf 10066837526) (lf 3211529) (lf 3211529))) (node (node (lf 3959676955) (lf 1144031962157006934) (lf 3959676955) (lf 3959676955)) (node (lf 13356277955) (lf 963882476215304246) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 6936714439023520940044) (lf 1859747) (lf 1859747)) (node (lf 3260741) (lf 6789140497428692369440) (lf 3260741) (lf 3260741))) (node (node (lf 1008894837821472912) (lf 9371783745845017919518) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13758980235) (lf 8412724216084984234060) (lf 13758980235) (lf 13758980235)) (node (lf 2056363) (lf 87970459942926) (lf 2056363) (lf 2056363)) (node (lf 3424627) (lf 846767993571999782) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 936845484885524528) (lf 1138821)) (node (lf 125355601207428) (lf 9371954882630858309662) (lf 125355601207428) (lf 125355601207428)) (node (lf 130306155323533) (lf 9372081009808703979598) (lf 130306155323533) (lf 130306155323533)) (node (lf 1040495) (lf 8560136005003482988558) (lf 1040495) (lf 1040495))) (node (node (lf 7453250302387237781643) (lf 927837189676056622) (lf 118760409858116) (lf 7453250302387237781643)) (node (lf 34637904994319) (lf 1144037459110920236) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134467) (lf 1130506870898262042) (lf 14430134467) (lf 14430134467)) (node (lf 16577798361) (lf 990899680093700116) (lf 16577798361) (lf 16577798361))) (node (node (lf 1220629) (lf 1144016568389681157) (lf 1220629) (lf 1220629)) (node (lf 103916399648939) (lf 138546787041332) (lf 103916399648939) (lf 103916399648939)) (node (lf 138553499295948) (lf 6936615359831718608908) (lf 138553499295948) (lf 138553499295948)) (node (lf 3473693) (lf 7231844337501482516506) (lf 3473693) (lf 3473693))) (node (node (lf 1279055281267048460) (lf 86864908615710) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 56630687948871) (lf 1144037459110920246) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777095) (lf 936825693676224524) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490135) (lf 120957016981536) (lf 3490135) (lf 3490135)))) (node (node (node (lf 303109) (lf 927828389891653637) (lf 999902483717783608) (lf 303109)) (node (lf 3288670247) (lf 3624304684) (lf 3288670247) (lf 3288670247)) (node (lf 114912858300615) (lf 9298194966416557129828) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449944145) (lf 82473304375316) (lf 7449944145) (lf 7449944145))) (node (node (lf 96216999387275) (lf 112155286732805) (lf 15571058792) (lf 96216999387275)) (node (lf 1450033) (lf 918829986595913774) (lf 1450033) (lf 1450033)) (node (lf 48934106587207) (lf 1044959919126413348) (lf 48934106587207) (lf 48934106587207)) (node (lf 208915598770236) (lf 6493974572352735019030) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 1253401) (lf 1144026463994478597) (lf 1253401) (lf 1253401)) (node (lf 68723570810925) (lf 1144026463994478644) (lf 68723570810925) (lf 68723570810925)) (node (lf 1144036915261587614) (lf 5903633720499123699724) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3506477) (lf 7674674281662374150170) (lf 3506477) (lf 3506477))) (node (node (lf 88521357615247) (lf 8264925058224903012382) (lf 88521357615247) (lf 88521357615247)) (node (lf 1646665) (lf 8486430117691059191866) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 5534689832924518449166) (lf 15638257865) (lf 15638257865)) (node (lf 3490145) (lf 14899478560) (lf 3490145) (lf 3490145)))) (node (node (node (lf 335877) (lf 95660598984709) (lf 120958896029756) (lf 335877)) (node (lf 12416589993) (lf 126450682740780) (lf 12416589993) (lf 12416589993)) (node (lf 8781650092566125297806) (lf 124809469067276) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974899) (lf 6936696429023057936404) (lf 974899) (lf 974899))) (node (node (lf 5435957263) (lf 139646903238708) (lf 5435957263) (lf 5435957263)) (node (lf 33538661720085) (lf 7600977388355065577518) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191327264458147414166) (lf 120958896332860) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204511707358) (lf 999895884366217238) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 12416393365) (lf 1008923973201428566) (lf 12416393365) (lf 12416393365)) (node (lf 12685090993) (lf 1135033558256894004) (lf 12685090993) (lf 12685090993)) (node (lf 123709622460577) (lf 6051252709085342334988) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309881) (lf 990900780007997466) (lf 3309881) (lf 3309881))) (node (node (lf 2214846489) (lf 963857187447685150) (lf 2214846489) (lf 2214846489)) (node (lf 14564270277) (lf 9372080998813587701818) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 82472901722126) (lf 1958125) (lf 1958125)) (node (lf 3506539) (lf 999913477492047908) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1646745) (lf 125351036813317) (lf 127555966140476) (lf 1646745)) (node (lf 26941055131661) (lf 1135019264605519916) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573265) (lf 1130506870495608852) (lf 123709085573265) (lf 123709085573265)) (node (lf 8389566565) (lf 792714902438805524) (lf 8389566565) (lf 8389566565))) (node (node (lf 14027202705) (lf 139646903238710) (lf 14027202705) (lf 14027202705)) (node (lf 31339772813353) (lf 9371909855430677545006) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272279) (lf 1044959922079203408) (lf 15101272279) (lf 15101272279)) (node (lf 3326217) (lf 990900779739562006) (lf 3326217) (lf 3326217))) (node (node (lf 86871821664394) (lf 1135030260460388448) (lf 86871821664394) (lf 86871821664394)) (node (lf 8338874188302428700867) (lf 1135019264605519926) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 999889286625263628) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260743) (lf 6789149504627947126816) (lf 3260743) (lf 3260743))) (node (node (lf 11476967587) (lf 8412634118803669221406) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 9298185946023162839116) (lf 42336231399437) (lf 42336231399437)) (node (lf 893029) (lf 747675607630135310) (lf 893029) (lf 893029)) (node (lf 3252619) (lf 122056931262502) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 139647037456389) (lf 7674728336952530599984) (lf 1138823)) (node (lf 56628540203047) (lf 9371981904228622581790) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854109071898132676) (lf 9371954913417183887446) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927759) (lf 122055320649742) (lf 7449927759) (lf 7449927759))) (node (node (lf 5167751181) (lf 1026916379263352837) (lf 118760544075846) (lf 5167751181)) (node (lf 91277957943849737030778894) (lf 1144040757645852716) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832787653) (lf 1022435873004388378) (lf 14832787653) (lf 14832787653)) (node (lf 16510681304) (lf 118757188632596) (lf 16510681304) (lf 16510681304))) (node (node (lf 47832447049751) (lf 963882476215304197) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126003273486450842) (lf 963872580610506804) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862863) (lf 5682263784414951669772) (lf 140202833862863) (lf 140202833862863)) (node (lf 3490079) (lf 990879889286758426) (lf 3490079) (lf 3490079))) (node (node (lf 18144022454287) (lf 927828389891768350) (lf 18144022454287) (lf 18144022454287)) (node (lf 98531217821735768226848774) (lf 1144040757645852726) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805189808295) (lf 9395748876) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277145) (lf 107762877497376) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1351813) (lf 1026907583170199557) (lf 12348538936) (lf 1351813)) (node (lf 3825541157) (lf 117653515960364) (lf 3825541157) (lf 3825541157)) (node (lf 114912858267791) (lf 1022398488668962828) (lf 114912858267791) (lf 114912858267791)) (node (lf 1657385143260479568) (lf 6789095454835348815892) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 113810124955787) (lf 117653515960325) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879702673) (lf 1026916379263418414) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419557713788998) (lf 1022431475763118118) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 139105000063164) (lf 990879889018322966) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 5972893719) (lf 1008919575154917454) (lf 5972893719) (lf 5972893719)) (node (lf 16912982202) (lf 1135020364117164084) (lf 16912982202) (lf 16912982202)) (node (lf 193520556769312) (lf 999881590043754508) (lf 193520556769312) (lf 193520556769312)) (node (lf 3309873) (lf 990895282449776666) (lf 3309873) (lf 3309873))) (node (node (lf 122606352326799) (lf 86865042898974) (lf 122606352326799) (lf 122606352326799)) (node (lf 7047028807) (lf 8412679170193105797178) (lf 7047028807) (lf 7047028807)) (node (lf 1049465172316979368) (lf 7674512145478718750734) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3424613) (lf 91270471270436) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1187975) (lf 3624239109) (lf 999906882032795708) (lf 1187975)) (node (lf 3154485291) (lf 927843783054671916) (lf 3154485291) (lf 3154485291)) (node (lf 53331750412365) (lf 1022401787338113038) (lf 53331750412365) (lf 53331750412365)) (node (lf 13651122103079349665842) (lf 7969714097152671875092) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3288604689) (lf 112159112134710) (lf 3288604689) (lf 3288604689)) (node (lf 93091568007182266614972436) (lf 8486421103894734667822) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798001593970114710) (lf 124808529051710) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227907) (lf 101165136543766) (lf 3227907) (lf 3227907))) (node (node (lf 14564139161) (lf 1035945568885194757) (lf 14564139161) (lf 14564139161)) (node (lf 12617973936) (lf 927843783054671926) (lf 12617973936) (lf 12617973936)) (node (lf 1013431976714698912) (lf 6936696424625011425292) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473723) (lf 114359544709146) (lf 3473723) (lf 3473723))) (node (node (lf 6509830161) (lf 1134993975837900830) (lf 6509830161) (lf 6509830161)) (node (lf 15638143177) (lf 8486430127586663841868) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 999883789201260558) (lf 1941675) (lf 1941675)) (node (lf 3408241) (lf 14899511332) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1006739467) (lf 138547391594540) (lf 120960238354494) (lf 1006739467)) (node (lf 33538124849165) (lf 1026933971449659436) (lf 33538124849165) (lf 33538124849165)) (node (lf 8265082710607389065360) (lf 124809469132820) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523800679) (lf 7969822183543728963604) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 918836587625283642) (lf 1812111379) (lf 1812111379)) (node (lf 1405154423445192728) (lf 9298185929530488422446) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1777817) (lf 15235481688) (lf 1777817) (lf 1777817)) (node (lf 3326223) (lf 114359276273686) (lf 3326223) (lf 3326223))) (node (node (lf 837756402512576650) (lf 1135032458745249797) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11953940561512800755716) (lf 1026933971449659446) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 130307766132901) (lf 792710504392294412) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440973) (lf 6789194540624220913696) (lf 3440973) (lf 3440973))) (node (node (lf 12013887651) (lf 7896134291938117009438) (lf 12013887651) (lf 12013887651)) (node (lf 12248998395249496195084) (lf 9372081008709192351820) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8389501029) (lf 91268994875406) (lf 8389501029) (lf 8389501029)) (node (lf 3375485) (lf 108862791794726) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 548871) (lf 3506557) (lf 14765309990) (lf 548871)) (node (lf 29140078370853) (lf 8265105202209998159902) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724082829) (lf 8486511193479468286030) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 8560081961807954444302) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476770955) (lf 95661135872005) (lf 14496235582) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 1026938369496236076) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728595) (lf 1022424877619511318) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 103364025614356) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 1026922976333217797) (lf 14161191059) (lf 14161191059)) (node (lf 34638710399003) (lf 102258474139700) (lf 34638710399003) (lf 34638710399003)) (node (lf 23220273178) (lf 2056412) (lf 23220273178) (lf 23220273178)) (node (lf 3227927) (lf 127553416003606) (lf 3227927) (lf 3227927))) (node (node (lf 4093861909) (lf 1144039658738401380) (lf 4093861909) (lf 4093861909)) (node (lf 13758963909) (lf 1026938369496236086) (lf 13758963909) (lf 13758963909)) (node (lf 1044961022799544484) (lf 999900281741705228) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3408207) (lf 101165807632416) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1597579) (lf 86864908500997) (lf 114361021104176) (lf 1597579)) (node (lf 783718705347707014) (lf 918829986595848236) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8707854109071898083468) (lf 9372081014206750490710) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 990910674807488526) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 1135002772669693998) (lf 122060556337232) (lf 1171471)) (node (lf 131403519221903) (lf 927837185984856110) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832672917) (lf 1130506871300915232) (lf 14832672917) (lf 14832672917)) (node (lf 2072827) (lf 5903651740395191353366) (lf 2072827) (lf 2072827))) (node (node (lf 118208171548823) (lf 1008918475777507404) (lf 118208171548823) (lf 118208171548823)) (node (lf 33539064504365) (lf 1144016568389681204) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699579551) (lf 6936642381429482881036) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227943) (lf 999889287564787738) (lf 3227943) (lf 3227943))) (node (node (lf 17044242358287) (lf 1144001175226777630) (lf 17044242358287) (lf 17044242358287)) (node (lf 127008023044291) (lf 8412634134196832010298) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 999913475881435148) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473755) (lf 108862389141536) (lf 3473755) (lf 3473755)))) (node (node (node (lf 581639) (lf 1134993976442454046) (lf 114361557975096) (lf 581639)) (node (lf 11342766245) (lf 139646432870444) (lf 11342766245) (lf 11342766245)) (node (lf 122609439694991) (lf 1022407284762116108) (lf 122609439694991) (lf 122609439694991)) (node (lf 1657384043480219696) (lf 999883789603913748) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 7600842263877932630150) (lf 125351036878853) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959873587) (lf 7600896323561772761134) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 11811971120) (lf 119311441649815) (lf 119311441649815)) (node (lf 1720444884563640382) (lf 999889287296352278) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5972959257) (lf 1035941172919189582) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705583) (lf 1144031961552699444) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025212065) (lf 6789095450437302304780) (lf 123710025212065) (lf 123710025212065)) (node (lf 3506485) (lf 972862187813453850) (lf 3506485) (lf 3506485))) (node (node (lf 720663361889681550) (lf 1008893184392462366) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 7047094345) (lf 8486511182484352008250) (lf 7047094345) (lf 7047094345)) (node (lf 909411) (lf 6124994650483552600078) (lf 909411) (lf 909411)) (node (lf 3424615) (lf 846766894060372004) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1253509) (lf 112155286667269) (lf 114361826410556) (lf 1253509)) (node (lf 3959775243) (lf 1135009369000722476) (lf 3959775243) (lf 3959775243)) (node (lf 6510223437) (lf 124809334865934) (lf 6510223437) (lf 6510223437)) (node (lf 2056419) (lf 738671706910261268) (lf 2056419) (lf 2056419))) (node (node (lf 11879456911) (lf 123154362794038) (lf 11879456911) (lf 11879456911)) (node (lf 31339772698647) (lf 8412643134799017001006) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549291054346977304) (lf 15235317828) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3514795) (lf 936831191234363414) (lf 3514795) (lf 3514795))) (node (node (lf 221203) (lf 1144031961552699397) (lf 221203) (lf 221203)) (node (lf 1597507) (lf 1135009369000722486) (lf 1597507) (lf 1597507)) (node (lf 1876195) (lf 999887087601975308) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 14899429402) (lf 3547567) (lf 3547567))) (node (node (lf 15100813471) (lf 8412553054010376405022) (lf 15100813471) (lf 15100813471)) (node (lf 614467) (lf 8486466156383682871372) (lf 614467) (lf 614467)) (node (lf 1859787) (lf 7969714093854136991758) (lf 1859787) (lf 1859787)) (node (lf 3539313) (lf 96768163708966) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 286739) (lf 3408255) (lf 101166881374256) (lf 286739)) (node (lf 1026913085091496068) (lf 9371909846634584522782) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114912724033677) (lf 9371972923417646891086) (lf 114912724033677) (lf 114912724033677)) (node (lf 138554371768524) (lf 8560117990604973473806) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 13624270987) (lf 837765192095219719) (lf 15570108478) (lf 13624270987)) (node (lf 26941189349391) (lf 1026943867054456876) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761491) (lf 1022405086678351898) (lf 1761491) (lf 1761491)) (node (lf 17114783975) (lf 120956211675156) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013756563) (lf 1135009369000722437) (lf 12013756563) (lf 12013756563)) (node (lf 11584834534455803985946) (lf 123151745204276) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 16980386013) (lf 5903597691702104670220) (lf 16980386013) (lf 16980386013)) (node (lf 3375389) (lf 6789122479731647971354) (lf 3375389) (lf 3375389))) (node (node (lf 4093911053) (lf 1144052852743716988) (lf 4093911053) (lf 4093911053)) (node (lf 8412634141899923931268) (lf 1026943867054456886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798918) (lf 999902480764993548) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178833) (lf 103364830920736) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7158066364012550996100) (lf 86870478733342) (lf 127555160834096) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 1026916379263352876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100949364581849158054887438) (lf 9298194964217533874272) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718383) (lf 6936651393026784149524) (lf 17114718383) (lf 17114718383))) (node (node (lf 81605370723237347941498886) (lf 8925921332) (lf 14765719640) (lf 81605370723237347941498886)) (node (lf 1071953480082866318) (lf 1135002771930906670) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 120960373522580) (lf 1022408385884373028) (lf 120960373522580) (lf 120960373522580)) (node (lf 208915598835820) (lf 999883789738131478) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 963853893275631750) (lf 1035940073407561804) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570860077) (lf 1026932871938015284) (lf 68723570860077) (lf 68723570860077)) (node (lf 1144037465621446814) (lf 999880490532110348) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3391789) (lf 792718200973688858) (lf 3391789) (lf 3391789))) (node (node (lf 10551816850933027127318) (lf 7527055295275178770462) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 8486466154191170060422) (lf 7896134307331279798330) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274537) (lf 14765096972) (lf 7047274537) (lf 7047274537)) (node (lf 3375457) (lf 118757993938976) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1630343) (lf 1144001175697211422) (lf 14765457464) (lf 1630343)) (node (lf 11879653541) (lf 117653515976748) (lf 11879653541) (lf 11879653541)) (node (lf 8781650092566125297862) (lf 124803965501452) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958515) (lf 6125039689778361270292) (lf 958515) (lf 958515))) (node (node (lf 1140973581) (lf 138546787024901) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286629) (lf 8486340039101441851438) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976533143) (lf 15235219512) (lf 122609976533143) (lf 122609976533143)) (node (lf 1148555360443678942) (lf 91269531746326) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12416393367) (lf 1144027563506122757) (lf 12416393367) (lf 12416393367)) (node (lf 69823216672799) (lf 1144037459110920244) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709890961617) (lf 990876589812301836) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178809) (lf 10335272986) (lf 3178809) (lf 3178809))) (node (node (lf 999887088878010510) (lf 837756396002263070) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 14564270279) (lf 9371972912422530613306) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 7674521152677973508110) (lf 811051) (lf 811051)) (node (lf 3359083) (lf 122056797044772) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1384593) (lf 113258623778860) (lf 14765490236) (lf 1384593)) (node (lf 12550758563) (lf 1008918473160097836) (lf 12550758563) (lf 12550758563)) (node (lf 123709085573325) (lf 1022405086275698708) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 747678906165018644) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 138547391594550) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855638) (lf 8265105211006091182126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384969) (lf 1022435876628267088) (lf 14564384969) (lf 14564384969)) (node (lf 3227913) (lf 7305793441184017317910) (lf 3227913) (lf 3227913))) (node (node (lf 102815008776339) (lf 1035951068658057312) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624713411) (lf 1008918473160097846) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 738667308863750156) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 6936714450018637217824) (lf 3342661) (lf 3342661))) (node (node (lf 1335331) (lf 7600977379558972555294) (lf 1335331) (lf 1335331)) (node (lf 13893198019) (lf 8486511192379956658252) (lf 13893198019) (lf 13893198019)) (node (lf 1663147) (lf 6936714440123032567822) (lf 1663147) (lf 1663147)) (node (lf 3473779) (lf 103365233573926) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 120958090723376) (lf 1204357)) (node (lf 1368103) (lf 9298185920734395400222) (lf 1368103) (lf 1368103)) (node (lf 130306960629957) (lf 8412724221582542372950) (lf 130306960629957) (lf 130306960629957)) (node (lf 909391) (lf 103363622961166) (lf 909391) (lf 909391))) (node (node (lf 1155085) (lf 963865983540641797) (lf 14765555780) (lf 1155085)) (node (lf 34637770711055) (lf 1035953265466703916) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 137999044558874) (lf 14430134419) (lf 14430134419)) (node (lf 16577798329) (lf 107762072190996) (lf 16577798329) (lf 16577798329))) (node (node (lf 10182836929063844724740) (lf 1144016568994218042) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916399648923) (lf 139646432886836) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025162959) (lf 639588117061419020) (lf 123710025162959) (lf 123710025162959)) (node (lf 3490077) (lf 7305631313796454940698) (lf 3490077) (lf 3490077))) (node (node (lf 1279055281669701644) (lf 86865042833438) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 98530627489893313900199942) (lf 1035953265466703926) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 972854491232059404) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178841) (lf 122056528609312) (lf 3178841) (lf 3178841)))) (node (node (node (lf 565253) (lf 927828393717252126) (lf 103366441533496) (lf 565253)) (node (lf 3825541159) (lf 102258474123308) (lf 3825541159) (lf 3825541159)) (node (lf 122609573945547) (lf 9371981942711529554020) (lf 122609573945547) (lf 122609573945547)) (node (lf 7449747505) (lf 5903651739295679725588) (lf 7449747505) (lf 7449747505))) (node (node (lf 96217938927759) (lf 112159112134708) (lf 15571075176) (lf 96217938927759)) (node (lf 3288719405) (lf 927837185984872494) (lf 3288719405) (lf 3288719405)) (node (lf 48934106587159) (lf 15235055652) (lf 48934106587159) (lf 48934106587159)) (node (lf 1711436585663037500) (lf 6936696430122569564182) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1677910037) (lf 1144026464464650316) (lf 1677910037) (lf 1677910037)) (node (lf 8389107765) (lf 963883575726948404) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 6051207673089068548108) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 999900282681229338) (lf 3522861) (lf 3522861))) (node (node (lf 122606352326811) (lf 8486285987109820284958) (lf 122606352326811) (lf 122606352326811)) (node (lf 4899528773) (lf 9298086856935755857978) (lf 4899528773) (lf 4899528773)) (node (lf 15638257833) (lf 5903624714399380570126) (lf 15638257833) (lf 15638257833)) (node (lf 3514795) (lf 127554087092256) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598021) (lf 95666437472300) (lf 122058407657532) (lf 598021)) (node (lf 15637815465) (lf 138546787041324) (lf 15637815465) (lf 15637815465)) (node (lf 8781650092566125265038) (lf 1044959917515800588) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 811091) (lf 720657308400746516) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 139646432870407) (lf 2214731789) (lf 2214731789)) (node (lf 64324987297813) (lf 7896125293534955274286) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 15235252284) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1148555360443678942) (lf 96767089967126) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14563877013) (lf 1008923973335646294) (lf 14563877013) (lf 14563877013)) (node (lf 12685090977) (lf 1144040757645852724) (lf 12685090977) (lf 12685090977)) (node (lf 1013431976714764496) (lf 6125039685380314759180) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359035) (lf 999907979262738458) (lf 3359035) (lf 3359035))) (node (node (lf 2214846481) (lf 1008893184392478750) (lf 2214846481) (lf 2214846481)) (node (lf 15638012101) (lf 7896134317226884448332) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 693632412101591054) (lf 1941731) (lf 1941731)) (node (lf 3539307) (lf 114360215797796) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1646761) (lf 125353251864620) (lf 936856480001851454) (lf 1646761)) (node (lf 33538393350181) (lf 1144026463994478636) (lf 33538393350181) (lf 33538393350181)) (node (lf 123709085556937) (lf 1022425976996937748) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566517) (lf 7674638249566820237332) (lf 8389566517) (lf 8389566517))) (node (node (lf 7674638256168252850316) (lf 918836583665713157) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339772813337) (lf 8412724199592309817390) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384969) (lf 15235416144) (lf 14564384969) (lf 14564384969)) (node (lf 3162383) (lf 108861718052886) (lf 3162383) (lf 3162383))) (node (node (lf 102265185853586) (lf 1144037459580928096) (lf 102265185853586) (lf 102265185853586)) (node (lf 1613893) (lf 1144026463994478646) (lf 1613893) (lf 1613893)) (node (lf 107598382910851810972958756) (lf 90169349013516) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3342663) (lf 7305658338692754096160) (lf 3342663) (lf 3342663))) (node (node (lf 12013838499) (lf 8486421095098641645598) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 9371972922318135263308) (lf 44535388872717) (lf 44535388872717)) (node (lf 1024109) (lf 7674593210272011567118) (lf 1024109) (lf 1024109)) (node (lf 3449251) (lf 11140579366) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 86864371630085) (lf 107763951239216) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 9372080983420424912926) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8117504253868195217548) (lf 9298185951520720978006) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927727) (lf 1044913185855356942) (lf 7449927727) (lf 7449927727))) (node (node (lf 79174300680324) (lf 1026916381478387758) (lf 122060556255302) (lf 79174300680324)) (node (lf 97318524510375) (lf 1144052852273938476) (lf 97318524510375) (lf 97318524510375)) (node (lf 14832787605) (lf 124809469181978) (lf 14832787605) (lf 14832787605)) (node (lf 16510681272) (lf 122060555845652) (lf 16510681272) (lf 16510681272))) (node (node (lf 84022336846697872777953286) (lf 963882479369502796) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1126003273486385306) (lf 1008908577555300404) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123710025097375) (lf 5903624713299868942348) (lf 123710025097375) (lf 123710025097375)) (node (lf 3178785) (lf 999887088541499418) (lf 3178785) (lf 3178785))) (node (node (lf 34636831121435) (lf 963857187447603230) (lf 34636831121435) (lf 34636831121435)) (node (lf 118211393167559) (lf 1144052852273938486) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266394310) (lf 990899679556829196) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342681) (lf 7674737335355692335136) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1613957) (lf 1026907585519583262) (lf 7674728341350577111096) (lf 1613957)) (node (lf 7046766629) (lf 123151745187884) (lf 7046766629) (lf 7046766629)) (node (lf 131406606508239) (lf 1022399588180606988) (lf 131406606508239) (lf 131406606508239)) (node (lf 1657385143260479536) (lf 6936669407425293664276) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 113811198697611) (lf 117656670355508) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318457376912) (lf 1035923578652377134) (lf 97318457376912) (lf 97318457376912)) (node (lf 12618104419557713788950) (lf 1044959919260631078) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 139104999932092) (lf 999887088273063958) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 2214797333) (lf 1008919575289135182) (lf 2214797333) (lf 2214797333)) (node (lf 34638576148527) (lf 1144027563506122804) (lf 34638576148527) (lf 34638576148527)) (node (lf 193520556703776) (lf 82472767504396) (lf 193520556703776) (lf 193520556703776)) (node (lf 3375413) (lf 103364428267546) (lf 3375413) (lf 3375413))) (node (node (lf 87421577519247) (lf 837756396002246686) (lf 87421577519247) (lf 87421577519247)) (node (lf 5436416069) (lf 8486466146488078221370) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 8559955861018387841038) (lf 909421) (lf 909421)) (node (lf 3457381) (lf 7674638258362913259556) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1253511) (lf 8925921324) (lf 107764756545596) (lf 1253511)) (node (lf 3020251171) (lf 963872580610506796) (lf 3020251171) (lf 3020251171)) (node (lf 5436465229) (lf 1130488178395004942) (lf 5436465229) (lf 5436465229)) (node (lf 2056439) (lf 990879888884105236) (lf 2056439) (lf 2056439))) (node (node (lf 5436088337) (lf 113254932594693) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025196665124454420) (lf 9298077843139431333934) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 16846127166) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 846759197478977558) (lf 3260675) (lf 3260675))) (node (node (lf 7969822190145161576596) (lf 1135024762163740677) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12617973920) (lf 963872580610506806) (lf 12617973920) (lf 12617973920)) (node (lf 1013431976446263456) (lf 720652910354235404) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3506491) (lf 990910675612794906) (lf 3506491) (lf 3506491))) (node (node (lf 10625756950164884619280) (lf 1144001175226859550) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1663051) (lf 9298086866831360507980) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 84671925010446) (lf 1958115) (lf 1958115)) (node (lf 3441009) (lf 127554355527716) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1812045835) (lf 139646432804869) (lf 122059749982270) (lf 1812045835)) (node (lf 90671650296583557193433100) (lf 1035941170838618156) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 941365585509941392) (lf 1044959918052671508) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800663) (lf 101165002326036) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812127763) (lf 927843786880041018) (lf 1812127763) (lf 1812127763)) (node (lf 1405154423310975000) (lf 9371972905825460846638) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101272265) (lf 16846094424) (lf 15101272265) (lf 15101272265)) (node (lf 3195157) (lf 118757322850326) (lf 3195157) (lf 3195157))) (node (node (lf 2214813717) (lf 1135032459349426276) (lf 2214813717) (lf 2214813717)) (node (lf 13490495683) (lf 1035941170838618166) (lf 13490495683) (lf 13490495683)) (node (lf 128108474179749) (lf 7674638245168773726220) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457357) (lf 96767761055776) (lf 3457357) (lf 3457357))) (node (node (lf 8338730055520019054755) (lf 8265069173412979130398) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124497688531386380) (lf 8412679181188222074958) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693645) (lf 6936768483318561112078) (lf 7315693645) (lf 7315693645)) (node (lf 3391869) (lf 999913477626265638) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155659) (lf 3539325) (lf 14899527718) (lf 155659)) (node (lf 55528894341157) (lf 8412679154799943008286) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793849485) (lf 9298167932724164952142) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980484325) (lf 96766553096206) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 95661135872007) (lf 14899970110) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 1035945568885194796) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 712787) (lf 1022431474689376278) (lf 712787) (lf 712787)) (node (lf 2089207) (lf 891794094777942036) (lf 2089207) (lf 2089207))) (node (node (lf 10403111059) (lf 1026922978682372154) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 112155286749236) (lf 34638576050203) (lf 34638576050203)) (node (lf 190221015138330) (lf 1859806) (lf 190221015138330) (lf 190221015138330)) (node (lf 3277079) (lf 6051252716781923729434) (lf 3277079) (lf 3277079))) (node (node (lf 4093861901) (lf 1135033558256893957) (lf 4093861901) (lf 4093861901)) (node (lf 125907840344261) (lf 1035945568885194806) (lf 125907840344261) (lf 125907840344261)) (node (lf 1062975421309026468) (lf 101164465455116) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3440975) (lf 846764695037116448) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1335443) (lf 86870344499230) (lf 118759067680816) (lf 1335443)) (node (lf 8486285992611741450374) (lf 927837185984806956) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 8486529217773582450784) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 14765113358) (lf 16040911055) (lf 16040911055))) (node (node (lf 43433863667727) (lf 1144009971319816197) (lf 14765654096) (lf 43433863667727)) (node (lf 792729753094504590) (lf 963865983540690990) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 120960776290500) (lf 124809335013408) (lf 120960776290500) (lf 120960776290500)) (node (lf 2089211) (lf 6936669408524805292054) (lf 2089211) (lf 2089211))) (node (node (lf 118208171532435) (lf 1026932871938015237) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094124085) (lf 927853678659469364) (lf 4094124085) (lf 4094124085)) (node (lf 140202699514015) (lf 666609714825691148) (lf 140202699514015) (lf 140202699514015)) (node (lf 3260711) (lf 90170288537626) (lf 3260711) (lf 3260711))) (node (node (lf 34636696870935) (lf 783713200071098398) (lf 34636696870935) (lf 34636696870935)) (node (lf 127008023109831) (lf 8486421110491804434490) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 114358605185036) (lf 1908841) (lf 1908841)) (node (lf 3490139) (lf 7969930276531855818784) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1171591) (lf 1134993975837704199) (lf 999917876880801848) (lf 1171591)) (node (lf 11879653543) (lf 102258474139692) (lf 11879653543) (lf 11879653543)) (node (lf 131406606491847) (lf 1022418279878557708) (lf 131406606491847) (lf 131406606491847)) (node (lf 974965) (lf 8559982885914686996500) (lf 974965) (lf 974965))) (node (node (lf 7600842271574581174406) (lf 125353251864628) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12550824099) (lf 7896044228741662457902) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415255) (lf 15235153968) (lf 135804250415255) (lf 135804250415255)) (node (lf 210015244697662) (lf 90170020102166) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 5973155865) (lf 1135020364117164037) (lf 5973155865) (lf 5973155865)) (node (lf 69823216705567) (lf 1026943867054456884) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025179345) (lf 6936669403027247153164) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522869) (lf 120956614328346) (lf 3522869) (lf 3522869))) (node (node (lf 8191075032088930599054) (lf 1026907583170379806) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7047159881) (lf 9298167921729048674362) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 6936651389728249266190) (lf 909387) (lf 909387)) (node (lf 3457383) (lf 999902482375606308) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1384581) (lf 112159112134700) (lf 118759872987196) (lf 1384581)) (node (lf 11745452195) (lf 1144016568389681196) (lf 11745452195) (lf 11745452195)) (node (lf 6510223433) (lf 15234875406) (lf 6510223433) (lf 6510223433)) (node (lf 2056403) (lf 7231862348601457147924) (lf 2056403) (lf 2056403))) (node (node (lf 14026940559) (lf 125351036895237) (lf 14026940559) (lf 14026940559)) (node (lf 34638307680295) (lf 8486430111093989425198) (lf 34638307680295) (lf 34638307680295)) (node (lf 1549287205854838808) (lf 16845930564) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3383707) (lf 120956345892886) (lf 3383707) (lf 3383707))) (node (node (lf 221195) (lf 1144031962022789206) (lf 221195) (lf 221195)) (node (lf 4765294659) (lf 1144016568389681206) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 87970325725196) (lf 1892579) (lf 1892579)) (node (lf 3195205) (lf 127553684439066) (lf 3195205) (lf 3195205))) (node (node (lf 15100813465) (lf 8486340030305348829214) (lf 15100813465) (lf 15100813465)) (node (lf 13893214411) (lf 9298122895628379537484) (lf 13893214411) (lf 13893214411)) (node (lf 1859755) (lf 990879888481452046) (lf 1859755) (lf 1859755)) (node (lf 3359091) (lf 7674674288259443916838) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548883) (lf 3441023) (lf 999902483180912688) (lf 548883)) (node (lf 1026913085091496068) (lf 8486511167091189219358) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130306960662733) (lf 9298194954321929224270) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 101164599672846) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 918829990421299246) (lf 108864805060676) (lf 11476885643)) (node (lf 34637904994343) (lf 1035951066443415596) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728707) (lf 1130491477735243802) (lf 1728707) (lf 1728707)) (node (lf 17114783959) (lf 122055723302932) (lf 17114783959) (lf 17114783959))) (node (node (lf 14161240211) (lf 1135009369605242938) (lf 14161240211) (lf 14161240211)) (node (lf 11584825526706189451290) (lf 125351036895284) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 139103322218701) (lf 6051171644292049518604) (lf 139103322218701) (lf 139103322218701)) (node (lf 3391773) (lf 6936696432321592819738) (lf 3391773) (lf 3391773))) (node (node (lf 4093812749) (lf 1144052852877934716) (lf 4093812749) (lf 4093812749)) (node (lf 1630279) (lf 1035951066443415606) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 103363488743436) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244369) (lf 936836688792502304) (lf 3244369) (lf 3244369)))) (node (node (node (lf 106501) (lf 837756401169678366) (lf 846777889176649784) (lf 106501)) (node (lf 1384489) (lf 1035923578652311596) (lf 1384489) (lf 1384489)) (node (lf 12322920481182758551566) (lf 9371981940512506298464) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040714415) (lf 675621312126959636) (lf 16040714415) (lf 16040714415))) (node (node (lf 81605370723245044590043142) (lf 102258474123269) (lf 14899937368) (lf 81605370723245044590043142)) (node (lf 1071953480082833550) (lf 1144009971319865390) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 120960776175764) (lf 1022424878559035428) (lf 120960776175764) (lf 120960776175764)) (node (lf 1711436585663037500) (lf 84672461881366) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 963857191877664902) (lf 1135019264605519877) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8389107771) (lf 1035940071326974004) (lf 8389107771) (lf 8389107771)) (node (lf 1144037465621381278) (lf 8559955859918876213260) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3440941) (lf 96767358402586) (lf 3440941) (lf 3440941))) (node (node (lf 10551816850933027127310) (lf 7600842271570151194654) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8486466157489772093574) (lf 8265069188806141919290) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13282128667113555558440) (lf 14899314700) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408225) (lf 122060555943968) (lf 3408225) (lf 3408225)))) (node (node (node (lf 139269) (lf 1144001175226662919) (lf 14899675192) (lf 139269)) (node (lf 12416524453) (lf 123151745204268) (lf 12416524453) (lf 12416524453)) (node (lf 8191291231262545068174) (lf 1022431474018287628) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974947) (lf 6493974571253223391252) (lf 974947) (lf 974947))) (node (node (lf 2214731791) (lf 138547391594548) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286613) (lf 9297996778346138517550) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653068439) (lf 1130517868296405052) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204511772910) (lf 6936768487716607623190) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 14563877015) (lf 1144027563976278094) (lf 14563877015) (lf 14563877015)) (node (lf 69823216607263) (lf 1135032458745249844) (lf 69823216607263) (lf 69823216607263)) (node (lf 123709890961569) (lf 8559982881516640485388) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211577) (lf 990899680496353306) (lf 3211577) (lf 3211577))) (node (node (lf 999886538786652302) (lf 918821190502891550) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15638012103) (lf 9298194943326812946490) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 990874390923231246) (lf 614443) (lf 614443)) (node (lf 3391851) (lf 11006361636) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1646737) (lf 117656670355500) (lf 1044957171957956668) (lf 1646737)) (node (lf 12550758539) (lf 1026932871938015276) (lf 12550758539) (lf 12550758539)) (node (lf 114912858316945) (lf 1130493676355878932) (lf 114912858316945) (lf 114912858316945)) (node (lf 1728691) (lf 7674593213570546450452) (lf 1728691) (lf 1728691))) (node (node (lf 11879587985) (lf 138547525812278) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730988573316399126) (lf 8486466139891008454702) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777879) (lf 122059750137936) (lf 1777879) (lf 1777879)) (node (lf 3260681) (lf 7674728322658879438870) (lf 3260681) (lf 3260681))) (node (node (lf 102815008776331) (lf 1135030259721961477) (lf 102815008776331) (lf 102815008776331)) (node (lf 13624729795) (lf 1026932871938015286) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 7231862344203410636812) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162439) (lf 999889287967440928) (lf 3162439) (lf 3162439))) (node (node (lf 2617548835) (lf 7896125284738862252062) (lf 2617548835) (lf 2617548835)) (node (lf 13893197963) (lf 9298167931624653324364) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023323630321834) (lf 7674584203072756809742) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3506547) (lf 936839987327385638) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1335429) (lf 86870478536709) (lf 122057602351152) (lf 1335429)) (node (lf 56628540153895) (lf 9371972897029367824414) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793800333) (lf 8486511197877514797142) (lf 121509793800333) (lf 121509793800333)) (node (lf 909359) (lf 972855590743687182) (lf 909359) (lf 909359))) (node (node (lf 3020005387) (lf 963865986695086126) (lf 127556503011396) (lf 3020005387)) (node (lf 91277957943850287122169894) (lf 1135032458745249836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832836819) (lf 1022425977399590938) (lf 14832836819) (lf 14832836819)) (node (lf 16577667257) (lf 990906277163565076) (lf 16577667257) (lf 16577667257))) (node (node (lf 83572884127876) (lf 927853678659469317) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399583387) (lf 918836583665713204) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202833862871) (lf 7674485122781442850828) (lf 140202833862871) (lf 140202833862871)) (node (lf 3522845) (lf 7674566195271317061658) (lf 3522845) (lf 3522845))) (node (node (lf 1302559) (lf 837756396002181150) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 1135032458745249846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288167) (lf 120955674804236) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211609) (lf 10737926176) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1155205) (lf 963857187447488517) (lf 936849882932035640) (lf 1155205)) (node (lf 7046766631) (lf 112155286732844) (lf 7046766631) (lf 7046766631)) (node (lf 122609573945543) (lf 9372081021903331885156) (lf 122609573945543) (lf 122609573945543)) (node (lf 7315726417) (lf 6125012668180596998164) (lf 7315726417) (lf 7315726417))) (node (node (lf 113810124972175) (lf 113254932578309) (lf 113810124972175) (lf 113810124972175)) (node (lf 11215841098488869093392) (lf 963865983540707374) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 1022425978204897318) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104127525053) (lf 720658407912374294) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2214797335) (lf 1144026464598868044) (lf 2214797335) (lf 2214797335)) (node (lf 8389107757) (lf 1008919572671742004) (lf 8389107757) (lf 8389107757)) (node (lf 53332287299617) (lf 6936651388628737638412) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408175) (lf 101165404979226) (lf 3408175) (lf 3408175))) (node (node (lf 88521357582479) (lf 9297942726354516951070) (lf 88521357582479) (lf 88521357582479)) (node (lf 5436416071) (lf 9371873833230728282170) (lf 5436416071) (lf 5436416071)) (node (lf 15638241481) (lf 666610814337318926) (lf 15638241481) (lf 15638241481)) (node (lf 3375461) (lf 6936723459416915230756) (lf 3375461) (lf 3375461)))) (node (node (node (lf 598041) (lf 3490021381) (lf 1044938474622795836) (lf 598041)) (node (lf 15637881001) (lf 139646432886828) (lf 15637881001) (lf 15637881001)) (node (lf 8781650092016033906830) (lf 15234859020) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 811059) (lf 7305631310497920057364) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 139647037456436) (lf 3288473613) (lf 3288473613)) (node (lf 93089501971846011145191444) (lf 8265060175009817395246) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076770979996205891734) (lf 16845865020) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162371) (lf 7674674279463350894614) (lf 3162371) (lf 3162371))) (node (node (lf 12416458905) (lf 1026938369496236037) (lf 12416458905) (lf 12416458905)) (node (lf 12685025441) (lf 1144052852273938484) (lf 12685025441) (lf 12685025441)) (node (lf 8302034753247350751392) (lf 6493974566855176880140) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3391803) (lf 990906277566218266) (lf 3391803) (lf 3391803))) (node (node (lf 6509830175) (lf 1026907583170396190) (lf 6509830175) (lf 6509830175)) (node (lf 14564335817) (lf 8265069198701746569292) (lf 14564335817) (lf 14564335817)) (node (lf 2056429) (lf 7969687072256372719630) (lf 2056429) (lf 2056429)) (node (lf 3285391) (lf 118758262374436) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7379454317793767374980) (lf 126450682658821) (lf 122058944577598) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 963883575726948396) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556881) (lf 1022431474555158548) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852564533) (lf 96766955749396) (lf 7852564533) (lf 7852564533))) (node (node (lf 1204243) (lf 918836587491065914) (lf 1204243) (lf 1204243)) (node (lf 11511025036863824265240) (lf 9298167915131978907694) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1843417) (lf 16846028880) (lf 1843417) (lf 1843417)) (node (lf 3244303) (lf 990906277297782806) (lf 3244303) (lf 3244303))) (node (node (lf 102265185853578) (lf 1144037459715145824) (lf 102265185853578) (lf 102265185853578)) (node (lf 11953832472922519257092) (lf 963883575726948406) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 107598678076771388835266596) (lf 6936723446222775697420) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375437) (lf 999890387479085088) (lf 3375437) (lf 3375437))) (node (node (lf 11476983971) (lf 9298077834343338311710) (lf 11476983971) (lf 11476983971)) (node (lf 59928551661581) (lf 9298194953222417596492) (lf 59928551661581) (lf 59928551661581)) (node (lf 893005) (lf 990883187016384526) (lf 893005) (lf 893005)) (node (lf 3187075) (lf 7674728331454972461094) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 86870478651422) (lf 999907980739133488) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 95661001654316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707800064226900869260) (lf 9371972927815693402198) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735119) (lf 9529966606) (lf 8523735119) (lf 8523735119))) (node (node (lf 918813498284261508) (lf 1035923578652311557) (lf 14765572166) (lf 918813498284261508)) (node (lf 97318524510351) (lf 95661135921198) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832836805) (lf 1044959918455324698) (lf 14832836805) (lf 14832836805)) (node (lf 16510550200) (lf 14765162516) (lf 16510550200) (lf 16510550200))) (node (node (lf 84023517438318590189256710) (lf 963882476215304199) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9224218816401005428890) (lf 1026922976333217844) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202833862815) (lf 6124985642184786214924) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244321) (lf 87971265249306) (lf 3244321) (lf 3244321))) (node (node (lf 18144022421519) (lf 1026907583170314270) (lf 18144022421519) (lf 18144022421519)) (node (lf 127007486189767) (lf 7600977394952135344186) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266394278) (lf 107761535320076) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359067) (lf 7969885240535582031904) (lf 3359067) (lf 3359067)))) (node (node (node (lf 122887) (lf 1035914782559158277) (lf 7674737348549831868472) (lf 122887)) (node (lf 3825606697) (lf 125351036878892) (lf 3825606697) (lf 3825606697)) (node (lf 122609573945487) (lf 1022401787203895308) (lf 122609573945487) (lf 122609573945487)) (node (lf 13577299093589848621104) (lf 693635710636474388) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 113811198828687) (lf 123151745187845) (lf 113811198828687) (lf 113811198828687)) (node (lf 1466419) (lf 1135002771930923054) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 15235072038) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1139548160517701820) (lf 87970996813846) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3825410069) (lf 1026933971449659397) (lf 3825410069) (lf 3825410069)) (node (lf 34638576148511) (lf 1008923970718318644) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401054597152) (lf 5903651734897633214476) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391797) (lf 882790193923866650) (lf 3391797) (lf 3391797))) (node (node (lf 122606218076311) (lf 918821190502875166) (lf 122606218076311) (lf 122606218076311)) (node (lf 5973286981) (lf 9298122885732774887482) (lf 5973286981) (lf 5973286981)) (node (lf 893027) (lf 81373390077966) (lf 893027) (lf 893027)) (node (lf 3539301) (lf 96768029491236) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1384583) (lf 102258474057733) (lf 999907981544439868) (lf 1384583)) (node (lf 3959791659) (lf 1008908577555300396) (lf 3959791659) (lf 3959791659)) (node (lf 5436465225) (lf 1022408384407977998) (lf 5436465225) (lf 5436465225)) (node (lf 2023651) (lf 999887088138846228) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 113258757996598) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025198314593222676) (lf 9371864819434403758126) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332287348761) (lf 14898978878) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293443) (lf 990895282181341206) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 1135024762768031830) (lf 1269787) (lf 1269787)) (node (lf 12617908384) (lf 1008908577555300406) (lf 12617908384) (lf 12617908384)) (node (lf 1013430876934635680) (lf 7674566187574735667212) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3522875) (lf 118757591285786) (lf 3522875) (lf 3522875))) (node (node (lf 10805829785) (lf 7527109338470707314718) (lf 10805829785) (lf 10805829785)) (node (lf 5302231115) (lf 9371873843126332932172) (lf 5302231115) (lf 5302231115)) (node (lf 2056431) (lf 6936696425724523053070) (lf 2056431) (lf 2056431)) (node (lf 3457393) (lf 6936768496512700645414) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1812062219) (lf 139646903238700) (lf 1044949469739221054) (lf 1812062219)) (node (lf 90673421238059478307651620) (lf 1135020364117164076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1008921229322190992) (lf 15234924564) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800631) (lf 846758097967349780) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659219) (lf 963872580610506757) (lf 10134659219) (lf 10134659219)) (node (lf 1515689) (lf 9298194936729743179822) (lf 1515689) (lf 1515689)) (node (lf 15101272217) (lf 15235530972) (lf 15101272217) (lf 15101272217)) (node (lf 3277077) (lf 122060555862038) (lf 3277077) (lf 3277077))) (node (node (lf 2214813709) (lf 1135032459483644004) (lf 2214813709) (lf 2214813709)) (node (lf 13758931139) (lf 1135020364117164086) (lf 13758931139) (lf 13758931139)) (node (lf 1062977070778040516) (lf 96766418878476) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3490125) (lf 828750296527601696) (lf 3490125) (lf 3490125))) (node (node (lf 1351717) (lf 8486430102297896402974) (lf 1351717) (lf 1351717)) (node (lf 12249124496039062568972) (lf 8486466157483194499150) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315693613) (lf 7674638246268285353998) (lf 7315693613) (lf 7315693613)) (node (lf 3416479) (lf 8560226090190170095654) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p31905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48660ab92188fd31ffc3f4865a927312dc49c46fd8ff21bf2919c32914bd48c6522832914cd48be1df84e8a45b03e408f522b829e04a2914c0f106c1489e16182c516254896176880f0e931fd43a452238cee1fae3fa87eb0cb51cfe3ff873ea4431fcc3cc46f58fee1bd2365c67b0c321b2c26b521f8cf6186422886cb871e1b2c8c0858ca43b0b947d3521b82b248660778076a42f03c403b521589f61a7a909c7c70e85484627486ef80b21bbc3cd520f8f321fcc3c7520d808e0ac2905c983130a01da904c0e700ed481e0ad8076a40b13bc26a47a78cfa121c28187a70f6a1d74409830d02ef1724365417582ee00840ba4509861a1d7c284520383ae14f2900c37106d6129a8ffc2c9058e461a887c6a7221d47f6281875f8ebe1d943d451fb8d4e1a3431286cea3f30d048d950f7a1ee1e7a177c68505dd450e3529142a3ef176c2eb85d3238f471c36747918fea1e428fac56f1fa947ce30a845d0ba21f3c215478b8f6a1e2a8f8c0f300ed47be0b4910ca3db1d943af51eb8e961f1e3f087c6a3d3147c860514986824522404c8090eaa479e36286530611479687e87faa3c71ffc3d751e18ff61e0e4058782a29f158c8a751df8cf6186436142ef82360bba8eec3930b1945fe3d9917ea3b707040448172a3b3181404d90f4a3af0f9c20d51d587aa01da8e9c3e323a3121c28051cf8dde01623e7c7cf0ffe1e123a9c7ab0ea5473624384bc8dcf1b9c39551cb8c26464a8e4c7a10d85471e3318318a38b184c36147d18fa217428e1c09b1b5d1b3634786cc8dc71b8c3fe47a19012203437386e30ff61e848a5d14b23831704359516b87c218048b551bf8d5209a418e51bd84d217ba8ddc0bf08a546e61c5841aa3271ecc8bf879f0d861b9c3239192a36f202c3cf517f8a0a140c2e3917ea36b01bc03981eaa36719fc36347b39012203437386e30ff61e848d946e58dca1eca8d9c5050a0617048d8c64b0d5946be0838172a35b041c09851758c2645d2369c6a90da545963019164a357123c248802ca3531aa436a43218d520c8226cc6a90d1e1b42269c4d90cc2134a8d3c6210cfe0d2c36251a587de0fb401651a38cf6186436245918ac616428d0c5670c4e0e9c34885a4a33f36640c79054a33b092c1228580a337159c2b58226a3330ff48a087770caa1f3637387cd0ba11ad635a85d10ff6202c3e651978efe1ed439951958dca1e9a8c9c7fb0d594646300918fa31a1ab4876c7fb0dce1e7c40490eca31b0f8c30f86470c961b0c8c5c47f0a0146263ff87a0a2db17d4309916d0d85461e1f583e9005911fe23f87a0a30b00a40b951838b52163a8c0d153101d45fe32886c2a2fb15a42b5802ca2f719f4361477d8fc21df28bcc5f908ba0f7c04d83fca2ef44fc1ff51758cfe1b0a8b9c7fd0ffe1f6a8b8d0b90fb145be33986aca2db0f848b5c80d0dc61e8440486e70ff61ab43258500a2d3184c36251678aca181c2c051658d66458e3fd91618dce2024361515f9f2e457674881891b35456e05f915984d20ab28abc2b50c81455689d8808a2a71fd43e2515184b60ad414b50c3a18617428a7c3930b2144e63659139052d45362e887a50fc21f42879d0f30d95452e280864b0d6145261628308a28f170c2e78641051a10ba8a2c263058a0c428a1c50d0d71450628083fd227f1e7c4058776a27b1e7c89dc80b0ff51ce63f08738a2731ce43f08810a26f089431482289f4f0bec02c87510ddf1f5c3774f9f86d60eaa2cac04b0b2a0a8c1134105820a040c3384f9d9f3a3e7c1db8fa69f3b0ee41e18f9ca26b00e40a98076a24f16641e79126841b07c410651338c1216ea898c62707ce17ba893c04b224d44be025824900ed44b60808116a25708fc17b51298202054c08b5127845200ac1d65125879610dc2405123809a0f3c03b51218b62083a88fcfb50c723eaa88ec5670d4e1a34338409d806e0272391c7f90e4544660259118a237091402581f104514466114801700ed445e025824704551dbe3fb876ea22b1a9c343910e8eaf11d403b47198eae1ffc38c51138dce1fec35a51118eaa1d7437386e50ff61e9c28185050c96170435a510f8c5a1b3a0d7c343014e06ba886c30f0cb2141a35dc6a50c0e1aea885c2ff060201da884c67f069a1b2a883c3d900ed441688286b50ff61b9c3aa87e70612173432d51058b7e170c32d83090fd61fd43ac51038e5e1dec86a85cf07fd44063bf85d10dca1f4a6d2c09b1b4943fe3178456a1fb202c3aa50fb858a19fc18890f9a1ba1b1287bc80b0f5911fe371880c88f311e4037847ea1eb116c1ef83fca1ab181486a50f3a1ba0c32866c5610cee17fc86650cf8d520ce486786baa1e315942bf50ef8e0a1fcc37b50ed8c3e0f8c875c6c30ca21402874c32b04be0c32873c3d30d3543960b58310a1c742e43d646bd8d4a1af2870c5650716161a86fc6750c060ccc35750d9a1b21b9c3fd86b10c8e1934363830b21bb203486dc7ff0ead43663aa880921af0c2c32986c6a1ab026c14250d385860c22868c6a50d75433e2ed8318a19b081c2bb50cb88b614e2864c79f0f421b9c37187fb101a1ab42de86c28d7f182c35285110d7d1e3637a87f70f19431e1f08504a18b174440690c38ffe1f3a860c6a70da542fe162830ea17b0b1c11450bb82d60c3285cc80b101142de1ef83930855) (ReplayFast.packedGroup 6 0x4b5e89e86aea5ab0e2c25350f783ae058c87b52d38a160e2c24684eb094d46e623683e70c12142c8dc52d18c161ae2967c08901854b3627b86a2a5931a0440892c9101d4b2e15d82b900ed4b263e387910fae12ec2d384dd0d451b3631686cca58f18b486050f78a0643dc29d52c58c021ab290cc60924314b0e347910e8fcf116c3f352b984c64ae2960c3390d754afe3039142a57b180495692bba27a1ab295cc32f0d5e479418652b781ce031a95ac7890f494ace31586cca563182c28886b8a55f03c40f552ad890e4aae1f08500a55318ac28d86d4a54f3d940cc8f02a54b37ac0d08dd2a54707441b052a1847e3e9a94fc24d04254a7612a85baa507174c367525987c61402920c109025148b60838128a4330e2c87851f389a6134424a8128a3df093410551dd833e3eca8e3c68722a318ac36a514781ca031a8a2c25b0f95113e2f0844ea2430dac1d650fb8c561b3a85bc3e10f95351e0a18fa6901714b484547ff8cee49623fcc3df23e51fde31191468feb093c890408d808e02323f9c3e123dd15fe2b2857e8fe31a048ee47ef8d4e471a3f6c34121f51f9e30d90b68807100c94144338ac610ca3f0c18b1a8d1f7e020922c8faf158c92047d184a648623e0c61722a11ee619e91448ae315842b8458d8ac61632104c03304110dde01a837686f300d41bc41218082048208fc041023d048e0208122823b010408e411580620452054c03f015102b601f80ac815700fc05540af807e02ba10fc043043d0876021821c86f700d41bd4397808a0e5a1ccc04507310e560228394873701141cd458f8ac6163a396c7ff0e591c3e3ff870e8ef31ffc3bc47b58ffe1ee2379c80b0de51dce40587c08dbb1f5c36e476b8fae1daa393c7d70e4d1be63eb86f88ed31f5c3b946db8fe61b6a3b2c7f30ed11c963f987248e0b1fcc38247478eca1d1a39ac7650e691c5e3b287168f271ed43c9477f8f6a1dfa38dc7b50e351c563da87148f971f843e847bb8fc21f7a3a0c7f50e811db63fa87ba8ec71d8c3b6479d8ec61e723bac7630ee91eae3d587ca8ec31eac3b0473b8f561cea394c7ab0e511b663fc86d88ecf1fe43b346d78fee1b5a32dc7f10cb51f563f7865a8fa71fb432d46f38fce196a2e8c7d50ba11bc63e985d080b31bcc02c46eb8de20162374c6eb00b11b86374805880231b8400846dd8dba004236fc6df00211b6e36d80108db31b6400850f3868a18840b4826321e5460e3088563230515ce2b085728aeb15842ba45778ac215da1b7c04d06dd49fe023927ea457012491546d38c5a1b4a366c6a70d9916561238594a26f012c89b529b81d602728cec56523393e7e0268f9ea2b718bc8ad51ad809246b294cc61f22f50836122820ca25300e489451278496449a896c03922594a5e041809c844b012c11242278096089a114c04b045108b6025822c875b01341d643b1809a0ec21d5c04d07550ea602683a8875f01341d746d18d4e1b42367c6a70d9d1b5635386d48457012c11550bd809642f2050c037014107f62b581fc86e715a41b941178072045a062c0470189032602380c88b4b159c2d2412b809204aa096c049025904c60248130825f012409740c7808e031a060c0470181030e02380c2813f00dc04f40a3806e028a094c049025116062b285808b0b15942c245a38ace168a2d0c5670b41167e2b3859e8b3b159c2ce420b8076082a109c03b0425083e01d820e842300ec108438d807a0e3218cc6a906310c6e354831a863b1aa418e431f8d520c7a2c1c5650b05161e2b285868d731a9435c519b8096466a948c5d70ba64a423e7c7cf0ba14a5613c82751ae94a4e35392918d0e1b3a947c32306c51b5e36b8010811b0304045808d0bdd1ff63ff87fd0d5d4a361d6856906e219c2945c67102224a12944c493092a00b2943cf8d20ca14dc83352858bce1794049917ca50710d42a1847a886718642c7436f88660dbc1d552818cbe1a6a93fc08d018549f62ff820704fd49ee02684d2a4f30f7c22d842ea4ef19ec33e8c20a1cf387c1488ff48aff439c2bf52759e5e05fc6bf52738d1613bc34f5271891a12aa91bc4fd246d49be0be81891a9949b60a7814d0d3d13fe27f855ca4d7126c33852699d3a06246d54ebb9e363aec0d28de6a4cf006c00e8172a4cb13e434d526387264272930d0b90f6d497e42e8855067a218292dc5630c3a1a0c92d51e3a3c61ff292ec1e506c1496e10d858e9e1704fc7d34755807200f478546e78dce1d5292cc5610f6e1cf42b982d924af169c178869ca1a719cc2fd86ae9ee71d0c398c7e10e613ca67e48e8505a240d2785c4f7095d3c260c18c8c9c9f3c2c72781831aad393613190d29aab3c246aa81831c9939ae7948e6b02fa3dca92ace611ace060c78f5253840e3efa89dc4870a052026357913b10111e263f087889ab7351c6ad81831e1d351e0be81891a8d444e8898754a1f345241a090f8a4a30b2c338524f84c60cf4184524d85b21ef63de87e10e85492e3dd87f50e5d492639c875a997b08c465e479f87c2121c280879f10161eb429c47c58d1613cc34d47878f8a1fd43c3524789de1342922c7e10f79490e27b84aaa48318642c646ed8fe61bb402c523f8f761fd440047998fe61e64274523d829a01da91dd21b24321a7a91cc7950e031fdc380523789fe01da91ac7c70f49)) (q (ReplayFast.packedGroup 6 0x121c283548f89d61572a46c67f0d89522e2b38691273d522625584170951458e33e848722c54b5e96b92aca90f4cc43614763890e5212008c76300211fc62b187f0a90b1ab489e9258a35318ac29391a8a907053409754818ee61feaa3fc8030f7618eaa3ec06b025151ee23c90a8a8f30e9c34884d0a8ef169c31d547581060c72898c567226151ce1ba8570a8e31feca37d0b923bd51b636285c9061151ae348859ca8d31f3439554678f961f4aa32c51b238d078e0f192f8a8c709441095461894e12bc330849125ca1a7aa2fc661091e1a6ca2ec3d50719516e2d886a0a8b31e242155457a4b251568ca88050d65514e32686470c961d243c882ed097a0bc426e869ea8a31dfc3f1544fa32a204c8e2544d87c20fe2a25c6130bee119431d544984be0c22a23c5a7243151162fa86b2a88750dc408544186461acaa1fc57d095550aea1592c50c8e45b23f2c7350fc950f6304841b084643c407685b90b6e01daa1dc32f0d6550aea1585f50c261acc19186ad0ce619d45558aa30716486430485b90b0e464c0af9415041550e62d48570a86f1eec31e543582be464aa19c4a70cc21a82a18c5f50d5950be33a83290d5d50b68b886c2a85717d4359832f066e288aa14d1710c75509e084810b284b1a4c3385423825a508608581090ce1507e04080e1013950760078007085202ac1ca86fb8eea1beaa0dc6290551506601381b726a9505e07c8114a71b174c2f0841e884b4e342dd441d884a176420e44078832101c2f75415858e09b418f5413805e0364370440b8af2102c1c65411804e008c0bc48ab82ae038c8ea488d87b2120a1bdc76706f615b4109470b8eea1c2a22ac36706ed113e2278454910f22ac4468341110d503e29b90aea81b03cc241540b8822120aa04c0ed0901501e08e800d043950161e783aea807198425454018ba6178421053ff8c7242d29fec10724554fee1dd86eca7f3101420985eea7ef08ec01980410272473a9fac6890ce14fce24c8670a7e30434041831502f14fbe3e387d2a7db043433853eb848a08929f4c4c502594f9e041809ea7cb023c0b953e38d1e1b3a056c07b01594f8604080e10185479e85c90fd23cd4f7e3e5875b1022479a9eec64f0cae4f6e36293d9a1ba0c229e2d1a52789475601e91d498df00c40198c6ea7af01fc0554e67806200d40198e66a7ab0f0c6795121879244829e9c5a70d454f4619b93cf8c061aca9e6d1550d654f2e07480a2a793052c09753c781c6031a9e2c6270bdd4f0e0418172a78303840514de1834a37829dfc321059204c29dec23d239d4eee134910f0cc60c829dcc31b063a198c2f186cea76f09a419053b587c20ffa9d8d1cf27614ece91c84e6a7631e6c27353af8c021aca9d6c10702554eae2e38500a177098c85d53a989ba4cf29d3c1ff06ea161a89cc62122714e963138691074e16729d1c2070cee15ca8d9c34d23651b1e1a786c6a7430ca472651f7867247dc86850e58686098c872539f891a19c2977c68725dd4e761f1862308614e6e18a8670a6ff0b1419f937ea73311fc28253978d5a4554363524189de1234345927309aa19c41809240a6bf1b44860866326bd4e562e58500a727180c35653918d1e1b429c7c6870da14e3634485a4a71718649bc9389901e44223d3c341065e05a43d35387a5960ab298ac67526294e1624684d6a5af180496b50c98cea43248bf53838cfe05a41a09376a7030524094537f8f5246548f6881321ca1724884537da302496a9bdc6830436496c8f5d1eb05d54de62b186830fd54dde3d986c6a60701a498151458c4645129bac26f06394dce2d3859ea6e30cd49b7c6750d610a66053862305314db637987faa6d746dc28251cd82361a148e65369829e04ba9b3c0e9083d4d961f3852aa6c70924115536180da01c40f5535f8bc60c623f7c62d04d21fba9aec06f07194d6e24684a8a6b301ac241535782c20c2a9aac14b02514d4e31785eea6a3097c187516f8bf645ba9a7c31502e94d3604580c8a69709b413791aaa693021404e534782ae01da996c68926594d162d89218a68716c434d53418d1a189436a5163a19214042e085c722c61ab299fd0b90a02171c361533d8b4e1a6a99dc02305954ce630385b10d724cde34d9335893e43c2996c5b126594cce8ca8502a65b16742d185d30c5246749968224a6634554357532f83ea082a996c1f10b014cae1b583a8a653066425e5327a36e1402968c7930fa9143e28792d0a64b1234253532383323baa059c26b01660ab2990c50d0d794c7e0fc931d8496089298dc8050d594c66958838d09564c5e0a98104a62b0cd4357531386ee1d8c02c53118c0e1ae2987cfad1f4a12dc75f457f8b6e15fa981c68b09ea01d4039806f091a499489183d526050e1e304838721e14c3636287e910194c2e8ca87d4a613181c878530781120302982c4f90d3d4c0e25584d701fe04a2980d2f30d354bfe236850b0aa94bf608392fb829a04a297cc4730ab94bde22d90a8a5eb07a488552f384ae16ea978d2df0a554bbe27b869aa5db0f8c24387c30f9246243c587930a0e10c40d284bea5d7143425452e9855a0abc1338228a5cf12ec3c887a28e771cec37552e582a6045a971c26906314b8696b8504a5bf18ac94952dd840e1ffa96dc089019104160828116a5b33ecc78181a12115) (ReplayFast.packedGroup 6 0x15ce2fd86730ae556a6016804d2b211d5e23b8756ab4f058c8bf55a584c61874a7155a384b649f2ad0c5fd0ac2081c12d83310f9a1cac86a559f8046009c0b952e187c24b82a3ac3e12b1d51a615a825b28d20a0a6b5c09b066235aa042c0a1010a51d2a17c33304b60ad486f93a1a4fa1cd44035331a6621b128f5c683043647acace51e5a85e47949d0559d8b52496aacdc1e506bd51261618325289154462b19510a87f095ca1f53f58ace4fd29e2c56727891b2e2b186caa43f158c90f519987c24662a46c5f5291954be1df952eaa1b0ed4a8642f982720be210fc237043d000e0228002a8bf1264a2f528d809a4a323fcc5f70ff145061f091408feb00ec3fa50f98cfe43e2272c3b909c9540e0a382fa855f0694157541d80fe540a9eec0d328394e0607f93808b8b17149ee5593858a564aac8c6252b21561e0a69586a42f012490b553f81a654faa82c0d32a090e5e1e08396850f04ec1435599836a1baaa7bc0e529ed22ae12b88aa88ab0ee422a55978276505a0f1c51d03c555fe1e7957e88170f642054593879e164aa83c3d52a0d54b6125952ca9f70704a7d47f18c361fc2056c0cd015910ce33d84328fbf04d43ef47d78cf61f5a045c0e50115539e07094e6a6570f24995436f87960dba7cfc3c91f3d083601d820cab2b18bc05f82b0ab27097c1a08308ab231a34a4f548da6625232ac7c1690a0914262438508ab1b465428253db8ebe0c3a903c47f0d891dae2de85c327b5094e129920689cb04ec1b384b706f213863b584e680af138402b84e4ab1703b40515589879610dc1d755878d1604b2ac2c6910b45560e020813b0dd95606285852eaaff16641d5557d81ce10fcabdc1c1259d55e627984d2aaef18bc2284005806a1d94376800506ed55d60759296aae70394983478d8f1a11aaab8c5e30bda115aab7c0ed08224f9aab6c19b1a3555ae07380c4a20f095488340918122023c2f7556981e6559e12a82bcaacb03c424145938b2610e41d55563a33a08a2ab0c4c10a554fae0f893eaaabf10fc23dc0e708f55136300944ca42f052c90b552faa5e0dda1fcc3df07f145ce8b98640aabb4c54160936caa67198434f42afaa0203f4a9942a7855e178c153555b8a3e145c28d89faaab319d4a435557a2fa0dac33882c70059555640192450aed50e60a5922ca1c717cca1c453fa38a438c29f555381c64b3aaa8c4b720c1552e230954aaa9f0c9c185554d81d24a5aaa5c0a71c45552613187ecaa8f027420e55458cc21a6a17cc2f92a3e04729f6c10f27d9438630490e0aa8707bc10e5541879a01daa9fc07f2a0954f60719516aa7706e40f55539879610ec1d45537889206ec9f05535887e039c0615533a1de0472a1fc699287e083aa98c021013954be3b584e2aa5b1664114552b879e0eb2a94c417013d549e074809eaa4b03a404e552384ae01daa90c1390486047417d951f8ea61c22a8ec5d908ad4eb60d893acaa3701ec06680aaaa330f341d44851820e04b2426c851109a01da9fdc04527f5545e00a801d00ed54560fa82caaa27004c00d8076a56706fc959436d86da0e32a88c7e90f861642a87c68b0d120eb2a86c04506ce4c4aa85c10f02f1542604280870bdd4ace26192b2aa0f15f41c654a7852a02a2122c245294d541621480aaaa07069414880a8aa0306949eb439786ce162c1cb52b3829e4eb23b8c03701d201da3b3c3b506ce0e541bb87670ee10a9629092b2853f0a7c15285eea9ff06fc9d64287896e047a13ec27d0b860a1a375c54503d5087e02183bb0b161bac394821ea9fb00cc09d8041078e4ef2a7dc449259d53e624684ef0955000e3b491cf00060e5238fc0db0e3d022e045829f0189441e0799106a9ef0a841138023018953d601a83bf239d346e03f80a88fc31f8468d81811a493126624818d030230fa644c4b7191148760a1921c98c7033c6314cbd826a03e408e4cb38f761e92656ccad197a32ca648c0e101020302624cc9102fe3122a79c3d329e314441c654ef81ce0204208809e995b08f411b8caca9db035406e8c4ea9d7006c02d809ea9d333cc29b8cf898bf010c01f8c5ea9cf02040624cfb879a33eaa72cc790a6e31daa71c7cb0eb60c3aa70c77d07f9537e38a875ca473047c91c84e2a9bb03348e754ad829252b2a60c5650ad65302665d0fd0e7933266658cc907ea311aa6dc021013d53662b3856b0451535e18794d58b9e141aa69c5650ad6094410754d182d244ea67dc5670ad213041d64cf599f633d429b8ca8a99f1024a66c3d10719532e1e880ed081a120aa64d0db0615531e2b2856700c2017c2dd540b81da502a38fc6ed0e3d531639d82b6a9870f3434d54c1849e083aa5fc6770ade0b62a5ec5650ace52ee03980710b7552e63d491ed061552de1f18504a96b0f64a59c0f309011bbe37784e2a963174c2ed82aca95f139c3b4879aa7d3053c9f454ad81fe045a3b5c76b0f351c7e38f81dca957092411454a981fe0524096459b8b32166c34d54a783e2082a6bbcd7705d234daa52c6750ce62aaaa51c2c704da0c62a50c151022d527e2d2931d0b3952762c3825121e1526e232846115a53ede7908d6b0306398a760cfc51f6e0ba4760549982aa44b2807c0f101e60d7a7e3cd8d1f8e09dc807536781e24d9aa4bc0e9084152560719306a927012402381cea923))) (q (q (ReplayFast.packedGroup 6 0x5be6309861717a21b54566513f8a0a44fcb0356f7889a114405f852cadeb091c0fb829d04495bce275848d0a1a1a2c98892730aaa1a6c26883cb25e5501e3c484308e4b1c143929406ade301ec05456ef825e04a43459420addb0f84302809b07fa0ef49da56eb82a244b2b74c2c906411bfe37f8114adcf0acc13e51038136181488156e580425b8e0358116a6174ab4243930aadc30cc492656df84d24d4a2b9c573247e45bab6ec3bf07865132a3ac75d232a51d2a3bc7bb28ed5b6e91c80010ddd5b668b382450b3d57660c495d8870318241c055bb84da56eaa81c2432a055076068941ca7bb0edc9ee56d78cfa5a2a2c8c67b0b214e8e2ff93a29157011c4555675a24601dc023844ea633198c98c555d8cea5572aabc04d2aad5146a289606a49b17fc9d1820724992bfe5788aff07262ba2934c327065629127d7d2691f5d58861629675249d1fae19f89b88e331a34b1041af83ae05843dc8719035d17363d187a90fd647b42e6830ead9b01ccb6656d5813636a2b69c62d23d1538622c94e0ada3181cb0f46e78dce4352b67c0bf21fd5b36035847cad971ebc29c5357858a0cfc9ab56c98c2a118431d56c78c2218ea3e7c33d155d1eae1ef87ce8dbf1eac36f562b8d1e58aa927c2c5249d5b161318308ad870dac1c654d5a1b64624a6a56c188b611e484056bf8caa4aaab5ec4610c815aee23285f70c815ae6309863aad6f17dc53954738b4e51ca91cc13b2471118e231842aad6b0ad457d554f82d2553ab59c5e108454e9e9d390d4ad63097c2fc87caad5f11842328bd8ad5b0f44253465b8cb65a2ab55c37509595aa61f1958ead4f13ac28a8554ad4b3e7c26b56a383ca56d2b50d1ed102a1d748ca84870d8a171c28344d589aa1a447cf569f89d61562b4ec4eb28f15a6e32a8506ad3305a4ae9569788c214e2b48c25f2d2d57a60b495e8ad17187c36256898c425a423b5c2c506821dac35796892d155a5e30990f8ad2b1a44314859ead27061c6b356918c3e2ba29f7c56327de496aaa4c6212a915a3e198968d84b60ad4aef539d814e4e72adbc2630656026c15a83090dce56dab45c76b26615a263fd85c921fa4522b43c1631ec55a1612d82b5050151ae314946aa91b184ca465683a1123c041749004ad0301ac15e536d8ac24db48b743a187420dcab3fc34b211159f613b8dacacf7055c0f556798092011c0e2567784be43e2b3ac21b0eb21d241755673a3124962b38c06d016a4ba23c9c61b0f2559bea108130acdb0a9c12592e8acd70534096566984c6594ab33c16929ab5354188539590021fec3f591b72729599612f95db87be576ab31c62b0a4e430223fd13b08fe45eab30c61322f5597e0488178ac671b0c407963310195786195825f0bf25782b2ec5f3056a4e8c925d24b24f9549e0419526acb7081c9d187bd8f7a0b72665c2c304be081c1878ccb05b9398e10383311cc5537ea6f8192acb30ad431e5657817e18bc8dd96558bda0ab2af1d0fd0f6d43960b595e321c9594e31183df0f9958361f1960caca31b3c368862b0a55593e05f81ccac9b187c36145918c321642b25c80526e15926131830eac8f05ac88890baac8b17cc3e554f7848e53daad2c5632b49590e12382bca1770d0c85d5641813635fab1fc68f0ce158f685c872a81ff052407f563b874e1a44313949eac7302fc153563781720a9ab1ac459237558ce3f59189272958c67d68efd03323d7a32dc47f24b117162e2865b0fd647b4407946c8b8b17342e2421f843e4282b17c4d509a6124c1d555fd8ac60f8cafe51bd8d4e18b48de562d9f623a7c0c48dacac571494368562987ce107ab13d16f178545462939150ac4b0244afa4d3f831e34fab11c3a5293d5886312859c8dab1a3c31685250da9587e01e803b0b0d587634784d0ac37038c04656198ac6186c1f187caac2f1d1c40355e1abc20c3aae8c51d08da5742b0ac6890b39584e33186a0ac23169cb07c6090b01583631187caac17012c02685a4ac1308743938706ac0f0f841fe560584361f022c1c6090b05579e2b195e6a9b701aca6d47298e521b7a928c029005649421fcc45d07f1580e8a9925aac0302d407a55ff8ac6186c3e555fd8c361f321c0c02b070256caafdc7dd0c7957c630a95f08e8b1dfc3a254d7a36e43f4a6b55f98c5e1132afbc7e50c8157d69f68178abe71d8438455f188ba18eaaf7c7150e6557b612482a6abd746dc28355e3abc61d64af4c5070b961faaaf3c6810fd5579639c87bb052e18f410a9372abc71e8c3d487eb23da173418852ed87264bb43f855e18cae1f2aaefc09b0c0a0a0aaeec3df07fd3a067408d8b03123e22aedc6050f9557660c78f88abaf0f8c28355d59432276c10d89b6aba70f8428355d187ce46eaae7c0eb014557362e985e10835572e30b863cab9316c4ae3c6890b3d46160129184874b01341d2802cab8b03b494b55c38b5230e2967c2a9054e18bc96755c18c52088c0fe94630b3d56fe0248047039956f6ab182450b2e1602addc2c72b3e0c82adcd5b300ea0f541058580ab6f17e414147938d0a158c1c995110faa0ba43c984beab6b147405f81caab67161ca4e820aa37718bc8dd45d187c217443e591ed0f4a1fca8c5d17b090e462aad8c083014156be39c874aab5b3f3c13d8d9aab57169c31e40ff81fe04aa366c5170d99) (ReplayFast.packedGroup 6 0x42a226dc17b09ba136c480879f11f601340248f03214212e495591b70f5a241a26dc4dd02f6168448886a50036011c024868b09b6121433595f521ee073c4174907809a011c29c90cb08b2113c47e47af8c560f9c22b45a18b4223ec3cfc17b009a011c26e8de711fa113c1f3845908ae14e431586270f5a3bdc48a45a182f6013402384dd0f3e113c47e845b0b411e7e26e84590b43241cb65417b89ba05ec4818ef311fa1e7c48885a111f6241c3d784650a71241e8c486e32556192c96245a1809a011c1f385f5120e114422c85390f621ebc3dd91890dc61ab432593ab0b41241e2fa860f0c56189c48a81252326477c40688130dc61b9435981810a751686026804b008e114422c863b0b4e48642d08d79120d3bdea3781248f3f05ec48184dd09de240495888fb08ca1e7a779c17b1206379e26e84ef1202118429c87af1b0746248e94d798b520492391c6250d1a582a0bdc5490a8213740bd88fd0a2a24042438723024a189c344960a82f705ec417851f0a3224545b189008e9f0f8c8c5417b8a8e15043a78549009a007400d804709ba065c6bc8de7033205ec6ec4d79833e3e842148fa88e9f013402380491de63bdc2148dce8e471a0400e801b008e012428e851b105e05ec48a8ebb0c321c8c3629207101e1e4499447238342067475542fda3765914b674209866a4dc4b0b82dc822b35e46c182490449003609f82fd0e9e1bf43918115001a082226dc049009a136aad7c29f0119553e25b8f02aa830134aa05161a2c21dda14dc2ef2b5e0a6a91ac2c32a9d45261f191d1246a453a16cc80d21b6203c3a088110e6249142ff825f05860c9433b82072746452413f82d92e220b742bb83c104823c2aba1c2c1090e579aba0c3e708da114214bc61d052d191e3108646ae7f0ce4990573d81363632b9dc3e323a64ad42185739a31252dab9bc1891b115cd6060930726e95a860cd8e1aa9ab4f241b04177890e5a84a6a8311101a05dab99c7fb236e574ab98c4872bad57de2fb8617056a57dcaef564587960eb2b10c2b3054d453e340914ea7b31a0cb1051138ac25912882d113061d100632a86490c9e195c88243fb880217041fd48098c02581a323c8090c8e19349ec46478d8a191c404572f90261d74162946d8cfe51b29a8c32d0c06097c3ae880502d21abc326830ea49305a49a84297867a493c10d9249052d47962fa91e4ae5b0b1c1368320ae5736040bf8f7eae533b8c0cf8e14ae4f158c243955c8b8f46dc85c85050a06171cb92c6510d89453e30d914eae47437c33a972185824e52b8fc60126295c76041802cae37072404481ccae334e944e957178cb2140a3d5c5610bfa1eac93c5715879e0eaa712d5090139379e6f385491c49554e0d99552ae272ddcae88b6aae230a1406b827eae1f5c3c29e80db01aa0a0ab87c0df01b20a0a99fd1b7267d5c3688486c7157d5c2e1a789daae130cac52a57078be65b22b82c16922fd5be607593e6888717b422182b0ac1b098cb0653df8c3e0f7c9ef56878efa1c4a3ebc5a90fad4c3630c930caa47184c364539d8b521fc2976c68125d94dde2d496c68ed719fc3b5531b86962d8295dc3932739481e903913a97a3147c3684bc5936e0ad44d14bb389ee1a7a5d3c07300e216ec3514b21889a298e1e683ac93cf1a2c350490b8c02194432392bb255504965908ba712162f1409289e702ea298c0eb816301363c7c9e58d5096432ecc5904bcf8c8e47125d9c12513ce058c9588bcf26e21fec8db95a70a0a140c5e883e3090e2eca3d9c7b322fe4ddc36491950c8e16f498d490bad0e5be45e7812513ce142c5d381630c020f842829195100a242a5dec3d92a452ece5de82a517655be62869687824a279ca27c1752d0d0496092944f17895bce1f0918aa3d318ac8f447f78c0a026c8a041258fee5bcc5d98125177a4ab48ca88132cc2598c5e856f38fee04945de845b255a1e948ca91b70f76204c3d692990a722f4426e86870d36169c2fb96c88fef2e9c9588bcf0fee2f440928bbd0cfa5c1a3fbc7f7179d2b3623085f50a72478c35647f78d0e513c5e28125177a44549c786cf159a149c3078bb308c217d424383e323a652143d291950c921e243dd87f70de1513ea278bd12d2f147c9c7544f824a2ef433e96970a162e9ca2792acad2f5a5c5d9851d21615a5e0928bbd16c70f8c30f918a824b2d8c5e281252e0a2d8eb79962b17a25be42588b630cfe1b0c406918907c6496424488130dca20443c484612d2e10ac29e83b907320514a5756f3ade62f3cb158bd116c619fcb83c5f5238a2034371890b92161ab2b81c7fb21724712b79cbb32de60f9c5d383dd16c658ac5e8867f2df25c0cb82d6fd17895c0e2fb84650d86204440688130efa4624372970187fa14140bf853cadfb1434b7e56f39766148cb158bd12df25bcc5318b630cfe2f1436188110f7617e4b808acd056a190423292b1174d5c06958862f23765b3c1e5940d2ce2120a092cbcf0bea0492b7fc3d925e55bf628c81e52d3d04965e796fd159a0494485c6751641242637186b2824b58ac5e885192df2242448586ad0ff646dc0f2918f176602fc31795d12d4607345d3815f024a0f8428386550f9a096415692cb08e20e7422756fdac562f445e78b210cea1ab43fd90b9234e2d8ab7dd401093e4e32902c48d2409)) (q (ReplayFast.packedGroup 6 0x6242528c7c996f197c3504ca983120e12623c25723a9311662294c1188d329e33b965a993b0f0c235920f09c532260cd953e98cf06641e94c65808a010c65b4c6381ba318a49cccf9191233aa2a9c0fd034e48e21e9c0fd24710e1649c8ca919ca0f4c1c2865f0bba19ac63380e31a0e06ec64e81eb0892052c26b84218d9e14b21e9cd030a8a341a1c2c4a3093e0f4c65384210aa631941c281bb19fd329e2f285d501e2525a210c49f09460f4c01e85dd0bca17542b3856b0ad21084945854909d644842268c67008e02049f08ca700594a2e07481590ad615a46338047010200b40f58ca78cd619b40db81b3022132760dd80e30cbe159c7cf80c7221e5c7263fc54b2e910e161c281ea98a7154c66343d38cd615942b4838d07a612a249ccce518fe24e46298ca70aca15a420b838d00de028a629cc4318da1294653493998fe3394b9c8d03094a33940528d03193a24e494585e5299e1774228865f18a61514ba24c5398f6060c629528b8bca533c2ee8c9d08a2127c32f866b0aca15a426884d7037215148da838d2b02197c942c5dd0d9d3276a67803d0bba1794335866d0ace01347cf9121250a114c25284cd022124e66728d03299e326424f8c9b014a00f432f85dd0bca19ac33686650aca15a42288c9708521294bae838d193a135c94589391901327628585e519ca533c2ee8451093e00f432f866b00924a1464e84d1024e1b3cac04c9d993a06e4295575d99ca00f432f866b0cda1994030806f00e64a2c64e975b8a8a54ea1c2c5650ad201cc038806b02b20e141c6573999ca03a4b9c8d02aea7197c2ee97458d9e14a21c2c66b070a12a40a89517022d5ce620b80a2a9b30b8ca904c7f98fe341a9d6c14b27594d762b285690106105c9ae9528a7ab012408393d498ff5d14672866b18fe533c2548ca72873151c0da80f1198f05640f54c7fae8a029467285dd0cd6179c2b285670ad615a465481b528723e7c1e4912119f60e3428a948902ea4d84ba9835506ae536410782ad2e7231fc6638a1eaea7179c3368318a87306d405285dd0bca1144a1c9752aeb315142a484a8aea706d432f866b0aca15a4ba9838d2eb2135c25485450a555d662f285d5093e15240ac84212eab03a40f557538cd601bc03983d32b3212a2ba7d38109ad5d260a881b5255d5d1667284a51a051c9e2ea86b8843b04e4172821d05f61c9c3a8571d8cbe19ac29785290386135ab7fc0ed2cfb104405156458ace15a4b22565d81c607aaa6cc5dd0bce159c2b594d926c206cc156822ca7ab15ac2b480372e39466e12382a12335342e06080210251087611a82e50439333633b8675152d2c06023804b05610c7e18f8ccd2cba338417085670ad62c0418f93d51a1635e62ee85e71af252f4154565dacba159c2b5967d045a331c560567d863e197c2ee85e7055235e434e565d863e52f632f85650ace597434e520da97a012c2ee85e7241a52f633694bcab87058c4f553d5863e197c8bec5a70d3935e62b3856b197f092c1144b01845a32fa18fc31f1a165d142b285d5160243448be85e70cda159c18c93d5065235e45e653d599aa2c0618f8d0b29a64f541a98b01198f32fc6638ce0960315942b38b010b522bf29eac5dd0bce0d4c1544ceda7aa0f1c1e28ceca7ab4f5467c54cf8aca15a4a674cbb99e6162c65d55558bf619ccaaa916ea9a7159c2b594aaa98f12dc37754bd996a4eda8bec5650ace570a65ac16d02de45f218fccb5063e531cb8a8257297a475433585e70cda534c19d83212252490aa69ccb50baa450a18fd4d3298e5c5412b94bd23aa32d42ea90d1063e33542b29748863f19ac2f3866d063e44b492147cf8f9e2c9265ac5dd196a179c2b3856b04ae08a4154967d1726159461585a705e219b42ea8353169a434418c8a93058219dc618974f249959f62b385652dfe5d52663c28f198d32d6a69967d29a6159c2b5825704521594bac8cbf196a086cba98afcaeb315945cc94d3162a32d41038a56acfb15942b38c3516aa59f454d57578aca159c9795755a9a61a642f3866d0aca175467a835521a20c6466a9749ae9232d2ba9caaf040e28c2918d75324622a72ba9c32b066e2f4aaf1d3a32bc65122ba8d513013931b66368cb1831205fc6344caf996231141fa8caeae935d3cba48b56ae9f48c4199832d16493c26125822698db3c24636574d8cbe1a7aba5c6812615570eae18c36ae9330dc1038a9cae8b15942b39744ae8f1a042c7574596a216a45aa4c858c2218546084c3d987a321c1fa8c84ae7332d4663827718ad31fe65a8ccd05a231fab8ac5650ace5c46037806d0b755b3e2328a92ad97159c2b49714acfb081c65a565d8d3e0f6c94e56178d3e0f6c2dd560184b65972975c48d09d64baaa8ec5170da148261eb9208a8df5ce440653ab9fb640ac13b8daea65317d48c74591a3be46042c850f79ee2359c13b8f7c8e6f1cb439b50cb84b616a4b2e4fa19f6242b429b90a69def40947ea82771b4d379e01b803b1fb259f4814490789de1a6a480c7e70f0e1fc247ec1e12c01136e2e9951c82f7379c023804d02f6136c4818901120e1e7c47e4ef38726427a6f3c4db120615340bd90b0920f11b4227490191f6136c481817b00b601340238061120223f4227854d21612406213845d08fa42a23cfd0a9214210a471445a188c2) (q (ReplayFast.packedGroup 6 0xce401b803b1aea00e473480150026060c0bc8f26914700dc01d9294913b09e46ba48619116096c31088b12bbe0d148f3872a90bb218413190f910b9222e42288830eaa228cb68889d1116081c42a488b908a1d544518855108a00dc01d888b0d7e35ac447488b908a0054009803b0672332c4454583807600f42c148e3908a32b442a4647868a191a3aac8e30eaa1fec85c8c792389238e3aa87fb217259848d388e3007200f4a7c47558eaa17d4309803b286245bc33a889710221eec48e90e1118d2476422803b007a223c49485850b4e59644334897979e50c23aac7550c262474b308845007200f4a7c8896923b11942fa8845007600f4408880d0f761b8c31d864119da169c2c2889d056a21d23aac7550c2600e401e94f92de6254a3aac755197632dc309850b123a19f48e48335116932de65b86132de632ec9628675117932de3fd90b91976184c42296f3112f225c8d388e2995b469c42e4c79908a00e401e867d29f2225a323c2630c8d25c61608c9c92bf47144acd1552861248e2ed841e921320443dd96b891e700ec01e86090b0d23b6309863c91b719dc985486f85c634d2422c039007a2114a7c88db10de5b444ac92b1196e24a2474c50d0ea9236e01e803929f223cc01d88e911c6438446d486f80ca00f401c94f9108a23cc031803b00ce01a4437895f12fa16142c385a70b62174c2ed85f12232184c15482b30c7a1f6485c917a90df2114476887511e6184c01e803929f200ec870886f2de6219a476c84511da0cdc47986130c060194031803b007a019c03488c70b0a16c42c385a72232174c2ed88f70c7a0acc15448f792121f6a476c8f30c26180c33f83332ab12116672884511e600e401e94f90eaa142c286916f12be32b4498484599ca2114479803d007253e4471916f11da4ac446dccad11b5211601e803929f223cc422895322de25c49588cad124521160328015007a00e4a7c812d19e2203440991890dca45bc42292b1007a00e4a7c8c7902be00dc0b488f70956137429d890f82fe05f469848f7890a19bc95593b711ed211601e803929f2257c8c4848723a6140c4a4815f02d2058c487884504d2456c18e80bf06ae0712678d17511e533b633992c499d74cfc3fd4ce591e6339433f970299d309a4aca4ce5807a00e4a7c87fb217223ccb3088e2999705e40b48f2699870ab489b82a6997700e401e848d09d612aa65bc8f3195b184cb794ca9806e00f46d8909707ea42aa2b9c2070ae5327ea5f90cc91e744544798c9f195224d2638cc71084532a688a803b21c2260c2b0803d007253e44b38685090e4ac44c685fb2aba234a64fd115007a00e4a7c8967255a465440287a311e61a1424388d305825c7c4c696d1130632762b092229937081c6b54c99890e4b448e64c978b4e1612644c48728ad1d9e25b8766990f18049704c81834a3af263ec661095931ee7888de11d6d31e62818505090e0f8448e4c77a972140a63ac33102d2332a638c3e7090131a66928e5302fe38f2631c1431cf51f362b087cd0e5649f262dd3a3064a492a62cc04b008e17b42f082b098af0394b2143c987925b0a62ac2771d8931460b682c9276d313e017803f29b90ade14882b6988b1a0c9f7493985ca54823cec16916351e6604083750cd612aa3b7c15103d51bae0a886ea8ddb19fc16281768ad70d9c1ca439bac120472040cce50102127c681438d876e473a1c2c3bb239d0206672808107aa15942b392f32e99083e8778cbc810302041178cb70aca15ac10794d3195902066728d03094a020463c838519ca340c0be8c9b071a4d74628438d81020e140c48c78813f065c97d408199ca340ca67838501020e1404f8537196e339468194cf19da313c3b78145071a00c402c879d18aa139a1c6c385013e339468194cf094a539204fccb719ca340ca678ced189e0e141cd83f11272027c3b7814505e23114908409f9a063394a678ced196e313c2b4856507360fc4252893918ae0e34039806f0ede0e140a2935d2782027c01080790f3200c40be86ed0dde325c62d86f7096212dca828c81032e04aa3ccc14518ea31a462c8c890f321bda62bc76f070a051467294cf18aa31dc01886ee92733394a67838518c64f04a76439b99ca340ca6783850102340c67294cf19da32dc49c8c4f07360e1463e8c8718ae05fc63884a518e931c6a6784a5084e31dc63484290c72316463d8c7101ca55ea643cce5299e129420b8c7718ea10a49e08c5898fb340c67294cf19da32dc627876f070a05140189210988b00cc0178c448edf534c632439b870a051467294cf07361dbc62a846b0f321e3a62ac4b1070a3394a678ce9096e33c4643814d29fe32640be84a518ed1dbe67294cf070a02060658c6329da0204a94439b828a138c3ca876f18aa037406d8c6319d2330c1cd919b19753156271879b193a000c6744c4f99ca340ca6783850aca159c2b48f9f07924484213838d096212941f88417189e53b462a4c4f9a0633942b2856907920e3420b84a5299e0e1429b94e51952313a62ac145193a313c0c48c7692730e140a28ce51a06533c2b285670ad233cca7480dd12723e7c1e49121084e0e3425883f1193924e6681893919f2315249ccceb008a0e146728d03299e33cc06e94e9028a33b42528c7d00621bbc49c93d502fa327a67cc38519ca) (ReplayFast.packedGroup 6 0x1cec15b48bd809a0124277868b09ad22e60d181a11ba122d602e805b03d614bc45a804d008e1e7c41a48b5808e0124458ce2923ba3c0a456d2ad256a1f9a454c10728fa4c1a451c4c326d1133e0a68129025e133ca104893810231341fa8cda911f121c32d47698026442a1cac0131779002e37c87690156002c1ca487f802609240a694d32dde012c0e5887f044a08a489b8689284204b426684cb0ce251ac16585b304d24e1a43fd4d3029a009c0fc9587025a132c338487b8be617d45cb486d827e0b4417b40c38876030a42ec11d2be60d4242ac44927c11f0635b92868e6f096c15a87c10e6e577a422c48d0d16491a3c3c58d0f0e10aa403c0130cc21a6ca998257268d1ff61ef86150855048e11a82e505f6547c09147cd85260a447f847859c0237dc1478e188d6b12440b945838d16241a13fc5f904b60ad413f44c59d0a10b60c48d8e87ef0094014817886ef0efc1bb43f380664ef216ac13b023d09ae13580bd01250a36232845d175d0a2e2d385a90d360456344812480d31d748f69195100e4704283406784d20aa2032c01300ee094c12a869c80c7004c079910704a61a7201ec013009248f201dc4c527d200a41d6403985c632f201bd3cb0033573c1af40178e62200c3594015a3f616ea009c015108a018c00b8019002600dc4474017807600f42c2401380c6005c03388450b0647ec11380390025018e2c191fb002e00f40338069051a16ea01cd08d052a402200cc58323f6005400c8037806e160a00cc92d0b5224a2009c01300c6211403280c51c3a005c03388450b0647ec113801300c601940628019007200ec6fc8df11b7a0a3c16982d11c0a384c1a98e0c806f01940318037007a01a49c792930ba617849c684230a86120200ac065022a0054232893b0b0621741458583002e00f4146c687250656ca145c065022a2514031806907e211f403385bb128216a4654401580ca04544368065108a04544498617002a252430080190cea018c03483f108fa00dc01e806704b60ccc15a82bd1afa406c66083f30d690456031806900ca0fc423e8845006e00ec033811508ba0af477b8854822b018c4228067057a188c1ef806900ca0fc423e8019007200ec01e845d051a0454145825b085a406c73a8fbd19820b4caed880305a90a2e00a828b10f50b5601d806300d201941f8847d1f7a006401c8e7505aa330400a803d07ee1f3486187db0d5e25f464b863e885b00ec14982771f9504564228039006e005c01d8d291ae235f4168829102290a36031884500ce0af431183df00d201941f8847d0026031400c8015007200dc01d803d1c42345c6f78dbb1bfe10bc1fb827705a60b543c287fd10f50a2e2fb80190cea1ab422e85f70c460f7c031806900ca0fc423e858300262114062801700ce200c3fd87890f76190431d85a7051a10b4630838f2ca61c6414582271be90a3622e85f7108a005c033828d0522594c1128cb8904f17b420f4755856a568a2c1c75500ca253c2c187fb236e1d5401c803d23a653e44b345838eaa00544c69371003101963aa92df0032209c032897510fe00543aa898d0bea2114454861721be50bc40189830f76190431e84650b4e160c49a48278eaa211445482b510fd019600a875525be263442288a9003201940318037007a019c0348827126a11b41f3841f10fe1824199825b21be4e849054827a5be1d544228063006e019c15e964110fd00663aa88d300c6006403488a3115a230445a88bd104e45448fd848111720ea4465888388c20e4c84c4827915a228c3aa88d321f6209c009884500c60304460888300d222c245ac8ad11822114441875511a6018c00980692c560a94060882711631204aa588b8915b228c42288830eaa234c0318013002e019c9548bd1018a22e442e8827044e232c05388ad043637ea451c7550d0e234a42ec845002e0064034885c911740446bf827b1f7d21d60c4817d1a85219e1318296802b219c34391f72da21a9400a801700ce01a48fd86cf0b76174c2ee869b0d720b2c24b867090cf1d544698755256224d401e803929f2259c95687a50e625b444c18845115221fc12d820706624352430c21b229d2176312868d2682145c1d4949e8dcf0cac10386e72891216616295b68eab1d54445862111462164430833910b921860318037007a01a48688d8f20ba182c43383f520ca23a4241485991621d54451888b10ea17cc43088590c4200e401b803d06460b4c8688d311d2a182c2b7886711c60fd4a1448b1807200dc01d8e691aea22c40c78fc8916322c43aa48a39116218442c875510ea081c451891c90b30ad442c48618eaa018c4228067057a00dc01d88c710b23efc6bf827b20220ce443088b50a22379a463c063108a019c15e8755007200ec4638fbf1cee0b4c808833924be4062463c88b0eaa21d4031884500ce0af401d925290eb018c4228067057a5b4401c8037007621d446382b51f7e39dc6bf88cf05a24044806835503123df2467c039006e09ec1698d208eab1d54467884500c600ec03382bd1f7d1d563aa89311115233e3aa888b119e24c615a887a91e7060c79748cf8eaa233c3aa887b0eaa222c310884500c600dc01e806704b617e410382bd12fa40746bf8cc512a623cc3ed893107e6430a4a9c03b007a587c2c285f12b55247601d8fc91163))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9c27985172c5e49b4b774773963e255a3a3c4710ed113a6279868b0d361a7c2db85b9060213a402688e71a1d13a634584f32af247cc0f1803c88d71b5417387730f2619ec29a804f00a2015401a874722da245c2fa91c510221eec46c85a72d7211ac3c7922109d213dc1c5909291b319ec8b69219122d1d1e36a82e70ee61e4c33d91b90e8e23642c1916d123523668dc87470b4e2362473cde725f1236630c867b238a20448b587c71236163428a838f10891d1e24387470cf6236445986750582579c40791c48f2724fc3c9867511891e4e33d88e709ee47144069189101e256c1c787930a2a14744ab883b090e4e2c16088c48f2713dc4228957255a4bfc493477385ce1b543b9879292b7186433d803300621d048a9858d0b4e1a8c178895b11891e4e4bc88e7118a19d4160898712ae121c9bc8793101e5b5a4c3c6190cf600cc01892730b060bc42d382db242616324bcc03501020e3c1c9895709e61a2c939848d0b06211418084d70a3204a4b779381004e50fc63747738daa186433d802f006a1dcc1c9929910221df43e3858d0b4e25e490c88d90c0257724bcc6d50ee60e4c30c867b253220443e3858d0b4e203c3a087890ffa00cc01884f724321a8c17888b30cea256a4acc67525ad250e1a58cca90ef0acc94747738ee622ec43b880d0dc64dc243bc67b2c991dce279868b0d36169c2fa861923be20444ac87bb0cea18ec22e92d311651d1e30083e1090e250c2bac02f006a4ed2173c6d50e2621dc4758979222a262c2f985750f6e1dcc33d91830f7e1d1c85c86190d8a00cc01882e705c2233433b82da92f322842f985750f6e1dccace88ea92b70b0416d490586020bfc6f387570abd232634c836290ef00cc01a95548e271c4c43b85630a1a450c990973f262217c4191890510e6097c30885d090ef143c95f89268e27143c38985fd0bfe2192389c02f006a1c4c9da877b0eda15d2389c50f10ca4c840188339116631d447a4575806600d42d485748e1b11941fd4577806600d433b85768dab1b5443b833111911b5601780310e26170c2e086d5024a05a40c9870d236e43f4886492b8cb20c3a36ac71310ee1b544c385ff258225e241fc64d0c9600bc01881690326535c38647138e26192c0178035107e24ac1f083ff12874c9c3bb483f8daa261c3058511107e25e433b88c8907f00bc01a80310716367474995b30046009cb71809c8e271b544c3802f006600d4018883f03261c4c922877d0aee4ed44bc892b0a220e2c6ce8e931e9e44b40359296907f057c0b4883f0249227eb1e86c4907f1b544c3802f006600c419c831b063a0afc464887704b20b747b982848dab00bc01980311d2a250c43b8603066e3ae43578803100a1cc438a828504b6227c3b1918f0326256c4c481630daa20fa7f8c5fb21a648fc7f84161805e00c40b094df21753fc601980350ce615da74ace951fe224aa74ad0091d2a0492804c877212e200c9c983e70bea00d4040867312f2182462d8877113e40243f2901aa12f0f9c01a80810f76425c33989790c12402462d889ea12f1cc492283e70bea00d404080330aee25e43048c5b113e21dc80dc02f00665a12804c6170bea48642d3965910ed3fc62fa802f006a0f841ff877d10064b1475cc67511913a5619785f5005e00cc43b825f002f005c1424e7b834e04e41718cb72a3e44aa729d587029a4e7c09640138026482271ec013241932d60098cb49c43004caa04e1d802659d270cc0132c450e9600983a48eaf004c3ab4e13802656a2706c013242d094e00982529c0b004caab4e018026441a6ffc013269537e6009943c9bef004c9e24df180264a226f7c0132595379e00992f49bc3004c91b4dcf802648ea6dec01324351f4600987d09afb004c8ff4d71802646926a1c013230d34d600991aa9a4b004c8974d0f8026448a016c013005901de009807699ff1aa40ba4cf98276531a679c621194d332e10d8cca84eb09e413a8d0e99e3296c1978a7e99db363c13b8fc899cb19acb55808099b71a9cb1f4ccba29e4604b6b4cc584564d8c12586a28fd3158433b82c10fd1330633586610cce59ba65dc01307ae47c265cd2a50356068c75f4cb782720472656c1b5230932a60cb944e929f185c4a7438d808a0e3263ac67718e91b9e12f86e6843b08d410e41778cfa05da653c67d240d325e33b96e098f319cc9b64c618bfe329a3fec45d0ff9316e35496de98af097c62d4c4d829654ea5e7c14b2eb52ef61a0972e91fb0aec47e44438c5e110a58fc61b25d915ae19e93d88187039c06143ef876a15aa135c3ef04d500ee1e6803a931b0a8462b42318462550a4c1c0cf2ad9124e347951c8743124c1d0497d819a5bc24bac0411e05259e0d9949492a70d0c872494f8bf251a24a4c2672b81118e30a8462928b19dc9264941806a54321fcc5f707f124ee00983db04aa486a498c10123b50e3606e838c925324a482c86bb125a24ec95889309277081c7e789358426093c126835a92632c5c04d80371b3524b61988b1e9253416435d94a304223f3cad68275203255d448ec31d0bb64342474cfb32116068c71448e3865e4d5a45ac047009a22d4227852d117b123445e48d39e02389c0cf8fb0919f3c040d28e269197066c6e748c7891a13bc25448c18ba61764228473b834606ac75c42b78466) (ReplayFast.packedGroup 6 0x39440bf8d228e8b01cc9ac47438bee1194b63473f8c025154956473d85863272399c7cf06820d2c550472d81c653ea392c56307261fe21cdc5650ce1002699983fa800f08cc39286f70152001c004839a8e53094caf64713890e45241c982e9097d1b2e33f868b09de49cc246858305e2169c17681190d951c46344869d06ba0d6c2da85b31b9d1c3e34485b10d3911ee1e5843b08f51bce260852886230b140b483108aeb05a42ba46d582d243a2305c2bb0ed215da2cbd0d10c161aec352867126320094014802b01420b2c8df900f11fa46122c0c6890b6649922bbc69d0d3e24ec1ae457590261d7486b44bd82d20c2a1fdc8132a450fa60f08360860f07841af42df816e07840e6423180861ca411842d78b2e446a104c09b0efa1cc49d383fa832b4ab40b493da82c30ad4ae5405587d20dca029c11700a3009c1054017805634d41b940018daa02d416b8323006600c400b800112de233443c85f911d60b04028897b0aee19dc3de405190f200cc34180511316445494988a10c5609fc12d89472bfa1caa028c02f00624714408880d0efa1c3c2ba8193125e057c304972d00070e2cad94001806600c47f880010c06215c33a885b05820822000c02f006600c43598803100a1cc438a86f30006000443988c504fe064c33a82091136057c15f93b680071acc402871510061cc401780330062219445982850cea000c104400180a2511c0004051805e00cc01888bf10e219d486f88031002201439887410e2a0a1416e80038326096415f815f0641000630886b3100620043fd88050f8e1eec3a0879121721c54b64863b005e00c40ca81d70a6e477c0008825116e234434391a880030004027805100aa014c01980310cea082416f86590ca60b0417d858d0e9a1d440018701023a12f200bc6d505ae0c8c01780330062005c486887904be17e42c04017802e217c2b1830710fa4454343885302c217d440e86b322a2200cb06886a860f0c1c30c90f910b51c362fa93cd2cc10c1e01780310b86098c35988530ff6201488a90b90e2a21f48d183070325005e00b85c904be096c4449115122619ec8b240178c0600bc01980168de700bc01980350c021acc401877d0e620ffc2e782850aea21c216bc33925621a941918035010200bc01980310de623d4457885f07c2440c3028741276a1ddc8db91d111fe1a2c24692730ce20bc415f82d68de700bc01a80310de622cc42b81690c0a064cb4393b48de700bc01886f30e2205a40c946f3858600cc0188741107e0b722c0c169050a57bc0c94575805e00d438644e989ee0e1e343869e85cf34f46d484b71b410b6e1e8847c85031fc48c09298816b1b5438982db016a262c88a86872d2e228442184f70d361a7c46685a705e223ac1a48792816b13dc36a871305b60b9c4bd84e912ba186433d82810d4623ac17888cd058215d436a871305b60b9c4bd82810d460c0447584e912ba2064421846b128e250c45083870ed237bc05a94b1054e446c2c0438792f600d41c3892f23a61e943be83f888d7079428e81e30e8e1572140c4e912ba186401780330b4e16dc2dc846b0d3e198c47582811086079437989470fe21f0c396925d05660d7443c832304f91bce0f2802f006a14742ae845908da24bc1fd85f70efe1bca140c619103200bc019834d2212204439887c708661fc492d8215128e228439981e706c20acc43c85f904fa0a0419192e304be2432399c62f00ee37bc23980b9055617b490f446b8c3219ec40c82f106021da446688eb058211ac4218575869a046c912910888d70b0440c80330062078c4a387f112861f0c450873f1bde11aa274c619103213cc34587c50d3e23342d385b70b720bc418087691bce23ac2748843069a4e24160867b0e920bb408c848d0d9513a61608819006600d4018851903c615744a387571c0224bc1fc877b0e8211ae16b83232b350b6e17386d5006a11ac2ba81e52d2e260440d82db0b721ccc4b284f30d16146434f88d109d21574180894d11e21d5c160893310661d141fc473385b6169cb4b8733129a1fc46c187c28e675a5c16d84f70bea169c2db881b03ca184428e889103c615743bf876908b21bce3f1863f0566497216dd6970ac623c434187c512ca4b34b4b803300620bc4468867505820b6c39e84870de515d636a857525de260439987c512c91cce2fa88f1105613dc90c86a3126620cc3a1877d0f1222444a683930ff915d636a85a70aea260441d9465127e124c3b945758f1e1ccc4a6884b0b4e17d436a88f110561de43f8896524e64b4c41989330e861df42ba47798f861cfc4199273163e2592399c78f0b7216dc2d385f50daa184427b8733114e224447896030ef51cce39987c30ef22242399c84b0e661ddc4484833806600c417888d10cea0b6a399c62f0daa43f441b88330e661dfc448d1b90aea24ca41bc62f10360c043b48def01724ba2419c69f0cc619e42c788f1042a20cc4718912906700bc019826925c60aa419196e710f920ae16088d08f1f16dc2d386d50c2200d404094650f1e20ac41984f7222a2244343869f05e223741a488d890571a1c88a85a709ee1a7c44a88371056208441286810726086c24386750582544244ac2f1112a2c7c47083491175225658f889491b323743c988b69177238445d879385824dea3c7c68728ca)) (q (ReplayFast.packedGroup 6 0x56f437b8ff504321b6a3acc663219d0a6614c871b8d124ce214cc299174a0bae19c892885331a240b58811248a081c9d185a70d3a0bfc1098fce852f19fc17541ad86fa2eac88a8ac282d7237414b952306fa239c4868627053205ac5d58ba52cc60a942b0867713be2e84243888116b21a1464c87d309ba491414593a282d7189c14c868905860c94a2490fd11c22fd488a82a52cc651243ae871b232a1d643c890fd064a0b0c2fc92dd11e22b644f98be30236473430b88eb02d614dc0d6490daa460a5c49382c31219249e1be92df17552436a918297121a4b7c5fc490d91ba548c14b92df0bf20c9448b8be90d1624345ba491782d2244e2438c76921b0c7ca2487590e9243f419292dd17ea181c35d857f11fe24dc34182f106a61da42b582eb15be0854b1b48ffa622181c352869f0d3a125c24f94252b6607d42c348f196ea598c15289cf16d605ac89d48e7aa460df414b88dd17462fc42fc82c3064a512488a90fd15ae239c15a8bed10ce2db2473c6890c4e4b7414c8bea91c317fc96e42998d1223c214bc8dd052e2f5c14c8b6d0cfe5a2a14cc37d17e22e8c88a825f28922b5c3ad875d056a1ce48ca829913e258ac8e98be0852f11e446e88e705860c9412f94490eb643f439888e10bf223fc5ef91150d0e2b4c96e82b504fe2f640ff91670b622f6c14b8b6891ff184cb3b8b6891c3237423c88e711c2512247ec6290d124b745fa88f18b625b62475c5f928921d6c3dd915691cf239c230908091cf239c5cf48dd91ba2964473d52306f92376161832711b9238e53a91151449237646e8a6911c6548c53a48e3a22a2894b6288e18eba4654b5448ddaa4629d488a86872cc60a94512899914d65b1424387591492046c342945312a5236685b8810919b20dc40648c58586578ca2485a70eb61d6435192450e820bc464f4509966a05a41f08508917f08ec78548bb81f603e475448b782d20022264c4c907565b2c92848b3805200ac16548af8cfe43ca453d5132a2e05e2450c7710036549244dc5c10a091f3e12f87ce912b181485b489196c2086c565488987c214042438a5d17762c6cad08ac691032d641608b1690fb14041f0850302c6277a43ccb6705822c92439cfcd1fe640e4774887183de0872435c2c1148d217e523937b1445216e550821b1609215e52d8b1927462ec2429ca57067a28c241fc3450682288241dc2c3032920de86d918902d2563c28185cf125520ce19c857690575cdc73f47b3868e05ac3d948258b9e140240ec3e10bee1194b8040c794a220ac53080c715320d0441280c7103a2a62412c825152d20ae4158a97018e2a64528867f1066057c51f8ccd22c62a1493988370bea4e5a41bc0c7153219fc1a5834d145a267c8df832306a61e848ad964d14f520ce0638a990cfe432451f482b818e2a64528867f06724ac48688a6f0bb60c740af83e127324712063c0c7222a28b2063ca51271e031c2928527150a29ec41587f984364522063ca51133e0d249c780c714f6146c152899f14a22a1408d87f91f2e4f2477540c7933e47ec54a8a5104360d241448427014e3fd470f80c9018e008c0368224905747ec54a482582d20cbc86c834114a120760b492b114de0f84282919507f5206e29e91e30d65206633884a706ea02023fcc1d715191efea2c87a48a1f143c279868b091a4bac28692bf26064e0425396c309ad1cd661585a706fa2f24549825f05860c942ff8207274631843db87bf21fa1cd4187818305091f8e1be8bc9064a097c30885630f9f17e42e847738b524e8a1bed73f0f9e0df48fb8339169a0f8452290d108ca176c18e815f060e1dcc55747cf86720df48fb86bf16651f16164816d06350df619c86bb06f91ef65ba846517251e4ea0680610e211d5e19887568f035b3c53a47118e8a3804a0683892611165e72a818d1a4d0df62cb91f706720df452b82070d7e2dd4a518211010a35aa1bec597067243442ed85d30d7e47dc16093210e22220453a8a9308ca528c18c831d060e198c33782c914621dec2bb92e50f0205bc016837d0ed20784807835f0f1e2a6c94e821b0b523ffa3c7d49f0b3e0f2434c84aa8f030bc43378663063e1a944d29185069247ac54d85810b3e1a6498c4711867243442ed94a30632198c183877b059208442cb86bd0e22009400d857706021e04a7994f107aa1a6a3bdc77b04491c4619c94a30422165c103878f00921c423c7c33921a2176c18c82c90cde198ca5182110b2e174c35f86bd005a1e3c2bbc57706b51e3e18082ff25ca0df43c083c9093e109434d4781a5ca081ca7c812d0e230cc47604307867243442ed8319059219bc331831d2946174c3c0816f060e0aa41588047005a15dc30592e506fb0df427c84aa860f0ce486885db0632198c02583070ef642f2183c33921a2176c18c86630b021c4430583070ed11e0686885db0ba6499c0b98089055a0ac415c860b0b0208a23bcc689248a4e8c9b987790ef70924125869c8ef3528c112459786721afc8fb8bf51532261486885f1063e4c8461584650136581c3bb8781236e1cd4956968f183e2bf4345848d24e613bc2c191bf060244a425583d50b2e311a3b9c5f904b6185c15a86410fb64624b4d90c28eaf096cafb47518bb60ce418e815f08ca026c2f883e1227d0de63b49272802300441bc47479c76) (ReplayFast.packedGroup 6 0x1e3c97986130b0611fc59f87511651216e399885b17562f3464d8a6690b7214c1768779a6362b2a399c73316090da603783688e87403ca06836980ea0af213ad0d10ba64a4c2ed86bf0d7a0d6c1af830103a209d41b48459201e1544446877903d611e41eb88f10d36198c344831910ca16740924713964a2f3453388790516325a2cec6bb0d7e14f43d887ad0f7642e48ef8bab179a0a2c3a1436984ea0d6c18082ff06be43442e9859d225a216c0f081b3036a06c4a5883690e252246345920490b70d6c180859d225a09d417f835f21a2176c2ea86bd0d4a5bbc0ba94a30632198c164885b0a9e15140f481730d360224a8985b32962089c389485ba1a2176c2e9929306be0d6c18082750b3a05d418c94a30baa1a94b77912d05fe07ac07194b1044a216c389ce292056401c78187131d41216e8da866f21a2175435d86a50a5a32b427793188e270a4c17480f9026a06ac42e459d84ea0d6c180835f12521afc86885d32526176c35d831d0b3a227499081eb01c652c43898f268b3b176c18e835f006e174c94981e5126616745928bab19362f322cec35f03c207942ed831d06b60c0417f85d31dee0a3447883690b3a049449a88c1071e477c2c8881110b622449228772926b06ec7e3929520550a361468ba308c22e7a499ca5914ce214c52f94b108ca06ec854489d84ea43442e99293113a265c533834d148d227686885d50d4a0d6c18096ef04ea0d7c49486bf006e174c94986bb0d7a24cc0f580e329621c4c7df889d1f9124ce2a28fc712660cc44de4933834e3b4c76282771a7522ae0b1899684eb4c8413a48859e5e3d6c31c8f668ef3403c24145a186060d0c443875905b109d61ad830106be43442ea85d30d761af435282750d16160c277848d020a12ac1ea94f111564bcc0128029005652c470c42758d7e0d6c1af8929006e43442e992930d7616843bc835b06020bfc1af85d3252614b40dc81bb03c252c441f8369125e09d46fe8ecf1fbe00fc14a82e905b109d613a8293007e0b6476082771aed0b664428ac1153e2aec55b82d92cc124be195883e84eb09d46f682771a251de63bc89332cf623c605f94b08b430c0c1ad82ff06be00dc2e992930bb614a43bc967b125e160449982a9296208a405295530b4200ac1d888f08b4314a423c88fb0f5616844934933907e0cac7e3492f86020bfc3b495172a2624ae0bc94928ef30c0c0f080e3068652c441f87791f8d24a635d8934924f24345c08bdf15020b1412f832b032924361a08b7b16d2292c2b086130f9f0cac3e747ab8f562ddc1a08c028f571eac30f861b18451eae4868341183e2fa43d58a8a921b2dac5c28a4d0f57097c3d548fb91ea23e41c98b830682306a47ccb790682302247acb8f068230ba478d05f060a3d52475c3932e75239e5ae8b5b16be24045ac48e3822a2eaa46ecffd20863f4c4388ef8911f176c2e98b0090fb21f454f834f137521f61a5834d134d214e511834b148d20fe41f885290d300d4019802f1add21964328bc917260cf457c486590ca2b241a58b5e90cb0d141a08ab88fd71aec35f829916562e8c62b8bea8e271fac1a187130fff0d0c5b3834f13991fae3e98759153e28841038aba8fa72b444d5834d15611de63bc875915a20d344d54779953e28841928ab08eb30d043f5471386960d244f54343868a0cf41a189dc8b3b1a24b0585a50b3e0f3c3b443698456349434485b32986167208ac11505d705ac14c825f064a184c41b8169101a0c3c361875d0ca24cca133c16908fd04560b581150696099c17543078aca23fa175cb590d7605ac14c94a316de0844176411582d60a6408a8ac30672433c2fc86bb1566198c8ba8ad921720cc496e4115822a0bac133c33916b10456360816b05321a9433f82eb06460ce45d185f922ea2044407880d217249143dd8791231204545d285650c0e1c6c092836917421c4c8e88307173e0f742f18267017e56e4ad9956322420a9ca0696f686d323ec345858324e615fc2d383530ed25b24b38862f173d0c1e38991d1173e0f749a941158bf2081c3ff877302290bae0b5829921a21aec2e985db05d60c1c5d282ed840e0cc47e442eb848a084c15c82a88533086452c8a4906fa0d2c1838a24843329241a0833d11c505ae0b5880d21b648d40b5881104320afc1608a4916b2491419c92e321a21aec2e98b6f0ef21dcc5b8421982d620443e3880f043229b452c837d06721aec52480c70cfe19dc64e82990cc61a249718a712b3a289214cc37d149219fc19c90d10be2174c35d80c70c26203c3a488110f76491414c82f105da0a5c10a82eb0b3e29c42d4908c85d7031c43288690b4e1a642b8863d0c760da411980df08ce421409d931285330ce486885f106fa184c40986e510221eec34f869d09ba169c31e82b306c6074429d421985320864175812484330bac0b58811248a1dcc3088219101a462440787490f8e1ce45ac8ba50d0658140d68ac30eb2163c92b82968eb31a0c10a87590d962e823acc6bb0aca23fc1a9888f090e21f415380bf173d08660b582990bf2204c372880d2312204439c8731248a1a9433c865f0d0e1a2c3ac8bab11ea23e45d18b59024a2e843098773174a181c35d8323111e121c65391d110fa2e7c0b1816502ce173c1ee83e52e1e5814561862f017e17bc70f82670156))) (q (q (ReplayFast.packedGroup 6 0x4654ac749298daa231401b837d0c2628cc33f86c5264220444068813147a1df48c486e510391b56462803721a217c42e986bb26422474494892f08ca0f8404d83fd0eee43f436a9293164924be1f08b47169a2c742b0911501360cac4a78aa89253184c4948b47072e2c72494c3fb232a1b943bf881c923b07d448e48c583ea00dc86885db0d7e4c840b588c512520c7458b492982d20cac79e48f58662081c7318f211f6e05f49e58f6c8ae30bfc35141f5a64207d42b8815f006e23d449488f9169924a63098ca709de2cfa47ac1f50ae2057c01b86bf11ea0fec0049195090e14141f084ef165123d60fa86bf11f223d459948f9a522434247ac1f50ae243442e9846509de4a4c2ecca45168a167624387f683eb4c840fa859d0ae21afcad8815f006e1aec0b584ef07c214143d491ed11f251242ec8bc311ea305247cca83246a297c47ac37d0c26329a2ecc0370d7e326c0b541f58d760844011802703ea17622cec59d006e1afc35e8571094256c43c7459d8b3a1b0429a857111ea13bc29648f58d7a15c425086bf2b6200dc47a459d86fa00dc35f853502d61af42b884a12b62057c86885d302ea13bc47a90c10b391dd69f686710b8f4cec0bc459d8b3a2a2c5338a57090e49a41628c768b3b0cc4b9e45718d7e56c40af80370b3a44a43ba93210ae205ac1f08505232a0fec47c45718b3a44a40af803721a217c435d86bf1252171c3db83fb00124654242864b090e141425583e106ea2cb45948571125b169c2c149298eea167489486bf2b6200dc47cc37d02ea23d60da859691e305ac59348c5806e1afc44ec16b146d216e30b86150c222b9a419c0e506bd20ae34583a7073a4c023f5c18f031a397a3e0c47308e201da3c7d19f1d1d165e2cb8d5d1f0e063c72a45979056062c2cb4775806e422a3a1c325118918cea0790a88c17117457142b18bb6174c158459d8d761a8c34f8689297654cc896859d0d761a8c34f8689253a0d6a2ecd0cf02f1048e25b81228aef18643e7421d9d7a3ddc10e8f8289eb2e3452783978ac21f3a175c2c305d50bb6342930a859b23e422e8b6c84eb117453c42199b1a3a0c0c48f8a806f4c8401b40ad948a0d344c940598cc60c6201bc27512521afc01b90d10ba64a4c35d82cd05da01641cb80ad0aee0cac10c85d909ea47d22ecc6bf006e43442e992930d7a086427a9091093e1a8c1ac8fab031a369a2bbcfdd215636c413d821909eb1e042328341149d02b613a90d10ba64a4c17682cd00b224bc15d82b9111e24a435f80370d761d14a0683d707a213d4351866106b202b47da818d1b6102b61cb8305015a367c0c68f9a815b15bc05643978656031a056cf27225a12aa02cc2ed04ea24a435f80371f92363c8398033047a15dca0684790e860f5c1e583d10766109c14486a320ce418482e8359008a3e3406a814527f6016437b8775015a0e5c70a82a11fd915de17690730d7e00dc6c789291f920b3413a90d10ba64a4c35d86bd20ca176482e849f0d3615dc34488f50b5218cc0638c2b2cee2e322ecc3f50ade2fd41a08b6e8aef434435e86a306b21f02176c2cd060609d486885d325261aec35f825505da50342dd86892c16182c6e785770d3224bc943886485db09d449486bf006e01bc03983b306d20f6c1ec83cf07aa21a43c7869506ba46d417690351f9241946c7905d20c2419c11d80d907ea01141b3814726250bb616690d10bb21af417681b32b3255dc85490d10ba64a4c3f5846508ba23e23f5c6bf06560a623c7c27506d20f542d983d907b6018412a85a7059a0c0c86885db0baa174c352857706b21e3c17695f50046022411482b085db0c1449486bf006e0bb46a88f511eb609ec1fa82188f1f0b34181827505661afc01b928720ca363c82e83f50fd50bb67e483051e4d0b3613a90d10bb60bb444782cd0632198c33782c90c1620cc97292650d3216761ea84aa89eb223465d869a859b09d417682bb0572434444789290d7e00dc2e99293059a0c041ac876909ea11644468cbb07a216747e48d75031a3dc22cec6bb0b3a363c6cf8db10ade24b4063459d8d361a2409286bb0d7e216c52f878f0b39216e13d905d20e615bc04d8ba48f1f031c2d4818d20e513d613a82cd06b21afc01b878f04ea0bb415d90d1111e0b343b4830105721afc2e992930bb20a3442d84f51c425bda42dd0d10ba64a4c13a82b3059a0bb415d888f0ed2216c1ac82f10d761af434d87130cf21a24092889d0c3209d415990d10be21b0c40885a9286d22760638bc3125a1f0242dc2f121a217c435d85a70d3216cc38981250c3219eca2186c2859b09d417682bb0572434444789290d7e00dc2e992930bb21aec1ae85770d161a2442d86a3253a22341e782cd2dee0a32166cda71faa4194822827b059a28d242dc4f91b791d5e07c94d885db1afc494803721a2174c94985db0d76216c18c866305da017c17f883285db1afc35d90d10ba64a4c01b892904ea216c1be82bd01de227417688f106962e345b78b0f08ca1d5a478cad91556026c1988d8e913b1afc35d90d10ba64a4c01b892904ea1d0c42d837d053223c41a5889d145523c6527889d88ca1e3e6d39065031a3eaa3a8ca330696287a176c275057a01ac86885db063a44b4a51822501de0d740af83190cde198c1be83691252174c35d86bf05da) (ReplayFast.packedGroup 6 0x4a4c368860f0c561c840e293c1124a05a45d1828d14be16745dc496f830605fc72a4925924a2054494cf111c7e06246a4492588f22e8c1468a5f0136352a40ac895102a230e5b6833d15ad2256527833d1455205612f830f0e8f1d6c3ae91952d7e1c4612f889482471a9401b833906ea0204988815d0d2a49ac2e38355060200342dc92bf015e0f5495881270246311c2ba80b79252071405b85288aeb14b40e18f6482bb0034988849f094a16e495f92b10e3615b4057803712b60dd40408127067223fc33c8687024606bc1c684bd02ba05d429681c312dd05761ea815d23aa078440a44bd90ca184c0ee438da5624afc0d7871b169a2a4c3f18c2e83bb07745498c2f1792077e2b187ce83bb1b14408873103ba2c7452f968f15910776362880d21b60c8c0ee84bd16190776161944903f506be01b833916562fc41758ba282bb077c0ae4123918624944bb88e512060f841a08574801b4c4424f803725621c6c0939121094a16e495f856d015e256c1ba808107aa0ce435281af0e2223fc343852d0a52109c00695b1036a0d84a06838d03b900360068357038a0574b3c80e500ed003609180cb0146120c3a3800d01ba036406980df1aae06ec688400d92f23ef4006900a92f3035c06d80d11abe06ec68b47478e8e34a406b8e748e8f036406f8d208247065c1b093cb03be07840dd91190e8e048c6c381831e6d048e006813f1d8e3eec7e881231fad1d1e73e8e911c9239c474d8dbf1c660b840a382ae8e23129424f837501020f541aa869524d6171c39081c527821c42390d2f10a591c460e2955f0e223d7c6d4817f1f591c4692a85371eb605f474c45c7a7da171a0d7c97b06aa1a5409593ed02ea5c6c0bc412b9d423d940be8fb2815f00dc4ad837501024ac409383390d4a52b4057812b279246b40d78985025e23fc2b692bf0e8a1a1c296896f038618cc0ee89791edd070e0b1816913c504ae27d9427025502be9588127006e0ce435289851302070c0dc81bf032e00dca56804912b60dd404083d52562049c19c86a50ada4c4438d92bf0b72127c8908001035e0d8447f87112b9e1a1c29480af23aa37bc0658cc50e4207744328f311cf205f47bf4721871a21943a3800d0e4206246b647479d1639947368e870772051c11d804324210e361c6800d0e8e35d2057c42700d604cc15e82890e3a02bc6ba8e690e8f06247b847219e0e392c0c18d528e3b1c747868d590306394238ec747031205f46a241dd9f0a412429b9044815f08ec00681dd015e0e3674c8e610a6e3a6a0eec1dd1a52037468e41dd81b2035472c40af815e396c7ce8e57008a4842057c1dd0e3a1c8437a80af1b760e346dc4981806e256c1ba80812562049c19c86a5035e2614a568980930b5174a2f8029128e04b434494ba930315b44bdd04f1fb625e60068ea092df391479a8f25001b08ec168800c92b715f4a31495788f20c8c4ad8957162e0a346d28a3492b72ccc8e18a4492af184c25e8b0d160e28cc4a9c09b11f912f616283410cfe1b1440690db0979167e6968d8505a235ca264cdab1ec2060c74e439b82d628dc2cf8b1683f70f840b481770aea28ea0d7c3010d2a508a093c03706721a9434581af07e207ec45e848d0b0649cc27782ff06020d4c1aa893f22862534a7c83d523aa251c38d839b0706132409382cb004602840bc8953108a072c05b83aa92a7148c0e1847901e91326277848d0d16481426b852309912536277848d0d1652b4082920509ae148cb65494786ea51740409250927f1a942ea86b7020a12a247ec5f708ca5144a2544418efa581a0d7c1af256211040b585f103f658ac345803706720c8c35288bd0b0649cc1808353022a2eac5ba831f0586097c0b485f9217e0cf4082875d21fa2b7ca7c919511fa311cb5496710c5e2f7a08ac03706720bac440811488835bf40fdc68b006e0ce435288bd091a160c93984ef26060c041a987692e2a19c408296ef1166231ca7c920509ae4c6435b871b1f3e111c22084490bde59b40fd493781c603941b04935aad248a2499c3e70c4e1142494d493039e0724071807683f707ec138850f80420b2a0d7c037067206bc9588b16835f00dc19181af2562167c51b41afac564ac40d7850f165506beb1582a5222a06bc551491d8426518c47cc2ff0d3923d63d287a90efa1cc48f683fd2bbe18d4af048c585822d7a44fc04b049601da43fc0bf25d120566f7836087d337bc1f480768dab0a9c43f81c48d770b0462245f1853205aa2cfcb330c2659dc58341af937e2c1c0d78b2685170f84310825b216e1e9440897250a0100de48e803683eb5a3c33f889e806f43442e986bb0b3e07d401b9293179900de47c88c507c21b5401b944912661d720fac8f90daa231401b86e711f21b540fa828a8b3f23e440a86d5118a07d401b90d10be21aec990828b1786026c1fd84650efe581a145c331040e1aec145907328c63f22145d0d10ba61aec35f86bd0b4e0a2c2d484a1024a23d4344820d0b3d205636a8037289247b440a952291f300dc36a88c507c223e4494857582d20c9cac68574925323e44628a470cfe184c01b86c51022203440993210efa4624372881d14bd23e686885d311f24a4c53348f983ea00dc47c926902d23ce236ac8c521a2174c36a8929146a24d49498a44926b0f8401b83fb1267)) (q (ReplayFast.packedGroup 6 0x2601b80af04ea169c95883390d4a0bfc180835306aa1a5434c8009095624fc02992e5020a161c00e80210ace179c2ee94d32e2a028494982a9072a15dc0598cf504e207ee432889280131a6434a803706aa0d4c18082ff015e09d409383390d4a19bc33584911ca6041425786b7001215b42bf871b0b0e56cc9468245003e008c3b4950b03f6445415380b701ce14b485782eb0be318cc2ba42eb9f463e642728ebc83f700dc19c80af0d320c0434a86a50cd6041425786b7001256cc011950b25621c6c248866f1ca612141aa82750b4e049c0fd857725261b44307862b0e42071405282eb05860b144bd890116190bae092888111ce17c41608b1c83f700dc19c80af0d320c0434a86a50cd6041425786b7001256cc011950b0cde049c2bf92b10e364a342b684911ca612141aa82750b4e07ec94986d10c1e18ac39081c5014a0bac092828d11ce1c4c52f87f717451c4e2f88ba111d62e7a2f8d2ab0f4a1e243e3927924b62b12175d2b1006e09d423c832302d20bac40a8c7685d73d7c1758f131d4a139478a42eb8a6e3d6a0fdc037067202bc34c83010d2a1a943358105095e1adc00495b30046542c2bf801f0ed2124417f866f1ca60d5413a812703f602dc29681691ec907ee01b80af04ea4ac419c81fb07362eac561834b16b107ee01b8339015e09d434c83010d2a1a943358105095e1adc00492b10b4e1c6c05981252b66008c050848506aa0bc409381fb05d62b449bd8b6685d7049433d809b0fee12f46ca85371ab907ee01b80af04ea0ce44328485038711943fb40b385e2049c01b8339064622cc2f880b3024a249c42f40b3907e07ec5188a570ad62a6a004c0af006e1a54242835304ea169c9588127067200242c091fb0166070c17580c70e2628dc51a8a450ea207ea389c561024e00dc19c85f10cee1c4c4cf8a468e271c4c41f81fa8e27295c1768a8a85d7169c0e1869905e200dc19c832305d5070e01b8339038609c4389809b0b421cd20e1c86b146a29143a888b6816719bc31489492c1634d40598768801302bc01b848504ea169c95883390386445400485778aee21ac51982c5146915de32b871312f6026c39a82c5162215dc58a4735963a23f443c47138e6a0b0c440895310f1002634c82f10b4e00dc19c832300120bae49789450e26097c093803706460bac5fa89e3832a307a175c25f006e0c8c175899982d24f6cb4c47138e262f0c4a98ba4925f0c8c4978b17163a254c592492f84be05a48fe830e801300dc19c80c7125e28cc51a8a4502d20d04004492f8ac2049c01b83390be219dc4cc892f133f0bb452e499994a65d2c526492f925e2a6c1a081fa925f4de43d19698838712141788037015e09d42d392b1024e0ce419181c3018e158445985f10cee21ac2fe892f024a288c6228a46925f0f844978a2114a605a4ad2492f85da2a1c2b58a289167287c5208a330ad628d2435c2c310d5070e2428037015e09d42d392b1024e0ce419181c30d824a4c307862b116624bc4cc82c30582239c092499992f62404162898892f72c1c1628b16925f0bc401b8339064625ec49785610bfe26645838b17165e15ac55149999312097c2e84989851a1fda480cb0916222404585492f925e2cb24bdc2f1006e0ce41918945125e05ac5d28b6f067a2b62497d6af0fed22ce17888b3118a1cd44a248c5925e2caa459cb8d184e2bd42b58bc28e6b0b0c462471f897a123e39a8b4c838700dc19c8127015e09d41a983550d321a9433582ff06021a54082848f2a5616ec1d983d9256201bc05185a7038609c22d0c65306460b0c1628a9f21e62c52138c127073626242d082708387518c73396d528c6070c0cb88b310ca026c6938d911af635746b6813d008a08e438f48b381363bdc29b8d6686db3cfc7a183f51a91070e0ba852d06da21940e18f4886db18cc87b42758a1a13dca3040afa56200dc19c86a5001a5174a2f802904ea02bc28684f7176612a434494bb022d09d634a894683bb119413a415d96662c5c1a28aa2815f057401b92b1001a517401280a1005600a41ea836d28be0f24057895b06ea02042d383390d4a22cc4a394250cf21a242dd929d297601b412581170906500c1b0936103ba0e6c14c8989054e06ec05f897b1fb6081c4ab4989873609c44c3c98115be04545514981867a0d145ba4271806e0ce44c08ac283bb0d8401b86b70142169c093833906461a940ee82cd0bb209c42f7860f0f56221c16c8ac71446261604d82e685b320fc12f82d906820b140ca8af28f57260419e83450f56158c5cd4981806e0ce41918733124e2604b008bcc930358043bc492790a6299a3d5c7cf107d176614482a7014a06ec05f88dd051a1eac22d8926859b169c4328289054e06ec05f88dd12ae0a3439a8341059907761b080370d6e049c19c86a5124a09c42ec85ef0c1e0772492c289054e06ec43945d9806e1adc09383390d4a09c42f7860f0bb224944bcc6c510221eeca254925924a1e943d4924523da48d453381250ee62f32492c3e12b1e22222ecc39b024e00dc19c8323124a11942ec49258d8a0fec4069195106e22221cdc03706720c8c1cd415da5620034a2f803706721a94343894682470ad4433400da622049c95884a5257e02bc01b837501020ce419186a5001a05741aa869524d60afc2e38123222a) (q (ReplayFast.packedGroup 6 0x5740fa92b1024e00dc19c873303be08743448581123a09c43bc80b7040e11940138fdb1faa1dec2948437087a1692138c03706722b445e683e10c2e568205bc21d0d1224742b3803706721ccc09386a50ef2081c7ed85291fb2189c35b965f08ca3f543a28483025a01b40f080b6843b00dc19c8127024a09c42b6821c84e300dc19c8bcd0b5215d210ec6130d8620348c4888883bf049c01b83390c0e4c4438d800d016643c424f83890d361a8c17f830106aa082c00f8023004e1da40bc9587016d05769588127006e0ce4191825f02ba598c4c3821d05b2159430393110e3600340ef80b3004e43c4105849f0ae108761a2833d162a20ec5c541dfa5620574b318987024e00dc19c83230d4a02cc0ef86072622459c8789515093e0e2493586a305fe0c041aa95870416007c011876902f202da0efc2d9068a0cf45cd8b9921962c520aec1f52562057412f8127006e0c8c10e81df04e20b140ca8aef05f3158c166c6110f9d09c655a8abd115a2ada0efc60504be0d1419e82712526183c14581df170d0a2e95687a5216e195c0ca427197362e2c4568b80843b049c01b833906461c6c8fd85a105b20d1419e81951715057601b8339064608748fd898102ba045456f421d84be087456d8aa315a6158c16183e302d217e430894e2843b0cf45b48b71160e0f8c0b485f9058656920fad2b1024e00dc19c832303ea219494996630c1e087413882cd0516230a166cb83067a2bb2145c25f07c2121c28087a50e22195c4cc427197722e8c146859c843b225452f41f5a562049c01b833903ea07ec8fd9663043a2a3c53c8a6d14562a0c52f82630e490876b3191fb006e0ce4191821d04b609c40928b5f1746086c39b41fba56207ec5f84271824e4a4c8fd860f04e22cac59b8b490e4a2cfa138c16b0e8e512210ecaf915922aa456b92932cc6097ca2486e70c16174c3ad820915e907d636092b1073606bc0fd8037067208745648b1d16be297c30b81f4843b4ac41cd81af03f600dc19185a1043a293c4578a2a843b00dc191825f06121d6c39890d503fe003410e95b7040e2aa2006c6070b0e00348b3421dab6e2bd20fdc03706720e346158b4d17921b9c54941afa562049c01b833906460e6c0d781fb14ce28c454585a104c606520fdc3e107f64654956850502d229720d7c39b024e00dc19c8323035e18141f083fb232a1404956865505162adcb488ac6835f0e6c0938037067206bc5e084650b3906be19185a104be51d418440b3801202bc13a85a7256202cc0d7839b05320874b888271015e0024059821d04ea4ac444681fa843b181cad98307004e198434994a1095507ee05980af04ea52ec0f5803728c60a2495880af04ea06bc1cd829901664f2c1ab83390b4e15dc004832303f6123c34984f90b76092c15381b7037602fc46e8957051a045412f8bf517be2fe42ff95fd11c107eea5d92b1006e02bc13a81af07360a6405993cb06ae0ce42d385770646044c08b8027197e0a9c0dd80bf12ae04546308bf4835f06bc01b80b306ae002405782752562049c19c81fb2a66129c24786b7294252b40a88027197e56cca31821d054e038c44685d903d5087600480af04ea4ac410e8935111908762d38037256202bc0d7800903f654cc25386b7091e02cca5080272b660b340a8912d27960db425e81690ae907ee0d792b1006e02cc1ab83390b4e02bc13a8009024e1a4c27d84f9060e16eca31806d045e092c9b0888d03f6087408b85d9059a065c232907d206e3f2c7448fef1dca06d416888bb05ca0be2166c127006e0ce419182cd0aea17c416cc88705b117c630b87aa843b4ac42d380af006e09d405981af0d2613ec004830728c613e42dd824b26c201b444681fb06ae049c19c821d0bb30a2415381bb0bb221ca10ec037015e13ec34986a500124ac405993cb035e09d418384f90b76092c036888d26c2065c2d3946303f6087408293ed06ae12f42ba85f1107e119477b45f186da11942bfce890306364a2bac03706720c8c5928a67179a580456844bd824e15b43098979059b184c093803706720c8c3d5888705b2254c511421d824e00a4a9580f70b4e00dc1918d79063e224c6648c3d18ca184c3d582d905c604e442e41fb806e4f2c1ab812706720c8c352812d037206dc01d9421054e317c227831f112632bc30989570f560b643bc820710a506be958803701664f2c1ab8009015e09d409383390d4a06bc10e848f0d2613ec27c82cd060e16ec096806d284222340fd448faa6612aa166c27525621a4c18384f90b7601b444693610496123ca3193cb097a0b3449244bd897a15b633f867b0cfa2e1a0fdcd7903f508769588037015e09d40d780b30012049c19c94ad02a2045c89680270206124465f821d0ada197c39384a10d3d15b613a81170922040c01386a5020a509433c84a70d6e56cc38f421da56200dc9e58357001202bc13a812706721a941448d79284a129c35b95b328c615d40f0888d054e06ec16688728167002401b80af04ea4ac4093833906c2095405986610d2612ac25394ad0d6e15b42c395b30f260b5c0298023004e07b40358179057a0bac144852d0be208722b6d4ad04aa518c2dd94bb06d20f6408b912d0512009c11482eb0a5a15d47ed86331eee07bc10e42eb838a072405f852881670954a5e88ff2c2d) (ReplayFast.packedGroup 6 0xa6c3a585cf280d004e023801285331a5c9f941f383e6082a146c3c307a5051e0a08145028e3942145c5df0bd2114213ac5e50bba1142047c089011e0ab2139c40d2b1509c62be820c84b325c4063421f8c52572210ec19b1901084e0389680841311743fb41fb85660d820fac62f2ded05de0b4817683bf1dcc60f41dd8c5e21fa0d7c25f058606b60b4830f0ebe44ea093c34b2c09048e7c98e8d02fa3d1a08cc0230a1d02be0fc8228801300dc9588009257e143427b8275015e517c35184a906aa4b942af8029299902de34396508167046475d8199033e3762006c17d1d41002600480b7024e1c82004d38f0012049c05b880a8013049c05b852d006e0ce40ba80b305fe0c04097800904263c0c7b28fdb034e05a44de89e5040e22aa004c127016e02cc180812f001200dc17f852d0c0e4c4438d800d21e209141059121093e0e24000801f03da42bc3b480cb024605ae78182e9200d048e781813b216a087c80340b38246181c988871b01664cd43514123824e02dc29680370672048c351936902d63c0c85a852d02ea413c7b281a701fa54820b5c1270d464da40ae4123824e02dc296803706721a9405994630ace1a2490a812f020a3a84091815d9e060b8c82741238a5a05d47ed8f03209e3d940d382d11375045662a8ed2816f4ac4093803706720c8c05b8289222a048c0ef81af03ba0574294811502d606b414690a8835b0d04486861f25ee13d20b5c16b0ca2194c4c4825f133105ae294816b051a2c945e08bcd10f233bc46d416b82d6065616182c5162905ae12f89e302d618541cb416b832a300a08ac127022a2fa45ef8b75035a2ccc5fa84870c2a17e4342825f058a158433b83e328cd05760ee81af016e44540ef812305124ac40938037067218bc05f81f502ba19e434480b302d60ab497494b12ce20a9c2f6807105fe1ae405182452dee0d845e7838f03a256640fd8115035a05a44424115806e0ce408a8b1706822c1a0fdc0370672082410e81fb16be2e3c30c84f483f70d0458e81fb178508769588037067230bc3f188c484131a8c26e92b1006e0ce410e820916ce2e6c3de827102d216a47ac421d824e00dc19c821d04b209c661a82f9179909661a081251776121c9649660843b08740fdc207013607ea10ec037067215841048b25059a2d52104c4650a7d07ee4378d6883bb02dc88a92b1006e0ce423c862f017e07d434481fa835f048c01b92b1053202dc88a81270672077c063856103ba291452b81af151507760ee856106822934519867d10d6236a0eec561146a291c52e81af90d619dc1764123a562048c44e81af08f2077484041afa562048c44e80b7222a00dc19c862f017e07d40ef86790d12031c05985610bfa05ac15692e9296259c4153825900ea0bfc35c824509061a8c24f81af0f02184c46c86c4835f41fc7e5856f20e9048e05b9115256200dc19c81230c5e02fc0fa8689035e07ee059816b25d259c403a848283eb02fc317803706721a940fa85670b02582c0fd869d242a16d41f441fb86a60d5436a94b12c4907d605f862f222a00dc19c80b302d61a7417f92e8835f02dc091911503be02fc31792b1024e00dc19c86790d1202cc0b582ad2ce20a9c2f680a3042a0914b7b838f035e3f2c6c98277202506be958839b006e0ce419181af03f607d430984f50d8a4374ac941f58b2204920d7c465073505ae1a9835705720aec35184fb09f2545c6f7951302f259e20aec0bf0c5e049c01b844f237617b41f68443055a449c1a9869d0d4613e4a874123824602dc88a92b1024e00dc19c832308f2420414685290736097c66f850928921d6c2328c090c261c42091c0b7222a4ac409380370646109c23c812304be4204294839b19be116c30293df03f5048e958842708f200dc19c815c816f4ac401b8339016e09cc23c812302bb0a34840412383ea02dc0d792b104e611e401b815d024605ac478820910b22c22104d475289105ae12f832315a62a94373944908ca41ec572875b0d6e0822091c479024e048c10e827102d62a8a138c61b0ac6097c30283df2cca1bc43ad878b28921f9c553421d88f2097c10e860507be116c8ec885b19b244020d7d1fb035d048e091821d0c0a116c66c96690eee476210ec037064605ac5838b2f2d2247ec5994123824e00dc191821d02d6048c583421d8ac6188c12f860507be5994378875b0f16512492787e71615057695880b703ea049c01b8323113a057410e827107be0a2c1318e4d0eb617dcaff428b915a28a2138c27304e2289a139c0b703ea598c0d74271a56202dc44e815d024e00dc191861d04c609c452685f7051509c601b8323016e4ac444e815d043a39343ad87c703ea15ac92d82f10b4e1a7434381ae843b158c50f861704c617dc2e8415d82ba02dc0fa81af23f6598c53e415d816e07d495884272d8102de0fa92b1024e00dc19c80b70532057441f91fb2cc6087413888ad145e0cf4529427194520cf4526421d944e0cf4525415d924e29748fd9663024a22b452d40b782ba4ac40938037067202dc4408ac3162e2e845ac88e323f6598c09287f9173d02de0ae81f52562049c01b8339016e1a1c94991fb2cc6174c3078125051a087435c830700124cda10ec21d0b3a2eea10ec6050b520f8444487a5248a1df43dd911310ae43d4139863e816f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfa432b88150f0200e43a690371c1240f4799903f1f820a4c03f80fd06ce07bc118474d82720bec3a68701197a047407e8e40807339d43f0900b0072404a3c0cdf51ff23f847dc8ff71fce1e0473748158daa3b447778ef11c623b5c6e68ec30f030ed406888be800f409480090451df6001c71143e983a2065c43f83e910e221ec40a86b3100620143dd86e50c7a14ec55c828f21cd0fa636a83e90f023b6c719886f01a63c2a43fcfbb1ce23fd47f48ecd05a200e2433c49f071616ec1288866800f034409c800690e30ba4172903a90df3bac76682e11db5219e3c28fd9209a40144388f008e670b847d346bdae220e2c9b34155915e4d9a032c35f06ba03ac129403780ca15040aa80370a2518767118f5b034a3bea0bdc8cf1ec5019627d84f909ee1a1c0aa806510fe187446588c911b5019627d84f909ee055435e815500ca07ac074906d1ec6061c6d64065a22a1a1cb3181e108f247ec9dc88eb0566232c03288a502f621bc39989730c160cbc43388e491d70d6c34c88da91cf009453148e3acc611e446d48df91be3c7c75f81a71f2d23866bf8db10c72369a46fc8df1e9a068475748df833a4c8a46ec8dd1ced111622295ae91bb3a8c31c8e988ae3066c70f41558ae212842b886870d4e055246dd0a7205218e4859415582aa340c08248d982aa1a1c35386cf0bba0412465c0eb29d60192461c321067522ee128932e8e8f039403245718e8e1a1c27b9650816715c405988cb1d7515be2b78fb0913b3a7c7d8817d1ec51f362da80768e8f1d1c27d84f91176227c34c80a30d0e443cb3184f70012144c44a81bb0f99225627d84f92cf201941b047cd88f20d5c461860b0f0b1f343c2889d20291d1e343910f2cc622540dd94e701ca236427b84790e8e22da44ac1e11129236634c8936918b39dc0be8f2e91873a5c6d181831ead22ee27c86870d3a0d54b3c8768916f447c7be48958d0e13ec35386cf038a217e2ee94228c8b19142cb818b0342068c6e345fd90be125c24f85fd0ce1217e672885e880f4d24203477bab3e499c0b98d710ef51c6e189826f04da1c6a449cd9303123a22444c1391129209e2ed882687d70fac0494881827e250243fc87f1102362c0bf8f3a91030604440474790ea1d1c31c8889116e391a43ac89310ea05fc69048b78312353a3a3c747116e34a40bf8e40916f05f40c48d4a8e8f3c5c6af81830e8d0f061e09312916717542f28422915f127ca0043d39a860f4c00b4575a9461f142ba48ad84de00b2455c31b1afa248c18e48a59eae418c0c38da2913b0a547f1489585ca001a36ac0410da915c60598eaa8adf49bc721817f1a5515962b885650ade34fc71a489390ea38e2445c327066a2d92444c17d02fe34ba443cc6d188632c461d817d187d22060c68d4c90ff3e246b181871e351f363e6878484eb33ec13a487385c63e9a35ac0830d6921be399896c90d721bc4358e5c90df3a040c6818b1a5521aeaec8d62875f0f341d7485fa7e6107242cc1550209215e42881cc90a7184c642483f9ae2114241dc2c9005920565c8846116fd1f9e472846111bd0ca64cb832913451f8e0a788508fc339d480582d11f791f3e2fa85f92d6d1ef6b5a80c68f5717d4a3f936e8f27092405746d5808a1b523c0c3b7077a3bb23bdc08908a5195e32b90371dca0b947f746578cae3b5c1708ec88caf0b8c1748fe685230a4432b4779834e3c3a39bc0410e6d0eb6229844f07da0eb23a8c239047e3daa3a5c08901851d1e72c84a11f511d1607e89388e6f010c01f8dc48e6b012c12380768e67119423089188e4f32e470f8f97033e3baa2bbc57709ad15560a38c6285230a442aa81a303423702392c75915811c7e6b890fe8ca7194c6f1471b9a6a12b408883d28caf3c7c6f581a51d7d194e39d8f8e8c8b195c3298db28c8722944779549131d0f5632285bd0c850f262b686c487570f541b583c90b620eaa389cc7109051c4672c8e31033e36ea37dcf5b1f56066477d40918d4e18940488e128c1b15e4306460ba936182c56b46f1881a541a373c02102591b5601f8dca8d7303e4090437186e212b235bc04119f105360a688508caf067c0d18e2e870b01141c24653834236da30ec0ed0905181e26681308c0b03f473d45fd8baa179420f45f1885254fc2ecc6fb07dd168602280431ee916767f4823320191646ae7809d0c1254222c3c4cb198116160cb81a3033633fc64a457d8a86103c3a24577837e134217bc247044900e609a82e30072547c17b4575a6ea00b22b8c565031a1f822b7c185030e34722b2cd5b18d115567548f11033e3752148c291035206740d38dc2852331ec0cd81991b91001e1488006843b155410e81991ba1155678e821d1bd114fe14982e9000d143e6028baf15c615ac5bc45098d0e598c36785250c4a0eba27ad0a71b5a0fd484a44bd9c0e10a4810445b9116110e94a8cec87f723cc6bf43e99ba606e471443df84aa343a1e9c37f00590a6e10d839305350e6e301825b07c6188c1cd87cb0f4a200c92c864b27250e6e32a864929090e5e230861507c610ac8f0943087070e0c2c2438d87a2120a1b6c12d0389005e00b802c8673121c97391d286131fa440643079c7a316a17cc5590aaa0bbe0ab80f107290bb687e90b9058a0d04a3642d9a6fa469a166c10127850a6e053862305de) (ReplayFast.packedGroup 6 0x4f2c13a835708364fcc34e88bb01f50abe06682ae950708d411f8fe4812709bc0494a7d8cda19ac40c4a7b849e082a53cc07300d61202459d1bf2e6922360408375116517862f08a71034e3742319c6331f65066e0cd8f9103363c640d48de48bc306a45384325864a17821c6c88d071a50ca538ce1b1e9206947744a6fa82a0c7413783d28fff0d243ff40c381860094a9c4a6d94da0674b504a6d9e92068c6ed4a618d2a19c252fcf1f1bd606a47cb432985c632da0cdc3291e8a066c70b4329833a068c6eb432586520c9419989e89483386c774819f1f2928f65208335066e28f252dca93149e0d0452f4a59ade62fba376cc19178e2e440b486ec94a3189cae48c288fdb2a4412f8bc718622e4430987ec85b30b646184a4195220cc45a542d9985a0b642d48c28865b0cb4520833324650cb65a58b1d065a28f2520ca91064a2f1a51fcdef10c928d6076958b26924fe2517d0ad1e0212dc84f4a2d848a07ccaca4a2b8cc2129a484cfb1031a36b2479cfb103163a7a445c88b16091f4e4849522884b23cc21247258e4a1f4a1a3c347069a2d92514c3371469289e33e867f1705171633b85c4944b184c23f4a23a31a458a50fc0c70e7a290a4f9cde903563af24f8c5e70cda32d419049e39e923a3c0c18d98810f507c050958b010e114a4cfcf651b5e060c75049999d1a3d1c0c18d9685b32e4461682d915ed262630495b2915b0444b9688ad0641261e07384809303011c026844e92f7463487686b092f3148c23c49578b864c524a9d27f053d24fe49f8fb28e8f011c3a3494985c639f2278c4ed09e2544a006c00d24a924fe75081891b5d175e2eb8858927317d48e549378bea45cca2248818c26184450d47598eb20d2c3e9428fa1ce0a3c1498dfa8caf40348128e772042407432b8880926b3a446cd81831e990fee1fd8e768aff15fc7a1492f925e24d40d381a91ba524d66ee81ab1d5d24be70f8eeb034a3d32493c3a7126500360068f6487330d9c1da83988fc31f8473b49259ae257e2491c18311092476a0f9297039d1f7e3ef800b0e0d24669c0962c90f3041c9e14781a1123c040d58e268aab05b43c0413d827a15520cac19510f11d6619e875882c317e40b0490f8bea5b22436c23b10d9179609a941684eb09d42f246b9826a1ae2454c1512ea90fb60de88a887430fb41d0490d8c2e5792480c13b2db50ade02182b680c70f5c03147878c361e1a348c6911c3123fe3548e0491fb580c3ee48f9869e0d1c3e948e391c605d22f4c1cd2b7e041c01645d78bae17a421148f384a207f2478c0fd29b123be18985ee91d7406476a82e3201917962f285dd08a5238e354939a91b31aa418a8cb50ce109de69982771d6118168278ea10c0a0b447ed40fb9d3e41348148f0121123d8c7ec80fb05a239ea302d04f20563d9484586051e05233e85493ff205519a6334866d10b11d5e7818ea1209e422c3ab90b491972a4c15a8af88e371c6c19048c98c5e5954abb48c1aa1e0dac63e45af878a16ba3a8c7511ed208ec7bd48bfa2d222be8b888ec8ad315a42b385e50bba2c82452c5d30bb60aa244ad3490641106e1f388c1083521aeaba886a83f3012c0fc83d290770cecb96883a912700c4785487fa85a190243ac5f30bf2031a433c7c5022d217e9a4831c902b4a9c7d9461d9f6236b40bf8f6285b7103416d40078c3a001a32bc0d301be381a003c657000d156e285855a8fcf035c06c9024898b13147c64231a4aa243c1188e488d9f06340c58d30843b08747b246bd8cea1aea2e3cf631d3e060c6d6401f803e4e3a14dc0090a2500deb948f8c803f00dca4c801e853307cc2f740838a3e05d2032ced50342406201bc4f70d0e01941eb803721f6502201bc0650d0e007c01b86990106594201bc0b70d0e1a7400f806507ae1a9c29381b508f252ccba986cf06be171c2ee82990ce2125c01b40838a4e06d4a5a836080cb0a6c35e80650d0e007c353808327860274b8a93ec85371af40328699003e06d414d46bd816e1a1c36780092df6144c35e47e1831235fa3c0c16f0dab0b1c01646bd803e06d4b16429baaea0d82032c065016d08ae1a4829a80cb007c35e86870d9e1b54b7d80830bba149c88786a724ca1a7417f8065092e19c49f8929b06bd01968fd822b0d9e177400f92b30d4e57349f993f100ca1e047d4906303163a5a3c0d6830fcd1b5600485130daa13ec34392651196238a36ac01f0d0e1b3c2ee85d30d4e1b5424b86710a2643442e3c3150b8d1d364498f8e8dab58b435ec01f036a02da00fc4f7003d18e60fb82248bfb05f40c58f3c8bc327244c9832d1379142643a8e4e87d30f9cabb4039807240b21b1c21306c50b2e0c181851b1d007e00f80b6846306246a841ef9e0a3b5431c8efa80733f942c59020806f174cb59401f806e007c34380390d32225201cc68709f613e4b3c88f900ed00de27d86870d4e07bc01b801f007207120f7c85f0d9d00e603684fb0d0e004c07096fb0d9d007e343910f09f2149c01b86a70a121b3c0dc81bb0bba00e49dc81550902007c34c956706b5007e27d84f90d3a04143b4801f00360074165809d0bf905562f085d301e203a40aa40398d0e1b3c312860f0bc2174c36a910f09f613e40cb92b109ba0c8c46c83550d3a169c35e8481113e0d5c433841f00025d4411785b904a2)) (q (ReplayFast.packedGroup 6 0x1fec87e830b061e097c52d400782b2078400382ff1c420d6434c869709f234943b485a3008e25b41538039051e226200bc2e51fe5001e00b83d70012001c9c780f102b2559424083f100b20d5ca5e8735004a1aa404987c52946057c0d993ad02de1cdc045804d08723884700802d146a08bc126836506fe21a451e90331c2241bc7708d8d20b604e406683c081170f9c22b83d30c1e03ec4aa4025804a006c00e892a804b4e3c0124059802e0f5c07884812aca0f9c0038159032e016435480930366022c08884391c420d6c18b912d0bde103c460827506e104469d683d701e21204ab283e701161aa40ac84db225a0d6c18a95c502221a4c3ab41118ce24fcc24b842281f711fc4bb40938d520f5c078848102b2524c4f88093039e508c09686630d1200a41908a632ae1024eb9683d701e21204ab281b7017610eca0f83d31a6a0b2408883210942128c2ed871280b3005c1eb80f1090255941f38007271e05640cb805903664eb41fb809301f63884531950f04eb16d434e40fb90ca50441f384570c4e08b470d9039202e3ba47f980d11111024eb1c90ff05fa08847104059802e0f5c07884812aca0f9c003938f02b2524c03b8093039e01641eb94a910ca421ca0589e28127005c1eb815901e2001ca498077045e55941f88481271e06dc05f843b10ca40e480b8ee920f204e4a0f8d9901ae250483b849f210d022e2ee964508ad0166b1c90ff044200ea00bc1e1000e056400f80170d260f6c02c86a9011615a44c08e1d284624ec12885b506b6216430281b3062a4a34227408b80b2007c00b83db02b2078444f8693000e022c0d9816f04ea24ec03b835b054e16e42da8317062a236431883af084a34d2045c159003e005c0f083db00b21aa43498007292624ec03b89f110b20944a11860480b3007c00b800700b2260449d96570115016600f801707b605640f0889f000e01640d9827512760a9c045c8652115016600f801707b605640f08007292624ec03b85b5075e214c1ad832300120164031cbc712862f2202cd08b11f6428200bc017000e018c0458093036626040b694a31ae20164229408b800e024c045806280b3178c02c869c811703ec18d4063800e024c0038017130205641ad8025801213e46f7832d10ca415200bc08b004a05bc03194a30f8a001c004869d0cc61a249718319075e18c42f68017093e28f48344025811606cc031800702b2009413ac04d0f3e24f207dc6630d39022e031800702b20d6c07d87c5063a04b404581ce81f7001ca49806302b20096004835b09f237bc196802481270d5c467406386ae233c003c09307ae00240788007036a056489295650902149c13a80fb0d260d6c1b9806281f706d4003809307ae03c424085270372056407d42758f8a29bc51e827481f70f5c07d42d99e7239fc0c18d8881f700240cb835b0d3a1cd4331831b065a09d451f82d8802f585420d80168127024c293800706b607840da81bb037205640cb80fb063a0c6c2f185ed0cc61a741ef845081f700241ad80fb12760dce4b9895511ca25dc3d3890281f705641ad80fb00120d6c0ac84f90e6a219419682d99e7240bc76e90570e8a3faa07dc00905720cb471083e90a2641ac8298f3b206223c476f4093803e14a2012c86520b1001e0da81bb037205641918357000e03c41eb8009004a007c07d8529086a10dc16c8373090609d41e688db2e5a1c6c164809307a50f3644684a30bad0dce1eb80090646198c33c848304ea0dcc25187130bb60c8443288e7083e3d1a1b9c6630e36236a16cc007036a007c07d8529087a05641ab83d7004a03c416c9565081a104c1b98669112a2194670886519c638921b9cce51c4a199c25642d98cba197c51a40fb800e03c41eb840301f6125c250849f02b20d5c01281b900120c8c0da8529087a10dc2898373081e09d446d86a9115a27c4477427592e62554386897681f703c4b3e4025801203c40da81bb004a0a9a003c00703c20d5c0dd82a7036a0564004802581f6198c9db833a800f06ec00f88c9004a0d5c0da815903c2001c294827506460024289849f092e13e41f88419110a03ec34e83cd0d525cb444a831312465d444c491310c1e111c117887505b2195c14788cb294a15b4a4343cd90ca144c1918ce3124619c43078627057e22ec8708865079a306c5e4841f12250f36432856d0dda17d41e648858012198c33c8693112a2194442841f11cf1bb431ac7a12389107e0b48bc8800f078400f8529119200941ab8323036a06ec0dc81590012144c24f83e7271a107c22886091c42239c07d869d0b6a001c16c83fb119618d44a1c56d2391239e34988e69247101c05148e791ba248c47048db90ca24d2464c4a100490f36362880d0dc61acc16c4025803e009446d852906ae06ec153815911920f3446081e101f5236e0dd801f06ae239c294862f055a17ac46d885891cf09d42944025803e14a4012801f06ae06ec13a88db10b21aa44328cdc86e3298c8908370883725b44aa88e512ee24f44a18898804b06d401285c681f74c1444f869c804b007c0dd80e90a5203ec2518a85004a1a249e5841b11ce551a542d5cd279503ee07d835711b71a4c46d40fb803e14a40dd80fb004b03a40ac93cb07ce1144710869d0b6a298c89080252a8d03ee00f81b50a5206ec0dc85df088e) (ReplayFast.packedGroup 6 0x1e243e387fd273a1fc45d59447179910d619785f519120cbc2438169288a01a43fd91b70a0e173c85f8b8082b704440ad8853086a1d3c5da44398f4a5cec3e38295229d10d6429867d0d8620348c4843503fa0cac67844358cfa1b0c406918903fa19f4361880d2312121c0b485070b9e43e45bf415b8222056c092861922f620348c491d322f61e8419b8cf082b7044442982668223056c21a8bc1184a0cbc0888c0307c605a49b54435883e300430f8bbf17120d0433f86c5101a436c91a8b42883f17d420f918f1759107e197897b065e2ddc1a0867f02d2107a212c76b16ed056e0ad8006883f17d430991692662203432694c886130b143428308879b06047d943c5901a1b8ca1543098ff646dc40084872bd10b7e1a08176839f2e045cc81cf23a5056e243815b0d0a1a2427b869b0b620c241e283e305be05a41e685070656287c3d142df8d0a2f4c5e582df16450f360b485070f4646545de8c370e7a2d5a1e2cc13176a2cec6058341058a0c9c2e243098612474c8ca8805102645bc9b8929916a10c261848335065e2c62184c5f5288a1fec85c83092cc22eda184c685058a05a40d68c79078a2d4216fc3092531056e34484f70d3616c40ad8b6516fe2e745899227172e05a41f1867d064e19dc16f415b82b617d4a228c890ff62e0413ad0b92cc1056e197888a800f0024003406382d2226c1964025890e0f3492c40038c12000a003c063000e2e440ad8c2d004a1a1c8d48c19180e121c88a8af70436453cb3987c282b747ec012400780c6009434391a9000e17d48fd8687222a1a6c2d38275167e056c20dd481262909d620d87a5232a1f1c402931504e9106e243850123a6172c59b83df16f10706a7381c1037608c2196c6af0ff646dc0b485050a06173c32c910480c7009419680070d0e44548fd91510d361a7c2d382f10a1e107c20d80631639107e5e38af7185a15ac5c8441ba6e217d440187c71912056a207d12d0b2d0fa631395c686fb198c34f42df8b9a141a012c02505be0df416f8c311526180c5a693151726306c2438c31169a19d4342972087bf1a14aae43cda32a592a1e2c675066a1abcaae87fb0b9657aa1e0c3e3229a474a1b9c5632ab90da631096f2862f32fc34d430b81a61e349eb42df8012289c51e82df0c6a3062175c67522c50b7e1758a27147a009430982df0c26289c31a8b9116961b0c243880d0fd24624614838b21c248642bd8989293a5cb4516815f2bae301a175ca27147a0bac3868b9116962bdc54891a706960ad424385f9101a22fc3f485a7243230a2175c6130cfa0b7e51e91c914b109d65a487f1166d09b61c98786835b05a40d685c908fd07f60b4973083bb121cb4c4025801200920adcb8315da496c60b410b8cbe29f2031cb0d155215ac5a4402580c62f24618832f0049018e0fe810b0c260cb4031410b83fa042c0ad81dc84330cbca2241fd800e08645dc8bc72cc2203437181fd2c4d08660858a2703bb184c0ee86c283fb1a249a141dd865e1e82095c2ff017e07741ac8058804b2e4c162841f004904463fd944482172e441a086ec80271a24a2d4007803e002410c84fb021630c460d81110026001c54983370a5207f430e8275090e2a4c2fa8977012a09b41f3812b1856434c40187fb0e6246dc412828284eb0acc8ad88ca84db02545498bf12b9e4b5c1f0915b0c92253c57c41fd9862121c0fe421982162a4c24f849718620c7c60d8513090e07f4354821924324384304949d265e509210ccc1b17261a142438a930c0630ac2b0955d169907f65e4841f26664d420e7d195100a434a0dbc6a910b106ce7428f8d02fa3cf20adc67d0cf6305a0a7d2751ef9042e0888013000e002451e85290216053c60c8b8315da2cfc1a586752919053e309867d029e2e4457b8b4b1522121c1a582c104b60ad43649139101e085410d8c9d14a230b20a7c67d23910536110941a821759e427d82eb0c5e00e405f82ad021617ac2f39422825b46549a841118012057c0888c1b1862121c2819195100a4f44549411182be04440af8a2482570e2c6fc41118c2630642fa919282171a5c1b04013a71e004a07dc92912de35740be8d26817702ec10c40c591e641b205dc7eb1aca062c6964093894241b201dc67d1705004e27d803b000e004c1ed86930e8e022e42b81ca8077024c0098007018a00ec1eb8013281a03cc04980072b7e002465d8735049a022c05d81c92e3607340b6843b07a609b416381fc8177001c42894a90255022eadf8def10ca022c0e4971b123a05e4080833b0b2d022e428812d2952008407d403b8126004c003803b02b61a5c02c8747017e0da201dc0930026001c06280bb0d52024c003808b039204b4085810906424fd42f185ed0076113205dc0930026001c05d80c5829e593c10940bb8126004c0038009018a07240e594a901ca02ec07dc09d06761592062c0930026001cadf87e32c9e0b7c432800909f21cd403b832d045e093419d90511f0e3fac76e8fc520ae40bc1e280dd008600cc90e4093800e004c049815b00b21a5c27c87468127004c00395bf011607240e5814f025a039401080390189022e0cb87e329321d5a01cc4fb09f237ba00bd039002e3ba2009c00700261a641b04013800e00e40ad82ff00b2004c4674059839605340e64039800e0d82012c7ed288a))) (q (q (ReplayFast.packedGroup 6 0x5a8c3f1964e84eb09d42fa84310fb61b8c22b944484eb17d421882750fb110c6309800700ae14740f295bf0862116423984710c821da40fd42ed800e015c176851d03ca56fc2318b550c2213dc235855d06c20d7422c82b3064624da231d37110061eec00380570a3a0794adf843108b211cc23684710ed2028c1b082b307aa4f4c2a682828863001c02b851d03ca13dc2ae4383ae665c7a1a2c51d03ca56fc62880bf19d256d4111816f0bd20e8c38f421fa4020ec2088c3830059015e0039697000e087c0888057184a0d14609439f92e230da1a2c487153a08245fd81e5131e10c202bc21f02220e7c6008289000e079402b81e512c610c202bca890bf2187c1f1895d12c2001c5f3917908ba026c3bb87f7233246dc3c184890916097413094b7085e1b7436d815f0f361bdc1a284f700ae260c6b0439f843e04440038b63073d096612c8a42873f0e7c0f2894b08610e7e309839bade62f72088c21f0736304c5818c2516ae474c3d2873107ee2a74088836d17f50e6e10f839b18022bc4b448a890bf20e7c1a58b88873f096c1f1839f0ca21954862968a873f0f8c92c865b0f4a193c8a2439b843e5a243a7821f2d122cec5748a7f079a0e6a0ffcae92d1e09fc3aa8bdd03fe4384605439b8cfa121c8c5933f07c21cac3ec8bdd04fe1d540b081ff2c22302a10fc39b000e0e7c10f8463168a2a2c86f88030efa2a2c4b581e522f210c45f44463a3a61e948ca877d08c511de86f971f14e9118e0f2964b148a235c8bc84311665087e59e8c03150219d424390df10022cf45c0868505824de464e8c11181a4cb410f84f70b350e7e1cf8b6312f6115e19a8337147510e61608456873f001c1cd839f166a10d653b90df0ff642e48ba8b768803044c921439f873e4f449b88a38873f19f424381e50ff646dc89d92ad02be59e421884348737001c1cd839f168a0cd433a85f50d5e200c3988af3168a2a2cb47827f0eaa2fa40ff90e1183d0e7e243839f07c6474c3d29195100a592c55785f5087229121cfcb3d0bea4c5440188010e622cf433a8951073e2e041609379080230421cfcaeb167a2f7cb478a8087370e7c1cd846288eb5c7c86f8a6a87370c34553839b1475118e59a8ae126e21fec85c91a716ed117e0ff961088af201433a93150b7e1f521cfc67d090e4cfc3fd839f288910e69c98649228910d65938b692e4629a2218c50b09ee10042af847708ea1da41b086a32a660ae496a85ba88031a2428584f70b0224145d943f796ae0cc454e43cd96760cc453f439f866e0cd42fa8a45231e28e21b6c27f0eaa07fc8708c3686d3000c57d43458142028ca0f802100d60db2188cb4306622a22156c62905590c3619a897a83bb17e412f816903ba0f8404d88f4850758b4a4c861c835b17e415a825b050504b616183270359021e004808682235a3c8cb9178810f001c08891e9025a021c0888007061a57445d48bbf0a3a0794b518a652c9e041c4889411090e35c4b1a87f6861b04b4043800702222f4c567851d03ca0c3421a8ba8861b0da45df40878222001c8f4808686133e346c782df82fe3cf2162c1e509fe022a110cdad20da063c74f4087800e0444096808683c72dcc2fb863e839b0c9c1958a4282ef189c1cf85b32c29052611085b52b8d021e0bb862f2ba202fc28e81e52d46593c04395bf28220fdc08385e91ae2023c8dd82b90f82052449f417782ee14740f2843482ef073416281e304c60cf40b483110eba46540bb9549184905de0bb81dd17f5078e1628b0305be2bc20e6cb89173a2afc1a2816919e504b6003811123d204b20adc6270d122432096c1e3000e044409689151782001c0f285f50a3a121c0ad8ad1017e5744b5181cd1756299c0af9411020e0f8404d95d31ae21e94a7091ba82b7056c00381e50a3a10d45d5944510061cc4b468a66825b07942fa851d025a2e2c4b5830915e602fcae896a3039a2fa4545810728220f8404d93511ae21dfc1e6430982d20cbc2fa82630c2e0cf495c84010ce61744218412d83ca147418480bf2ba218bcb5181cd2b7e057c083941102f235c404791bb05661164096832f090e01a449b85c9217d04b65ba8a57090e04b4b4c430988720c3418444478aba1a8c21dd56906c10c3619e848702d20cbc03490bf04be28c2184c1e50a3a0c2421a830c86130b1419793af0ff60c248db90fd0c96599a186cadf04c60c3221cc1e50a3a121c0b4832f288a1fec8db95d3086a2dd210ccde10d35078e00381110432078a1e6d63507f9078e27b81e3066e29740f286130a3a0f3423f42ed89ee1a243138bb32c1611aa10cc61304ce17d41978647084e08643fd91b721fa0bb455b97130fe6097c52641e38bea14740f2855d03c61164238944510061eecb5c85a70d4611ac18082ff007a011c45381c6886b11b42ad4431983e46e45f4430d865e121c0b480690619107ea238bca84cb0e4c24384392555056e19b8a668223001cb4b811102b609946128bc11806308c429832f07c6158ca2288032d622a2a132c15b022209946008c21177e477c40691892d51099620f815b8222065c0ad84351872304c4c58bd303fb0e4c30d86810ac6121c1f181fd0f4a1e8c3c487c70f2210c421584630fe212ec25f863708be16b4ac1960d2c321bdc13280a8886b056c0888435176e04941c991d30f4a) (ReplayFast.packedGroup 6 0x16435080130b4e5c1c61b4167812e4dc43fd91b723a6059a0d6d6c927522b320b3d3710ff646dc19a8675090e4b5c8e88bdf0b82172c9a283df039d05861d7821e82b7121c9ca4097acc6025a093c48719d504461978a28812f0024093809702ce184c088815b0bea464c0b0879c82b72a240e68bbe8223044416283e70a6a056c04b86130012049c0b381ad14762d0c8b2867f161506b604b8127001206b45448af10bf20ad412d8b890cfe0d2c89c88bf042a086c2d383e9184106b604b8111024e00240b3861326e217d43d08803232645d4398815f156e5cb4004816700062e143aa8a4c82c317d43d0867522ea0cb45ae41278222025c09380090c26598440887bb02c22894133918b02be17040d681af164506b68ad91bf276e0acc1a9866322fa23b20b0c2c52cc22034371880f0c26049c004867d0a6a4dc4243826702c208045e5860907164384a4e8a2c82c30f9c0adc307111e0f9c183915b19d218240fc835303e9049e004867d024e070c0ad81af164643cc556415bacc2203437188110f761cc4309937104ce299456781610eaa107a093d661101a1b8c40886130012049c512918b02be173c2e0972d0006056c386833722de031a0adc7c714862ab45898b4f056a0d2cace815b16a5049eb30880d0dc6203c40887bb0e62184c004867d26e2049ca51800310ea121c512815f0636096415f8331193a0da44bf87bd035a15d4320809506fe11644554127acc2203c40686e326e22044309867d090e28948c5815f0b9e1704b96800304b2049c55f897106d1049e19187390e6209ac1028755172e049c619425984b22952102c6a9040909ae39c86130ba6176c19082bf0cc658cc64e8ccd0f7a2e5c1a5890d2c0a30ca102c5670c4e1a24b058312840325c45b241cdad222e220e1c12b02ca06be2fa81ae82cf115c188416582560734591412b86620c9c19a8a648223002404b82c5022204ac0b38457288a200c3fd88050efa46dc3729705103a2e82095c111012e59844069189025609ac9568b308257598440686e32312184c9b8812b06624ab441b8ba88223025c08882c50c261f3c0b3845702ca28ec594890b22c9059e3e7861315122f9c1f0809b038611941fe865122c10596309845708ea200c3fd87bb217205948ad82b32d7645d45b5416588ea1fec85c91b710061eec398861305fa29ac56a891b123e47248bf825b056a50bc0b0827f23be193c0b281670f9624dc10282010b5e0f9436f42fd900a1b943fd91b710061df440e4111812e184c088826b2de62cc2135c6130e1a5bcc19b8a3682230b14b30880d0dc6462440887bb0f9e184c33e85350a264dc417e8c5122b633a415995cf0096091447696bb0b4e2dcc243913b0fd2057c5f9972d04d6044217ec6132de62b74b3f8b72840719d44af41afacc22034371870d287628a204bc009071a0bf404b81af184a2d144b58a8b21be200c3fd87310f7643f41cf8af303f22f04161924883f3528c8df8c5122b633a4971816f0572155485e83a307a506be00481f9035e2c945ab831f148906be004838d040606ba18fd35102d2465489d41af97a606bc54e42038012121c1c686750bea4c5419687fb236e111c8e841f98012121c1c683f703f22d5c46b93cf0ff646dc89d815f063615d458a82bf07021a141a241f980121f14101898f06da46fc8ad8ce925c605bc15c8555217a0e8c0fc4203ac96465489d815f237e0db204bc3e700120e34162831f0a6a0cec04b8c25168a2a2c86f88030e621eec1cf820315e50e7ea17827f02c2117c60f4097858a002419d83e7063e14d404b8203a2b633a462d83530c1207d602580390d3e1a8c3449127297638040fa4097858a002419d83f70bf20e341cf8b5711aa234455782b50c2e4f3c49b88030ff6201423387310f7646dc37281ad04fe18f48e8913b012e05fc11e83e502be059429d972d09be000ca098b5104061b5a1cfc00906760db61fb848700120e342208b0306da1cbc39591b72276057cb968b9d00061a141cf444187ee17e4243964b232a474489d85cb02be0f7cb968ac1000650bc5cc43f7890e002454e8a450bea592c8ca91d10b960f7c52b42fd80120b141fb82fd071a14d42898cd3090e128c53a8b3317f617e423142fd858a00241fb82fd06750fde6128b4515162fa42fa8477013611942208802871b0fdc19b833514890bf616285350012144c17e915b0576573c1ab835305060e347d042fd86460b1429a80090a26121c17e8a7516662fec2fc8d0108c70f7c5ba42fd890e4ab4231847f0f4a291417e8aae8947121c231873f16ad11fe243846308d7026c522446383862a744ac8a7486271a2489883131bfe19c2223cb670b960f7a218d111232a0c3c402895687bb309419a8b44868b2d5c63c8b5081430284b7280a285fb1cc40d642ed8046000a162c007058a5cfc04342c5800e09d602b91e9017d04ae54496f314e502fe02b8087000e09d405f81e50a3a0bb4628915b19d25744b518345057210c4b2782b3042a08a40af855d2cd600ac22c82fd07ba1a8c2d392770c261f3c31f87dd0fb6454c8c4858f2922308205fcc25090e147454e85f905da02fc8ad95d12d460d140958431058a0acc5fd815f18721a8c22c95d30c22169c659863e85db13dc28e81e52b7e11ac223427584ea0bb2218c1e50a3a)) (q (ReplayFast.packedGroup 6 0x160c42283cf007902a600084ef015102c6a7c83ab108902a61288005015202c4894893e816302a41188005295a0722054d41f000202a405883112b6102c600281ca8153001412894ad2252507c0e34005800202a40028251225205b2054c0010d1600140da82512252002419d811106be55d4435812b29f2127c24687990ee901e611b8384800b000427780050002094403c86a9015214640a086a90d160c04004835506a659e42b7888729f2144c2c1840924d60dfc62380f5016220ea0a0c00104a201e435480a90d1600142b2815703720c6c17f81e10cde070c34d40a982a625342c1407980f20014000852304a2002419d8565037207841624079800209440a98583129a1a9419d811119ad0016002825103fe0d5435f93ca800b000428c85230a4a001437981ff01d209441aa885f02de044412c80e906aa549400d93cb02ae507c20c84ed09e2349412b87292b0a18c466a8cd72a1100160ff93cb256209440ff9525004629ec074835510be0d649e5807902de044412c83f1283e065cb7f84171c2a4164742901120ce3f24832905d0526034c0548141078608e400286f683ff002400082fd02df000412884b1032e52b4972815304020084a92809d01da13bc2c1894d0d520cec088928703fd05b60b6816f29f10c462469488860f034429f42c5917a0b142c0876885fb1464118889d091a13bc175d4890a250b16345848d29f213bcb5242c385d23fa215fc2bf2d263c7a15fc181031a354215bd56f05190a662fe81851e3d0a3626282858d9e359c0c78e6084ff0604724426b871612aa12cce9f1ec606148364251a4e6000210fc28f20323f9414a8e068423507c4cf420587720efc8474201a56202820ffcc93190633441468cce83f3166478441f580d654c20efd4ad112104fe11f813e828f051c6aa4165808224020a3c1471a3e05fc71b4147831205f46a0413f846639aa09ec13d028e04fa095cc4b194a0624639411182ca04ac08841c580e6045a0a1c1c51d6904fe7c0813f0286396a0edcf871e7205f473f41d98b661f320e7cc491945071671681891a6d070e68784d68383094410541ad8a6e0a320b7c4ef091a1a2c2bb816f11fd059ea519410814b034415b409781d6101a031d46304a2182414c405782a20412012c2070bfe0a12009c52920e10006004809700ae004c0008025166a2d0c8fd8b410d0e4454553801f0d362c2c2d388fd121d00960008013012e009459d91fb16a61a041c991d306721e9426e87c70fe20166343933c804b004c04b8057004a474c3d287bb0d0e007c99e890e804b025c000801323f6007c2fa92930bba4454552938f0d0e2ce430886a71612331410d83870d360c042d381052e8e07048a9828f2bf5000604b8013004a018c02b8001222a2bc402c8bbf05860c9c0b496a90ebe592202cd1fb18420f8c230801f25261774307911515e21a1c3538b89070e1a6c18085a72846496c3e187c923121e2ca5b842f02be02949dc83550389000604b805700260094031929323f6183c19a86750bea11841cb881b126e01140e882b300b200041af4059866a19d430a85f508c22b3449b80590f55018e02b8c01222a2b848fd937117fe200c3fd88050efa1f1c8db86e5103a2ddc5ea959d24b6511c5fe40258026025c031802500ae4454949860f07c6474c3d287890f7647ec343801f08c23314217842b014a2bfc147933d07a9009601280638026025c0318167176a0b0c193816922761ea48f69649222a2ba20b3c94b13e21a9c343938f222a4a4c5748b7f23f6183c00f8c0f198a0e1c34d83010b4e041492d81c10f86454c14791890fba18f42e091d080c7004c04b81670bea4dc43fd91b7066a19d4243806323a2172c1ef8b5a82cf4dc42fa88010ff646dc33a929323f6178c24391d12276172c0af83df06422df415f95e68027004c04b8167166a2d149948b4282cf004c0b3809716762d8c5ab41678026025c0b38a23012e004c0b38a45071a180c6444167967a1c34096c3371471004e0098167025a06b45df8327171223348fc41af8b4e243a0d6c09700ae059c9b88013025a1fec85c81af0c3e1b0c33c88030cea1eec2fa81ac835f0cd433a8425175904b60b38013012e0bac5b1812d1769059e00980972462059c6128bc118060b0c0b484312d51004e04b80570a6a004c0d781cf0a5230040e18a890bf2076493b8c21238a204492287bb0ee65b24a238c1c83b32a249a28c1d040e0764b9682111fb507665c4815f28de45d20e7c097002606bc19a897b0869073615a8936835f2d8c0d741c38a6a11840e141af835e0bac60786190736121c33e8a25267e057c3db972d14fe1dcc0018c0a835f2d8c0d741c388f2144c85241af85d6121c33e86132cc2289499f96f3101e057c3958bdd14fe0f340ff93b7268a0afc64e8c0a8027025c02b801302ce30946118c0307c64dc440187fb248a1df48db850502be5cb454591d917d2000c0ef41678026025c0b38c3918260e4c30d80971826015c23083e30f7e474a0b3d37110021fec8db91d30cea3044ba18b808027025c02b8013184a0f74601937110061eec33a896512d218542fa84610f562b34320805990360f1c12081db03b24ec2009c09702ce304c02b85350a520f8c8e987a5236e1e243dd87ad0d121854230842f0a7214f405284dd03a2) (q (ReplayFast.packedGroup 6 0x2dd4b8f8b14823310e459987f7148903260b189388033142c00c40858bea184c8e28811101a1eec371863d10ee511200cc0190656006404285170ab902162ae81dd00320324042849b0a364cac08c8175094a02d41ee89e9141628040fe8a18810b03240ee80190936146c9958119094a021428d92ef0b4e0f744ed8a1907a6282c50083e30d0609b2042c005235a126c28d932b0232129434391152526238c96d860f010a165c09689b7143227dc5058265140104b6042822b028604b410040c983ba00640e780c882331a34312911d0b4a1c64887931e819300140ba851b2656126c35383750d0e4bbc274911524d6169c4a3948302324cb406482910329073e00281dd00324bbc34386a724d60b1c28d932b222a564416484e92906169c2528375080e065628d8195139e073c4e84195832a27bc4df89ad13ea121c35e41958c0206540e7c3f90eee1df48db88032e3e4ab44e141958a36556c4ff89c10d025c9a096c45d0259026e04d831f1345026e000827e803315740ca81dd0136129419d80190ac9026e04d81dd032a129435481cb0936073c2208231074610d20cac1cb02ea077404d8194839714d428c80be832b56c424d84a502be0a1435481cf068e107c20c409b83ba09742ae809b093612940b1819702ea06540e78c8f18d6062462093c10b0a31720cac1950c260b9a0cacb9d17a606549188c25067e245a04dc55d013612940e5409b8d52126c0cb809b039f001428a868b24e6160c26783ab09ad026e2528197235a026c191835f2df20a642cb81cf06fe06ac1f4409b800a12940cb849b235a0dd40a188e32b621f3c344912122be026c5fd8c25130a2a7204dc34d16e629541f0845f013645da0a1c19706be5be414c81430b2e073c0d5837e84bb07742ae85f502c624e412e9195100a4c5449c8b330bea0dd41f082530a0a1e948ca877d100a0ffcb8f846a84b7098c12d89968833283450e84870831117e0b184578a0a44ec1f08be6888f46b4393422b97ce2dcc5ee8add17ee2cc4160822a82074b94081831a87fb0cdc4d24275a5ae09d4643426182c644eca5b850507c22f5212ec163227652dc28283e117be14545f4401187c2026cb76877304c2097400883fe868f287430983fc84eb058c50641dd84ea0d1c00081dc868f1a9c343842109d1077613a853503ba12c4345927302a60d1c0ba842119fa32ac6738cf719420ef463394ad191510860029316868f0014354810485cf0d1c0b182bf07c2329c2828b8926fe2efa10bc2170b1d064e19181930136295215fcbe716e60d3465341dd84ea03fc173817511be0afc4fc8a0d13d607744d242bf8c260ff40ba841f057e0cbc9e0829104a6277a173c55d0a6609d407f84470202567c8c293c323b644a4351869f0d1254ac41f860f0e4e115c50e8a0d090e0b9c987818d0841115e1fe86130bea50d2223c0ff11be10d4220c9f9143a283495e8675139510d630983fd0c26107c19182bf066a46fc9e0887d05221b248b589be8657147c2ae4275a4e20cac29a82748863451c00280e512a510664fc838313950cae1959243000a12443308667090a2ecc2ae869b0832133c2d38407084228744fb94650bee4aac50084258f4a1eecaf84421a88a1fec8db842128ca496495589ec88434aac4fc432b8aba490c330866724e22ecc19586130922106420f83fd080f101c8ed8726883f51143fd90b9238a598433f825316d5106619182850d6a06ca203c23127820a421feca0b2de627da1fbc6c111f10dfe1bf8dde87d338ac0c78d3287cb27e422e8a0287bf0f7c5368f1d035237a21efca6d1f29072e11881cb2782068a1eec231079b4f041e643d3940211744fb43cd85220e8e09794db02610cae00284ce83bb0cac0ee439f82be17821cdc98112490e5e0cb87fe829318a40a44253a2d6242c8e241cf83a21912085c3b90d6d03ce07983d704a5021e00081ea800b341c0008005010e197c2ee84ef0841001632f869f0216197c34f879922520014ba64081896e17c2002c5e70cda00140e780091185001632f869b01020dd43358005072d042e085806f2eae4a02085c0870cbe1a7c000967a810f021c68340a3a32227ba043c0870a82042a043c65f0d3e028c0a9912d010d028e04083750cd6490a043c5e7010e19b419040878cbe021c68185410d36142cb8a80a2872f5c5404e4087872e021c0e785d522860cea0e7cc49039e310c0c38c8c810f05d429a8519010d042e33284f702150e5e32f866b0cda19942a2854910310e16030805b0905025e075809701450dfe6da818f1a190db60178d5286d3420429b9084868b10fc23c433990de0b8c1614331887e261a196c1012c590c9e541859c863f0cc44e441a394be068c0ce8ddc8627198c3344311859a0312184c4150c190bf6b958f30858b10fc95b42bd81de0af2096c3cd066a04b214cd57323b60b24971429381e2449213fc335066e264a128ce97031e368a100c74d0e221cec32981891a2d071e9b284508343071c0d087791d6907fe7fa88711dd506ce0d9829904fe39820e5cf971d2205f47a641a18342067475341c79f0e3b740cc8f3883870d54110416f882211e20b6c02304150506277801e82570afc18440f5a7c614aa054c0e92cf500f6347928519b5001601092e50955000600080050152078412882ff1122) (ReplayFast.packedGroup 6 0xee4168820b1f7d01ee0328f7d07563b5404f8e77026a00040ce81750152408481283b700f6038ca0f955312ce59ec6bf844b04d240343f382a905a209147df407b80ca3df41d58ed500f600a204fc0a9204201947be83ab1daa31fc49884a50942409480e9027097a027c3b340a9805201947be83ab1daa1cb403dce0703564062014c0651efa0eac76a810f204e04ec000819d00f639dc0a888a90ede4abc6bf80e3204a381c1e180a920220d54806901911d65bac08b8f2f005203dc1578cb729b2109c25e8707205a55fc1938c4e8153067400080651efa01ec73b88a91afe061cb758f2e80f701ec80880a9031e35fa054c07b000201947be819d01520d6a03dc0651efa0eac76a80f9006200040ce936106aa403480c88eb29b20ca4416902d0e121c1c3a9886d1f7e06b4035816d000201947be819d06aa0eac4758ed501f2403480c83290e121d4c4368fbf236a35fc0e2902500f6381c1ee898680f701947be83ab1daa03e4806901906521c1c37c807b019a083c4be8fe505124faa0e2c00100ca3df41aa83ab11d6403476a80f920320ca4384875310da3efc38386f90ec2043c81394d9205a00c409d8041078603648e7832703e2071470381831e5e259c1448351060605d20e2c07b2a0a25f4810828903f106b637c800100ca3df40ce91b526c20eac76a810f204e04ec02092af03d61dc481280cb01c635fc1e18e07239e01eca82897d064e408414481f103f1043e0328f7d07563b54000819d02b240a40d6900d255e07ac81280e301d2381c6bf84a11cee03e480c83290e0e1be4a8d810f205506b60ce800100ca3df481484a11cee02a41aa8d7f031e4042087c001033a109cab084bc80cb06b47978065204e40a425087e1021e40aa0d6d02900ca0fa20a7c0210389019681584dd03a200040ce80651afe053c1e9818d20220286a99825c80cb40a4815810f1e5e2314b7f902500024e0476a941f1c0e40ac032819d0a6e0f0c0d684b10a56109c18583f10141043e000819d27860b340878e770316097480843f982d221721f4d027094205f473b43dd887e40aa1e9cf7d0fc244a40a743ab833a0eac626902a87570eac08380e907f50eae9c081b9205506c61ec889e833b40a41ee819d1daa012426e83ab0509041e08381b126a90676814819d204a150c815419d87a6409c1e183e91c0e06747be8065205214d4142804d204212dc9ee923887a70f4c81443e9833a40a402383d305090f7681383d38a8240aa1d5c5452055067681585452051027e1f883f52a4e35fa032c0652546027c0838f2f033a40620b6c16d01390b4607c93f705a21bfa12bc2571a1d0b9e17390468747189c8d08119233a18e21cdc1e903ce01da1cbc68b09e6108493840198032157a1c1c4ef13cd0dfe31786291f3d083e0d582e9041e529a0c9c19324550de6279801e802315142a08010868f012493d425d84ba1a1c345852c858b12e42598efc8437426c25a8ef4817f064c098408b811600245f3408b868e02fc5f49465003e4e3c88a808b13de2f5456a80a7017e2fa48fd8be5068e24845b58cc50692086c6f982c5278e0a142af40bf96d6022c4f791b3101a4624ad3408b8d560d1c29a808b017d0dce14285568117079400f808a84bf0cbc888825f26a20c3c8ca9716868f000405b80090a260d0e29690b0832b1a2c0ca432b8532156218fc5f50ec5002e069842900150b9e25b9040857f05a4ae142b78a820a12124c249259d0a7e3928343072e27aa14cc4f7050909d624a82230735073630b81cc811758ac28f855d2da6598cb66808b04ea55ac37381c8850b1434008427f856e06ca13ac0892ad5004600c8543271e0042136c68104d902c697e83608023142c00080b1002200642a181751eca025e0b1816913d10016002809684cb0014b0d4063800a018a02bc00500ad098e0028922836f00140db4261800a298212ec00511c508ae00284448413001442c4091800a0242100c0050b2107ee0028c5a83c70014b7741df800a46f20eec005053d04160028104839f00149f64195800a4e7a0c9c0052841050e0029424825b00149fc408d800a023208cc0050bdd032600286708163004400c8543000202c408c80850192282c4fb8a01090e08244d140c9810a04b41ec83d10b02499493b86130cc6198420080c8825b11f403580e7025e22c208cc00108b211c4239876906f21a8c2d386130232282c4fb84870fee268a08cc16308ae1e948ca87bb102644240fd81e28193058c22b919510261ea438b9109057e5c340c992e28163004450e816317f602c460994b70f4a1df48bc8a9c8163004400c845917f611c42398379184a121c3fb8a9c8023142c0084085800a1aa49204011800200642a180110109028e05189fa810b02140ef80b10b05021604280c90bea184c8c789ed2de627ea042c459010a28344fc84191396121c3009141030e19d413a408584c2465440285f5262a2d1459e8b33090e08245224011803211c4239837900320044239847108b21da43518bb30b4e19e43448085141a270c30980b5866a1eaa042c487010a27e44e589dd143618041b9401182c624e40b1847308e211643b48bb30cf21a2405a8119168a2fa44b48c232e3e18041f083830ac6184440187cb09161224922877d00222a2a08cc163090e44ec8ca88050232))))) (q (q (q (ReplayFast.packedGroup 6 0x10401781870306036416c8e8b1cf20d5c1e18e73254208fc1eec11b0ddd0f1671781831a7107d60fa80a9283e4d848da88a1029624ba0fac0a9283e0f141ef8291051604bc0fa8130878b4e04454829086a34d848da814b2a7a4d52175d381102a1dbc0718a70851702a414583c500120a4426184cb05d6231a0c5c3510302062c71f43c5851608c21cdc39b069a0d2457c439b95720d3c5c9428ba36a4d8400a8397099a052c70681e3051614ba1cbc92f01510e560b18c94870b209c1f54379992208c200ac0092c561a3c353848d028249cc2c1930305fe0ca4210851304d600520b7c8031022225a002c005087a05ba1b9c24127610da62a88284840f272c10389a4854b1454b4e428f89220b24064414d87ce07ea0a2c2690299049e07f9369198212a205ac0b515a2049c563814500122b3c2fa918f158a148c24684ef28f250aca388124824f0dcc05a8ad10cfa049c147414580122b3c05a8ad1028a0f14a914145935602d41fb8ad0816b02d456282a5028a2b0c34380b5158a45444d58ac725620da4567828fa6e22a820a2cac70bee4ab48ca880500122b3c98a8aa0816b02d456484270d4e0de42748145091a145c1cb961d26823e7a0a2c0b515924bbc27485a706f22b1c0a28ac30a160a3c28f89ab163e077c0924145958e02d45648009159e17d497785a702890dce0048ace86d31fec8db8163227502d623086150d0e0504004869b159e2a842d380b486a33c440c28e548657145426840e78a2e1362046c5e30bb6039c04641df89ee1a242c081df17650ca69398421118d051621292ac821b05149d8401b80360432107c01b041d0ade00d82b6864f006c195401980360062185c01b07350be600d83728023006c008428580360a1214cc01b053103ce00d80f285df006c17741d98036076210cc01b043100e600d8038855f006c456428f80360be2133c01b0f81077e00d890483a3006c40341cd803624ea0e5c01b0729071e00d8e0082f3006c6fb4173803637c203bc01b1bdd018600d8de680bf006c6f0405d803636f202dc01b0fa1013600d8d708097006c89a402d803600b2024c01b00ed011e00d8768803b00244ed401b808e013400d801d089e0c2c02480011069012600e801b07fd00760008009061622f400e83e900961c8c420805b106a18ac024405b861622f441c801b009a220a025c8bd003a14b2024c049003a22f400d81c70a25012645e830b003a20e400d88b5003e0da200ec8bd00360c2c02e805b00be018400e8001102e20e4426872306a2210441a81fd105e077c1fd401d800222f400d830b009a011c41c86130cfa007441a86c32de6204441892452e82142cae6893323720dd4420883d21c619dc414401d917a1b0421385328037002418581790396073400d801d00921c8c28d83fa809305e40e581cd003a0c2c00d88230096011c14781d0803b0c2c42485f500ba016c02f80610a2e1454426918f1069006e0e6830b039621240bc805d00b6017c030801b0a2e145442693291069006e18581cb00360074023804b054e0acc0b98179039a151c2a1883903a201240ef8169105d07360e5830b1092017402f805b00c20734426861302f24ca441a846d10625bcc193883883a30c2c02e805f00b601840e5884d107219f442485f508b20f720e6d3910e460c2c0e591c7258e0fea0e5c17903960794adf41cb8a3e072a0bcc05b00c212040e682af02f2263c309891106520e141f3804d008e074487f949302be190a0e8c52304ce258a0bcc1cd03a205e419b886283a30cbc0bcc1cd065217d400e801b02f2016c030848108b20c2ca4996790a46074440d83e88653016c0308481039a0abc22c830b00ba012c023805f1092213441785f50c260cbc32389372c42208a157c30b2cc60abc2908849105e20e42fa94d1227a50ea0e6c05b00c2120422c830b0652077cb3188491046073440f432980b60184240845906520c8c185805d00b6011c02f806100022124426881f0c26073449b8823056607e2194c407065209fa203c05d00b6021a194c05d003a045a13fc27f0189097e0b4825e86170c2c194440383563ab2024c04d00923d747a984b71d5510062a4854f21610ffe02680470f3d0fee4168841107220d43fc882287d3001c05443dd8c2621fa1e9c5f326ed0b16857954f2141086e162821a875f3fb4172903487571a1c34d4369809a012451741df98b2223c0ef43518a3626021a3c2b500510ca60238049125d071e0268047038e14aa183c307203d0c9e27583468617065c93341718c2a5af2086c10d0daa05c2183ce030852408a157c047009a26043d7838482b71a140ad41cd866e0732154c3af280a1a6a127c2830abd083e2a282b68417134c24684d5264907e63179158838b0fdc14f41ad86d23e5a0cecf970ae23d320c9c0e30edd05b60db974e821f064c2639368815327540048a11015200244ea8a130cfe284450986130d8620343719371138902a62fa89c5083647ec50792930c5627f488a89b30d0e496c43085a7120e281204fc1950a5901ee0d5830680cb0f64035840314f215f421e811880a34b941278050805301947be83ab1daa00a403d8f2f034e406203dd02b205201947be83ab1daa027c73b81350002567c0ce93610152408403d80f12ade50e4abe967b1afe409c703900d019a) (ReplayFast.packedGroup 6 0x904a7a8c4f20ba09cc6c740078026014c79e80070196003c077802901c638540748d8f005e024c83383c300fa109c037842920c20ea401580c91dc6069403680811a36507414482251fd90206007800701d2363c00980531e7a032c077802901c63854017809320ce0f0c03e842708524184995905d07ea01bc1d483650dee1d941bb407d81923b8c0d280fd2a021bdc3829583050e0904119906120e6449c7f640078126003c8368007019d01ee0409070800f419c1e180c91dc6010403d813b0156363ca0986f501b2014c79e807d20da004c00781a5000d02ae03d800f20da419c1e180c91dc604ec0298f3d00260104252905d006a507c70a81a500fe034c37086f5000f02ac8388461000d01ee836906700a63cf4007815101923b8c11784a520ba036c8398d0f20c201ec067d0711c2a02060dd86ea80f706940404007841e001c3754053add6003a009c00f2dd641c400780531e7a004c82e80c91dc603f40499067077e04ec258807b27660b5203dc00f01923b8c0cb81a50ede038c70a40538a8a41b2007c00f0126419a007c00f20ba004e252906c801f13747c69071019e003c0648ee3026e0efc009901101d6014c03d903502a6037412b81cb20c24a1c25b836718ce54bc79e83f127cd037683980db847a08dc7e482451fd9033e06e80cf20ca385421f819880f7003c0758cd7048608ec11a90731f923fb40f8859504020832009cf8d01b6014c11f80132069014e26e800f01aa41c407080c91dc63e3409b804129ea1e6c1df80350216037c830819710aa00da009c241047208cc7e48fed00a64b92007c12b20da12840079287094a41748338d8f01aa41c40648f8d1262385401b807b033e03247718137002501ee0648ee3086e55440cd401381923b8c009905902ce47ecac49061015e52d465f802900f63fb20cfd12924e5066e21384372a361764830400fa0da129482e8d8f01aa41c4064800f07e20fd4832812b126200dc054897907d1003e8368d8f1f1a0b7c2509067094a41741df80d520e203247718f8d026e24c401b83e90962003ca9740d5a0e20adc836400f801e48e204ec0d5013a363a0ccccd701b6035406790111b1e38549e094e7080a104c0ee40c9819241c20c6c2cb1e7904feb7f82ca8267153c836411b81d23132064c11b020e032208dc0c903724e047428f3d04b20b2c0748bce80eb40d411d80751f91038694396ff20d90326a5681b3051a06fc43c40afa0ba1394020907320ba12dc09d83bb295e02bc80883bb005e0e641f785890b1616ac2138fed276253dc0668e14815f0eec01780d706e501ae0998139009201ac81a409d81ba033c836906529de385203ad035046a090c7f6827120e501ae03a806d008d018e1dc83bf20c20dac82e4053a0e60b5c0f8824b19ae124406487f5015d012ea65940b094d008e90c804b0716008c33384ab07b6177c304949d07ce53e427d8053009258a40708451070254aa011c06300d601cc025811b0c120e2ca4e91b9243243840f980030046027427d962904d60194000959f03a20032031c04b0c120e2ca4e91b9243243840299629283e0e0409f94f92a56113c000852c80a70f6423780488097046c28886090716527490c805307b211bc208804902a2000c02586a9067650440888ca5192605fc625404ba1c248641ec860907165274237804902a2012c1f380630c5e10ea09fc3e70d4e18ac031405387164384304949d2c52014c03582ed0139046e304838b07ce108c8eb80ed013a008cad94119881a4f2a080c2870e1612dc1cc40df89c612c41f440a186d6164c205952d0b3207dc1b7811880e3153c663405d848e0172028c0511f2e00fc9c0805100e202a406f819f0142040408d868b2932045c9c2806b29f64f0c68a411b81521c8405040df859a34e2050ca41283e3662038c051270200fc05480710142037c2508f97005e07540e98a41210644a481c813f023608fc11a90171fe606161509572827f0f0c1dc907d0e9641e208dc04107ba351a06fd087014300fc9c080510152028408091db11a5028608093e502ea1284050831922520df2050c4a122520282038ceb7031a3b747739129094202847744051add600fe0548395007e0144038868b00ad01c605480510e420baa028c051015201c4a0f8a7105161c82038c0df00a23aa471f81350062010401f8d49031e3ce47a3835506ae3cc4796823f01ae01c40718cc71e8a1a8c08d8f41027e3cac1728fa707860efc7a18f3f081211ea09fd273224d046e09a803100820ee4a634071872e014601f80a9072a061201fc0df01520e5478881d503a601449c08e3f01f6048c018941f1baa0f7c01f828b11460f34a41812f0262066c20b807100d6009c0108f3f04c64a6c1df91371e5a04fc908405181523c440e981d5072a20541488ea9283e352407d802f1e8e014417e819902360ecc19884a10df60f0cb184199847608d479182451e55046e0208fa702361bbc250963080a33aa402081530942127425281052c62098479f80511e960efc9178f2307e61e6a06fc0a901be07d407d93811f2e06640bf8d38820b198c08240df83ea02a41ca80df030b052c0f140dfa36a02a41cb80e30ede07acb3d8cc70266278c198857f078a01041f58d271b023654018818507860b641ab8d7b047e037c1ee889287d7)) (q (ReplayFast.packedGroup 6 0xd5c0048005006e026c031838d00a60d3c03e807925c501f655f833510f901ee445832f2e1101ae0ae908a806f0d5c01e80ef006e05440f5886700d501be19c81fe806f00041ab8359006e01ac02f800503fe5bd418e954d00a5017e083805e80d700241ab805a806f0d5c0778359006e01ac037800b00f6041c9aa80210212030418d8fe91e6e383c1828295016901ee1ac8357006e01ac037807a80eb1a1c03a838680f70b0c76d406f85ee445ca5191fb0eb20a7a035c357001600dc035835900de0b4c7e1824523de3fa401382e926aa3b6a03cc37d0cc601d60e6869c80df0d5c1ac806f0d8201d405694a3237e47bcaa68fc304f6361a037c35906ae01e476d82e91fd20a8470781ab222a272a01bc06b06ae0b8c0378037059e01e403d94a3237e1fbc8f7954d015a3b1c13d8d3c80f701bc88a803700d60b3c03a4079820e4f248df92c300eb01d41a6833f164901d64de8341139501be035806f059e00da037c2e105c60d5c03794a310fa0bdc03c834900ea272a03ccaaf00eb4ee40838ecc80df01bc19e833f134d01be05a8349137901ae035803d01de052c043406b9d2238cc1ac8948807b00f415e835904aa4b32031d54d10bd017e18d82c926a90176bac935e80b7044400540539b36063c748404f89fa16dc351403d86ae4c8401b803d039a0d5c1ac811106fa4b8a01ec2b906ae03bc01b811125c6198c10c403786ae002a018c14903b2017c351402b825204bc24a81090079006e2d386ba800f507c003401389d6082a003cf632112171c30e8dad030e001c0a880e3000252b408b8f01004203dc1aa81a70182413414482e302720fe2007c0e302a2045c01082c9276e0302005c00b000a02747c640058016335c0078e1501a6033406890651b1e4044838854b000a41b2007d41f0016363c06c906520e206ec21f854b236a261a005c04f0a6a0004838800b09621c82005c0c91dc6003c742813501f2002c833802b20ca0f0c00d8e1509ce1e54380801305a900ae838800f04fe013c29a802b05264182015c037009e14d4005906701923b8c0078e85026a01041dc84b70062016c078802b20ba11e41f884e108a900de00d80c90016419c771805320c212dc2138e15001e3a1402e87df006e03c409a8041006200ac82e94af07dd00c601893b080bb002c83383b920c2014e21b90708037006c838402b87a2018a00dc04f001600ac830805d250e06ec029808912ce05d48c2801b25c5014e79e941f00a6363a031c22f00ea055c024405d8016419c0648ee30a6a10fc02d81bb27c20cc46c783d107b202ba02dc00f04fd00ae015804e80a7003c0c18e848057002c015805d250d013e0059067001e0324771805320e212dc830805b009e01760078e852a6e1cb40c6402baafa00aa02dc0c91c2a3b8c009800f00a612c4838805b07d2083c12c954d0441016e00780c9006e031415b83e880a7002c83380c91dc6003c74280f900ba018c91c805b032e003c029941f20e2038c11085452cf5018e02e800b20ce0324771800f1d0a04d401880410dde40d4005906701923b8c0078e85026a138c3ca87970e021bf435c82f32b2d0176005906701923b8c0078e8501f204d41e183bf078e0ee4031906520ba41cc830827f05de40d402e81210e061bf40358f290bc901aea8386f10812088202ec0c91dc6335c17280a11fd9016e70a801383564162005c00b01aa04cc005d071002641940648ee3001e3a1409a80310082016c02e800b02b2259c0da97551c2a034c83695992b3e4d8407780090052144c24f83f120ba0ef41128fed04660294374837b08b5002e064800b00a600da005c01320ca003c262941f1c2a002c000872080bb003c7428f3d00ba05f47c6405d9e7a003c7428159059603a4043405b81923b8c02e815900b6065c0358f3d034a597470a406b80b601740ac906d01923b8cacc905901c606ac70a405b80ba003c742805b1e7a096416580e9000201c202dc05d02b2004c83281b503d6038c02d800b1c29017600990650192003c7428f8d02fa3cf40298e15006e002c000805b82ea1fbc2964053801e013ea0f84c480170324771800f1d0a03e409a84b10982047c8308707076e002a009c01300573cf40078e85027e0962009d07128723e34836800f1d0a55bc216400f800e014c79e400781923b8c00381a720b1001e0648ee301fa003c003906501e2004c02783d700d6011c08e802b06b5013e007800720ca03247719067050e41c483080358a960a4a015c00720ca003c0648ee307ae03cc02e83ae80271c243a9801320ce003c003906501e205441eb8049045e0324771806b008e40d417d82e320b1004e007800720ca03c40098e1500f641b2009c0c91dc603f4007800720ca01fc009804f019a03446c790110056046482e402b800e41940078151038e41cc38487530e060324771802b1fda00d483083cb00b640d41729502806b162c080402b801e001c83280f102a20324771804119ae1cd412383cb20c20d9c08086d90b1207b411382a3053a04b4ac5401380fe0324771813b0e0e1be438180fd001e001c83280f102a2010468d8289002640440e3907329fa3f24126804907a20f2c82e9061006a0d9c08080790db216247f681ed044d004e0648ee302761be4007800720ca03c40a88041283a3fb40d89073078e) (q (ReplayFast.packedGroup 6 0xad41e0899a824b04944d0825f026902d605a89b1136a20840fe89ae8337124c00f91fb28ca1a1c3688bd1041e56ec11680d10f0a26c44c889b502ae26a44d386810bf25c9a0ccc1730051063e97e96e925f500b633782c900aa00b20c6c447015d062e05793c9125d061eb9691bf063a0c6c2f1826f05921a42038c4a100e23414104407180e213dc25081e10d0e0d0a067c03d00f101c60008071019e331a00cc2692699005ea5182250032415480b80171b3209e401140198032061c7708ed31d963b6413c82e10045061e0d58e031c16384413c82e30045006669d81ab1a31002600480188137002404d40978012025a0c1c009061105f6004832482e700245e240938012024a0b7c009108d059e004884282c70024505415d801228020abc009136d054e0048b90828b002450e413f80122afa09dc009173904de00489e8826b002450c413380122c0a096c009067504ae00489c8824300244fb411d8012268a085c009142903ae1cd80a8807700eca4340e78012575206fc4930022037c0ba8f65057e00240b480972322463c4ef85fb25a603aa06fc0110109034695b93c70abd02ce00380b2818f0c8c1888908814f4654402807fa7a22692008c0090022018e3458d050651008e0048023149e01fc0538a4b08da29240318a5704a62952053c00914aa018c9948a5680ff002452a80c700c6295c03f9661149901fe03f880d0dc6048203fc00900c6295c03f8023149e29542fa918f14960344529867b14421b1c000899480ff002452a806314ae17d40118a4f014e29348c78a4b00fe294c33d97030241029e0048a55014e031e40686e326e228ca053c0632cc2295a03fc2a523420e9c28a827480c700044ca8063032e058c03f8a21014e4d0452980c7149a44ec3d287892576471c52540c78046039c52740a78012065c03f8a2102c6008c527851b0022145c525810b149a029c3118dd92e76567c1c783932b22294a03fc00900c6008c52793bb0da61b348fd91850a3600445268a5307623bcc52540638012008c5278a472d2e26540318a21258e004465440638012047452a40238256002452a8a5700c6037c3fd916f018e26543d98a47025a293403f8a4b0046094c52440df8012295406f899480470f9c3548609004607ec1d1407f80124ca452a40638012295c52a812d149a094c0b7932914921f1c5258523091a0324031807f00b20e3c3eb8a52825b002452b8a551446458c5258673018e094c0648a4882574b7c0008a4b08c2265409088050dca480a090ca3300124dc452a411fa746016208ec32f2c8d046633d877324c2471208bc69f0d4651cc5154111ad2a51ac11183a4821b0e84016410ba5b6001a081d3811269040608393fd064d01a635886b30c9619342e18069061d03f62fa92df13a632244e840f7873e29c42018dda81e70b9c76c40f1a7024d6c093405b8012016a075c16302d2279202cc05901e22e340758b9900124a4c5cb887b161e18ac5bd8461066a075c40d405981e22e340758b9913ae4b7cb158b7b23f62e1400f8461172a0f8c02c826c81e303ac5cc80f12d2e275a078c0eb1732124c8fd9465170a2e545bd8b1f0b4e4bba075c0eb00122e5a075c00113ae2c3c9b887fb01bf46dcad340d18a2a0e9c277963b089e134ca0c82f8815f068c0ce4091a7022272031c523108901762fa83e30c2a243c230817123a610bc21585390a7a090406883bb021900f60ab803c80a70014014403d81f255341aa80f92dd60024078803d271e002c0008062807b03e4057835505fe03c401e80f301f25bac00080eb00a64a4c34385e30c560c64337805d020e0d5400292af012250043c2860b04a2418a048c00901265bec9c2872080a70d54a518a7b05fe03ac07c80f1001203ccb758005001600a42218053043e026c1c6834d144100f61aa803d01220d549af80f92dd6000400480f10016018e04d878f00c60e32048c0f9015e037c0f4835501e203e4b7580012946070c04885830e4102460008cff0d2a073c34c800901264614390848d000612ac41597110612024429740df85fe03e400280491a1e0f2cb7580df01ed03ce07c835501e6259a07cc0f901c60d54004800b0002044402f892f013503e607b800906aa03e2031c34d00c503e600081110136017c459892e81ef0d5400540f181e203ce0008005015e09a407b80f301d60a9a07bc06d049103ce00080050012038c07980f1259e09a402d40f3801203ac02d40f1801246fc02d40ef844a44dc8ac40eb800a528c112822904d246fc156955301c605dc02440e19dfe400c172904a81bf23840c788dc81bb44a408140db81e2314a06ad57311d1034ea87869e816f000405b40cf8a9242c205bc4af118e13dc05b8342819b0a142af401989ee0062064d345004503160b984d6815f00040ba40ad840a424c1da909a80b70cec02d4045998e0d82021c04500863fea01bc157006d01962a18064815704e416840a58316076a03dc44b00f5026e000809a8143065c0e2409d8d06085a049c20f0a2502362f5808c810f0ae40a240818d520a3a03fc4ef28f101f62a6836880f301e41ad407b81ca08aa03cc00506b901d627c84fb009100f6004805a806f05645d34005800a0d6403a400586ae001401b8009007a01ea031c87d00fa0cd4b85403d86b20004077803d0ede) (ReplayFast.packedGroup 6 0xa6cb7d8827055601dc9a7801680ef00143548143119d00b620084c9093e0a6c1c282af058e00b203ac40102b207ac0748071230a267a022c1750089013e0028ed31c060c1c00d81ab202d012e8458e2903563c0a022c40102b207ac0748071133d00e6648892e803f02f408640038006007c03b804b1015007e027801d000605141a58157003e01dc04c809700ea00e427b804480eb0bfc03a4099800602b204bc2bb017207e203bc4ef003d013e09b801d023a05f400196910289012e27b801f803e49cc0258003028a00741a0813701ca0d2c0ab801f01320274354819506021a2c33782c70d36135c1e792f300ee2294033837f2b65007e0258099000605140278097290600741a0834b026e055c00f92e30f2614b40b5409dab7652aa00fc097025600740018145013204d4027804b068204dc08e83530696055c180801f023218bc0fc810b00ce02e4a0f80c9223634949d58121068a0e2404984f4812f012c03c812b06fa54cc3518163000605140278099003a0d041a5813702ae09a4190811d235a025c00296eb2a9a123c12e912112b603cc2cf82e30229025e35185a70006051404c81350cf60d8415991c50bf222ba027c003028a026409a8619012e1a8c2d3812b009e0d8406683270566095422c83d9023a17e431f87db015a462406f404f803a079c0f480050d46169c1be804b013204d4001814506820d2c09b815704d20c8408e92cf042a227c219804f0f86042c3da8772812f0bfc180803d0006033413380ac8097012c04b95450d4600f404e80cd050a5ab204ec099012e0074351812b0582000c0a282f1026a00f404e91a3101e1d2414b80e7042a20443dd804b0152422c29881ad08b20f4421f82b107a643c4085409d8b06025e00e804b0b6e042c0018145013204d433d85632606058c09582c10cee121c986404b803a04ac04c813501da49cc0b18003028a19ec35185a70c3254cc8d188110f8e16341c8838f0fe2006c92d809d101a46243dd880f02ce05bc1608487193a042c2dc80df012e02a4162904f27920bd4319845900961f4c1ea8daf0bf2035ca6240df82c6121c001852d01be4aac09040ed8006051404c813505e20c04023812b058203c42d3937b02ae03b407e880f0e921b2a07ec003028a02648d1813481db01dc2d38003028a026409a861902c60f24408880d0f8e436c3f880ed003503c609582c1008e0c041788003028a026409a867b0d361a2c8b4880f101a1d2486d829701ce02b403b80ed817207e408e9449026d026634480990d35039600e8003028a0d2c0c7826902ad02660958003028a169c2d8810b003a19fc04c9169102249149d1811c813304ac04c801d058216c408585b30b4e000c0a2834b02ae18a407282f10602011c03b915901c60d7c08e832312890396344869e81bf0c2c23680cc813304ac09b85b10216000c0a2801d06821d0c08e409786160c9a001d1fb003a000c3e3911502ae185c09a80e70d06163c2d381410755000e00180830151000e001846125be006a001c7b10f4a14f4001812107c24aac8638655222a055c0bf8181129e0472001c097026e56ec095911502ae185c0b9811d0136000c2fc810b0c821f943aa409786061d6c88a8157012e1ee400e40138106037c2fa8615084e13ac29a84b101ca0f944fc801300fa428c03f88030efa1eeca2688092dba18ec32083750132169c159824124e205949c081ee81cb4ca406f401389d64d6c00893810025037e030801b0242117406f4061a4e613ac246868b06560e7428a889101ca0184a4740df81be006c2758515112242a4072c07d01e102b600d8615015a05140b180e52de60482072c01f015a05140b1801b253220443e380bf026a0a049ce85a72432042a05fc50b03bd02b605180a7a652006a051ca0d003e028c00d80a7142e4d1400d8a0d0a66142c50d816124c5029e339831e8147006c05680a3014e474a056c0a316c6006a051c0a31419007e00d8531003e058c9948a0c803f006c00f80ad0152006c230867328f617d405f9299142e039490c87db035d02fe2fa80e5101902b600d831f003f2d8c0a2401b82d202b44fd812501fa1aa4343801f222a47ec4d789c1017e0aa434d89d113fe086c00d40ad82d204940ae943110061f1c4e880ad01da26bc4ff892d24b505a6092815d28621fec85c8a0322ea2742092c15d0cea270207ec9e102ba274407e9383140503f64e889e102ba02b44d7833d23ca2702056c62d015903d6107849704b903b631280ac811302248d740e5a3121b8c8d8925880d305a4b82913d00d100ce019836c81a31a240ec869c818f031c057922d0e4d031e0cb82132ae6039468588de816b4624371914a815b020c07a90c081074454b4b8493003e020c05a8327050a02b430e4083816a020a056c493003e02b406680b581a2001405a40ad8926007c2a58083092647ecac480ed28ca0b6c056854b041e14d40489089215a3d8c7808a2f0aa5020e249801f01060a142af95c52c59020e249801f064e147c14280d123f603fc04195bb018e44a4116806f01fa0072041c493003e020c19340d18926007c0929465032e03440c591ad0f010496107938e81a303449e38284816b5a5c0cd91fb0926519405a8125068e2672092d465092647ec0cd80b510b60664a3291fb024a158c12d85f50052)))) (q (q (ReplayFast.packedGroup 6 0x63c96c403180620a64040803100020094027801d00fd013e04080310002009403b804f27023eba040c01100620004021804f010201f2018c001080256ec0184087819e0d7a042c0250107000c08092d88103083c000806080ff000496c800280fb00041348015004a0c84a0f820f0a6615bc21f8313019901eeadd8cc2809b18bc345800d09de07e4047801d0892031200fc00104d20054012972d237e0c84004852d001a198c33782c90c5e07e402681fb003e13bc033941f017a112418b816d0222060c2b740778002507c43c804f8002000c00a81f90012013a038c19711624e0405d4047808e04cc1a4813a806309a40f38005007a07a4351837d00620c8465f92ce80bf0004abe854b041e5714b16800327021c9a023c34f069a04fa016c197012202ca015c20f0049009e19085db0bc609a41324025804e4e041088f65004a000a013cf65000600b484540199a12009c19380030032043c10e401980560064013807d2d3d00ae00c948f004d00660238019004e4da417c401980b6030c00c93bf008d009e03b80272702000c1ef941f0461009e03b802700be009c03b8355010a01c2013c0771a12052c1a89361236a00ac45080052702000c0978129004e0424a458229054e02844f14077808e000c07b8193042101c69e480508033178c2f6801904d20234226406b800614b44584063a2525bac1b0406180061c9ca0f832d23b501760cb887d162a0d24557404f917227ca023c8150392000a020c8e9000500a6198814f2a69009684581a91c51006ea0f85c68027010443940098a5e004429940038052020c0018009004a27e403f87fb236e004c9568a0c80270094014801300c2006a012c0090052000c2858047141a028c8dc846d090e285c03f88030ff61cc48db85010b9e013c1ba841d134a025419b80251395013e00180090052011c03f8803248a028c8dc8a170ce6438c05f8a1a808f00a428580628013000c0538029008e142c23696a70052011c8dc80030012598440686e326e245bc4e340098052011c8dc8003140e19cca188029008e46e45038803248a000c3398029008e11b428585f509ee002401e8116808f00a43098047009e018414c93c903ce07a401e92cd01a2169cb7989d3141201743e18433042a01ba02ec02900c2000c02786132de61b8c9e8899c809f00a4023820f00c20a644e793c9007a01aa023c04f00ba011c045405d80c200a2027c2530005011e0148061024e13dc0018047007a28bc5d992cd079e4804a8740478c2617d4004845908e211ccb308047102251dc9664029802a013c4d28071001a00a40278003015227744e586750582437c0ad8a0d100a1b943fd91b710061eec3c492451096213c34584ef00ee1a6c93982b500ba16c42db80471372006c05c862f2cd901de4e58a17125a4e8a038c04f00060ff40054069823e008a027c077009e01ec0018069000619d403886ad0ff642e48ba89cc80f70cd40014071800616f42e0833500e1013e03b8003009e0c3400d404f800601dc027867f0405013e001807726e21fec85c91b71006491433a916322fe477c0af972d0d52008c4e989d92c764e940c38269010e169c027832119864e8c164801f00b215e40bc4077813626ec33f8613000645944c9402f805e008a03ac1b70d3d01c69b780b50ff620348db90ea80a301e40068360802b005434380830002594200ac083002901260a481770d12011c90a80488087520ca6a403b84ee3aca017c34d069228c2010d57306bd00760de8088802f0d841be9273002d0036010804f032e00740068353000a04b401d8727005e02ba01dc6a9032e01c42ed803b11be0c84451837c80771aa4038941f030a55f401d8919050601bc7d08b9280770a6c07a8931082a123a017c58704b90086096804f003a00341a98005032e0084134803b03ae3e147cb834d005e13bca99837d04ba0c82017c1970a620634224843f131a507c7d280431f563de46b383b701b208d401788931f4e398409c80ff1d7d00ee0cb832300a20d340a98a4f161a19d4301861324e600ea028cf97007e0144aba915c80e301ec218404f80020c8c001804f0bea01c447b801d1436220400185f501520d4c159863d2d76169c2d489f90d46285c277960f26d2446c03789dc80e3000c02785f506a60acc03888030ff61eec85c88ed2cc2477c2d38383141101c600185f52881013e00185f5009e000c05482b306461acc40187fb0f7642e40b888ed22ea598400d85a72e31013e00e89dd0646000c1a9870f142e434c400874110061cc43398005056626944e58207253e0b047b882dd031209f2010c213018d00761a98141070d00369c78001009e007407f8005235a04c4010929b00190076000804f06a6001419192d900d600744ee870d13a5013e1a99272808b13bc00b402d834e3c0a00bc001002e10043904017880205640f580e901c64abc0388045002e00b434486270102114c3bd83e705361322016c159255e07ac071844f236a01c41d6837102aa0a6a00bc017271e02b200bc071002e125c24c80b6802f01c40ac8401255e07ac07180e9008a4da403a9519009e25d40659361000a00f4016959f01de005c825823f01c2429474e909d076e224a00bc005008a10049b4815903d6038c9b08071255e03a403a9519005a567c077803d093e) (ReplayFast.packedGroup 5 0x3c0068007032e002cab992e30cc655d42cb912900e9003e007800b2111003e107800b2115001e0cb800700560044497801b032e003c0594011800e065c02781972702002c9e48122800f065c00580150d52009401f81d7002214b47c98197004a1a2c02b800702f6046c4cc401180161aa40088005001a46fc18d80a504260412008c197004a002c0098011007a4d848da92af01b600d4ab28e0d02a254cc1be840900aa0aba009c00b032e00fc0eb86a9002600f400b8321004e09bc49795250205004e02881ad0d3222da008c197004a5bfc07d938100520a42005c00b003e00040018023002232440d14011802a004400f801d000203ac001804703ae00bc301805d262a2014372800b004614f423484670a761374b968715001a0c8c01682c900420064001961311764c740098113270206440d3803a80271d44019871d027a1424009804d0c0e09da016c0150022007c00e800101d6000c0058023005e075c006832104de00b4060806d03e643da016c1a30005008e00a801d000200443548315013e007c0008003001601041f692d88043000c97292fb06f20a4200ec015003e002c00e831b0592008c0cb8047005e017419981a102524bec1b1401d8016007c00e80010041007600e80238002000a00ec00b0022065c00e92fd00a1007665c800b803a008c00581b501f1002e0118355003e0054001800b008e0cdc0174023800a007c00a80790646000402280030d46014c02e8047005e169c15a93710ff615cc85c802d069a477c01185b1157900b63518afd158216c49398cc5008601ba00ec01f0002009400189670096000408380248023000400e802d0022007c018973503d220ca018c03d00810076016801106aa0004001802511d2000c1aa801d25b100b60088001004a000c00f802d12ce012c0088001004a007c083802d800603541b040118062007c10780010022000c0c6802d07da0182011c02300d201643b69601100250ac560403180220794001854503ce007c097803112ce1e02018c1e703ca00440978003003e00e42a28003125e003c2e3401f803e001400082690062063c03b8051006e0124027c011004900c600f80050002000c018803700920094148801100f9012600295750092017c1274049800a020a01bc005041e0212018c01f000a003402891bf2aea0374146401f84d2007c01e8031002e0c840009361006e554c03d4037803e00f4018800126c218bc04b806703d6013c0248036809f1c3cadd8228809b16843998146803f00c40278015000214bc0438031009e000400a852d000256ec026801e80ef46b49df404f800200c4001826900a2)) (q (ReplayFast.packedGroup 2 0x2aa004c00906be002400381970162001c18a800f032e0054354800d000e0024031941f0016457a006c09f11610026007800d000e002c00482132aea103a004c011001e0034003800b002a4b8c15c866304d2065c35495750b2e01c49c09129293244b446986a100e6024c032800900d6053449391328023) (q (ReplayFast.packedGroup 1 0x16c0cb95bb000e4614004803d001e46d4083800500161aa402280630d460df4aa681c1032a1c8406990171dd240e474790831b323f3483c80d70772) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31905 : (runProg 6 (evenMask 217) (s31905,get4 s31905 0) p31905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h45 h46 h47 h56 h64 h78 h86 h90 h91 h95 h96 h106 h109 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s31905 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R (R Z7622 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z869,Z5010,Z869,Z869⟩,⟨(R Z1950 u46 46),Z5723,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2761 53),(R Z6978 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4188 u86 86),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u65 Z202 65)⟩,⟨Z1099,(R Z5147 u86 86),Z1099,Z1099⟩,⟨(R Z2081 u120 120),Z6170,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3013 57),(R Z7133 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4388,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z5306,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R Z6697 u46 46) u64 64) u128 128),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨Z3422,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u14 Z655 14),Z4689,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1744,(R Z5463 u91 91),Z1744,Z1744⟩,⟨(R Z2608 u122 122),(R Z6830 u95 95),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3679,Z7439,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4053,(R (R Z7672 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z950,(R (R Z5058 u86 86) u91 91),Z950,Z950⟩,⟨Z1974,Z5809,Z1974,Z1974⟩,⟨(R u53 Z2821 53),Z7010,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4245,(R (R (R Z7831 u47 47) u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨Z1161,(R Z5194 u90 90),Z1161,Z1161⟩,⟨(R u106 Z2175 106),(R (R Z6292 u64 64) u128 128),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u124 (R Z3102 u122 122) 124),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨Z517,Z4480,Z517,Z517⟩,⟨(R Z1499 u95 95),(R Z5335 u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2444,Z6736,Z2444,Z2444⟩,⟨Z3472,Z7310,Z3472,Z3472⟩⟩,⟨⟨Z711,(R Z4916 u86 86),Z711,Z711⟩,⟨Z1802,Z5523,Z1802,Z1802⟩,⟨Z2662,(R (R Z6868 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3735,(R Z7470 u46 46),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4104,(R Z7715 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5083 u86 86) u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2014,Z5968,Z2014,Z2014⟩,⟨(R (R u56 Z2883 56) u64 64),Z7062,(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨Z328,(R Z4286 u90 90),Z328,Z328⟩,⟨(R u57 Z1239 57),(R Z5221 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2220,Z6469,Z2220,Z2220⟩,⟨Z3211,Z7205,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z561 4),Z4530,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1566,(R Z5385 u90 90),Z1566,Z1566⟩,⟨Z2481,Z6766,Z2481,Z2481⟩,⟨Z3566,(R Z7363 u95 95),Z3566,Z3566⟩⟩,⟨⟨Z746,(R Z4941 u90 90),Z746,Z746⟩,⟨(R u4 Z1834 4),Z5558,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2724 53),Z6901,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3784,Z7516,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4134 u86 86),(R (R Z7753 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u53 Z1033 53),(R Z5109 u86 86),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u56 Z2038 56),Z6077,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2937 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4333 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1346,Z5259,Z1346,Z1346⟩,⟨(R (R Z2263 u42 42) u60 60),(R (R (R Z6598 u64 64) u95 95) u128 128),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z3327,(R Z7254 u47 47),Z3327,Z3327⟩⟩,⟨⟨(R u14 Z602 14),Z4615,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5425 u91 91),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6788,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3611,(R (R Z7392 u46 46) u47 47),Z3611,Z3611⟩⟩,⟨⟨(R u96 Z792 96),Z4968,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5673,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u117 Z2744 117),(R Z6937 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3830,Z7572,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R (R Z7632 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z888,Z5024,Z888,Z888⟩,⟨Z1961,Z5737,Z1961,Z1961⟩,⟨(R u117 Z2785 117),Z6986,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4197,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u65 Z212 65)⟩,⟨Z1129,(R Z5163 u86 86),Z1129,Z1129⟩,⟨(R u57 (R u45 Z2100 45) 57),Z6226,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7139 u95 95),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u65 Z427 65),Z4402,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u61 61),(R (R Z5316 u90 90) u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R Z6708 u47 47) u64 64) u128 128),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3428,Z7294,Z3428,Z3428⟩⟩,⟨⟨(R u14 Z663 14),Z4705,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u106 Z1752 106),(R Z5479 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2613,(R Z6839 u95 95),Z2613,Z2613⟩,⟨Z3684,(R Z7449 u46 46),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4060 u90 90),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z967 u91 91),(R Z5064 u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1984,Z5841,Z1984,Z1984⟩,⟨(R u117 Z2845 117),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z302,Z4250,(R (R (R Z7841 u47 47) u64 64) u128 128),Z302⟩,⟨(R Z1177 u95 95),(R Z5201 u90 90),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R u106 Z2185 106) u122 122),(R (R Z6346 u64 64) u128 128),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7179 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4490,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1507,(R Z5354 u90 90),Z1507,Z1507⟩,⟨(R Z2448 u109 109),Z6742,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3505,Z7321,Z3505,Z3505⟩⟩,⟨⟨Z719,(R Z4922 u91 91),Z719,Z719⟩,⟨Z1813,Z5530,Z1813,Z1813⟩,⟨(R u56 Z2667 56),(R (R Z6877 u64 64) u128 128),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3741,(R Z7475 u46 46),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4116,(R (R Z7726 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5090 u86 86) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2021,Z5990,Z2021,Z2021⟩,⟨(R u57 Z2916 57),(R (R Z7067 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z333,(R Z4293 u90 90),Z333,Z333⟩,⟨(R u121 Z1280 121),Z5228,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2226,Z6502,Z2226,Z2226⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7221,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4546,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1570,(R Z5398 u90 90),Z1570,Z1570⟩,⟨Z2487,(R Z6770 u95 95),Z2487,Z2487⟩,⟨Z3575,(R (R Z7367 u47 47) u95 95),Z3575,Z3575⟩⟩,⟨⟨(R Z754 u95 95),(R Z4950 u90 90),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u68 Z1848 68),Z5571,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),(R Z6908 u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3791,(R (R Z7530 u64 64) u128 128),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4143 u86 86),(R (R Z7763 u46 46) u47 47),(R u68 Z167 68)⟩,⟨(R u117 Z1064 117),(R Z5127 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u56 Z2050 56),Z6106,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u121 Z2941 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4346 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1358,Z5266,Z1358,Z1358⟩,⟨(R (R Z2268 u42 42) u60 60),Z6630,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3351,(R (R Z7262 u47 47) u95 95),Z3351,Z3351⟩⟩,⟨⟨(R u45 (R u14 Z609 14) 45),Z4619,(R u45 (R u14 Z609 14) 45),(R u45 (R u14 Z609 14) 45)⟩,⟨(R u1 Z1668 1),(R Z5443 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6795,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3635,Z7399,Z3635,Z3635⟩⟩,⟨⟨(R u96 Z804 96),Z4977,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u117 Z1903 117),Z5679,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2749 117),(R Z6943 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3835,(R (R Z7587 u64 64) u128 128),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R (R Z7651 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z5040,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1965,Z5746,Z1965,Z1965⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z6998 u47 47),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u65 Z219 65),Z4209,(R (R Z7807 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1135,(R Z5176 u86 86),Z1135,Z1135⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6254,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z3039 121),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z436,Z4416,Z436,Z436⟩,⟨(R Z1473 u61 61),(R (R Z5322 u90 90) u91 91),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u106 Z2391 106),Z6719,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3454,(R Z7298 u95 95),Z3454,Z3454⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R Z4904 u86 86),(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨Z1773,(R Z5492 u91 91),Z1773,Z1773⟩,⟨Z2639,(R Z6849 u95 95),Z2639,Z2639⟩,⟨Z3719,(R Z7456 u95 95),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4076,(R Z7693 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),(R Z5072 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2003 u47 47),Z5852,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2857 u120 120),Z7047,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z309,(R Z4258 u90 90),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z309⟩,⟨(R Z1181 u95 95),(R Z5208 u91 91),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2189,Z6378,Z2189,Z2189⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z7188,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z545 u91 91),Z4506,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u14 Z1517 14),(R Z5361 u90 90),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2452,(R (R Z6747 u64 64) u128 128),Z2452,Z2452⟩,⟨Z3531,(R Z7344 u95 95),Z3531,Z3531⟩⟩,⟨⟨Z732,Z4928,Z732,Z732⟩,⟨Z1817,Z5536,Z1817,Z1817⟩,⟨(R u124 Z2694 124),(R (R Z6883 u64 64) u128 128),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3761,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4120,(R Z7735 u95 95),(R u4 Z149 4)⟩,⟨(R u68 Z1012 68),(R (R Z5096 u86 86) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2026,Z6010,Z2026,Z2026⟩,⟨(R u57 Z2921 57),Z7071,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4309 u90 90),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1302,Z5234,Z1302,Z1302⟩,⟨Z2236,Z6552,Z2236,Z2236⟩,⟨(R (R Z3260 u95 95) u128 128),Z7232,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4552,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1574 u32 32),(R Z5407 u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2495,(R (R Z6778 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3585,(R (R Z7376 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨Z758,(R Z4955 u91 91),Z758,Z758⟩,⟨(R u68 Z1857 68),Z5580,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6914 u47 47),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3806,(R (R Z7551 u64 64) u128 128),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4161 u86 86),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R Z1070 u86 86),(R Z5133 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2061,Z6122,Z2061,Z2061⟩,⟨(R (R u121 Z2945 121) u122 122),(R (R Z7106 u64 64) u128 128),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4365 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1394,Z5283,Z1394,Z1394⟩,⟨(R u106 Z2272 106),(R Z6662 u47 47),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3357,Z7272,Z3357,Z3357⟩⟩,⟨⟨(R Z646 u78 78),Z4666,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1700 65),(R Z5449 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,Z6800,Z2581,Z2581⟩,⟨Z3644,(R (R Z7410 u64 64) u128 128),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z840 65),Z4995,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z5692,Z1924,Z1924⟩,⟨Z2753,Z6957,Z2753,Z2753⟩,⟨Z3841,(R (R Z7601 u46 46) u95 95),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3966,(R (R (R Z7659 u64 64) u95 95) u128 128),(R u65 Z23 65)⟩,⟨Z932,Z5049,Z932,Z932⟩,⟨Z1970,Z5800,Z1970,Z1970⟩,⟨(R u53 Z2817 53),(R (R Z7005 u46 46) u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u14 Z243 14),Z4228,(R (R Z7822 u64 64) u128 128),(R u14 Z243 14)⟩,⟨Z1153,(R Z5182 u86 86),Z1153,Z1153⟩,⟨(R u106 Z2164 106),Z6270,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u124 Z3098 124),(R (R Z7162 u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z493,Z4472,Z493,Z493⟩,⟨(R Z1495 u95 95),(R Z5329 u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2434,(R Z6728 u47 47),Z2434,Z2434⟩,⟨Z3462,Z7302,Z3462,Z3462⟩⟩,⟨⟨Z706,(R Z4909 u86 86),Z706,Z706⟩,⟨Z1789,(R Z5498 u91 91),Z1789,Z1789⟩,⟨Z2649,(R (R Z6853 u47 47) u95 95),Z2649,Z2649⟩,⟨Z3727,(R Z7465 u47 47),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4088,(R (R Z7702 u47 47) u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z5077 u86 86) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2009,Z5868,Z2009,Z2009⟩,⟨(R u56 Z2878 56),Z7056,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z317,(R Z4270 u90 90),Z317,Z317⟩,⟨(R u96 Z1213 96),(R Z5215 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2204,Z6425,Z2204,Z2204⟩,⟨(R (R Z3205 u122 122) u128 128),Z7196,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4520,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1530 96),(R Z5368 u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6755 u95 95),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3540,(R Z7353 u95 95),Z3540,Z3540⟩⟩,⟨⟨Z738,Z4936,Z738,Z738⟩,⟨(R u4 Z1827 4),Z5552,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2707 124),Z6894,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3776,Z7495,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4126 u86 86) u90 90),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u4 Z158 4)⟩,⟨Z1023,(R Z5103 u86 86),Z1023,Z1023⟩,⟨Z2030,Z6030,Z2030,Z2030⟩,⟨(R u57 Z2928 57),Z7076,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4321 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1310,Z5252,Z1310,Z1310⟩,⟨Z2240,(R Z6577 u95 95),Z2240,Z2240⟩,⟨Z3319,(R Z7245 u47 47),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z590 68),Z4598,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1649 96),(R Z5419 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2503 u128 128),Z6782,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3593,Z7386,Z3593,Z3593⟩⟩,⟨⟨(R u14 Z771 14),(R Z4961 u91 91),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u68 Z1863 68),Z5657,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),(R Z6928 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3826,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z175,(R Z4181 u86 86),(R (R Z7779 u47 47) u95 95),Z175⟩,⟨Z1090,(R Z5141 u86 86),Z1090,Z1090⟩,⟨(R Z2077 u120 120),Z6150,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z2999,(R Z7119 u95 95),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z389 1),Z4375,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1418 u60 60),Z5297,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6682,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3386,(R Z7280 u47 47),Z3386,Z3386⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4673,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1736 u42 42),(R Z5457 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2598,Z6812,Z2598,Z2598⟩,⟨Z3672,(R (R Z7422 u64 64) u128 128),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z851 65),Z5001,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1945 u46 46),Z5701,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6969,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,⟨Z3868,Z7612,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R (R Z7627 u46 46) u47 47),(R u1 Z7 1)⟩,⟨Z871,Z5011,Z871,Z871⟩,⟨Z1952,Z5724,Z1952,Z1952⟩,⟨(R u53 Z2762 53),(R Z6979 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4190 u90 90),(R (R Z7788 u47 47) u95 95),(R u65 Z206 65)⟩,⟨Z1100,(R Z5158 u86 86),Z1100,Z1100⟩,⟨(R Z2082 u120 120),Z6196,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3014 57),(R Z7134 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4396,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,Z5312,Z1447,Z1447⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R Z6698 u46 46) u64 64) u128 128),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3424,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u14 Z657 14),Z4690,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u106 Z1746 106),(R Z5474 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2609,Z6833,Z2609,Z2609⟩,⟨Z3680,(R Z7441 u47 47),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4056,(R Z7675 u47 47),(R u65 Z29 65)⟩,⟨Z956,(R Z5059 u86 86),Z956,Z956⟩,⟨Z1975,Z5810,Z1975,Z1975⟩,⟨(R u53 Z2822 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4246,(R (R Z7836 u64 64) u128 128),(R (R Z280 u78 78) u86 86)⟩,⟨Z1162,(R Z5196 u90 90),Z1162,Z1162⟩,⟨(R u106 Z2177 106),Z6310,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R Z7172 u64 64) u128 128),(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨Z518,Z4486,Z518,Z518⟩,⟨Z1500,(R Z5338 u90 90),Z1500,Z1500⟩,⟨Z2445,Z6737,Z2445,Z2445⟩,⟨Z3489,(R Z7311 u95 95),Z3489,Z3489⟩⟩,⟨⟨Z713,(R Z4919 u86 86),Z713,Z713⟩,⟨Z1803,Z5525,Z1803,Z1803⟩,⟨Z2663,(R Z6870 u46 46),Z2663,Z2663⟩,⟨Z3737,(R Z7471 u47 47),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4113,(R Z7720 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z5086 u86 86) u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2016,Z5970,Z2016,Z2016⟩,⟨(R (R u56 Z2884 56) u64 64),(R Z7064 u46 46),(R (R u56 Z2884 56) u64 64),(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨Z329,(R Z4288 u90 90),Z329,Z329⟩,⟨(R u57 Z1242 57),Z5223,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2222,Z6470,Z2222,Z2222⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7209,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4533,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1567,(R Z5388 u90 90),Z1567,Z1567⟩,⟨Z2482,Z6767,Z2482,Z2482⟩,⟨Z3568,(R Z7364 u95 95),Z3568,Z3568⟩⟩,⟨⟨Z749,(R Z4943 u90 90),Z749,Z749⟩,⟨(R u4 Z1836 4),Z5566,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),Z6902,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3786,(R (R Z7521 u64 64) u128 128),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4136 u86 86),(R Z7755 u46 46),(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),(R Z5110 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u56 Z2040 56),Z6078,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u121 Z2938 121),Z7085,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4334 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1347,Z5261,Z1347,Z1347⟩,⟨(R Z2264 u42 42),(R (R (R Z6600 u64 64) u95 95) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3331,(R (R Z7256 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u45 (R u14 Z603 14) 45),Z4616,(R u45 (R u14 Z603 14) 45),(R u45 (R u14 Z603 14) 45)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5426 u91 91),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6789 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3613,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z793,Z4972,Z793,Z793⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5674,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u117 Z2745 117),Z6940,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3831,(R Z7574 u46 46),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,Z7637,(R u1 Z14 1)⟩,⟨(R (R Z911 u86 86) u90 90),Z5027,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1962,Z5741,Z1962,Z1962⟩,⟨(R u117 Z2787 117),(R Z6989 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4198,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u65 Z213 65)⟩,⟨Z1130,(R Z5164 u86 86),Z1130,Z1130⟩,⟨(R u57 (R u45 Z2102 45) 57),(R (R Z6232 u64 64) u128 128),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7140 u95 95),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u65 Z428 65),Z4404,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u61 61),(R (R Z5318 u90 90) u91 91),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u106 Z2385 106),(R (R Z6710 u64 64) u128 128),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3430,Z7295,Z3430,Z3430⟩⟩,⟨⟨(R u14 Z664 14),Z4729,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u106 Z1755 106),(R Z5480 u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2623,(R Z6844 u46 46),Z2623,Z2623⟩,⟨Z3686,(R Z7450 u47 47),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4061 u91 91),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R Z968 u91 91),(R Z5066 u86 86),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1998 u47 47),Z5842,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2846 117),Z7038,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z303,Z4251,(R (R Z7842 u64 64) u128 128),Z303⟩,⟨Z1178,(R Z5202 u90 90),Z1178,Z1178⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z6348 u64 64) u128 128),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3158,(R Z7184 u46 46),Z3158,Z3158⟩⟩,⟨⟨Z541,Z4493,Z541,Z541⟩,⟨(R u14 Z1508 14),(R Z5356 u90 90),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R Z2449 u109 109),(R Z6744 u46 46),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3527,(R Z7323 u95 95),Z3527,Z3527⟩⟩,⟨⟨Z722,Z4923,Z722,Z722⟩,⟨Z1814,Z5531,Z1814,Z1814⟩,⟨Z2670,(R (R Z6878 u46 46) u47 47),Z2670,Z2670⟩,⟨Z3756,(R (R Z7478 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4117,(R (R Z7727 u46 46) u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z5091 u86 86) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2023,Z5992,Z2023,Z2023⟩,⟨(R u57 Z2917 57),Z7068,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z334,(R Z4294 u90 90),Z334,Z334⟩,⟨(R (R Z1282 u90 90) u91 91),Z5229,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2228,Z6510,Z2228,Z2228⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7224 u47 47),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u68 Z577 68),Z4548,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1571,(R Z5401 u90 90),Z1571,Z1571⟩,⟨Z2489,Z6773,Z2489,Z2489⟩,⟨Z3577,(R Z7368 u95 95),Z3577,Z3577⟩⟩,⟨⟨(R Z755 u95 95),(R Z4951 u90 90),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u68 Z1851 68),Z5575,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2731 53),Z6910,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3799,(R Z7533 u95 95),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4145 u86 86),(R Z7764 u46 46),(R u68 Z168 68)⟩,⟨(R u117 Z1065 117),(R Z5129 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2052,Z6108,Z2052,Z2052⟩,⟨(R u121 Z2942 121),Z7096,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4361 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1363,Z5267,Z1363,Z1363⟩,⟨(R u106 Z2269 106),Z6646,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3352,(R (R (R Z7264 u64 64) u95 95) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u45 Z615 45),Z4620,(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u65 Z1689 65),(R Z5445 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6796,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3637,Z7400,Z3637,Z3637⟩⟩,⟨⟨(R Z806 u78 78),Z4978,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u117 Z1907 117),Z5687,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2750 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3837,(R Z7588 u95 95),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R Z7654 u95 95),(R u65 Z20 65)⟩,⟨(R (R Z916 u86 86) u90 90),Z5041,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1966,Z5752,Z1966,Z1966⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6999,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨Z225,Z4210,(R (R Z7811 u64 64) u128 128),Z225⟩,⟨Z1137,(R Z5177 u86 86),Z1137,Z1137⟩,⟨(R u121 Z2123 121),Z6256,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3086 124),(R Z7148 u46 46),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z440,Z4417,Z440,Z440⟩,⟨Z1478,(R (R Z5325 u90 90) u91 91),Z1478,Z1478⟩,⟨(R (R Z2398 u78 78) u109 109),Z6721,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3455,Z7299,Z3455,Z3455⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R (R Z4905 u86 86) u90 90),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨Z1782,(R Z5493 u91 91),Z1782,Z1782⟩,⟨Z2645,(R Z6850 u95 95),Z2645,Z2645⟩,⟨Z3722,(R (R Z7457 u46 46) u95 95),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4077,(R Z7694 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),(R (R (R Z5073 u86 86) u90 90) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2004,Z5855,Z2004,Z2004⟩,⟨(R u56 Z2865 56),(R (R Z7052 u64 64) u128 128),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z310,(R Z4265 u90 90),(R (R (R Z7851 u46 46) u64 64) u128 128),Z310⟩,⟨Z1182,(R Z5210 u91 91),Z1182,Z1182⟩,⟨Z2191,Z6394,Z2191,Z2191⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z7190,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z546,Z4509,Z546,Z546⟩,⟨Z1518,(R Z5362 u90 90),Z1518,Z1518⟩,⟨(R Z2453 u109 109),Z6749,(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3533,Z7347,Z3533,Z3533⟩⟩,⟨⟨Z733,Z4930,Z733,Z733⟩,⟨Z1818,Z5537,Z1818,Z1818⟩,⟨(R u124 Z2700 124),Z6884,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3762,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4121 u86 86),(R (R Z7737 u46 46) u95 95),(R u4 Z150 4)⟩,⟨(R u68 Z1013 68),(R (R Z5097 u86 86) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2027,(R Z6018 u47 47),Z2027,Z2027⟩,⟨(R u57 Z2922 57),Z7072,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4310 u90 90),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1305,Z5247,Z1305,Z1305⟩,⟨Z2237,(R Z6553 u46 46),Z2237,Z2237⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7235 u47 47),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4594,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1643 96),(R Z5410 u90 90),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2498,Z6779,Z2498,Z2498⟩,⟨Z3586,(R Z7379 u46 46),Z3586,Z3586⟩⟩,⟨⟨(R u14 Z759 14),(R Z4957 u91 91),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R u68 Z1859 68),Z5586,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3808,(R Z7554 u47 47),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4165 u86 86),(R (R Z7768 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1079,(R Z5136 u86 86),Z1079,Z1079⟩,⟨Z2065,Z6132,Z2065,Z2065⟩,⟨(R u57 Z2951 57),(R Z7109 u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4366 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1396,Z5284,Z1396,Z1396⟩,⟨(R u124 Z2274 124),Z6666,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3359,(R Z7274 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4668,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1706,(R Z5452 u91 91),Z1706,Z1706⟩,⟨Z2582,(R Z6803 u47 47),Z2582,Z2582⟩,⟨Z3647,Z7412,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z843 65),Z4996,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,Z5696,Z1931,Z1931⟩,⟨(R u56 (R u53 Z2754 53) 56),(R Z6962 u95 95),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩,⟨Z3854,(R (R Z7602 u47 47) u95 95),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3970,Z7661,(R u65 Z24 65)⟩,⟨Z935,Z5050,Z935,Z935⟩,⟨Z1971,Z5801,Z1971,Z1971⟩,⟨(R u53 Z2818 53),(R (R Z7006 u47 47) u95 95),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u14 Z248 14),Z4229,(R (R Z7826 u64 64) u128 128),(R u14 Z248 14)⟩,⟨Z1155,(R Z5186 u86 86),Z1155,Z1155⟩,⟨(R u106 Z2167 106),Z6274,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R u124 (R Z3099 u122 122) 124) u128 128),(R (R Z7166 u64 64) u128 128),(R (R u124 (R Z3099 u122 122) 124) u128 128),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩⟩,⟨⟨Z512,Z4477,Z512,Z512⟩,⟨(R Z1496 u95 95),(R Z5331 u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2435,Z6732,Z2435,Z2435⟩,⟨Z3465,(R Z7303 u46 46),Z3465,Z3465⟩⟩,⟨⟨Z707,(R Z4910 u86 86),Z707,Z707⟩,⟨Z1790,(R Z5502 u91 91),Z1790,Z1790⟩,⟨Z2659,(R (R (R Z6855 u64 64) u95 95) u128 128),Z2659,Z2659⟩,⟨Z3729,(R (R Z7467 u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4097,(R (R (R Z7704 u64 64) u95 95) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z5079 u86 86) u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2010,Z5958,Z2010,Z2010⟩,⟨(R (R u56 Z2880 56) u64 64),Z7057,(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨Z322,(R Z4277 u90 90),Z322,Z322⟩,⟨(R u96 Z1216 96),(R Z5216 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2210 u47 47),Z6426,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3206 u122 122) u128 128),(R Z7198 u46 46),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4526,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z5371 u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6761 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3550,(R Z7358 u46 46),Z3550,Z3550⟩⟩,⟨⟨Z740,(R (R Z4937 u90 90) u91 91),Z740,Z740⟩,⟨(R u4 Z1828 4),Z5553,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2715 u120 120),Z6895,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3778,(R (R Z7500 u64 64) u128 128),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4129 u86 86) u91 91),(R Z7745 u47 47),(R u68 Z160 68)⟩,⟨(R u53 Z1027 53),(R Z5104 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2032,Z6038,Z2032,Z2032⟩,⟨(R (R u57 Z2929 57) u61 61),Z7077,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4322 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1312,Z5253,Z1312,Z1312⟩,⟨Z2241,(R Z6578 u95 95),Z2241,Z2241⟩,⟨Z3321,(R (R Z7247 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z592 68),Z4601,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5420 u91 91),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R Z2504 u128 128),Z6783,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3594,(R (R Z7387 u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨(R u14 Z773 14),(R Z4964 u91 91),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u68 Z1864 68),Z5658,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),(R Z6929 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3827,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4182 u86 86),(R (R Z7783 u46 46) u95 95),(R u1 Z176 1)⟩,⟨Z1093,(R Z5142 u86 86),Z1093,Z1093⟩,⟨Z2078,(R Z6158 u47 47),Z2078,Z2078⟩,⟨(R u57 Z3010 57),Z7123,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4376,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5301,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u124 (R u106 Z2284 106) 124),(R (R Z6686 u64 64) u128 128),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3390,(R (R Z7282 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R Z651 u109 109),Z4685,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1738 u42 42),(R Z5458 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2599,(R Z6820 u95 95),Z2599,Z2599⟩,⟨Z3674,Z7423,Z3674,Z3674⟩⟩,⟨⟨(R u65 Z854 65),Z5003,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1946 u46 46),Z5707,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2758 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3873,(R (R Z7617 u64 64) u128 128),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3878,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z875,Z5022,Z875,Z875⟩,⟨Z1954,Z5733,Z1954,Z1954⟩,⟨(R u53 Z2763 53),Z6980,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4193 u91 91),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u65 Z207 65)⟩,⟨Z1101,(R Z5159 u86 86),Z1101,Z1101⟩,⟨Z2083,Z6202,Z2083,Z2083⟩,⟨(R u57 Z3015 57),(R (R Z7136 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4397,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1450,(R (R Z5313 u90 90) u91 91),Z1450,Z1450⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R Z6700 u46 46) u64 64) u128 128),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3425,(R (R Z7292 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u14 Z658 14),Z4692,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u106 Z1749 106),(R Z5475 u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2610 u122 122),(R Z6836 u47 47),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3682,(R (R Z7443 u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4057 u90 90),(R (R Z7677 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R Z964 u91 91),(R Z5061 u86 86),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1976,Z5816,Z1976,Z1976⟩,⟨(R u117 Z2843 117),(R Z7027 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z281,Z4248,(R (R Z7837 u46 46) u47 47),Z281⟩,⟨Z1165,(R Z5197 u90 90),Z1165,Z1165⟩,⟨(R u106 Z2180 106),Z6312,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7173,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z526,Z4488,Z526,Z526⟩,⟨Z1505,(R Z5339 u90 90),Z1505,Z1505⟩,⟨Z2446,Z6738,Z2446,Z2446⟩,⟨Z3501,(R Z7317 u47 47),Z3501,Z3501⟩⟩,⟨⟨Z716,(R Z4920 u86 86),Z716,Z716⟩,⟨Z1805,Z5526,Z1805,Z1805⟩,⟨Z2665,(R Z6871 u47 47),Z2665,Z2665⟩,⟨Z3738,(R (R Z7473 u64 64) u128 128),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4114,(R (R Z7722 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5087 u86 86) u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2018,Z5974,Z2018,Z2018⟩,⟨(R (R u56 Z2885 56) u64 64),(R Z7065 u47 47),(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨Z330,(R Z4289 u90 90),Z330,Z330⟩,⟨(R u57 Z1248 57),Z5224,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,(R (R Z6489 u64 64) u128 128),Z2224,Z2224⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7212 u47 47),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4534,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1568,(R Z5389 u90 90),Z1568,Z1568⟩,⟨Z2484,Z6768,Z2484,Z2484⟩,⟨Z3569,(R Z7365 u95 95),Z3569,Z3569⟩⟩,⟨⟨(R Z752 u95 95),(R Z4945 u90 90),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u4 Z1837 4),Z5567,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2726 53),Z6904,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3787,(R Z7522 u95 95),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4141 u86 86),(R (R Z7758 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u53 Z1043 53),(R Z5113 u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u56 Z2044 56),(R Z6086 u46 46),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2939 121),(R Z7086 u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4344 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1349,Z5262,Z1349,Z1349⟩,⟨(R (R Z2265 u42 42) u60 60),(R (R Z6626 u64 64) u128 128),(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨Z3337,(R Z7259 u95 95),Z3337,Z3337⟩⟩,⟨⟨(R u45 (R u14 Z606 14) 45),Z4617,(R u45 (R u14 Z606 14) 45),(R u45 (R u14 Z606 14) 45)⟩,⟨Z1659,(R Z5429 u91 91),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6790 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3620,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R u96 Z794 96),Z4973,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z5675,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u117 Z2747 117),Z6941,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3832,(R (R Z7577 u64 64) u128 128),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R (R Z7642 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R Z913 u86 86),Z5028,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1963,Z5742,Z1963,Z1963⟩,⟨(R (R Z2805 u86 86) u120 120),Z6990,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z214 65),Z4199,(R (R (R Z7796 u64 64) u95 95) u128 128),(R u65 Z214 65)⟩,⟨Z1132,(R Z5172 u86 86),Z1132,Z1132⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6234,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z3036 121),(R (R Z7141 u46 46) u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4413,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1471 u61 61),(R (R Z5320 u90 90) u91 91),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u106 Z2386 106),Z6716,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3451,Z7296,Z3451,Z3451⟩⟩,⟨⟨(R u14 Z666 14),Z4730,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1761,(R Z5488 u91 91),Z1761,Z1761⟩,⟨Z2634,(R Z6845 u47 47),Z2634,Z2634⟩,⟨Z3689,(R (R Z7452 u64 64) u128 128),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4064 u91 91),(R (R Z7687 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R Z969 u91 91),(R Z5067 u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2000,Z5845,Z2000,Z2000⟩,⟨(R u117 Z2847 117),Z7043,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z304,(R (R Z4254 u90 90) u91 91),(R (R (R Z7845 u46 46) u64 64) u128 128),Z304⟩,⟨(R Z1179 u95 95),(R Z5206 u90 90),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6350,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z7185 u47 47),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z543 u91 91),Z4494,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1509,(R Z5357 u90 90),Z1509,Z1509⟩,⟨(R Z2450 u109 109),(R Z6745 u47 47),(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3528,(R Z7334 u95 95),Z3528,Z3528⟩⟩,⟨⟨(R Z728 u47 47),Z4925,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1815,Z5533,Z1815,Z1815⟩,⟨(R u56 Z2673 56),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3758,(R (R Z7482 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4118,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5093 u86 86) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2024,(R Z5994 u95 95),Z2024,Z2024⟩,⟨(R u57 Z2918 57),Z7069,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4305 u90 90),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1299,Z5230,Z1299,Z1299⟩,⟨Z2233,(R (R Z6530 u64 64) u128 128),Z2233,Z2233⟩,⟨(R Z3258 u128 128),(R (R Z7226 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4549,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1572,(R Z5402 u90 90),Z1572,Z1572⟩,⟨Z2491,(R Z6775 u46 46),Z2491,Z2491⟩,⟨Z3581,(R (R (R Z7369 u64 64) u95 95) u128 128),Z3581,Z3581⟩⟩,⟨⟨(R Z756 u95 95),(R Z4952 u91 91),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u68 Z1853 68),Z5576,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),Z6911,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3801,(R (R Z7536 u47 47) u95 95),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4146 u86 86),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),(R Z5131 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2058,Z6110,Z2058,Z2058⟩,⟨(R u121 Z2943 121),(R Z7098 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4362 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1364,Z5278,Z1364,Z1364⟩,⟨(R u106 Z2270 106),Z6654,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3353,Z7265,Z3353,Z3353⟩⟩,⟨⟨Z637,Z4656,Z637,Z637⟩,⟨(R u65 Z1692 65),(R Z5447 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z6797 u95 95),Z2560,Z2560⟩,⟨Z3641,Z7401,Z3641,Z3641⟩⟩,⟨⟨Z811,Z4991,Z811,Z811⟩,⟨(R u117 Z1909 117),Z5688,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2751 117),Z6949,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3839,(R (R Z7596 u64 64) u128 128),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R (R Z7656 u46 46) u95 95),(R u65 Z21 65)⟩,⟨Z917,Z5045,Z917,Z917⟩,⟨Z1967,Z5796,Z1967,Z1967⟩,⟨(R u56 (R u53 Z2809 53) 56),(R (R Z7000 u64 64) u128 128),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨Z228,Z4217,(R (R (R Z7814 u46 46) u64 64) u128 128),Z228⟩,⟨Z1146,(R Z5178 u86 86),Z1146,Z1146⟩,⟨(R u121 Z2125 121),(R Z6260 u95 95),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3087 124),(R (R Z7151 u64 64) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z464 u42 42),Z4420,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1479,(R (R Z5326 u90 90) u91 91),Z1479,Z1479⟩,⟨Z2432,(R Z6722 u95 95),Z2432,Z2432⟩,⟨Z3456,Z7300,Z3456,Z3456⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R (R Z4906 u86 86) u91 91),(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨Z1787,(R Z5494 u91 91),Z1787,Z1787⟩,⟨Z2646,(R Z6851 u95 95),Z2646,Z2646⟩,⟨Z3725,(R (R Z7458 u47 47) u95 95),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4080,(R (R Z7696 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z5074 u86 86) u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2005,Z5856,Z2005,Z2005⟩,⟨(R u56 Z2869 56),Z7053,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z315,(R Z4266 u90 90),(R (R (R Z7852 u47 47) u64 64) u128 128),Z315⟩,⟨(R u56 Z1186 56),(R Z5211 u91 91),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2193,(R (R Z6398 u64 64) u128 128),Z2193,Z2193⟩,⟨(R (R Z3183 u46 46) u61 61),Z7192,(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u4 Z548 4),Z4510,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u14 Z1519 14),(R Z5364 u90 90),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2454,Z6750,Z2454,Z2454⟩,⟨Z3534,(R Z7350 u47 47),Z3534,Z3534⟩⟩,⟨⟨Z735,Z4932,Z735,Z735⟩,⟨(R u4 Z1822 4),Z5540,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2701 124),Z6886,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3763,(R (R Z7488 u64 64) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4122 u86 86),(R (R Z7738 u47 47) u95 95),(R u4 Z151 4)⟩,⟨(R u68 Z1015 68),(R (R Z5100 u86 86) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2028,Z6022,Z2028,Z2028⟩,⟨(R u57 Z2926 57),(R Z7073 u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4311 u90 90),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1308,Z5249,Z1308,Z1308⟩,⟨Z2238,(R (R Z6566 u64 64) u128 128),Z2238,Z2238⟩,⟨(R Z3263 u95 95),(R (R Z7237 u64 64) u128 128),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u68 Z587 68),Z4596,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1644 96),(R Z5411 u90 90),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2501 u128 128),Z6780,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3589,(R Z7380 u47 47),Z3589,Z3589⟩⟩,⟨⟨(R u14 Z760 14),(R Z4959 u91 91),(R u14 Z760 14),(R u14 Z760 14)⟩,⟨(R u68 Z1860 68),Z5654,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),(R Z6923 u95 95),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3809,(R (R Z7556 u64 64) u128 128),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4166 u86 86),(R Z7770 u95 95),(R u68 Z173 68)⟩,⟨Z1087,(R Z5137 u86 86),Z1087,Z1087⟩,⟨Z2067,Z6142,Z2067,Z2067⟩,⟨(R u57 Z2953 57),Z7112,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z384,Z4373,Z384,Z384⟩,⟨Z1397,Z5292,Z1397,Z1397⟩,⟨(R u124 Z2276 124),(R (R Z6670 u64 64) u128 128),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3382,(R (R Z7277 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4670,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1712,(R Z5453 u91 91),Z1712,Z1712⟩,⟨Z2583,(R (R Z6805 u64 64) u128 128),Z2583,Z2583⟩,⟨Z3651,Z7416,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z845 65),Z4997,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,Z5697,Z1937,Z1937⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6965,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,⟨Z3861,(R (R (R Z7604 u64 64) u95 95) u128 128),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4049 u86 86),(R (R Z7666 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z938,Z5056,Z938,Z938⟩,⟨Z1972,Z5805,Z1972,Z1972⟩,⟨(R u53 Z2819 53),(R Z7007 u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4230,(R (R Z7827 u46 46) u47 47),(R (R Z275 u78 78) u86 86)⟩,⟨Z1156,(R Z5192 u86 86),Z1156,Z1156⟩,⟨(R u106 Z2169 106),(R Z6282 u47 47),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R Z7167 u46 46) u47 47),(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩⟩,⟨⟨Z514,Z4478,Z514,Z514⟩,⟨(R Z1497 u95 95),(R Z5333 u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2436,Z6733,Z2436,Z2436⟩,⟨Z3469,(R Z7304 u47 47),Z3469,Z3469⟩⟩,⟨⟨Z708,(R Z4912 u86 86),Z708,Z708⟩,⟨Z1796,(R Z5508 u91 91),Z1796,Z1796⟩,⟨Z2660,(R Z6859 u46 46),Z2660,Z2660⟩,⟨Z3732,Z7468,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4100,Z7706,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z5081 u86 86) u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2011,Z5962,Z2011,Z2011⟩,⟨(R (R u56 Z2881 56) u64 64),Z7058,(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨Z323,(R Z4278 u90 90),Z323,Z323⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5217 u91 91),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R Z2212 u47 47),Z6442,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3207 u122 122) u128 128),(R Z7199 u47 47),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4528,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1564,(R Z5372 u90 90),Z1564,Z1564⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6763 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3563,(R (R Z7361 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨Z742,(R Z4938 u90 90),Z742,Z742⟩,⟨(R u4 Z1831 4),Z5554,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),Z6899,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3780,Z7506,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4130 u86 86) u91 91),(R (R Z7747 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u53 Z1030 53),(R Z5106 u86 86),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u56 Z2033 56),Z6040,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u121 Z2935 121),(R Z7078 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4325 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1313,Z5256,Z1313,Z1313⟩,⟨Z2242,(R (R Z6588 u46 46) u95 95),Z2242,Z2242⟩,⟨Z3323,(R Z7248 u95 95),Z3323,Z3323⟩⟩,⟨⟨Z595,Z4613,Z595,Z595⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5422 u91 91),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R Z2505 u128 128),(R Z6784 u95 95),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3595,(R Z7388 u46 46),Z3595,Z3595⟩⟩,⟨⟨(R Z783 u32 32),(R Z4965 u91 91),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1871,Z5661,Z1871,Z1871⟩,⟨(R u117 Z2742 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3828,(R (R Z7566 u64 64) u128 128),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4185 u86 86),(R (R Z7784 u47 47) u95 95),(R u1 Z180 1)⟩,⟨Z1097,(R Z5143 u86 86),Z1097,Z1097⟩,⟨(R Z2079 u120 120),Z6162,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3011 57),(R (R Z7127 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4380,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5302,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u124 Z2285 124),(R (R Z6688 u64 64) u128 128),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3413,(R (R Z7286 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u14 Z653 14),Z4686,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u106 Z1740 106),(R Z5459 u91 91),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2602,Z6823,Z2602,Z2602⟩,⟨Z3675,(R (R Z7433 u64 64) u128 128),Z3675,Z3675⟩⟩,⟨⟨Z859,Z5005,Z859,Z859⟩,⟨(R Z1948 u46 46),Z5719,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2759 53),Z6972,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3874,(R Z7620 u47 47),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z882,Z5023,Z882,Z882⟩,⟨Z1959,Z5736,Z1959,Z1959⟩,⟨(R u117 Z2784 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4195 u91 91),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u65 Z208 65)⟩,⟨Z1102,(R Z5160 u86 86),Z1102,Z1102⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6210,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7138 u95 95),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u65 Z424 65),Z4400,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R (R Z5315 u90 90) u91 91),Z1461,Z1461⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R Z6706 u47 47) u64 64) u128 128),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3427,Z7293,Z3427,Z3427⟩⟩,⟨⟨(R u14 Z660 14),Z4701,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1750,(R Z5476 u91 91),Z1750,Z1750⟩,⟨(R Z2611 u122 122),(R (R Z6838 u64 64) u128 128),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3683,(R Z7444 u95 95),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4058 u90 90),(R (R Z7681 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z966,(R Z5062 u86 86),Z966,Z966⟩,⟨Z1977,Z5838,Z1977,Z1977⟩,⟨(R u117 Z2844 117),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z301,Z4249,(R (R (R Z7839 u46 46) u64 64) u128 128),Z301⟩,⟨(R Z1176 u95 95),(R Z5199 u90 90),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6334 u46 46),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7178,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z532,Z4489,Z532,Z532⟩,⟨(R u14 Z1506 14),(R Z5352 u90 90),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2447,(R Z6739 u95 95),Z2447,Z2447⟩,⟨Z3503,(R (R Z7319 u64 64) u128 128),Z3503,Z3503⟩⟩,⟨⟨Z717,(R Z4921 u90 90),Z717,Z717⟩,⟨Z1808,Z5527,Z1808,Z1808⟩,⟨Z2666,(R (R Z6873 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3739,Z7474,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4115,(R Z7724 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5088 u86 86) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2020,Z5986,Z2020,Z2020⟩,⟨(R u57 Z2914 57),Z7066,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z332,(R Z4290 u90 90),Z332,Z332⟩,⟨(R u121 Z1279 121),Z5226,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2225,(R (R Z6490 u64 64) u128 128),Z2225,Z2225⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7214 u64 64) u128 128),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4545,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1569,(R Z5397 u90 90),Z1569,Z1569⟩,⟨Z2485,Z6769,Z2485,Z2485⟩,⟨Z3570,(R (R Z7366 u46 46) u95 95),Z3570,Z3570⟩⟩,⟨⟨Z753,(R Z4946 u90 90),Z753,Z753⟩,⟨(R u4 Z1838 4),Z5570,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),Z6907,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3789,(R Z7528 u47 47),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4142 u86 86),(R (R Z7762 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),(R Z5114 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u56 Z2047 56),(R (R Z6098 u64 64) u128 128),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2940 121),Z7087,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4345 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1352,Z5263,Z1352,Z1352⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R Z6628 u64 64) u128 128),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3341,(R (R Z7261 u46 46) u95 95),Z3341,Z3341⟩⟩,⟨⟨(R u45 (R u14 Z608 14) 45),Z4618,(R u45 (R u14 Z608 14) 45),(R u45 (R u14 Z608 14) 45)⟩,⟨(R u1 Z1663 1),(R Z5430 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6792 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3633,(R (R Z7397 u64 64) u128 128),Z3633,Z3633⟩⟩,⟨⟨(R u96 Z803 96),Z4974,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u117 Z1900 117),Z5678,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2748 117),(R Z6942 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3833,Z7582,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R Z7649 u47 47),(R u1 Z16 1)⟩,⟨(R Z914 u90 90),Z5037,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1964,Z5745,Z1964,Z1964⟩,⟨Z2806,(R (R Z6991 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z218 65),Z4206,(R (R Z7802 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1134,(R Z5173 u86 86),Z1134,Z1134⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6236,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z3037 121),(R (R Z7142 u47 47) u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4414,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u61 61),(R (R Z5321 u90 90) u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2388,Z6717,Z2388,Z2388⟩,⟨Z3452,Z7297,Z3452,Z3452⟩⟩,⟨⟨(R u14 Z669 14),Z4732,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1765,(R Z5489 u91 91),Z1765,Z1765⟩,⟨Z2635,(R (R Z6847 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3691,(R Z7455 u95 95),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4068,(R Z7688 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,(R Z5068 u86 86),Z970,Z970⟩,⟨(R Z2001 u47 47),Z5846,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2848 117),(R Z7044 u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z306,(R Z4257 u90 90),(R (R (R Z7847 u47 47) u64 64) u128 128),Z306⟩,⟨(R Z1180 u95 95),(R Z5207 u90 90),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R (R u106 Z2188 106) u122 122),Z6370,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7187 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z544 u91 91),Z4505,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u14 Z1510 14),(R Z5358 u90 90),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2451 u109 109),Z6746,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3530,(R (R Z7342 u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨(R Z729 u47 47),Z4926,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1816,Z5535,Z1816,Z1816⟩,⟨(R Z2690 u60 60),(R (R (R Z6882 u47 47) u64 64) u128 128),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3759,(R (R Z7483 u46 46) u47 47),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4119,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u68 Z1010 68),(R (R Z5095 u86 86) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2025,Z6006,Z2025,Z2025⟩,⟨(R u57 Z2920 57),Z7070,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4306 u90 90),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1300,Z5233,Z1300,Z1300⟩,⟨Z2234,Z6548,Z2234,Z2234⟩,⟨(R (R Z3259 u95 95) u128 128),Z7228,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4550,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1573,(R Z5406 u90 90),Z1573,Z1573⟩,⟨Z2493,Z6777,Z2493,Z2493⟩,⟨Z3582,(R Z7373 u46 46),Z3582,Z3582⟩⟩,⟨⟨(R Z757 u95 95),(R Z4954 u91 91),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R u68 Z1854 68),Z5579,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),(R Z6913 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3803,(R (R (R Z7538 u64 64) u95 95) u128 128),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4154 u86 86),(R Z7766 u47 47),(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),(R Z5132 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2060,Z6116,Z2060,Z2060⟩,⟨(R u121 Z2944 121),Z7101,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4364 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1367,Z5280,Z1367,Z1367⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z6661 u47 47),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3355,Z7266,Z3355,Z3355⟩⟩,⟨⟨Z639,Z4665,Z639,Z639⟩,⟨(R u65 Z1698 65),(R Z5448 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z6798,Z2576,Z2576⟩,⟨Z3642,(R Z7408 u47 47),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z814 1),Z4993,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1913 117),Z5691,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2752 117),Z6953,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3840,(R Z7599 u95 95),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3898,(R (R Z7657 u47 47) u95 95),(R u65 Z22 65)⟩,⟨Z926,Z5046,Z926,Z926⟩,⟨Z1968,Z5797,Z1968,Z1968⟩,⟨(R u56 (R u53 Z2810 53) 56),(R Z7004 u95 95),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u14 Z236 14),Z4218,(R (R Z7817 u64 64) u128 128),(R u14 Z236 14)⟩,⟨Z1151,(R Z5181 u86 86),Z1151,Z1151⟩,⟨(R u106 Z2163 106),Z6266,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u124 Z3088 124),(R Z7159 u46 46),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4469,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1481,(R Z5328 u90 90),Z1481,Z1481⟩,⟨Z2433,Z6725,Z2433,Z2433⟩,⟨Z3458,Z7301,Z3458,Z3458⟩⟩,⟨⟨Z705,(R Z4907 u86 86),Z705,Z705⟩,⟨Z1788,(R Z5497 u91 91),Z1788,Z1788⟩,⟨Z2648,(R (R Z6852 u46 46) u95 95),Z2648,Z2648⟩,⟨Z3726,(R (R (R Z7460 u64 64) u95 95) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4085,(R Z7699 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z5076 u86 86) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2008,Z5862,Z2008,Z2008⟩,⟨(R u56 Z2871 56),Z7055,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z316,(R Z4269 u90 90),Z316,Z316⟩,⟨(R Z1203 u32 32),(R Z5213 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2198,Z6422,Z2198,Z2198⟩,⟨Z3204,(R Z7193 u95 95),Z3204,Z3204⟩⟩,⟨⟨(R u4 Z551 4),Z4512,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u14 Z1520 14),(R Z5366 u90 90),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2472,Z6754,Z2472,Z2472⟩,⟨Z3538,(R (R Z7352 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨Z736,Z4935,Z736,Z736⟩,⟨(R u4 Z1825 4),Z5541,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2706 124),(R Z6892 u95 95),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3775,Z7491,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4125 u86 86) u90 90),(R Z7739 u95 95),(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),(R (R Z5101 u86 86) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2029,(R (R Z6026 u64 64) u128 128),Z2029,Z2029⟩,⟨(R u57 Z2927 57),Z7075,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4312 u90 90),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1309,Z5251,Z1309,Z1309⟩,⟨Z2239,(R (R Z6568 u64 64) u128 128),Z2239,Z2239⟩,⟨Z3317,Z7242,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z589 68),Z4597,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1646 96),(R Z5417 u90 90),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2502,Z6781,Z2502,Z2502⟩,⟨Z3591,(R Z7384 u46 46),Z3591,Z3591⟩⟩,⟨⟨(R u14 Z762 14),(R Z4960 u91 91),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u68 Z1862 68),Z5656,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2739 117),Z6927,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3823,(R (R Z7560 u64 64) u128 128),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4169 u86 86),(R (R Z7773 u47 47) u95 95),(R u68 Z174 68)⟩,⟨Z1088,(R Z5139 u86 86),Z1088,Z1088⟩,⟨Z2071,Z6146,Z2071,Z2071⟩,⟨(R u57 Z2955 57),(R (R Z7117 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z387,Z4374,Z387,Z387⟩,⟨(R Z1415 u32 32),Z5296,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u124 (R u106 Z2280 106) 124),(R (R Z6672 u64 64) u128 128),(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨Z3385,(R Z7279 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4672,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1734 u42 42),(R Z5455 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2585,Z6808,Z2585,Z2585⟩,⟨Z3671,(R Z7420 u47 47),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z849 65),Z5000,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1943,Z5700,Z1943,Z1943⟩,⟨(R u56 (R u53 Z2756 53) 56),(R Z6967 u46 46),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,⟨Z3866,Z7606,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4052 u86 86),(R Z7670 u47 47),(R u65 Z26 65)⟩,⟨Z941,(R (R Z5057 u86 86) u90 90),Z941,Z941⟩,⟨Z1973,Z5806,Z1973,Z1973⟩,⟨(R u53 Z2820 53),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z277 u86 86),Z4233,(R (R (R Z7829 u46 46) u64 64) u128 128),(R Z277 u86 86)⟩,⟨Z1158,(R (R Z5193 u90 90) u91 91),Z1158,Z1158⟩,⟨(R u106 Z2173 106),Z6286,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R u124 (R Z3101 u122 122) 124) u128 128),(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R u124 (R Z3101 u122 122) 124) u128 128),(R (R u124 (R Z3101 u122 122) 124) u128 128)⟩⟩,⟨⟨Z515,Z4479,Z515,Z515⟩,⟨Z1498,(R Z5334 u90 90),Z1498,Z1498⟩,⟨Z2437,Z6735,Z2437,Z2437⟩,⟨Z3471,(R (R Z7306 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨Z710,(R Z4915 u86 86),Z710,Z710⟩,⟨Z1797,Z5521,Z1797,Z1797⟩,⟨Z2661,(R (R Z6862 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3733,Z7469,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4101,Z7712,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5082 u86 86) u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2012,Z5966,Z2012,Z2012⟩,⟨(R u56 Z2882 56),(R Z7059 u95 95),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z327,(R Z4285 u90 90),Z327,Z327⟩,⟨Z1235,(R Z5220 u91 91),Z1235,Z1235⟩,⟨(R Z2215 u47 47),(R (R Z6446 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3208 u128 128),(R (R Z7201 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4529,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1565,(R Z5383 u90 90),Z1565,Z1565⟩,⟨(R (R Z2479 u47 47) u64 64),Z6764,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3564,(R Z7362 u95 95),Z3564,Z3564⟩⟩,⟨⟨Z744,(R Z4940 u90 90),Z744,Z744⟩,⟨(R u4 Z1833 4),Z5557,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2722 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3783,(R (R Z7511 u64 64) u128 128),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4133 u86 86),(R Z7751 u47 47),(R u68 Z162 68)⟩,⟨(R u53 Z1032 53),(R Z5108 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u56 Z2036 56),Z6050,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2936 121),(R Z7079 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4328 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1314,Z5257,Z1314,Z1314⟩,⟨Z2249,(R (R Z6589 u47 47) u95 95),Z2249,Z2249⟩,⟨Z3325,(R Z7253 u46 46),Z3325,Z3325⟩⟩,⟨⟨Z599,Z4614,Z599,Z599⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5424 u91 91),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R Z2506 u128 128),Z6787,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3596,(R (R Z7391 u64 64) u128 128),Z3596,Z3596⟩⟩,⟨⟨(R u96 Z790 96),Z4967,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u53 Z1874 53),Z5662,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2743 117),Z6936,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3829,Z7568,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4186 u86 86),(R Z7785 u95 95),(R u1 Z186 1)⟩,⟨Z1098,(R Z5146 u86 86),Z1098,Z1098⟩,⟨(R Z2080 u120 120),(R (R Z6166 u64 64) u128 128),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3012 57),(R Z7128 u95 95),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4385,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z5305,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R u124 Z2287 124),(R (R Z6690 u46 46) u47 47),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3417,(R (R Z7287 u46 46) u47 47),Z3417,Z3417⟩⟩,⟨⟨(R u14 Z654 14),Z4688,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u106 Z1743 106),(R Z5462 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2607 u122 122),(R (R Z6828 u64 64) u128 128),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3677,(R Z7435 u95 95),Z3677,Z3677⟩⟩,⟨⟨Z864,Z5007,Z864,Z864⟩,⟨(R Z1949 u46 46),Z5720,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2760 53),Z6976,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3875,Z7621,Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31905 ok31905)
