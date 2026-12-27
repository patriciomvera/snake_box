import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s31176 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506559) (lf 118759604551760) (lf 155653)) (node (lf 55528894341157) (lf 1144039658134208540) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028805) (lf 1022424877485293588) (lf 7047028805) (lf 7047028805)) (node (lf 16040911055) (lf 103363623239694) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812045835) (lf 1026915279751708677) (lf 17181671518) (lf 1812045835)) (node (lf 11068262641749675245580) (lf 837764094731173932) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107586579) (lf 124807321796646) (lf 6107586579) (lf 6107586579)) (node (lf 2072827) (lf 855768601662275606) (lf 2072827) (lf 2072827))) (node (node (lf 1204243) (lf 1144016568389681159) (lf 1204243) (lf 1204243)) (node (lf 797232803100295312) (lf 7896044232040197341236) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 104576584825607806998102042) (lf 127558583386192) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244315) (lf 1153018271965249562) (lf 3244315) (lf 3244315))) (node (node (lf 85232590831888008332066826) (lf 963857187447488540) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139100905971885) (lf 8486466157483194499150) (lf 139100905971885) (lf 139100905971885)) (node (lf 7047274537) (lf 104466222252044) (lf 7047274537) (lf 7047274537)) (node (lf 3178833) (lf 828753601907441700) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204363) (lf 126450682527749) (lf 107764756643908) (lf 1204363)) (node (lf 6912548903) (lf 7600869293167915466782) (lf 6912548903) (lf 6912548903)) (node (lf 13893214411) (lf 124804636737558) (lf 13893214411) (lf 13893214411)) (node (lf 140753327947952) (lf 5903633724897170210836) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 80999653353768227677749252) (lf 918829990421299246) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812884109) (lf 963864884297777196) (lf 130304812884109) (lf 130304812884109)) (node (lf 16443482261) (lf 16845865144) (lf 16443482261) (lf 16443482261)) (node (lf 210015244730478) (lf 846767999477399574) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 29139004497941) (lf 963883575726948359) (lf 29139004497941) (lf 29139004497941)) (node (lf 1387172460461703188) (lf 9372080995515052818484) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 17248788641) (lf 846758103201513484) (lf 17248788641) (lf 17248788641)) (node (lf 3309861) (lf 140750240301082) (lf 3309861) (lf 3309861))) (node (node (lf 1279039888305635348) (lf 837765192095219740) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 21475229728) (lf 9371972927815693402198) (lf 21475229728) (lf 21475229728)) (node (lf 909355) (lf 140752253452300) (lf 909355) (lf 909355)) (node (lf 3391835) (lf 1044936279760633894) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 927828393583034398) (lf 17181409374) (lf 1105927)) (node (lf 7046766629) (lf 9298077834343338311710) (lf 7046766629) (lf 7046766629)) (node (lf 1062970472097464516) (lf 124804905173018) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056419) (lf 720657309608706068) (lf 2056419) (lf 2056419))) (node (node (lf 81605370723245044590043142) (lf 1144009971790233646) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318524510375) (lf 9371756733043346669614) (lf 97318524510375) (lf 97318524510375)) (node (lf 12617996333166656897094) (lf 124809066807384) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3195139) (lf 882808891124514838) (lf 3195139) (lf 3195139))) (node (node (lf 963857191877664902) (lf 1144031961552699397) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 20804157478) (lf 8486466146488078221370) (lf 20804157478) (lf 20804157478)) (node (lf 1876069) (lf 846761401736445964) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 103366442352672) (lf 3391797) (lf 3391797))) (node (node (lf 88521357615255) (lf 1135006070465789980) (lf 88521357615255) (lf 88521357615255)) (node (lf 15369543875) (lf 124806918930444) (lf 15369543875) (lf 15369543875)) (node (lf 2056363) (lf 846761401870663694) (lf 2056363) (lf 2056363)) (node (lf 3359083) (lf 120958896963632) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1253511) (lf 1134993975837704199) (lf 972885277557784644) (lf 1253511)) (node (lf 3154468899) (lf 9298194927933650157598) (lf 3154468899) (lf 3154468899)) (node (lf 1071970524325265550) (lf 124805307826208) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007269) (lf 972880883537870868) (lf 2007269) (lf 2007269))) (node (node (lf 2214731791) (lf 927843783054671877) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715651726) (lf 9371873826633658515502) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1777753) (lf 1022425980218163268) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 1044917583902130198) (lf 3211535) (lf 3211535))) (node (node (lf 12416458905) (lf 1135033558256893957) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559987) (lf 9371873843126332932172) (lf 105016045559987) (lf 105016045559987)) (node (lf 13208364209916567371846) (lf 738667311011233804) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3408193) (lf 972881983854805024) (lf 3408193) (lf 3408193))) (node (node (lf 2214846493) (lf 1144026463994478620) (lf 2214846493) (lf 2214846493)) (node (lf 118211393151171) (lf 1022408384407977998) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906676909) (lf 7305658328797149446158) (lf 15906676909) (lf 15906676909)) (node (lf 3449251) (lf 118759873773656) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 86870344319004) (lf 120960776077400) (lf 155659)) (node (lf 99517413499043) (lf 7600833264370896437278) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 124809334915092) (lf 13490512069) (lf 13490512069)) (node (lf 16040714415) (lf 120959030902798) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476770955) (lf 1035922481221517356) (lf 11476770955) (lf 11476770955)) (node (lf 11068532859376786243596) (lf 9371783753541599313964) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14430134467) (lf 124809335062566) (lf 14430134467) (lf 14430134467)) (node (lf 1711436586065756268) (lf 1153006177068728342) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5570224147) (lf 963882479369502796) (lf 5570224147) (lf 5570224147)) (node (lf 3557187603) (lf 7896134304032744914996) (lf 3557187603) (lf 3557187603)) (node (lf 52232909938767) (lf 1044959922616074328) (lf 52232909938767) (lf 52232909938767)) (node (lf 3473693) (lf 972878684917268506) (lf 3473693) (lf 3473693))) (node (node (lf 102815008776331) (lf 1134993975837704220) (lf 102815008776331) (lf 102815008776331)) (node (lf 138551150149804) (lf 1035941170838716494) (lf 138551150149804) (lf 138551150149804)) (node (lf 128108608659625) (lf 103363489021964) (lf 128108608659625) (lf 128108608659625)) (node (lf 3293521) (lf 891813892295540772) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1597587) (lf 138546786828295) (lf 972886383780364358) (lf 1597587)) (node (lf 127004935774371) (lf 7527109338470707314718) (lf 127004935774371) (lf 127004935774371)) (node (lf 13893197963) (lf 137998776385558) (lf 13893197963) (lf 13893197963)) (node (lf 811091) (lf 7969669061156398088212) (lf 811091) (lf 811091))) (node (node (lf 112711552835723) (lf 963865983540641799) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488486540) (lf 9371909854331165917228) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1098999269854691476) (lf 124807858815046) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 141304358887615) (lf 1153012774138593302) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10182836931263069331460) (lf 113258758094926) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 99517816152213) (lf 8412634134196832010298) (lf 99517816152213) (lf 99517816152213)) (node (lf 140752254075040) (lf 990873291277369356) (lf 140752254075040) (lf 140752254075040)) (node (lf 3391789) (lf 120956614590490) (lf 3391789) (lf 3391789))) (node (node (lf 1302559) (lf 95663551791132) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 1135032458745249882) (lf 4765294659) (lf 4765294659)) (node (lf 109412288176133264657432618) (lf 5682272792713718054926) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3539291) (lf 140750106181670) (lf 3539291) (lf 3539291)))) (node (node (node (lf 581639) (lf 963857187447488519) (lf 140750643249220) (lf 581639)) (node (lf 12416524455) (lf 8486430102297896402974) (lf 12416524455) (lf 12416524455)) (node (lf 8707854107422429315212) (lf 124804905287706) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1728691) (lf 1153009475469443092) (lf 1728691) (lf 1728691))) (node (node (lf 113810124972175) (lf 918833288956182580) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318524477583) (lf 837765194242801710) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441748119) (lf 15235252318) (lf 119311441748119) (lf 119311441748119)) (node (lf 3547567) (lf 103364160110614) (lf 3547567) (lf 3547567))) (node (node (lf 2214797335) (lf 138546787336197) (lf 2214797335) (lf 2214797335)) (node (lf 170427658059798) (lf 1035930175722438714) (lf 170427658059798) (lf 170427658059798)) (node (lf 107598678076771388835266596) (lf 1153006176397639692) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408183) (lf 120958628397088) (lf 3408183) (lf 3408183))) (node (node (lf 105014166282391) (lf 963872580610506780) (lf 105014166282391) (lf 105014166282391)) (node (lf 8412634141899923931268) (lf 1022425976460066828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389501029) (lf 6493974567954688507918) (lf 8389501029) (lf 8389501029)) (node (lf 3539307) (lf 140750240481328) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1253509) (lf 1144001175226662919) (lf 972886377069412422) (lf 1253509)) (node (lf 11745468587) (lf 7895990184446622285868) (lf 11745468587) (lf 11745468587)) (node (lf 44535523156041) (lf 124805307940896) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114783959) (lf 140750106034196) (lf 17114783959) (lf 17114783959))) (node (node (lf 3288473613) (lf 102260621656069) (lf 3288473613) (lf 3288473613)) (node (lf 26941189365801) (lf 9298122879135705120814) (lf 26941189365801) (lf 26941189365801)) (node (lf 1777879) (lf 124807723860036) (lf 1777879) (lf 1777879)) (node (lf 3326223) (lf 855771900465643546) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 1144040758115811430) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 9298122895628379537484) (lf 103916399583387) (lf 103916399583387)) (node (lf 135805324288167) (lf 828759097855049740) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522881) (lf 882793493264105504) (lf 3522881) (lf 3522881))) (node (node (lf 10805829785) (lf 1035941170838618140) (lf 10805829785) (lf 10805829785)) (node (lf 7896134315035445444742) (lf 138001461133326) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 792711605111881742) (lf 1957999) (lf 1957999)) (node (lf 3375485) (lf 108864403341382) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 98964972404764) (lf 17181671608) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 8486276979910565527582) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012101) (lf 1022405086409916438) (lf 15638012101) (lf 15638012101)) (node (lf 15906709681) (lf 1153030365788028942) (lf 15906709681) (lf 15906709681))) (node (node (lf 13624270987) (lf 1135001673158066220) (lf 13624270987) (lf 13624270987)) (node (lf 103915460059277) (lf 9298077842039919706156) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832787605) (lf 1022424879364341808) (lf 14832787605) (lf 14832787605)) (node (lf 1711436586065756268) (lf 7231844335302459260950) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10403111059) (lf 1026932871938015239) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 963869282344288308) (lf 12550840499) (lf 12550840499)) (node (lf 52232909873183) (lf 127558584336488) (lf 52232909873183) (lf 52232909873183)) (node (lf 3178785) (lf 104466222366746) (lf 3178785) (lf 3178785))) (node (node (lf 102265185853578) (lf 837764092583575580) (lf 102265185853578) (lf 102265185853578)) (node (lf 140200551768223) (lf 9371972923417646891086) (lf 140200551768223) (lf 140200551768223)) (node (lf 15638241449) (lf 972881982512627724) (lf 15638241449) (lf 15638241449)) (node (lf 3490135) (lf 140749837729828) (lf 3490135) (lf 3490135)))) (node (node (node (lf 106501) (lf 139646432673799) (lf 12617236560) (lf 106501)) (node (lf 1035920284480454790) (lf 8412553054010376405022) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124497688531386436) (lf 1130491477735243802) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056437) (lf 846761402273316884) (lf 2056437) (lf 2056437))) (node (node (lf 7527046280383705464964) (lf 1035923578652311557) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189349415) (lf 8486529189186280128556) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761367) (lf 16846127288) (lf 1761367) (lf 1761367)) (node (lf 1153061709118619838) (lf 104465953898518) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1237015) (lf 117656670388310) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 7896134307331279798330) (lf 103915996881045) (lf 103915996881045)) (node (lf 827491) (lf 5682272791614206427148) (lf 827491) (lf 827491)) (node (lf 3408175) (lf 828753601639006240) (lf 3408175) (lf 3408175))) (node (node (lf 18144022421519) (lf 1144009971319816220) (lf 18144022421519) (lf 18144022421519)) (node (lf 14161600707) (lf 1144052852273938522) (lf 14161600707) (lf 14161600707)) (node (lf 1941707) (lf 846759202847375374) (lf 1941707) (lf 1941707)) (node (lf 3424613) (lf 1153030367398641702) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1630343) (lf 86867458637831) (lf 14765506640) (lf 1630343)) (node (lf 15637749925) (lf 9298122870339612098590) (lf 15637749925) (lf 15637749925)) (node (lf 44535523106831) (lf 1022413883174158368) (lf 44535523106831) (lf 44535523106831)) (node (lf 958565) (lf 1153018271562596372) (lf 958565) (lf 958565))) (node (node (lf 113811198828687) (lf 1035926877187244037) (lf 113811198828687) (lf 113811198828687)) (node (lf 96218744414351) (lf 9371783754641110941742) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211661586583) (lf 17181925564) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227913) (lf 140750240268310) (lf 3227913) (lf 3227913))) (node (node (lf 5972959257) (lf 139646433181701) (lf 5972959257) (lf 5972959257)) (node (lf 101716906541208) (lf 9371972912422530613306) (lf 101716906541208) (lf 101716906541208)) (node (lf 128108474179749) (lf 855771899526119436) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359035) (lf 882808891795603488) (lf 3359035) (lf 3359035))) (node (node (lf 105014032031887) (lf 1135009369000722460) (lf 105014032031887) (lf 105014032031887)) (node (lf 47834057990211) (lf 138003474382860) (lf 47834057990211) (lf 47834057990211)) (node (lf 8389500973) (lf 720654011073822734) (lf 8389500973) (lf 8389500973)) (node (lf 3391859) (lf 140749300170800) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1384593) (lf 837764092583575557) (lf 8560262136579375169606) (lf 1384593)) (node (lf 11745452195) (lf 9297942734051098345516) (lf 11745452195) (lf 11745452195)) (node (lf 12396576851988690042896) (lf 124807187562532) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 206715971502168) (lf 104463537520660) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 5436219409) (lf 1035930177802911802) (lf 5436219409) (lf 5436219409)) (node (lf 3288703017) (lf 1144009971320176686) (lf 3288703017) (lf 3288703017)) (node (lf 1777865) (lf 1022435875957178438) (lf 1777865) (lf 1777865)) (node (lf 3277077) (lf 990879889286758426) (lf 3277077) (lf 3277077))) (node (node (lf 50029725442067) (lf 1144052852273938439) (lf 50029725442067) (lf 50029725442067)) (node (lf 9224227824150620029098) (lf 1144026463994593356) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076870068535266394310) (lf 1153018271025725452) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162439) (lf 972865486348484640) (lf 3162439) (lf 3162439))) (node (node (lf 11208532131) (lf 1026938369496236060) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 124809334865934) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523735119) (lf 891813890819145742) (lf 8523735119) (lf 8523735119)) (node (lf 3473789) (lf 12752191582) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1597573) (lf 102263641554972) (lf 118760008024152) (lf 1597573)) (node (lf 8412526037914533249156) (lf 7895990176750040891422) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302231115) (lf 138001326981142) (lf 5302231115) (lf 5302231115)) (node (lf 1153052362330144944) (lf 1153040261392826382) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1155085) (lf 810743599364210734) (lf 1155085) (lf 1155085)) (node (lf 130304812916909) (lf 8412643133699505373228) (lf 130304812916909) (lf 130304812916909)) (node (lf 16443449541) (lf 1044959919931719728) (lf 16443449541) (lf 16443449541)) (node (lf 9445872513900345131196) (lf 720658410059857942) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14161240211) (lf 1135019264605519879) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 1135006070466101300) (lf 12550824083) (lf 12550824083)) (node (lf 69825364418591) (lf 639588118269378572) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326241) (lf 103364428546074) (lf 3326241) (lf 3326241))) (node (node (lf 18143888236557) (lf 1026915279751708700) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019321196232862) (lf 1035945568885227606) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 893003) (lf 76972122832908) (lf 893003) (lf 893003)) (node (lf 3277145) (lf 828759099599880230) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1155205) (lf 810734803405406238) (lf 140751985410136) (lf 1155205)) (node (lf 2751782949) (lf 7600977379558972555294) (lf 2751782949) (lf 2751782949)) (node (lf 121509793849485) (lf 124807321698330) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056439) (lf 1153006176934510612) (lf 2056439) (lf 2056439))) (node (node (lf 43433863667727) (lf 1135002772535476270) (lf 43433863667727) (lf 43433863667727)) (node (lf 11142049619144025096206) (lf 9371981911925203976236) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 52232775720983) (lf 17181376611) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249067261) (lf 972878684648833046) (lf 17249067261) (lf 17249067261))) (node (node (lf 118208171532435) (lf 1035945570965700694) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002839869819446395028) (lf 9298086856935755857978) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1876195) (lf 675616915288408076) (lf 1876195) (lf 1876195)) (node (lf 3244337) (lf 828759099197227040) (lf 3244337) (lf 3244337))) (node (node (lf 52228882915351) (lf 963869282075574300) (lf 52228882915351) (lf 52228882915351)) (node (lf 55530505150531) (lf 1022398488668962828) (lf 55530505150531) (lf 55530505150531)) (node (lf 1958059) (lf 8559964868217642598414) (lf 1958059) (lf 1958059)) (node (lf 3424615) (lf 120958628528176) (lf 3424615) (lf 3424615)))) (node (node (node (lf 598041) (lf 1035914782559158279) (lf 14765506654) (lf 598041)) (node (lf 1400875) (lf 1134993975838195742) (lf 1400875) (lf 1400875)) (node (lf 100949364644899552838074382) (lf 124807321747488) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852564533) (lf 120958628298772) (lf 7852564533) (lf 7852564533))) (node (node (lf 7600842271574581174406) (lf 1144013269854748677) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131404458745999) (lf 9371864819434403758126) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108004270019068054) (lf 16846127294) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3195149) (lf 82469680971798) (lf 3195149) (lf 3195149))) (node (node (lf 14563877015) (lf 1135032459349426276) (lf 14563877015) (lf 14563877015)) (node (lf 1414197357163462698) (lf 7896134317226884448332) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 9003074083391570215076) (lf 1153009474932572172) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506491) (lf 103364831199264) (lf 3506491) (lf 3506491))) (node (node (lf 855771900802187406) (lf 112156226453532) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 98531217821735768226848774) (lf 1022398488803180558) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941709) (lf 8560009904213916385294) (lf 1941709) (lf 1941709)) (node (lf 3252619) (lf 12752224440) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1646761) (lf 918828887084204039) (lf 140751984590928) (lf 1646761)) (node (lf 12550758539) (lf 9371756731943835041836) (lf 12550758539) (lf 12550758539)) (node (lf 1728595) (lf 1044959919126413348) (lf 1728595) (lf 1728595)) (node (lf 1024123) (lf 140747421237268) (lf 1024123) (lf 1024123))) (node (node (lf 10805715085) (lf 1135009369000722439) (lf 10805715085) (lf 10805715085)) (node (lf 11879702697) (lf 9371981913024715604014) (lf 11879702697) (lf 11879702697)) (node (lf 12765696389844703002698) (lf 140752723689542) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227927) (lf 990883187821690906) (lf 3227927) (lf 3227927))) (node (node (lf 50029859659795) (lf 810734797835190300) (lf 50029859659795) (lf 50029859659795)) (node (lf 9224227823600260169882) (lf 9371981929517390020684) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1908841) (lf 972878683977744396) (lf 1908841) (lf 1908841)) (node (lf 3375437) (lf 120957017243680) (lf 3375437) (lf 3375437))) (node (node (lf 1351717) (lf 126450683035676) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 1022401787740766228) (lf 5973286983) (lf 5973286983)) (node (lf 2089199) (lf 101164599984142) (lf 2089199) (lf 2089199)) (node (lf 3383707) (lf 140750643200068) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 14765457488) (lf 548869)) (node (lf 88253503491431971867082756) (lf 1135033558256893980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973352521) (lf 1022425976996937748) (lf 5973352521) (lf 5973352521)) (node (lf 16040911023) (lf 140750105985038) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812062219) (lf 1026915281966759980) (lf 140753058463838) (lf 1812062219)) (node (lf 11068532859376786292772) (lf 8412553061706957799468) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1761491) (lf 1022424878693253158) (lf 1761491) (lf 1761491)) (node (lf 2089211) (lf 693636811356061718) (lf 2089211) (lf 2089211))) (node (node (lf 1543675923) (lf 927853678659469317) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 837768492777685044) (lf 1466419) (lf 1466419)) (node (lf 1810637) (lf 17181728848) (lf 1810637) (lf 1810637)) (node (lf 3277083) (lf 103366442303514) (lf 3277083) (lf 3277083))) (node (node (lf 85232590957989897477251090) (lf 86867458637852) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 1135011022429913260) (lf 9298122896727891165262) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 7047258185) (lf 103363488907276) (lf 7047258185) (lf 7047258185)) (node (lf 3211601) (lf 990883188492779556) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335435) (lf 126452897726492) (lf 972885284268736580) (lf 1335435)) (node (lf 6912598055) (lf 810734800385507358) (lf 6912598055) (lf 6912598055)) (node (lf 13758980291) (lf 1022435872735952918) (lf 13758980291) (lf 13758980291)) (node (lf 958563) (lf 828744804740546580) (lf 958563) (lf 958563))) (node (node (lf 81000833945388945089052676) (lf 927837189676056622) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 8412679162496524402732) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16443285653) (lf 12752191587) (lf 16443285653) (lf 16443285653)) (node (lf 210015244730462) (lf 7305658333195195957270) (lf 210015244730462) (lf 210015244730462))) (node (node (lf 83417800140907063963435012) (lf 963883579015348302) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11363716796102272647188) (lf 7600977394952135344186) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 17248755873) (lf 855765302456254476) (lf 17248755873) (lf 17248755873)) (node (lf 3162407) (lf 990899680496353306) (lf 3162407) (lf 3162407))) (node (node (lf 1279039888305635340) (lf 918829986595848220) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 21475229728) (lf 9298194958719975735382) (lf 21475229728) (lf 21475229728)) (node (lf 811083) (lf 140746884366348) (lf 811083) (lf 811083)) (node (lf 3440987) (lf 140749837746214) (lf 3440987) (lf 3440987)))) (node (node (node (lf 122887) (lf 927828393717252126) (lf 140753059151976) (lf 122887)) (node (lf 7046832169) (lf 9371864810638310735902) (lf 7046832169) (lf 7046832169)) (node (lf 990904631520952460) (lf 1022435873004388378) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056371) (lf 7969714097152671875092) (lf 2056371) (lf 2056371))) (node (node (lf 87420906365067) (lf 1144009971319816199) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015240155307) (lf 7527109347266800336942) (lf 105015240155307) (lf 105015240155307)) (node (lf 12617996333166656897046) (lf 15235514556) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3260675) (lf 891816090379272214) (lf 3260675) (lf 3260675))) (node (node (lf 963857191810515078) (lf 1144031961552699399) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 20804157462) (lf 9298122885732774887482) (lf 20804157462) (lf 20804157462)) (node (lf 57731139018789) (lf 855768600991186956) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424565) (lf 104465953980448) (lf 3424565) (lf 3424565))) (node (node (lf 88521357615247) (lf 1144013269854748700) (lf 88521357615247) (lf 88521357615247)) (node (lf 13758963909) (lf 124807187365900) (lf 13758963909) (lf 13758963909)) (node (lf 1663147) (lf 855768601125404686) (lf 1663147) (lf 1663147)) (node (lf 3391851) (lf 103365904941104) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1384583) (lf 1134993976576671774) (lf 1044942872669454404) (lf 1384583)) (node (lf 3959808043) (lf 9371981904228622581790) (lf 3959808043) (lf 3959808043)) (node (lf 130855776895118) (lf 1022435873407041568) (lf 130855776895118) (lf 130855776895118)) (node (lf 16443547829) (lf 120958896734228) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288473615) (lf 927843786745823290) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715618958) (lf 963865983809404974) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5973401673) (lf 124807723745348) (lf 5973401673) (lf 5973401673)) (node (lf 3244303) (lf 140747555454998) (lf 3244303) (lf 3244303))) (node (node (lf 14563942553) (lf 1135033558861054054) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559979) (lf 963882476483821644) (lf 105016045559979) (lf 105016045559979)) (node (lf 13208364209916567371814) (lf 1153011673955860492) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3440961) (lf 120959031050272) (lf 3440961) (lf 3440961))) (node (node (lf 2214830105) (lf 963883575726948380) (lf 2214830105) (lf 2214830105)) (node (lf 127007486173379) (lf 1022413881966198798) (lf 127007486173379) (lf 127007486173379)) (node (lf 16980484301) (lf 7969741115451901263886) (lf 16980484301) (lf 16980484301)) (node (lf 3473785) (lf 14765490360) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286731) (lf 86870478536732) (lf 118759604600920) (lf 286731)) (node (lf 125905692565667) (lf 7895981169550786134046) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270279) (lf 138003474448404) (lf 14564270279) (lf 14564270279)) (node (lf 17248936169) (lf 104463134867470) (lf 17248936169) (lf 17248936169))) (node (node (lf 13624254603) (lf 1135001672419213317) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511147) (lf 7896125292435443646508) (lf 103915728511147) (lf 103915728511147)) (node (lf 14430134419) (lf 1044959919260631078) (lf 14430134419) (lf 14430134419)) (node (lf 1711436586065756268) (lf 828750302432985110) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10134659219) (lf 963882479503720524) (lf 10134659219) (lf 10134659219)) (node (lf 483379) (lf 927840485325258804) (lf 483379) (lf 483379)) (node (lf 69825364451415) (lf 140752723837016) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490077) (lf 120958628347930) (lf 3490077) (lf 3490077))) (node (node (lf 837756402512576650) (lf 1144001175226662940) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911243935) (lf 1135020364117262414) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638257865) (lf 1044938477039058956) (lf 15638257865) (lf 15638257865)) (node (lf 3342673) (lf 120958628429860) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597603) (lf 138547525812252) (lf 120959568150598) (lf 1597603)) (node (lf 127005338427555) (lf 7600896314765679738910) (lf 127005338427555) (lf 127005338427555)) (node (lf 927853687049044106) (lf 1044959918186889238) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 679987) (lf 990874391325884436) (lf 679987) (lf 679987))) (node (node (lf 112711552868493) (lf 95663551791109) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 1026915279752085548) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098997070428668052) (lf 15235219536) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 140204310388927) (lf 792716004097916950) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12147925139) (lf 1035941170838618117) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447589) (lf 8486421110491804434490) (lf 103916265447589) (lf 103916265447589)) (node (lf 17181671584) (lf 666609716973174796) (lf 17181671584) (lf 17181671584)) (node (lf 3457325) (lf 140752253567002) (lf 3457325) (lf 3457325))) (node (node (lf 18144022454295) (lf 1026916379263352860) (lf 18144022454295) (lf 18144022454295)) (node (lf 13356277955) (lf 1144039658134208602) (lf 13356277955) (lf 13356277955)) (node (lf 1958125) (lf 5903633721598635327502) (lf 1958125) (lf 1958125)) (node (lf 3318163) (lf 120959031099430) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1171591) (lf 963857190736281630) (lf 108864402489414) (lf 1171591)) (node (lf 15637749927) (lf 9298086841542593069086) (lf 15637749927) (lf 15637749927)) (node (lf 1062970472097415308) (lf 1044959918455324698) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9224480056518695862450) (lf 7231862348601457147924) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 113811198713999) (lf 963869285229969460) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015240155279) (lf 8412553062806469427246) (lf 105015240155279) (lf 105015240155279)) (node (lf 135804250415303) (lf 16845865054) (lf 135804250415303) (lf 135804250415303)) (node (lf 3383707) (lf 140750106050582) (lf 3383707) (lf 3383707))) (node (node (lf 5972893719) (lf 138547391594586) (lf 5972893719) (lf 5972893719)) (node (lf 101716906541208) (lf 1135009369000984634) (lf 101716906541208) (lf 101716906541208)) (node (lf 130307766132933) (lf 6493974566855176880140) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424567) (lf 101165807943712) (lf 3424567) (lf 3424567))) (node (node (lf 105014166282383) (lf 102260621656092) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630279) (lf 124803965648908) (lf 1630279) (lf 1630279)) (node (lf 7315693645) (lf 828750301896114190) (lf 7315693645) (lf 7315693645)) (node (lf 3285391) (lf 1153029268558086192) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1384581) (lf 1144001175831429150) (lf 120959567265862) (lf 1384581)) (node (lf 11611234467) (lf 783720899202629676) (lf 11611234467) (lf 11611234467)) (node (lf 44535523155985) (lf 1044959918857977888) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577781975) (lf 104463537405972) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957261) (lf 102263507599418) (lf 5435957261) (lf 5435957261)) (node (lf 3288719405) (lf 9371909855430677545006) (lf 3288719405) (lf 3288719405)) (node (lf 14564384969) (lf 1044959921273897028) (lf 14564384969) (lf 14564384969)) (node (lf 3178773) (lf 7231844337501482516506) (lf 3178773) (lf 3178773))) (node (node (lf 32437673631771) (lf 1144040758250029158) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276715) (lf 9371909871923351961676) (lf 105015911276715) (lf 105015911276715)) (node (lf 128108608413863) (lf 846773496364531724) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 7969876233336327274528) (lf 3547567) (lf 3547567))) (node (node (lf 10805829777) (lf 1135020364117164060) (lf 10805829777) (lf 10805829777)) (node (lf 8486430125394151096454) (lf 1022424877082640398) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735143) (lf 1153018271159943182) (lf 8523735143) (lf 8523735143)) (node (lf 3391869) (lf 12752191568) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138821) (lf 102258473926661) (lf 17181376606) (lf 1138821)) (node (lf 125906229502117) (lf 9297933719155262193694) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638143177) (lf 1022408384944848918) (lf 15638143177) (lf 15638143177)) (node (lf 17248919729) (lf 120955809169422) (lf 17248919729) (lf 17248919729))) (node (node (lf 11476885643) (lf 1144008871808172037) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511141) (lf 9371864818334892130348) (lf 103915728511141) (lf 103915728511141)) (node (lf 14161584277) (lf 1022425978875985968) (lf 14161584277) (lf 14161584277)) (node (lf 141304224522429) (lf 720658409120333846) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12013723795) (lf 1035940071326973957) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 9298122882434240004148) (lf 12148170915) (lf 12148170915)) (node (lf 69825364451359) (lf 5903597691702104670220) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211553) (lf 103364428431386) (lf 3211553) (lf 3211553))) (node (node (lf 102264984453258) (lf 918828887084204060) (lf 102264984453258) (lf 102264984453258)) (node (lf 105015844126878) (lf 9298194954321929224270) (lf 105015844126878) (lf 105015844126878)) (node (lf 1049465172316979368) (lf 120959030886412) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3178841) (lf 120958896865316) (lf 3178841) (lf 3178841)))) (node (node (node (lf 172037) (lf 139647037456412) (lf 17181409360) (lf 172037)) (node (lf 1035923583082487942) (lf 8486340030305348829214) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12249124497688531386380) (lf 124806919045146) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007267) (lf 855768601528057876) (lf 2007267) (lf 2007267))) (node (node (lf 918828891447050372) (lf 1035923580733145134) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189349391) (lf 9298185928430976794668) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232775721043) (lf 12348842078) (lf 52232775721043) (lf 52232775721043)) (node (lf 1153061709118554302) (lf 882806692101259286) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 5838725143) (lf 1026938371710943318) (lf 5838725143) (lf 5838725143)) (node (lf 6936804533563976614036) (lf 927843783860142138) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 843875) (lf 5903633720499123699724) (lf 843875) (lf 843875)) (node (lf 3440943) (lf 846768000148488224) (lf 3440943) (lf 3440943))) (node (node (lf 52229017165847) (lf 837768490630152220) (lf 52229017165847) (lf 52229017165847)) (node (lf 14161633475) (lf 9371981942711529554020) (lf 14161633475) (lf 14161633475)) (node (lf 1941675) (lf 7969669057857863204878) (lf 1941675) (lf 1941675)) (node (lf 3457381) (lf 120957419782182) (lf 3457381) (lf 3457381)))) (node (node (node (lf 139271) (lf 1026907583170199557) (lf 12751454288) (lf 139271)) (node (lf 12416589993) (lf 9371909846634584522782) (lf 12416589993) (lf 12416589993)) (node (lf 52232238784527) (lf 101165807984672) (lf 52232238784527) (lf 52232238784527)) (node (lf 958517) (lf 103366442254356) (lf 958517) (lf 958517))) (node (node (lf 6420178585566483398790) (lf 1035926879268028468) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105904783) (lf 7896125293534955274286) (lf 105015105904783) (lf 105015105904783)) (node (lf 135804116066455) (lf 124807724646468) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260681) (lf 882787996645490710) (lf 3260681) (lf 3260681))) (node (node (lf 10268893333) (lf 139646433181703) (lf 10268893333) (lf 10268893333)) (node (lf 12416516248) (lf 9298194943326812946490) (lf 12416516248) (lf 12416516248)) (node (lf 9003074085041039229124) (lf 720652911562194956) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391803) (lf 103364831084576) (lf 3391803) (lf 3391803))) (node (node (lf 105014031999119) (lf 1144016568389681180) (lf 105014031999119) (lf 105014031999119)) (node (lf 56630687948871) (lf 124803965763596) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315497005) (lf 7969714093854136991758) (lf 7315497005) (lf 7315497005)) (node (lf 3424627) (lf 1153040263674527792) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1646737) (lf 837764097616855084) (lf 120959567380550) (lf 1646737)) (node (lf 12550791339) (lf 9371729710346070769708) (lf 12550791339) (lf 12550791339)) (node (lf 1513254010252525584) (lf 1022424878559035428) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 25233883240) (lf 140750240251924) (lf 25233883240) (lf 25233883240))) (node (node (lf 9731956877) (lf 1035930177937129530) (lf 9731956877) (lf 9731956877)) (node (lf 3288702993) (lf 9298185929530488422446) (lf 3288702993) (lf 3288702993)) (node (lf 1777817) (lf 124809335324742) (lf 1777817) (lf 1777817)) (node (lf 3326229) (lf 720660609083113498) (lf 3326229) (lf 3326229))) (node (node (lf 32437539397643) (lf 1144052852877934716) (lf 32437539397643) (lf 32437539397643)) (node (lf 9224227824150620029082) (lf 9298185946023162839116) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076870068535266394278) (lf 103366442188812) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227975) (lf 120957017128992) (lf 3227975) (lf 3227975))) (node (node (lf 11476983971) (lf 1035945568885194780) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 124804099981326) (lf 1646665) (lf 1646665)) (node (lf 8523735087) (lf 101164599869454) (lf 8523735087) (lf 8523735087)) (node (lf 3506557) (lf 17181425848) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138823) (lf 113258757996572) (lf 14765506748) (lf 1138823)) (node (lf 8412526040113556504708) (lf 783713202621235230) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5167996995) (lf 138001461198870) (lf 5167996995) (lf 5167996995)) (node (lf 130857723297968) (lf 120955809284110) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 42333143932939) (lf 837765192095219717) (lf 42333143932939) (lf 42333143932939)) (node (lf 130304007577741) (lf 8486430109994477797420) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564237461) (lf 140754334122032) (lf 14564237461) (lf 14564237461)) (node (lf 9335178535360133824700) (lf 8560009908611962896406) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7748434236364146507923) (lf 1144026464464650316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 1144013269855060020) (lf 1482805) (lf 1482805)) (node (lf 69825364353055) (lf 5903624713299868942348) (lf 69825364353055) (lf 69825364353055)) (node (lf 3178789) (lf 140750106083354) (lf 3178789) (lf 3178789))) (node (node (lf 15944730714125) (lf 1135001672419213340) (lf 15944730714125) (lf 15944730714125)) (node (lf 139650795946142) (lf 1135024762163773526) (lf 139650795946142) (lf 139650795946142)) (node (lf 892971) (lf 140746884251660) (lf 892971) (lf 892971)) (node (lf 3293529) (lf 990888686185218086) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1220741) (lf 837756401035460638) (lf 14765490270) (lf 1220741)) (node (lf 3288670247) (lf 7896125284738862252062) (lf 3288670247) (lf 3288670247)) (node (lf 121509793800333) (lf 138001461231642) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023651) (lf 828750302298767380) (lf 2023651) (lf 2023651))) (node (node (lf 81604190059559036492267526) (lf 1135002771930857479) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11142328842871013457958) (lf 9372080991117006307372) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 48934106488855) (lf 17181728952) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105599) (lf 120958628315158) (lf 2105599) (lf 2105599))) (node (node (lf 711652314142883974) (lf 1035945571099918422) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9002857884217955877012) (lf 9371873833230728282170) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1892579) (lf 675616916227932172) (lf 1892579) (lf 1892579)) (node (lf 3260721) (lf 792721500716531744) (lf 3260721) (lf 3260721))) (node (node (lf 52228882915343) (lf 98962086723612) (lf 52228882915343) (lf 52228882915343)) (node (lf 55530505183301) (lf 1022401787203895308) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859787) (lf 1153003977508569102) (lf 1859787) (lf 1859787)) (node (lf 3457383) (lf 101166881685552) (lf 3457383) (lf 3457383)))) (node (node (node (lf 598057) (lf 1035914784774340638) (lf 17181671614) (lf 598057)) (node (lf 3154485291) (lf 1144001175227154462) (lf 3154485291) (lf 3154485291)) (node (lf 113813078204559) (lf 138001461280800) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549861) (lf 140749837598740) (lf 16980549861) (lf 16980549861))) (node (node (lf 7600842271574514024582) (lf 1144013270325116980) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7010555477762724118670) (lf 7896134300734210031662) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076770979996205891734) (lf 16845881438) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244301) (lf 140747555340310) (lf 3244301) (lf 3244301))) (node (node (lf 10805780629) (lf 1135032459483644004) (lf 10805780629) (lf 10805780629)) (node (lf 1414197357163462682) (lf 927853679464792140) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1892455) (lf 828752500785184780) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 1044938478381236256) (lf 3522875) (lf 3522875))) (node (node (lf 855771900802154638) (lf 1026932871938015260) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 118210990497987) (lf 1022399588314824718) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941677) (lf 1153009475066789902) (lf 1941677) (lf 1941677)) (node (lf 3375481) (lf 107764757495876) (lf 3375481) (lf 3375481)))) (node (node (node (lf 7379454317793767374980) (lf 927836090164428844) (lf 14764720208) (lf 7379454317793767374980)) (node (lf 1417261) (lf 7527109346167288709164) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 1022413883576811558) (lf 6107619411) (lf 6107619411)) (node (lf 1040507) (lf 5903651740395191353366) (lf 1040507) (lf 1040507))) (node (node (lf 11879456909) (lf 1135009369739460666) (lf 11879456909) (lf 11879456909)) (node (lf 11879702673) (lf 9372080992216517935150) (lf 11879702673) (lf 11879702673)) (node (lf 12765696389844703002650) (lf 124809065988176) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277079) (lf 1153012774407028762) (lf 3277079) (lf 3277079))) (node (node (lf 50029859659787) (lf 837756396002066460) (lf 50029859659787) (lf 50029859659787)) (node (lf 103916399665325) (lf 9372081008709192351820) (lf 103916399665325) (lf 103916399665325)) (node (lf 7047274597) (lf 120958628233228) (lf 7047274597) (lf 7047274597)) (node (lf 3457357) (lf 140752253616160) (lf 3457357) (lf 3457357))) (node (node (lf 55528894275619) (lf 138546787336220) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047028807) (lf 1022405086275698708) (lf 7047028807) (lf 7047028807)) (node (lf 1958095) (lf 140749837549582) (lf 1958095) (lf 1958095)) (node (lf 3408255) (lf 108863999836230) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 90119) (lf 95666437472263) (lf 12348801104) (lf 90119)) (node (lf 88255274378863047984037892) (lf 1144040757645852700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094345) (lf 124804502519828) (lf 7047094345) (lf 7047094345)) (node (lf 17114718415) (lf 891817189354029070) (lf 17114718415) (lf 17114718415))) (node (node (lf 9597722763) (lf 1026915279751708679) (lf 9597722763) (lf 9597722763)) (node (lf 11068532859376786292748) (lf 8486340038001930223660) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728707) (lf 1022425978204897318) (lf 1728707) (lf 1728707)) (node (lf 2056379) (lf 990876590483390486) (lf 2056379) (lf 2056379))) (node (node (lf 1812111379) (lf 927853682350473292) (lf 1812111379) (lf 1812111379)) (node (lf 434227) (lf 7896125296833490157620) (lf 434227) (lf 434227)) (node (lf 2072797) (lf 124809335472216) (lf 2072797) (lf 2072797)) (node (lf 3375389) (lf 891813891624452122) (lf 3375389) (lf 3375389))) (node (node (lf 85232590957989897477251082) (lf 1026907583170199580) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 138551150198964) (lf 9371909873022863589454) (lf 138551150198964) (lf 138551150198964)) (node (lf 7047258153) (lf 972880883000999948) (lf 7047258153) (lf 7047258153)) (node (lf 3244369) (lf 828759099465662500) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597579) (lf 138546786828293) (lf 107764756758596) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 9297969747952281223198) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 124809334931478) (lf 13758980235) (lf 13758980235)) (node (lf 958547) (lf 846759203250028564) (lf 958547) (lf 958547))) (node (node (lf 81000834017446539126980612) (lf 963865983540641797) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 8486466138791496826924) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1098999269854691524) (lf 15235268792) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1720444884832075870) (lf 990883187553255446) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 10182728842672787832836) (lf 113255738097669) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1387172460461588500) (lf 7896125300132025040954) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 17181671640) (lf 7231790286609372577804) (lf 17181671640) (lf 17181671640)) (node (lf 3309863) (lf 120956614475802) (lf 3309863) (lf 3309863))) (node (node (lf 1279038238836817932) (lf 927837185984806940) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 21475229728) (lf 9371981935014948159574) (lf 21475229728) (lf 21475229728)) (node (lf 811051) (lf 828743704826249230) (lf 811051) (lf 811051)) (node (lf 3473755) (lf 891816091453014054) (lf 3473755) (lf 3473755)))) (node (node (node (lf 188423) (lf 963857187447488517) (lf 120959433949252) (lf 188423)) (node (lf 11342766245) (lf 7896134291938117009438) (lf 11342766245) (lf 11342766245)) (node (lf 1062962225558880396) (lf 124809334964250) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859795) (lf 990879888884105236) (lf 1859795) (lf 1859795))) (node (node (lf 96216999387275) (lf 1144009971924451374) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524510351) (lf 7600896323561772761134) (lf 97318524510351) (lf 97318524510351)) (node (lf 12617996332616565440534) (lf 16846127292) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3416479) (lf 103364159995926) (lf 3416479) (lf 3416479))) (node (node (lf 1253401) (lf 1144031962157006934) (lf 1253401) (lf 1253401)) (node (lf 170427658059798) (lf 9371909862027747311674) (lf 170427658059798) (lf 170427658059798)) (node (lf 107598678076773038304280644) (lf 990876589812301836) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522869) (lf 101165807829024) (lf 3522869) (lf 3522869))) (node (node (lf 105014166282395) (lf 918836583665713180) (lf 105014166282395) (lf 105014166282395)) (node (lf 15369576645) (lf 124807321583628) (lf 15369576645) (lf 15369576645)) (node (lf 9224444023323630321834) (lf 990876589946519566) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3457387) (lf 140750106263600) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1646727) (lf 1144001175226662917) (lf 8560262135479863541828) (lf 1646727)) (node (lf 3154468875) (lf 9372080983420424912926) (lf 3154468875) (lf 3154468875)) (node (lf 130855776862350) (lf 124809335013408) (lf 130855776862350) (lf 130855776862350)) (node (lf 2007221) (lf 103364025892884) (lf 2007221) (lf 2007221))) (node (node (lf 5435957263) (lf 927843783054671879) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959233624260750) (lf 8412679163596036030510) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973401625) (lf 1022435875822960708) (lf 5973401625) (lf 5973401625)) (node (lf 3260687) (lf 828750302701420570) (lf 3260687) (lf 3260687))) (node (node (lf 14564139161) (lf 1135033558995271782) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559963) (lf 8412679180088710447180) (lf 105016045559963) (lf 105016045559963)) (node (lf 13208364209366475784230) (lf 828753600296828940) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3473729) (lf 104464342827040) (lf 3473729) (lf 3473729))) (node (node (lf 2214830097) (lf 113255738097692) (lf 2214830097) (lf 2214830097)) (node (lf 127008023044291) (lf 124806918946830) (lf 127008023044291) (lf 127008023044291)) (node (lf 16980484269) (lf 1153012773601722382) (lf 16980484269) (lf 16980484269)) (node (lf 3187075) (lf 12617973854) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548875) (lf 95666437472284) (lf 140751985377368) (lf 548875)) (node (lf 125906229436579) (lf 774706003366477854) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012103) (lf 124804502634516) (lf 15638012103) (lf 15638012103)) (node (lf 17248936113) (lf 140750240202766) (lf 17248936113) (lf 17248936113))) (node (node (lf 10403045515) (lf 1135001673023848492) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292621) (lf 918828888023990316) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564352197) (lf 124806919225392) (lf 14564352197) (lf 14564352197)) (node (lf 208915598884980) (lf 846764700942467094) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 10403094675) (lf 112159112249420) (lf 10403094675) (lf 10403094675)) (node (lf 417827) (lf 9298086853637220974644) (lf 417827) (lf 417827)) (node (lf 52232909938719) (lf 15235514462) (lf 52232909938719) (lf 52232909938719)) (node (lf 3522845) (lf 101165405290522) (lf 3522845) (lf 3522845))) (node (node (lf 86871821664394) (lf 783720896249823260) (lf 86871821664394) (lf 86871821664394)) (node (lf 140200551866543) (lf 1144027563506221134) (lf 140200551866543) (lf 140200551866543)) (node (lf 15638257833) (lf 140750105968652) (lf 15638257833) (lf 15638257833)) (node (lf 3424599) (lf 101166076379172) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7158066364012550996100) (lf 139646432673797) (lf 108864268386374) (lf 7158066364012550996100)) (node (lf 783718705347707014) (lf 7896044219945569435678) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1679437) (lf 140752723296278) (lf 1679437) (lf 1679437)) (node (lf 13651140117477859147826) (lf 1153003977911222292) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 774698310208405636) (lf 95666437832750) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 1135001672419590188) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1098999269451923604) (lf 124809066774616) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1153061709118619886) (lf 1153018271696814102) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12147957909) (lf 1135020364855738446) (lf 12147957909) (lf 12147957909)) (node (lf 103916265447573) (lf 9298077849736501100602) (lf 103916265447573) (lf 103916265447573)) (node (lf 17181638816) (lf 8559955859918876213260) (lf 17181638816) (lf 17181638816)) (node (lf 3522861) (lf 140747823890458) (lf 3522861) (lf 3522861))) (node (node (lf 18144022454287) (lf 1035923578652311580) (lf 18144022454287) (lf 18144022454287)) (node (lf 13624713411) (lf 1135033558256894042) (lf 13624713411) (lf 13624713411)) (node (lf 1941731) (lf 6124994650483552600078) (lf 1941731) (lf 1941731)) (node (lf 3514795) (lf 140750240399398) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 86867458637829) (lf 108864402604102) (lf 1237127)) (node (lf 11879653541) (lf 9371873817837565493278) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 1022407286104293408) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 990882087907393556) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911371) (lf 98964972716084) (lf 96217938911371) (lf 96217938911371)) (node (lf 131404458762415) (lf 8486340039101441851438) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311441649815) (lf 127558584074344) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178761) (lf 120959030968342) (lf 3178761) (lf 3178761))) (node (node (lf 2214797333) (lf 138546787336199) (lf 2214797333) (lf 2214797333)) (node (lf 12416614568) (lf 1144016568389943354) (lf 12416614568) (lf 12416614568)) (node (lf 130307766132901) (lf 828750301761896460) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473719) (lf 140749837697056) (lf 3473719) (lf 3473719))) (node (node (lf 87421577519247) (lf 1026922976333217820) (lf 87421577519247) (lf 87421577519247)) (node (lf 47834058006599) (lf 1022435872064864268) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693613) (lf 846764700405596174) (lf 7315693613) (lf 7315693613)) (node (lf 3482023) (lf 1153030368069730352) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1646725) (lf 783720902088310828) (lf 1044943972181082182) (lf 1646725)) (node (lf 12550774955) (lf 8412499018511429255212) (lf 12550774955) (lf 12550774955)) (node (lf 1513254010252525640) (lf 1022408385884373028) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 139654554501334) (lf 972881983049498644) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 3288604689) (lf 102260621656071) (lf 3288604689) (lf 3288604689)) (node (lf 3288719401) (lf 1035923578652672046) (lf 3288719401) (lf 3288719401)) (node (lf 14564384969) (lf 140752723673156) (lf 14564384969) (lf 14564384969)) (node (lf 3195157) (lf 720660608143589402) (lf 3195157) (lf 3195157))) (node (node (lf 50029859676187) (lf 1144052852273938437) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015911276699) (lf 1035940071327088716) (lf 105015911276699) (lf 105015911276699)) (node (lf 131407143297191) (lf 855780695619272716) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227973) (lf 990899680899006496) (lf 3227973) (lf 3227973))) (node (node (lf 88521290481808) (lf 1144027563506122780) (lf 88521290481808) (lf 88521290481808)) (node (lf 8486466154191170060422) (lf 124804099866638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927759) (lf 103366442205198) (lf 7449927759) (lf 7449927759)) (node (lf 3416479) (lf 118760007991384) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 102263507337244) (lf 140753059119208) (lf 1204357)) (node (lf 6641602578041397330052) (lf 9371720695450234617886) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1044953874296258756) (lf 124806919012374) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 17248886961) (lf 140747018469390) (lf 17248886961) (lf 17248886961))) (node (node (lf 13624369291) (lf 1144008872278605868) (lf 13624369291) (lf 13624369291)) (node (lf 97318390243469) (lf 7896134299634698403884) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832836805) (lf 124806381568048) (lf 14832836805) (lf 14832836805)) (node (lf 139104127525053) (lf 7969714098252183502870) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14161207443) (lf 1035940073407561804) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 9371909858729212428340) (lf 12148170899) (lf 12148170899)) (node (lf 69825364418639) (lf 828740406157099020) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244321) (lf 972880883940524058) (lf 3244321) (lf 3244321))) (node (node (lf 837756402512576650) (lf 927836086473162780) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139650796044462) (lf 9372081009808703979598) (lf 139650796044462) (lf 139650796044462)) (node (lf 909421) (lf 104463000649740) (lf 909421) (lf 909421)) (node (lf 3211609) (lf 140750106165284) (lf 3211609) (lf 3211609)))) (node (node (node (lf 303109) (lf 774706006386376734) (lf 120960776110168) (lf 303109)) (node (lf 1035923583015338118) (lf 9297996769550045495326) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124496039062568972) (lf 124807187480602) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007251) (lf 990876590349172756) (lf 2007251) (lf 2007251))) (node (node (lf 918828891648401540) (lf 1035923578652311559) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941189316623) (lf 9371972904725949218860) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106587159) (lf 15235219550) (lf 48934106587159) (lf 48934106587159)) (node (lf 1148555360443678910) (lf 891813891356016662) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 84023517438318590189256710) (lf 1026938371845161046) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759972) (lf 8412643141396086767674) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 811075) (lf 828744804203675660) (lf 811075) (lf 811075)) (node (lf 3457327) (lf 990883188224344096) (lf 3457327) (lf 3457327))) (node (node (lf 52229017165839) (lf 918833285130780700) (lf 52229017165839) (lf 52229017165839)) (node (lf 8338874188302428700867) (lf 9372081021903331885156) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958115) (lf 990874390923231246) (lf 1958115) (lf 1958115)) (node (lf 3359079) (lf 140748629196838) (lf 3359079) (lf 3359079)))) (node (node (node (lf 335889) (lf 1035914782559158277) (lf 17181425744) (lf 335889)) (node (lf 15637815465) (lf 1026907583170691102) (lf 15637815465) (lf 15637815465)) (node (lf 52232104501263) (lf 124806919094304) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389566565) (lf 101165002522644) (lf 8389566565) (lf 8389566565))) (node (node (lf 7600770206283894702214) (lf 1135006071070359604) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015105872015) (lf 8486421103894734667822) (lf 105015105872015) (lf 105015105872015)) (node (lf 1108004270019068102) (lf 15235268688) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3293449) (lf 1153029266813255702) (lf 3293449) (lf 3293449))) (node (node (lf 10805780631) (lf 139647037456474) (lf 10805780631) (lf 10805780631)) (node (lf 101716906541208) (lf 9371981919621785370682) (lf 101716906541208) (lf 101716906541208)) (node (lf 9003074085041039229092) (lf 990879888347234316) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440955) (lf 972880884343177248) (lf 3440955) (lf 3440955))) (node (node (lf 720663361889681550) (lf 927853678659469340) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 98530627489893313900199942) (lf 1044959917515800588) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941733) (lf 990879888481452046) (lf 1941733) (lf 1941733)) (node (lf 3506547) (lf 140752253747248) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1384601) (lf 837764092583575559) (lf 140750776680518) (lf 1384601)) (node (lf 11745452171) (lf 7600869300864496861228) (lf 11745452171) (lf 11745452171)) (node (lf 1513254010252492816) (lf 124809335046180) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 25233883224) (lf 120956211937300) (lf 25233883224) (lf 25233883224))) (node (node (lf 10805715087) (lf 1135009369000722437) (lf 10805715087) (lf 10805715087)) (node (lf 11215841098488869093392) (lf 9371972905825460846638) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232909905947) (lf 124807858077766) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162391) (lf 1153009475872096282) (lf 3162391) (lf 3162391))) (node (node (lf 50029725442059) (lf 774706000279355420) (lf 50029725442059) (lf 50029725442059)) (node (lf 9224227824150619963546) (lf 9371972922318135263308) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8781695141208057757862) (lf 104465953816588) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260743) (lf 87967239110688) (lf 3260743) (lf 3260743))) (node (node (lf 12013854883) (lf 1135024762163740700) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 1044959917650018318) (lf 4899528773) (lf 4899528773)) (node (lf 7449731119) (lf 972878684111962126) (lf 7449731119) (lf 7449731119)) (node (lf 3539325) (lf 107764488208452) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204359) (lf 117656804573212) (lf 12752224350) (lf 1204359)) (node (lf 1368103) (lf 9297942726354516951070) (lf 1368103) (lf 1368103)) (node (lf 6107537483) (lf 1022424877619511318) (lf 6107537483) (lf 6107537483)) (node (lf 140753462198448) (lf 1044913185855619086) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 42333143965709) (lf 837765197128482862) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915460010125) (lf 9298086849239174463532) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443482309) (lf 12617973859) (lf 16443482309) (lf 16443482309)) (node (lf 2089087) (lf 1153009475603660822) (lf 2089087) (lf 2089087))) (node (node (lf 1220629) (lf 963883575726948357) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 9371972909123995729972) (lf 29140480991253) (lf 29140480991253)) (node (lf 17248788697) (lf 6051198665889813790732) (lf 17248788697) (lf 17248788697)) (node (lf 3195173) (lf 120959031001114) (lf 3195173) (lf 3195173))) (node (node (lf 18143888187405) (lf 1144008871808172060) (lf 18143888187405) (lf 18143888187405)) (node (lf 2621488) (lf 1144031961552732246) (lf 2621488) (lf 2621488)) (node (lf 909411) (lf 972854491634925580) (lf 909411) (lf 909411)) (node (lf 3342681) (lf 882806693175001126) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1351813) (lf 837756401169678366) (lf 17181671612) (lf 1351813)) (node (lf 7046766631) (lf 918821191442595870) (lf 7046766631) (lf 7046766631)) (node (lf 130305886822541) (lf 1022424877887946778) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023635) (lf 846764700808249364) (lf 2023635) (lf 2023635))) (node (node (lf 81605370651179753903570950) (lf 1135002772669693998) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11142328842871013457934) (lf 810743596478529582) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 52232641470487) (lf 124807724630084) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105597) (lf 101165136855062) (lf 2105597) (lf 2105597))) (node (node (lf 7895918115861830975622) (lf 1135024762768031830) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424645268) (lf 963872580879171642) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1859779) (lf 5903651734897633214476) (lf 1859779) (lf 1859779)) (node (lf 3309873) (lf 990888685782564896) (lf 3309873) (lf 3309873))) (node (node (lf 52228882882575) (lf 1026919677798285340) (lf 52228882882575) (lf 52228882882575)) (node (lf 11953832472922519257092) (lf 1022405085738827788) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1859755) (lf 5903651735997144842254) (lf 1859755) (lf 1859755)) (node (lf 3506535) (lf 1044936280431722544) (lf 3506535) (lf 3506535)))) (node (node (node (lf 79791760605869320014184452) (lf 1134993975837704197) (lf 17181425758) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 9298185920734395400222) (lf 3959791659) (lf 3959791659)) (node (lf 131405532684431) (lf 1022424878290599968) (lf 131405532684431) (lf 131405532684431)) (node (lf 2072821) (lf 104466222317588) (lf 2072821) (lf 2072821))) (node (node (lf 1187857) (lf 1144013269854748679) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 927837186790375470) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108004270018969750) (lf 127558584090728) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3326221) (lf 972859989193064470) (lf 3326221) (lf 3326221))) (node (node (lf 12416393365) (lf 1144039658604183652) (lf 12416393365) (lf 12416393365)) (node (lf 1414197357163397146) (lf 8486430127586663841868) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 61029942616103) (lf 846766899294666764) (lf 61029942616103) (lf 61029942616103)) (node (lf 3350935) (lf 140750106132512) (lf 3350935) (lf 3350935))) (node (node (lf 855771350710796430) (lf 1035940071326973980) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 118211393167559) (lf 1022401787338113038) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980484325) (lf 828753600431046670) (lf 16980484325) (lf 16980484325)) (node (lf 3408249) (lf 108864269123654) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1138699) (lf 963864887183458348) (lf 127558113624144) (lf 1138699)) (node (lf 24741897609229) (lf 7600896322462261133356) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151171) (lf 124806919143462) (lf 5839151171) (lf 5839151171)) (node (lf 1007707) (lf 828747003898052630) (lf 1007707) (lf 1007707))) (node (node (lf 11879587985) (lf 1144016568389681157) (lf 11879587985) (lf 11879587985)) (node (lf 11879686313) (lf 7527109350565335220276) (lf 11879686313) (lf 11879686313)) (node (lf 12765696389844702937114) (lf 15235514448) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162395) (lf 828759098794573850) (lf 3162395) (lf 3162395))) (node (node (lf 50031738740763) (lf 918821190502694940) (lf 50031738740763) (lf 50031738740763)) (node (lf 139100906021045) (lf 963883575995449422) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731273498665) (lf 101164465766412) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457359) (lf 1044923081460269088) (lf 3457359) (lf 3457359))) (node (node (lf 55528357437477) (lf 139646433181724) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436416069) (lf 124806918995988) (lf 5436416069) (lf 5436416069)) (node (lf 1958063) (lf 104466222268430) (lf 1958063) (lf 1958063)) (node (lf 3441023) (lf 972886383511928902) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 548871) (lf 102263507337223) (lf 17181376592) (lf 548871)) (node (lf 99517145063587) (lf 1144052852273938460) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047159881) (lf 1022435872601735188) (lf 7047159881) (lf 7047159881)) (node (lf 17114718383) (lf 104463134752782) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403029131) (lf 1035922479140667397) (lf 10403029131) (lf 10403029131)) (node (lf 11068532857727317475340) (lf 9297996777246626889772) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728659) (lf 124805710479398) (lf 1728659) (lf 1728659)) (node (lf 2072701) (lf 693636812295585814) (lf 2072701) (lf 2072701))) (node (node (lf 1812127763) (lf 927853678659469319) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 9371864822732938641460) (lf 3959857203) (lf 3959857203)) (node (lf 16980353229) (lf 124809066037336) (lf 16980353229) (lf 16980353229)) (node (lf 3391773) (lf 101165405175834) (lf 3391773) (lf 3391773))) (node (node (lf 102815008776339) (lf 1035914782559158300) (lf 102815008776339) (lf 102815008776339)) (node (lf 138551150198956) (lf 1026933971449757774) (lf 138551150198956) (lf 138551150198956)) (node (lf 15638257893) (lf 120958896668684) (lf 15638257893) (lf 15638257893)) (node (lf 3260753) (lf 103366442385444) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1335443) (lf 138547391594524) (lf 140750643232836) (lf 1335443)) (node (lf 96218610196643) (lf 9371756724247253647390) (lf 96218610196643) (lf 96218610196643)) (node (lf 13893198019) (lf 124804636852246) (lf 13893198019) (lf 13893198019)) (node (lf 958515) (lf 675621313334919188) (lf 958515) (lf 958515))) (node (node (lf 95117487743115) (lf 963865986695086126) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707655931444491223180) (lf 9298122878036193493036) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 990910679371776148) (lf 124807724597316) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 141304358953151) (lf 747680007824130070) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10182836929063844724740) (lf 113258623877198) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996995733) (lf 918836584605384762) (lf 103915996995733) (lf 103915996995733)) (node (lf 14765719712) (lf 666609716033650700) (lf 14765719712) (lf 14765719712)) (node (lf 3375405) (lf 84668704227354) (lf 3375405) (lf 3375405))) (node (node (lf 1279039888305586188) (lf 963865983540641820) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1597507) (lf 9372081014206750490710) (lf 1597507) (lf 1597507)) (node (lf 614443) (lf 666610815545278478) (lf 614443) (lf 614443)) (node (lf 3490139) (lf 120958896881702) (lf 3490139) (lf 3490139)))) (node (node (node (lf 319495) (lf 963857190602063902) (lf 107764890976324) (lf 319495)) (node (lf 11879653543) (lf 927828390697353246) (lf 11879653543) (lf 11879653543)) (node (lf 1062970472097464460) (lf 138003474497562) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1859763) (lf 720657310548230164) (lf 1859763) (lf 1859763))) (node (node (lf 96217938927759) (lf 837768495663366196) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015240155303) (lf 7896044228741662457902) (lf 105015240155303) (lf 105015240155303)) (node (lf 119311441748167) (lf 12617277534) (lf 119311441748167) (lf 119311441748167)) (node (lf 3514795) (lf 120958896750614) (lf 3514795) (lf 3514795))) (node (node (lf 1677910037) (lf 126450683035653) (lf 1677910037) (lf 1677910037)) (node (lf 20804059158) (lf 1026922976333479994) (lf 20804059158) (lf 20804059158)) (node (lf 107598678076773038304280612) (lf 693631314737446924) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359031) (lf 972878685319921696) (lf 3359031) (lf 3359031))) (node (node (lf 88521357582479) (lf 927843783054671900) (lf 88521357582479) (lf 88521357582479)) (node (lf 15369609413) (lf 1022424876948422668) (lf 15369609413) (lf 15369609413)) (node (lf 1941613) (lf 693632414249074702) (lf 1941613) (lf 1941613)) (node (lf 3506539) (lf 120959031181360) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1187973) (lf 1144001175697211422) (lf 1153040265016705092) (lf 1187973)) (node (lf 3959775267) (lf 6862972516317008347180) (lf 3959775267) (lf 3959775267)) (node (lf 1071970524325265550) (lf 138003474546720) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114783975) (lf 1044938477575929876) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214731789) (lf 963872583764852794) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 8486466139891008454702) (lf 1450033) (lf 1450033)) (node (lf 1549287205854838808) (lf 124809335308356) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3293455) (lf 846764701210902554) (lf 3293455) (lf 3293455))) (node (node (lf 7969822190145161576596) (lf 1144040757645852677) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916399648923) (lf 8486466156383682871372) (lf 103916399648923) (lf 103916399648923)) (node (lf 135805324288199) (lf 846767998806310924) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506497) (lf 140750240350240) (lf 3506497) (lf 3506497))) (node (node (lf 10625473221738958618640) (lf 1026933971449659420) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 127008023109831) (lf 124807187382286) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906480301) (lf 846773496498749454) (lf 15906480301) (lf 15906480301)) (node (lf 3219847) (lf 17181409464) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548883) (lf 95666571690012) (lf 14765457502) (lf 548883)) (node (lf 99517413531813) (lf 8412490003615593103390) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270277) (lf 1022401787874983958) (lf 14564270277) (lf 14564270277)) (node (lf 17248919785) (lf 990900779202691086) (lf 17248919785) (lf 17248919785))) (node (node (lf 11476787339) (lf 1135001672419213319) (lf 11476787339) (lf 11476787339)) (node (lf 103915460059301) (lf 8412634126500250615852) (lf 103915460059301) (lf 103915460059301)) (node (lf 14832787653) (lf 124807187660848) (lf 14832787653) (lf 14832787653)) (node (lf 208915598884972) (lf 855771900197208086) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 12013707411) (lf 1026932874152804428) (lf 12013707411) (lf 12013707411)) (node (lf 417811) (lf 9371873829932193398836) (lf 417811) (lf 417811)) (node (lf 69825364451407) (lf 16846127198) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522847) (lf 140749837647898) (lf 3522847) (lf 3522847))) (node (node (lf 102265185853586) (lf 810742494416699420) (lf 102265185853586) (lf 102265185853586)) (node (lf 140200551866527) (lf 9298185947122674466894) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638241481) (lf 104463000535052) (lf 15638241481) (lf 15638241481)) (node (lf 3473751) (lf 1044936279626416164) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1089541) (lf 139646903238684) (lf 140750777450566) (lf 1089541)) (node (lf 8486285992611741450374) (lf 837756398149779486) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388872717) (lf 1022405086678351898) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 828747003763834900) (lf 2023669) (lf 2023669))) (node (node (lf 918813498284261508) (lf 1026916381478387758) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1433647) (lf 1144008871808548908) (lf 1433647) (lf 1433647)) (node (lf 1098999269854576788) (lf 15235514552) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 9445881521099734106302) (lf 103366442270742) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 810731505810817156) (lf 1144027563506122759) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973625493) (lf 9371864826031473524794) (lf 101716973625493) (lf 101716973625493)) (node (lf 140752254075040) (lf 1153002877862707212) (lf 140752254075040) (lf 140752254075040)) (node (lf 3359023) (lf 990882088712699936) (lf 3359023) (lf 3359023))) (node (node (lf 52229017165851) (lf 1135002771930857500) (lf 52229017165851) (lf 52229017165851)) (node (lf 13624729795) (lf 1144040757645852762) (lf 13624729795) (lf 13624729795)) (node (lf 2056429) (lf 828744804337893390) (lf 2056429) (lf 2056429)) (node (lf 3375461) (lf 990899681301659686) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1368199) (lf 86870344810526) (lf 140750777466950) (lf 1368199)) (node (lf 12416524453) (lf 963857187716382750) (lf 12416524453) (lf 12416524453)) (node (lf 52232238784583) (lf 1022408385615937568) (lf 52232238784583) (lf 52232238784583)) (node (lf 1024117) (lf 846767999343181844) (lf 1024117) (lf 1024117))) (node (node (lf 113810124955787) (lf 1026919680013271092) (lf 113810124955787) (lf 113810124955787)) (node (lf 131403519221903) (lf 9297996778346138517550) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804250415255) (lf 17181728956) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211529) (lf 104463671738390) (lf 3211529) (lf 3211529))) (node (node (lf 5972893717) (lf 138547525812314) (lf 5972893717) (lf 5972893717)) (node (lf 12416614552) (lf 9298185936127558189114) (lf 12416614552) (lf 12416614552)) (node (lf 134705812644005) (lf 846764700271378444) (lf 134705812644005) (lf 134705812644005)) (node (lf 3522871) (lf 104466222415904) (lf 3522871) (lf 3522871))) (node (node (lf 105014032031895) (lf 1035930175722176540) (lf 105014032031895) (lf 105014032031895)) (node (lf 56630151028807) (lf 124809334849548) (lf 56630151028807) (lf 56630151028807)) (node (lf 8389501005) (lf 855771899660337166) (lf 8389501005) (lf 8389501005)) (node (lf 3359091) (lf 120958090870832) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1253521) (lf 810742499852582956) (lf 140750776565830) (lf 1253521)) (node (lf 11611234443) (lf 8486285994806401679404) (lf 11611234443) (lf 11611234443)) (node (lf 12396576851988690042896) (lf 124806919127076) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852597337) (lf 120959030951956) (lf 7852597337) (lf 7852597337))) (node (node (lf 5436088337) (lf 1026922978548154426) (lf 5436088337) (lf 5436088337)) (node (lf 3288719377) (lf 1135002771931217966) (lf 3288719377) (lf 3288719377)) (node (lf 14564384921) (lf 124807857963078) (lf 14564384921) (lf 14564384921)) (node (lf 3227925) (lf 7969714100451206758426) (lf 3227925) (lf 3227925))) (node (node (lf 32437539397651) (lf 1144052852743716988) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911211163) (lf 1135019264605634636) (lf 105015911211163) (lf 105015911211163)) (node (lf 135805189808295) (lf 792710505600253964) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342661) (lf 882793494203629600) (lf 3342661) (lf 3342661))) (node (node (lf 2617548835) (lf 117653784674332) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489772093574) (lf 1022435872199081998) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7449927727) (lf 104465953832974) (lf 7449927727) (lf 7449927727)) (node (lf 3441021) (lf 14765506744) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1335429) (lf 102258473926663) (lf 12752224336) (lf 1335429)) (node (lf 8412490009117514285188) (lf 7600842271570151194654) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 124807187447830) (lf 1663051) (lf 1663051)) (node (lf 140753462198504) (lf 972855591146553358) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 7453250302387237781643) (lf 1144008871808172039) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511117) (lf 927836087278747692) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832836757) (lf 124806381682736) (lf 14832836757) (lf 14832836757)) (node (lf 9445872513900345131228) (lf 990879889018322966) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013756563) (lf 1135019265209892940) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 1035926877187555380) (lf 12550824099) (lf 12550824099)) (node (lf 52232641437727) (lf 846754804666581004) (lf 52232641437727) (lf 52232641437727)) (node (lf 3277089) (lf 120958896783386) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236565) (lf 963864884028997660) (lf 18143888236565) (lf 18143888236565)) (node (lf 139650796044446) (lf 1026938369496268886) (lf 139650796044446) (lf 139650796044446)) (node (lf 893027) (lf 140750240186380) (lf 893027) (lf 893027)) (node (lf 3227993) (lf 120959031083044) (lf 3227993) (lf 3227993)))) (node (node (node (lf 565253) (lf 783713205641134110) (lf 118759873036376) (lf 565253)) (node (lf 1384489) (lf 9371783745845017919518) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 138001327013914) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 693635712783958036) (lf 2007219) (lf 2007219))) (node (node (lf 1171471) (lf 1135002771930857477) (lf 1171471) (lf 1171471)) (node (lf 61026184060967) (lf 9298194935630231552044) (lf 61026184060967) (lf 61026184060967)) (node (lf 52232775721031) (lf 127558584041576) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249067261) (lf 101165136740374) (lf 17249067261) (lf 17249067261))) (node (node (lf 118208171548823) (lf 1035945568885194757) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759956) (lf 8486430117691059191866) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 811043) (lf 846759202713157644) (lf 811043) (lf 811043)) (node (lf 3178801) (lf 1153012774809681952) (lf 3178801) (lf 3178801))) (node (node (lf 17044242358287) (lf 927840484519739420) (lf 17044242358287) (lf 17044242358287)) (node (lf 1613893) (lf 9372081023002843512934) (lf 1613893) (lf 1613893)) (node (lf 1958091) (lf 675618015739559950) (lf 1958091) (lf 1958091)) (node (lf 3408231) (lf 103366442483760) (lf 3408231) (lf 3408231)))) (node (node (node (lf 598033) (lf 1035914784640122910) (lf 140751985426520) (lf 598033)) (node (lf 15637881001) (lf 1035914782559649822) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644900102929465414) (lf 124807187529760) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389566517) (lf 972878684514615316) (lf 8389566517) (lf 8389566517))) (node (node (lf 7600842263877932630150) (lf 1135006071204577332) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 9298077843139431333934) (lf 131403384938639) (lf 131403384938639)) (node (lf 972895731106496662) (lf 15235514558) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3326217) (lf 891795195900248086) (lf 3326217) (lf 3326217))) (node (node (lf 12416393367) (lf 1035953265466703877) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 9372080998813587701818) (lf 1531963) (lf 1531963)) (node (lf 8707908163813707907236) (lf 720652912501719052) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3473723) (lf 120958896832544) (lf 3473723) (lf 3473723))) (node (node (lf 855771900802187414) (lf 963882476215304220) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 98531217785703672605851654) (lf 140752723214348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2072813) (lf 720654012013346830) (lf 2072813) (lf 2072813)) (node (lf 3539315) (lf 140749300285488) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1646745) (lf 918828890909671468) (lf 1044953867785797712) (lf 1646745)) (node (lf 12550758563) (lf 810742496966901804) (lf 12550758563) (lf 12550758563)) (node (lf 1513254010118275088) (lf 124805576376356) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 25233784920) (lf 140752253517844) (lf 25233784920) (lf 25233784920))) (node (node (lf 11879456911) (lf 1135009369605242938) (lf 11879456911) (lf 11879456911)) (node (lf 11879702701) (lf 9298194936729743179822) (lf 11879702701) (lf 11879702701)) (node (lf 52232909840411) (lf 1044959921408114758) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 828753601236353050) (lf 3211543) (lf 3211543))) (node (node (lf 50031738724379) (lf 783713199668314140) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224218816401005428890) (lf 9298194953222417596492) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076870067985174806694) (lf 101164465651724) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342663) (lf 972865486751203360) (lf 3342663) (lf 3342663))) (node (node (lf 8338730055520019054755) (lf 1144031961552699420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416071) (lf 140752723230734) (lf 5436416071) (lf 5436416071)) (node (lf 1958119) (lf 120958628249614) (lf 1958119) (lf 1958119)) (node (lf 3359103) (lf 972885284000301124) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335431) (lf 125353386082332) (lf 17181425852) (lf 1335431)) (node (lf 3154452519) (lf 7527082316872943042590) (lf 3154452519) (lf 3154452519)) (node (lf 6107553867) (lf 1022425977131155478) (lf 6107553867) (lf 6107553867)) (node (lf 140753462165680) (lf 140747018584078) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 42334217805837) (lf 837765192095219719) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884133) (lf 9371873825534146887724) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832672917) (lf 15235252408) (lf 14832672917) (lf 14832672917)) (node (lf 1720444884832075870) (lf 738672808569372694) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 29139004465171) (lf 963883578881130574) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387172460461703204) (lf 9371981916323250487348) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14832836769) (lf 828743704692031500) (lf 14832836769) (lf 14832836769)) (node (lf 3227941) (lf 104463940173850) (lf 3227941) (lf 3227941))) (node (node (lf 10477894764999764770828) (lf 810743593928343580) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 2621472) (lf 9298185951520720978006) (lf 2621472) (lf 2621472)) (node (lf 909387) (lf 120955675066380) (lf 909387) (lf 909387)) (node (lf 3359067) (lf 120958628446246) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1613957) (lf 918821194328277022) (lf 127555966140510) (lf 1613957)) (node (lf 3288670245) (lf 8486421095098641645598) (lf 3288670245) (lf 3288670245)) (node (lf 130306960629901) (lf 1022425977399590938) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023603) (lf 855771900062990356) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723237347941498886) (lf 1144009971319816197) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11142328842871013425166) (lf 9297969756748374245422) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 52232641372183) (lf 15235252304) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 140749837615126) (lf 3162371) (lf 3162371))) (node (node (lf 963853893275631750) (lf 1135024762902249558) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3422871575) (lf 8412679170193105797178) (lf 3422871575) (lf 3422871575)) (node (lf 1859747) (lf 828747003226963980) (lf 1859747) (lf 1859747)) (node (lf 3375413) (lf 1153018272367902752) (lf 3375413) (lf 3375413))) (node (node (lf 10551960966121102983190) (lf 1035926877187244060) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 13758931139) (lf 1022407284762116108) (lf 13758931139) (lf 13758931139)) (node (lf 2056395) (lf 828747003361181710) (lf 2056395) (lf 2056395)) (node (lf 3539303) (lf 140749837828144) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1187975) (lf 1134993976442454046) (lf 891820483728162884) (lf 1187975)) (node (lf 3020251147) (lf 9371972897029367824414) (lf 3020251147) (lf 3020251147)) (node (lf 130855776895174) (lf 1022425977802244128) (lf 130855776895174) (lf 130855776895174)) (node (lf 16980549813) (lf 103364025778196) (lf 16980549813) (lf 16980549813))) (node (node (lf 1140973581) (lf 918836587491065914) (lf 1140973581) (lf 1140973581)) (node (lf 8781442908838841073806) (lf 9298086850338686091310) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1108003719927611542) (lf 17181925566) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162383) (lf 120956346155030) (lf 3162383) (lf 3162383))) (node (node (lf 14563877013) (lf 1144039658738401380) (lf 14563877013) (lf 14563877013)) (node (lf 11585104749883086422042) (lf 9298086866831360507980) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 57731273252903) (lf 7231862344203410636812) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375425) (lf 104464342712352) (lf 3375425) (lf 3375425))) (node (node (lf 1318945) (lf 1135019264605519900) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 1022405085873045518) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676941) (lf 846767998940528654) (lf 15906676941) (lf 15906676941)) (node (lf 3424633) (lf 12617973840) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1006739467) (lf 94566926204972) (lf 17180639312) (lf 1006739467)) (node (lf 26941055082509) (lf 7896044227642150830124) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586627) (lf 124807187578918) (lf 6107586627) (lf 6107586627)) (node (lf 1007675) (lf 846761402407534614) (lf 1007675) (lf 1007675))) (node (node (lf 792721505079378060) (lf 1144016568860000314) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11879686289) (lf 7600896326860307644468) (lf 11879686289) (lf 11879686289)) (node (lf 12765696388194831515674) (lf 15234482256) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195163) (lf 990888685379911706) (lf 3195163) (lf 3195163))) (node (node (lf 85231410240267290920763402) (lf 927828389891653660) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 139100906021037) (lf 8412679181188222074958) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047274569) (lf 140749837533196) (lf 7047274569) (lf 7047274569)) (node (lf 3490127) (lf 140748226543648) (lf 3490127) (lf 3490127))) (node (node (lf 55528894308389) (lf 1135032458745249820) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286981) (lf 124807187431444) (lf 5973286981) (lf 5973286981)) (node (lf 17114718439) (lf 120958896685070) (lf 17114718439) (lf 17114718439)) (node (lf 3473791) (lf 108863999950918) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p31176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a463488750a3ab1fd4364839c898f131c32551d3a31647328e8c25d2181473e01c803d05ee09a415351c185d647028e6c3050681472e2dc861c8e6717bc1118733057d1cbe3fc872ea39308e464551b3a36601728e3c2c505960de28e2c5fb0c2d3e7601c803d0c3216e41534d2d807600e401f8d2d0a8634927c0c03d007e3e047d085431f3940562fb85729ff340547c885431ff1470e85c875ea383096c15d47b38f9a1eca8dfc6830d0a0b2c1cc51bd8bd615828ddc6830d0a0b2c1ca46d18fb21b4402e47198f16079c3ae8718a37311d48ced19d00b9468602e91a104051ec63d887e10fdd46de0ab807aa36b1e4c37ac7e50de91f463f687d10c591bb63f386eca367469436746e78e7a1eac37351b1820604d286ac68321a91b660ac813a830b061436c51af86861ff43a5c7e10e9546b632c87d38fc21f4c31647418fda1d028d5c6e30f2f1f643cb51a98e221b7e3f286dea34f1e5c3ec8714a333469c8cc8b9aa34f142c28a8b8a8f071e0c8d2c7e70db1468e0b180fd00f5468638e86ce8da701743698798a33b4674368519f8f2e46763ec878486970c6c1a5519b80960b9238fc7d90e3d257e4ae895f00f51e9e845839c8d4b059403d41918a1611ec27d87a70f5a1d64400835d0b421a920c7c1910042063a8ccc50f1705465e17b91958bfa0b828c9c35d0eb61402257c23f0405129e2538635095d46462e8868ea2871a0c30391428eb71d6c3b587a88d5f1a0c33385ff0d5d463e33f86a2a2171a04885478d8fc21e323bfc7ad0efd430e33f8177218546363b5875aa3171d343ddc7cd0f75462617582bc8fef1fdc8905187a1721fa2886c2e705b9430633f910ca11f19fc0be908f06b6169c86051158a6644528c2c3d30ac14576862915ca307094c1aa518185d60e828bfc421088145f6208807aa2f715e430b46fd8fca1bf28bcc6d300b9130e23d84c2a2ef13a48b051758d0a0e3435951738ad6164a8b8c5d90c2d1b2e365869ea2df17f430e47c58f8a16a28b6c5f90d5945ae2fe82dca2d319a4356510f87a641d23f5c6790d451b1636287ea8d9719f43fb87fb0d961b143f487a1221e166434751238cfa10742e79122a2cf09cc2e2516581a2118a8b1c3c70881458624184d8a2bf18dc32484a88f3f1fe43cf515d8cfa13f48adc59f0d3d45662fc86b2a2af1fac3f68760a18b19e43fb87fb0d961b143f487a12189455624284870059454e342838f0d694546064830089bb095418044d789ba18f426b514f8be644828a6c5fb0b89452e2fd8466a29310a4213802c8d1319ec34491170d4319ec2f586a08acb14cc2b251478a7618041f3866b0aed45162109124a2870e343575141849609142aa513f8a7614fc11747c18d961f042d4513d8b521fa43fc87c08d8f1b1c3d3513b8b9e44e6287867b226e1a243f486cb0fee42aa89bc50f083e17c433d86250d3e42dc27c51358fda1e82899c425084600b285bd0b70f4144c6014818ca25f192c896c0950766046401647b98f721ff2895c53d0a7e00b2894c5150d3d449e3f8877b8f9a1dea892c5e721c9448e3fd86c50f421fdc36587e90d12189427c51218cf61a8288fcf671ce606746cb511d81a209cc1c582e0a23709cc17051198a7217848725117a2061fda889c67b04b6444a399c5630e661ee63f087b8a22b0f4c2b2511385d61a9488082baa22316a43d287cd0f89443e33e84f90c4a1a32886c30b06b11a7e33d869ea217141432e8696a20f13e421991070f3d44263fb91078ff21de2882c79f22071fe43f447358f9a1cd2880c7350f9a1ffa87fc22d0c0608c287ec04f045a180c86646d38f961b4a87dc3ab07d50cf601e824503e20862199c3330c6e0cf2056c039052e02b287cc6ed030b1f9c3894183830a00240c150f786220dc287ac5fd016a02b42ec808b04ea1712879c63f0c92135286ec56b081a4372878c53b0ada1712877c1f1042d43b602883af08420fa2875c247048a0a92874cc5f07ee3182873c40908814396342826d0b89436613490d8a1bb013c86e50e3809e092403d50e1821a04ba86fc10d02ba04ba86ec23100560fb286dc16103d9436630182dea1af0144206807aa1ab1a141cb50d38a761a0c333864aa1a3179c15250cf807202b238ec7e70e39432602790c8a19b091402781f10461432e16390c6a19308c400b807aa18f013c12382328ee31f943b846918d961fa434850c589f613f431285990d21430e1af90c18c5613fa85fc26d05560a941bb808701f602ba2d2d0bf0d221fa436587510f9e0d642d2862ca17f165c2cd862d06b21f4c3f08754a17b42842d38434a177182423350b98ff21d4285bc6c50ff542d604f8d96a143174c85050b386220cea858c1d7059607522a9c5390aa542be37c87d90dc542b60fc82e7050542ae33d85f10d3d1da633d816b04ba0d72364c6c90ed106fe09981bea153084c853c539078e1562852c6570ba21a2a84dc35b0c4e426a851c7fb0ea71fb43a950a1813e0a1a84fc30706b142761a68f4ca1370d742cd868aa13319ec3cf87a10d961b143f487fb0d12165434f47c38dbe1f943c0434f8b521fec3f687c2869b0d3c03a834ca12f193c2e7868aa12b0c2c1af5093862e08c2848c6530ce9423e33e817d06b9423617585f3073a1a84845c75f21131fe43fb5087813e068a842c3af07e1) (ReplayFast.packedGroup 6 0x19d28ced19d08e14a1636388010d454a0e362868aa503023c06d527f84da43da93ec27704f2455293dc089219d49e610482a4a4ef10bc3f9870b034549d61f3845ea4e7199c2ff86aca4e305a41bc526f8c9e49b684c84f90b32167c935c68b24d3445c34f526784b20d7a932c76b0f09456e844915b09f1498e3d98544a4c302e4706525f8af249762708670a4b70eac1f452598d16495e8c3835aa4ab120c25240c584ea03141705253849608b2928d13509f1493e04f8d56a49b0ef43ae805ca497140c22052498f0e1f6a923c7d10ff5491613982e4a4871b1c3e35241811a034a91fc6c50fb948f61278352a477044491cc15702751ef632887918af619ca3bfc41f08f61edc3de91350efe1e442808459036e131291bc78d0f4548d60ae812ea46709cc1b85231811a036a297c5030a5d48be2e8868aa45b1bd4361522b8cc2154a914c503078e120c27486610949458e21085df0a06458a913c08d01a94896210845ea44715ec2a252218c0e45a290fc6070d6548762e7868aa42f177c33083c70aa54856327920d8b9e46c4882868aa38f1df43d251bd8c0a45a22f1c5e30a0e1a5a8d8c47b2327107427c5191883e13e2889c1110275441e30286aca2071e3426050f581ee0362861c25b0f5542fe1d583eca13f1afc361509b8092485a84ac67f2325423633e91068ff31a1485f47ed809648523f3c41d2185064633f81908fcb00e487a47e18cf2426a3efc67b21191cce29987328fb317cc88947d78a1e42aa3eac53324191f3e34291c68f9b19fc84f47cb808a46c23e4c53323791f1633d9102895f00d425747b58cf246422a2c5310a89048e01981228ac314cc2b04205806a0812101c03504050ef601b83bc814b00c405240a180620282051c031014504d60228134824f00cc09340bb808602ea05fc043017d02f602180bc8183010c0604225808e0892094c0330251049601981248f5b19fc84a43d780920f5a1eac04907a90f6602483d88d4719ec35145638a66158a394c7ed0e511c1e3f687068daf1fe436b47878ff21ed23a3c7f90e8d00463e580108e771f2c39d46e58f961b923bac7cb0f0d1dce3e587748edb1f643b646f98fb21be2377c7d90ddd1dae3ec87728e9f1dac3a747458ed61d12396c76b0e591c3e3b5870e8e1b1dac38647918f5a1e42385c7ad0e151eae3e687c48edf1f843ef47438fc21d0a3aec75d0edd1e763ae879c8f171d743c547778eba1dda39ec7ab0e791c963d587248e431eac39046c18fce1b0237fc7e70dfd1afe3f286be8e471f94391462d8fae18b23e3c7d50c591b5e3e7862c8b531f242d446d58f8e16a202ec6d700b91b3e36a805c8d9b1b3c02e46c38d9a0172008c6c300211b06360801086bb144c0be835b0c5619ec1ae85a70b421a7c3d0c7fb0fda1e8428043598cfe0d621adc67f06b50d7e33f835e8d1f19e434750978cf2425a27ec67d09f9140633e850089f319f427c44fb8cfa13ea27fc67d09fd151e29885468a9314c42a4520b80a2482a904c04b241147fe2ed91fe8db3013436c50158a76405290dc5d923b5479e2ec91e6a32f09a48cb51598d0645628b6c68322d945d63039174a2d31a0c8b450fd848a43f287fc04f21fd02b607d80aca28314e48a050fb80a243ea88ec609223944a62f89128a1ef1a1487b50ef848a43ba86fc03b21bd437612590dca1c300ec870422d809e08b2117c04f045d08c60278230846b013c11a43ed80a20fb21f8c05107e10fae02883ea87d301441f443ef80a20fba842c05121091ac634186b08d671a0c35946ad8d061ab235ac6830d6908ce0278232842f00f410b5093809e424a1bcc68506f102ce01c80b2815f00e405741f78a7e07da1dac53d076904be01d812e81af012c06b40db8096036a2bbc53b0aed04f6026813c827f013409f4143809a050a0a0c04d0281036602580d881a7012c06940d580960352058c039016102d601c80b48277013409d45558a7215522bac53b0ae915ce29d85728ae314ec2b84215807a085210cc03d0431086e01e821a879300fc1e443718d0a0dc21b9c68506e50dd6342837486ef1a141bb50a58cf242922abc5390aad156629c85588d371a0434d46998d021a6234bc6810d2d480e33c9202a39f176c8e7513f809e44fa35fc6bf0021485e0789216a43303b40788f44a42f0fdc8dc521581a6023c909c0910b890ec61f6853d0762192a908c64b0236483a245c489091600b2907c5bd0b76025c895520d8bd6158a905c3af07d5482604880d4a40f012c02782dea40b17341008282a40719f433d8bb0a403014426b51ff85fe476a7d6ce0d056a3eb28fec5f30bd62bda8fdc483095547e66c98e6f033a3d8a8fbc197033a35128fac5fb23e71084231504d9c16414c228904ca3e33bc474b81b71ba947be00d801d03191a4633c8690a3db14cc2f782230ac51fde33c87f6a3d719542e4868b8cf21a2a8f4c26d054d1cae3e6872aa3cf00e401f844aa3cb2fec5de91e3833630ba8f0c3d31f6111962fd8464a3bf422c1cf4f81860a14c42f782231f020d042bc874f0ac61dac3df51dd84c64302346c6790d19427e131909e9c930a2c2e24d599c9235640cd8ef4a3b717ec30e51d98bee1862881c47b0a1613ea3fbc68b22061fda3bec7cd0ef9475e285869e8ea31d446a7819b1dcd1d460cb819d1a81)) (q (ReplayFast.packedGroup 6 0x3794389933d1bf51c4e1248dfa82471c4c3768122a7cf092411853e18216054c09f53c983e208529e3c0fb219d331e18b827706e126b62bb92530ae126ae2ac82510aa5268e2c8861a933f057c870498d81f611124bbc0f5248118864d689a712ee26c433d93b1277a26bc31093c713464f2435187fb0d8a26a4917847b131a331c8f587d113560c14854899ea78f173c4d689a727624f1a9e4c9ad279118864bb89b1277a26bc4d689a7276218844d185cf278f1a2c3f49089278e1a8a310c97713624ef44d789ad134e4ec428189a90a161a8c3fd86c5245e1a2c4c685950c414a1e23d8500a4bf1a8c88cd2870ff925de4d689a70d7645641c7897702664f5428689a8935b26b492f89a2935b4f844d285fb277a26bc21089ad0b9217444d59119131926b69f089a527ca26c496989ad277a26bc9d88688a4bf4f944d893e1134a4ef44d793b10b9e1a2c3f7876f24be1a244d6525f8906497a9f1c16106a94f869f289b1277a26bc9f187e921124f8292fd3b125ea497c9e75315a62a1f6a9f2c6bb27714f8e9d8868ca7c31f5c4d452f98a7619ac97c53df895610ec25453dd8bae4bbe1be92eea5f3120c97c53db8a021b1c40091288c43176434f87fb0d8a47ac4d583c7214e0a74221461f8c4216ac30f51858a6646129ecd10509fd4f5e3459105232119c691f8670a7ab3b8c80993d382ae05029e8d23f0ce91e1e3c387e8a79f0f9c33584d4a79b021c1ba53cba31a200c89050a78cc2429a9e4c9a7278f142c4d453c5a77a26ba9e1d2490ac14f0689085a106b14ef635e93bca77f161c2fb8616a77b175c88553bb83d213bc29653b98bf245a23e0c7c10e4d4ede9959120a7670c1436b53b1a7664ec29dac4110791178e35e85e2a767193c4d785dd0d7a442a9d8c65113551ade35b8696a75f47448e1d1c307394eb635c910aa757095c1a950a98bce42a2931c2130bc20a923f1d2630fc54c56844869ea583178496050ed87da0fa48769314a7530454089864aa74f021407990cf015e4d9c06993a588421824973400f801e002422880bd07aa1dde3bb86e8a74708ac30182dca74303d40e181ec8897040c0934443889616c42214439887e10e42e2471981de1c64237539f862e09dc1bb539d8bc215529cdc03101d61b0a9ccc0e70062011408186cd0dda4e4a9cbc5b30b86111a9cac0270046064a9c9c19d02494e4608281970249152e20885d90a954e3e2ea8592a71b147430e538b8cc615623aec049008a3b5a39ec5ff0d691b3e367873d05e91b761de875d0db9029604180a526914e2620683eea70f18148f953858c5e18f425453838c0e0e4435953818b5616dc22352e78bce4b9a9bfd0b926fb1d7c1cf537b82ca0d4a9bcc1110db14dde1fd86d0a6eb16c42e182a4891b123424c864a822f045c04383670325152e2a583c8a6e7045c3255371820604922a7c54f04314dbe122822ca6d304140cd8124814b4da4052536d810e02ba9b5c07f017a028c9b4d1a50dc14d9e04280f301a94d963af9363a11244829b0d12126bf428c1ac535d849e085a9adc305063d45f601f917ca6b3100c07791b8a6af0e540688396a4df142c93753558cca455425553538ca219cc3f187db0f6642242a293518b2a44829a7c7b10a894d3607180e11e754d2e0ae832d06a94d2604180bc9b9303bc0728dc888e700cc01b80351c9511b6236805708e54d1e2018d00a68b03dc16591bf0fd94d0e03b807906a54cc60389330a68301c40378354a67f193c33987e30fba1eec36285610b2a1a2a99ec15706a54cee91f868ca673122c26c53378d421ee43e453358c7e192426c5333823600b2998c06f06a54cbe03b8352a17f102485f532d8d421ef4995c76f0ff94ca60f78202a64f0a5410b5325859603dc180528986ee4a241b9532384da0dd2990d1170d1d069e04f81a6a63f0b9c16f531da22e1a3298dc0f901694c660aa8140a62f1bb437b53158c021712989c08703194c46046818ca61f1d0c190530d8cbe0df418886990b660dda985c64f0d194c2620e8434a60f1e7c38253058f060292981c11102794c061828342857b096c15e52ff8b720de297ec26321294bee04f81a4864b07e419252f98cca192a97bc09f08694bd6300866b07ce15c2979c3050fa54bc62f9869ea5df197c34c52ed8b361a2a975c26905514ba613482e0a5cf09a42e252e584020c7a971c6610c954b86303838d0d694b7e3278674a5bb0d9c32552dba16e13f296cd1490b894b5e34592d5a22e1a8a3c4c73d0f114b4e21092758c0249d2968c6630aa54b3e2d184f8a59b0214016419182ee0642965c6570d154b262e88282a58f42648ae52c582a604ea961c31106ed4b061098554a57f088c15d52bd8f7247b28c5d18b06814aee29987d2a5730c441b950c5a18a1a8a861c5f521854ade13c8374a153198485452b58cae1a3215ec0b90bea0af2959c6d70fd14ac636886e2a55f0eac25552ad8266130a955c30b06b54aa60ac8140a25f092411946a980e60f22353c6a90d4e44bc87252a785d60e72952c4e92547120c25452a182c20d4a94fc3bf09494a761888336a5373d647b28ef325330d940c74edd8a3642aa70bcedd0362385a94bc15502754a5637686cca527084c2f08558a5231dbc3aa528f86ca0e5a946c26d06e14a2e188864aa51309cc1cd52878ede) (ReplayFast.packedGroup 6 0x2249e65501a596461c3e650f9829a43e2a26c04928994d660a893588eff14443bf43b180a20ec2846c41d2119538620194e08303041c0c0546581065192a0cc1992831029606f80a4801f0394007539982924e62962c10b25891d6e072875aa8cf0394a3353c981ca4f22a0dc149283550062ed9400a72705349c954ff88264e3aa75c15929d5128e12884a2a9770df4a5d454f84a2153a9aac12b26a951ee079947aa8d31044a3454938496524a994c239265150de0cc9436a30b17b48c253bf8baa4efa993c24d264d4d36072934c9b9303c46e447cb828e1f2a4d0c6211341515e04294568e27010c3894c9981e6326239ec6670e794a4e3319292a4b7102492d50fd83e243f287dc40921f543be01e90eea7974f2c86054fd836206cc6fc54cf862a533aa7dc19d1ca51bce0a786f2a387470c3e652eb85ee4baaa7cd18d0fea1a32a7bc1e1073d53d628784fca9e7166427e54f182ee4f2c3d654ef8b2a166c9b046a584a61a92a76c24d042953ae267813ea9d31f443a48340a933100c07886c289471044a4c44938926128c32553eb896e53a49f584e6a9d312dc22783d4a9cf01140a586d0a5a308549688216a89703dc06b944b242553962fd861b29c716c423154e188a611baa6fc5db0c35001e01b876d0da2001c1de54dd81f652c2a6dc0f72481536606f807f08a64f24a6bc7c308dd51260d69448a9ab025404985c4a9a719849b954d1812a10aa8a0d1410461533e189802ca99b00ac10b536f83e24dbaa65c5fb084217642e254c98b9e1074218528b8d0a4a2aa63d1eb247f48fc3de54c586260c548a454c38bb210848fa82898512530607b87eca97f4b2c18292b28a2f145c5298a4d0a12296a28bc517170a14445ce45178a2e14345c654bd82b607b2171c4a7094a199487042db85c616e416d54bba1ee197ca5cc5b30d3552b6a568440a96f1fc43d98548a96b03d491354b381f252c604390cea95f193c93554ad8bce433c22154ab8bee15c2a54c5f70c354dc60a39370a6e717542aa50a78baa155a08cc11926e535ae06f8d6a8bbf177c8535485889e5212a53c07500e207b2a50c03707fa45e20c2c18501451d6e041946683030664040803101de05240d580450d861b34a5086f50dfa469409a818102fe50dc051847b23a21d6c8c954a5885a11baa51c1a903d94ac69589348a94303bc02281b3293f45e438b81e6855b12c4a0742a3854616cc156549d881a15ac1f653558042007400a802726a9526e0b19304a93315442c9549783864e9aa4ac5d50aa5524e2b582308247048c0f35491881a0fb2a47c21527d20862a46c43b015d522e07c80aea91303e4867548781d610bc051548587ee0f529b5c0df085e114c9b5548383824c0aa40c111027d51fe04280f3015d51f60e6945aa8f74d9c1c58c98a8f3094486b50af88de1e143c0876d0dbe0ef400680bc90d742bca31486790d6219c03d54778c0a1aca9bbc04926ed51d600a801d00f551ce009801b00f551c61fb844f08dd51be1d683c8a8db095c2c95391829a4e4286fc32d21bd51ae044808b0b8951a62a883c8a793114c0da80bc848b09149e4546788a202f2a32c1b7056a02eaa31c1b7269151060199440a8c300cc0a784032881517e0e393a6a8bb074492054038bb6500aa2dc159260551664bf89830a1e262aa2bc0f3219d4c1601c80f900f511c61fe80e5085e01fc9828470a8ab181435a54538f4e4482167c5d523890b1622d845d0b890a2616282cf0b890a06140859b05115146206856b2415469e0f391a709cd1bce3798124a89f095c1278554a89b1dcc8bc800307a9512e04782c501ad43e60f390f90249512604180baa88f0a9415580fb015d51161c5818ca867023489551c981c22fb263cd43319d60ff46804c6d98da472463c544382a205346035441a2f21bc4092543f81e60214069543d986a06645e1543b849a186aa1cc03d00720aaaa1bc0e701020282a1ac0f101c62fb2283c50707914cbe29d853904ae4cbc2c953ef87524fba636c241047a31b2a19c4050802338a8d0c1ef23412ffe5ff8197186950c699586a0a847179431994230d7a1a62a17c0e701de2f2aa16c15d06a550ae00d805f015d50a61979412a84f0574875c25306a52f86023804317c1326604280d6991743ac1184c7b98f6326411d8c8a98f7090c11e8c7aa84b1bec09a541981ce0204a0c542180ee5082a11c381069a5052a10c07906a9507e0aa941d839207b28dac135236a139a9f7c4b727dd5056a0a8cbaa8370664a0d479d82a61e72a0dc0e7010206aca0cc0a1030b06140f3541787ee1b32a0ac693195d504e29c853f27f51cfe85c873ea8230084057540f829204d2a06c049008a307aa05c4130b2550260648462a80f14e429f82510431501612882a6a8070bfc30e51d3a3da088c8e9540185fa095c30c53f180764fc29ffc7fb0ea60d6a9fecbcf033a3022391c7230d854fee1278218a7f30bdc1ca53f799ea341c25d8c26a7eb0bdc30c4309823e0c24190441b8b960ee420d8434a7e70d0417b821d05bd426e228909aa7e30434043912aa583198c9605173881a45ca389c0450e2636ea369c6d309cd4fbe201844f07aa499423753ed8b5616cc17053eb8ee61e629f4c5e10aa51e76085812e8de71bcc3ce84e6a2e7092c8b944d189a2134c3254713808e))) (q (q (ReplayFast.packedGroup 6 0x59b61ab8386acd74aac8e88177155959862f99660acd30c2ca77566784d20b7ab32c5b10b6e1862b31d47f05bd59862f88ade8ae317dc2ba43df8b1619ac2fb83df0ae1597e270852ca4c709641739262acbb19acb0e45378a6e0c3436b565b8172146c705565984da0c02b2bc5f70cd6161c2b85117a22e47aab2ac68506ee191ca6552ad8a1a4ab2b29c113028559462ed8618ac9f1a448e856318bee58c29a8d3510b2e16743fb564d843a0d02b25c743063d4ace29892b323d559261f083b4a61f4c3c3f7564782ee13eaaa0c2230eaa1d2c1a0478faa821e3ab22c78723d9590ea3f82a6ac831d4c36292ed06b158fe2ea8616ac7b055c09f56318baa58c2977c37d21ee16cc9775237826614340b684c3246e13eab1dc24b04654d4633c87d10fa61fec3f79350ac7317ccb1bc7c5216e475ab1ad4d503251cfe043948a86471cfc19153618be6098c9b0563381a218248b285c305c15676ace8500ac63161c30c55cb883e572ab17c0d103b5440e88187fcac5b176c153562b993207629e0d08921724f02b14c5db0551589e2f58564ac4b1fcc95a5623aaae187235bc5d70d6d4afe12d82eb257d58860cb8e60ac3f455c953552982a654a2b0ec3430262136215ec2eb05791a6e2eb869aa2a717e48a9561b8b0e4bd2b0cd28509f5585e12992a0ac2b1dbc36495e2a59f44d496756138bf6186aa77d4ef2a154dfe0b5937eac23142c94287c4ac1f42dc8c8560d8eaa1ff49e052498af61ef492487d4ac17076c0eb808d01ad58262f9931d2241459e2fe9166ac0f17443fb55098bfa5422a61d4c324355816341860722cd580e8208e03037a3b2aaefd5df06f158061b485c4abff161c30d51538cd2454aafec5d92b2957ee7048ecd03623d8aafcc42108894f469e8868cabef1b241cf522da45a04d2a2ac39128a94a4694892aaab475354ad15291a52219d2396c72d0f5157d61c692329ec319a47364f51807e00f42ac4e6d8c0e0e4435a4d4f9a9e3d4c2178f508247065c0914d919b223d840ce8e6cabe707c415355a18ba248bc175825b2b421fc2af8c5330bda107c3d555ef8baa186c856d0ad0aa91d163a287f4abdb53dc52d55eb8bfa0e6aaf4c25b05d6561aaf3d46b0165579654982eb15b1578e339839d0af25786173861a8b4b19e418585a4abbf09b41c455dd82a25062aedc17d02d627f2aeccf592baf148481d55d586f20dd41888388837f07840df4d5583363552ae9c27307160dd2ae8c3112a79550e1c59542ab9f10643d555cd836e386aae5c5f50f55423e85c879f211d572602780510aed571e2e182a6845f01e411755c58fde1a32ae1c41d08655706331928aab7f07840b681a095ff2bfc9608b348e470d0c1a3830d008e1c8c11255bd89c219d2addc047068d061604080e703320612091c105029a048aadcd2c1139956de0bb92aaab6b01bca0855b3833210caad8c59f09fd56be13187acab5b17dca6f47e38fc619caad5c4ff2b53169c3d655a7810e064aad2c1c503d9568e08c8192ab431cac142559f8f3e13faacec5a30fa5566e0bb8a5aa21b0874886839caa2f15e49604f7d8626545a74dc5ff0cce15ca3bfc3d30efe46126eccf7d1bb206f474d551784d6545a9bfc1e126fe4aaaaccc271045607da151c03d00720a8aacbc16b02fa27eaacac421088d564e2bc8672ab230c14190558f8b62186aac6c66b2029562e2298df6ab13561c39587650739561e04f85d30509561603a806f0601560e04f8d72ab03106421a557f84a64cc4180557d9cc6361c0ce8f56aaf71ef45da55798b6616e430d557784a60c026e9ce95037a374a6e6cdcd1d1a06f47ac5575875a10aaab9cdd51d2e06f47bc54fda9fa3b240da8db0a9fb06cc0d88e009e9753f47a58e8b037a372aa7ed4fd1d7a06d46d755719dca3d2c0dc8e8aaadf14847f1556d84da0c441bd8376a4ff0dec93f556b883e1402ab4d0db00e24a82ab3c071267910f621b843d0b895596299822329d1553eaa78320aac73c1c6bb81991e8955867858f49033235eaaafc41d09fd5576a3580ae8e8f1d1c3ed555ba88e021c155555988424592aabc0fb016955562d585b7088152e6a5c8376a2630094898552d871654b2aa9c07300ee07b2aa8c57903f21552aa7c7410ec155367858f49032e39629e1ce591e16066c6bd43e580a20f94016500ba78619ca7fec0fd03d93ae68058eb9097e3ff2aa5c095010e111aaa4c04d0096076aaa3c3172a060de2aa2c3530671550e06881d8935715644d58214aa831eec2b2553f85ee44723f5c5190fd545963049164aa7b09cc1c58378aa7710842ec91f528ae111aa9cd1d708f6142ca9bd2510ff554d66c68f1b2a67021c05955318bb6187215dc2630616088c1a082bb0e9b1cd43a6527984d649e2a97c157027954b613990f6aa5703242325529821604f2a93d3d30282054c19b5525a11242e489085a12181548e339839d2a4315e4173861eaa3f200c36487fd0e960e7c0a48342aa3b193c3b0875f2a371b148449351a6a21a2aa8cc03d00d600ec03483530665545e10481f6aa2b077c29355138a2605b48ae55118bb609b4152520585d6096c902550f84c647ac8c390c0aa1b15ec8f6550b8d161fa485c90c10b421fdaa84c2690bb61712a83c5130d45541620683e8aa07008c013818c9abb027c6ae53cd8166) (ReplayFast.packedGroup 6 0x101ca738738aa1f05bc33293bd2a1e56c4afc816f2b3a0d245d855b182de0c2cae086250ca2193c5da8a0712e22aec2ea937f2b6e05dc12e93af05e21d5c3aa875921720bcc39587bb0e961dbc363875f06860e7c0a495ff0af2161c33b8bb72c1a00041fc95b10ac1583625c84bb0a02167c2b055ff8aaa485c0fc90a116f557060b792912b3b267434d8a06aa1f05bc9de950f2b3a2ec43278349a6fe0c2ca7092ed0e921d843ee834906860d041cf839d0ce6052411d81e5080e5704000550f84f605bc185882d1062281c32794e125da1d243b087dd06860d041cf839d0ce6052411d80ed0af2101c36792c12a1e2802afcc64f176156760b795b702ee4a443ac86250ca2193c3638bb52152557c5bd5291a6fe0c2c33f95b702ee1d543ac90b925221d2c3b786c70ebe0d241a183410ce60e7c0a48407047a0794000847b09725672000d1b500021b4aae7d64305bd570625a85a4ab1b142490650ad8baa58c42c390acaa8f176430e554182065102a92c41d0f55547e23d85a4a9c3193c33a87dd25db1d4c36292ed2181459e3429166a97f09dcaa3546581ca53829f9c0e328c9003e1fb800ea6a71754ae752638a72570292bc5d92bf142ee86b807b213f012c23246a78d0a1a9a7a8c657297d32862c392168f0f0c2caa091dc8d371744b27469983e608d22eec5dd1ea1197e2c385568b3b034485d43d1a3d61e1ca8643cd84c60d62133d2570d1905be133816f0bae1af434c865f07770d347f34267acd2099c2ce869b231e44842f885e9229e1a84185850319420f34b0695250a164fcc3a5875f06920d0c1a0839f073a087411d814901da0b9c1dd83d1090613a49e78af722ca170c10243bb91161b3c54895ff0776160c9a94267acd2167434d918f224217a48a7830b19425834a9283cd0e961d7c28593f3073e077c29384e904ce2a9a1e6c69b231e44842f4914f06162ab48e8875521721d2c3af8343079a0e7c0d98a588b3b59a434d918f224217a48a786a11942498c285859d27e6194484f87490ea656dc4ff8a032c3627d2931c9fb175a2bbc9bf826905ee176c52c82050c3603442b58464994359a434d830b2cba1d2cb06459d8d3644842ca85a1229e0c2c2ce471783f21c5a316c2f729bd16762ce835f0eaa46343a587f50d1632822cec69b224216748a7918f061619fc27a862d26a21d3c650d09f27e51a6e6508505194205bc34d865d194359a43fd875323a23284b35899a99431ff43a5830b068208743fd875324c63284adb89ff0ca21dbc3398579061619fc4ff85310f7a1f4cac6847b13e9498ea8f865117523286650816f10061b243fd87532182498c1ce551f8ffa1d2c1858341043a32841a1876f0cfe19cc33a8579080e4b045d485310f7a1f4c08484b52ce6547c4fa567389625634a8fd37f23695066135822c9943200c36487fb0ea61ff43a5816f0d3a0c2c1ab834d23a20d0c1a0821d218232849558fd9193e0e74a8f839f04b20e5417381ab0bfa506416f8d7328fe10e47f1566d87560f229f4c66127d14fd62ed85fd27e9583e1a690128193032407f558dab1a280aaffcab3156e2a74b0d8aa6ab9f17dcaff55358b9e17244ed551b8fba546c3ed525d8cc2485c1e3857924ba129296cc5fb25b146d60a591b48693011c02283489293199425284a907862522a7fc5cf2b9d4fce8c786a10fae142c2898a5114960894530531f8ca619ca96dc1692a6944363eb850f2c1d428e12b94fe929304b403d47178af219442e585468def1f5c28792da86bb13a429242058c1259ca0b9c1ef040905be185960d0e9659a49b093bd0d3a0d5c0b786f702e60e5c38b835d14262874a92860904d20d043af910c86bb0d7485195068e2f29649bf89fa82e71bdc0b7830b2c1a1d2cb349361277a06a438b8949213e1fec0b987532b6d427e1859121231e1a842f4850b213e120c27493cf23fa034413493f2a13f2ba45d180d105ee593486c4949a77a59b238bc30b2c1a1d2cb349361277a2bbc55695250c12034413483410ebe087498f839c8def4ef41ab827b070d1b0628c8b9a87a30f3428582678616099c57443cd86162bbc133d3af01a20d041738463043a59d20b7c30b2c1a1d2cb3493bd2d1259743fd8753255605bcacb817390061b24185960d0e964d84a8f8341073a0e7c076871682df4ef4b34830b2c1a1d2cb2e87fb0ea6430413385a70b424aac0b488030d921ffc3be968b26c20d5c1c3817302ee05ac0b78aef2a3e0d0c1a0839d073e087411d81e51efa077c0988a59129225344a7894b03aa02dc06683cd096259e4a07812b0dee00b41d386c0879b2e2c4a4894d23322e6c22c83d1079a427ab2ec30b2242463c35085f1233259745c9568ba77a0d5c1c25689861658343a59669277a09748e893cb231a17ac2f888031726463c8cc965d890613a4b2e47178e2e079ab43d1210d4217c45c9568584d217f417b82dcad07463440187590d8e5a0623d850b0d3e167c280567f89b259f633590faacf717f416f5679890613a426b84d90c5e19acb3bd0fb095559d62e182dea52b4a5409356698c9e59a239dc32d2ac11c5e11d87170e760bd2112c483044959ce06882deace30b9c1ce472585ee1872390c5d70d7a476a30cc6bd0c31089627493ce840b1c9439082250f7a081297bc41d0ba64bdab37c1772abd)) (q (ReplayFast.packedGroup 6 0x7b2a10c57b1571057632285390a7a18cc8c1942102ca057425584a92e2b140c1e45713a3aa47aab88cbb504022aeab87c0cf08c55c366778ce1085e2f22b85c4b918295c26125913ea42318ec32286470c8218cc0e481c524215ace29d853d2d655c1e085920eae0b14e429f82932e07093410b57018c8a18ccb7fc40f09514a4662e8bc7187a039c0a69290a8670444a1956e5899a117a392c5fd0e49577e500857b140955de07e9576a9c75b943fd47318c9e5822394c7290e614c3eaef8372a13f16aca714a85950a1f6a83dd30f0d1541ce028909ea0df41ec70d845120e5385670a845520dd41fe83f907508a2387aae4c5fb00a2012c21084608bff17fc33395c8aa73107ca9c5151a2ca4542b7ec40b08bd1c962ed8724a8f300f4a3c518984b64622b7dc5d126434c848a756f9809a014426f56f7860a4d42b7ac57b267d5bce2f3917eade315e491556ef815e02d42ed946a857f088c88a87b70ea6477215cc2bf0b420ae2b76c5f30da95bae1a68ff2add305a4b1b56e78d8a4ad28e3c41f2b3a471c22c56e5a26a53d2b71c19d1b01382e0d68e0aadc31fa43cf955eaad711ecab547d58d421ee43ea56df8af24612b41c429019e119aad4c50b08f605dc28096832b5144f628884fc8d2314c42e4913d23d50d7e348835eadbb14ec29c8592ab87173cae14329865212b2a85ca850fd14d7e32a950a8dab1fdc890862726bd172e29885cb08321b528c7c6c71002463ab6dc5770ae60ebca8256d984a2085ab6bc31704ee0de2b6ad46b01595b4e3fd96d18d8a1ed2983c41d260d5b3e211968cad9b1754663916724660eb431b89aaad97199419d8337049e4a82b64cecb0362380a983c4fd260e421ab40d0890f3e5a0288ac5ed222949b623d850b24d953d620f94f4ad8f173c96556c5810e00b2b61d28509f95b06315862529dd5afe332803d00760ce2aa2c66500d600f401d80692a894346136837b21a1468602391a0ad7b17e48b856bbad6e4aaab5cc57b23095ade185834303560e7a0bec47b02fa1402b5ac62b0a0126b62fb89acad6710341f550c38a62430a975c5db25d54d3e2e4934f23d55ac68f596af8fde5ab63b78672a96b070ca5a56ab82de08123e4c3cb0af61f22b54c0eb08e950c6a188672ad4f2b8c28a8adcad4b17a4af15117a22e453ab51d11722415a862f887f6ace317dcb389642ad3f05bc5a5515b8f3e456a861c5cd21855a768f587e92112463ab4dcfc11bfe0ad47d3427d8b4e09f2b4cc0fb26d95a5e3508204ad2b1aec8b6478f8f1e1312b0fd61f245d5a4e2f89120ad230ff48dc56278092011cb13568fa2ae53dab46c5d922cd4c7698e86a0ad1707845aad51d073d2d4e1c786b084fb09f421a4b498c0a117a5a0c40b07d92cde8ef86a29467198458349cf83c205b47794205966e081451993bd0d762d4c5aa8b492a0e1fec89a9513139d2cde1028a332d162d545a489cf031e05b4796850d0a222d048de8b36ad1708145198b49139e063c289816d1e5959d670f81b11dc54f460b68f28840b4ef4102508d883a54e2595c5d3013e4232102cb5327a2077c1028b2b0b9e1a3cafbd5f70fe908169859675166e08145a087e90f3e56745a45675a7a259d45aa860523e6072cb4586b2a7a359d45aa86bb27a15a2eb3a86bb16a94f5e23d850927ad4f46327852d09c24f42b44c50b241959d61028b41169249be23d926eace7107c2f89538ab13175c34b47478cc21552102c747277a2d4c1029121159b1fec362930a950b42248a748f387ba1192102c205159a17cc3a3d3e516a908163a39395040923c6a8e951b2bc5081647882311ec22d542f88b3701a247d459585e90b42118c2e1820505ce0bdc4e79589150923c67b08b550be22cdc2f488f08e8f3d845aa85f1166e17a43a388f185f2034423194e50b86092c10247479ec22d542f88b3701a223cc478874703aa11941ee967303d601eab39c0d103d207523a3cf6116aa17c459b80d108ca04e409b81311ec22d542f88b3701a223cc47885e907ba01ec23182fb0b7e170c2dd914929ca08142bc821d03ea134432686730e8e0d1a160c24703e60b04116566b88ca118c2139490a34308e48d0564f80fe02eaad9c29729b9554607b94c10bf6036258ec40f007e012c07b86a4960f194c3a1876f26b6554498f48dd883a174c04f843307fa4c2246ccb1b277a2c843278b1d160e173c34587ef0ede19d4339964f11ba23644e184070b9e1a2c3fa86c90fd21e7c3f8877b073e0e740f181e504861b4c23d958d09fe4d64ad956638bfa0bdc30d565d82b64382b27c41d1635592e0dc8eba963b10b446e88d9069a270c9de8b210c9e1a343f787f50ede1b2433986750af2101c90b8b1d0f7a161458f85f72c860b9c1d281e303ca0174281878b08ee400ab21c5d90c355836188868504e654b41bb94d5031957fe01095f980de04ba9f5c3f927d5573e85282012c961fbaae0c50d241956c62fd91708cc7027c2ea86630b0e154c2aa83b703f242f2acec47b0a124642a87c3ff08065322a1bc5fd04d20bdcae75291a36650da154c5fd04d20bdcb3182a8869305bc1ab950f069a4ef41c28fd9072a0d24329864f16410d260b7959d06924a445d8559d855e05bc185882d140e5674a7092ed0d360bdc3a487610fba3edc1a18341073e19cc076823b05ea) (ReplayFast.packedGroup 6 0x6741a5827b01420024092434b84a60d2a38ed413065632f20f7c25319d61c749f381ef06974c94669420382c23ff20f7cc8318e608e40f7816104a609ec1a58202994b338c07880e501d632946485367990232f2675d3e70066320c0238ceb183a051c9b394170d9a338c07880ef1922585c62e541787e614e429d972699d733acb8f8c9099d7320c02380330b6a16f429d853d05ce08ec67582df283a508403980cb01ea0fac62e8ce319c20534a0b542182ae334c2de85b505ce33ac16f81d30276008406a8141283a320c11d804700665084672814f0d9a559e2018ce2a84316d42dd96e4a83b03c46714ceb99a633ac06e80e901da038c5e38c5d17d602140e480d299d7320c11d956719a6320c02380330a7214eca0e86cd07e65084a368ceaa83b055c0a6941d18b95c9ea368c78ae3f055c8755367847608f4648936719d55c46258853b0a7a12e425f8ce516823382aedc1a92bb62fac07b82cb28ba30f40d590db18b9576e0de8ce8a8430fccba183fb27e75c6467053678c2a33b2999c38503da072c1bc51e5853a515a652ccbd17d62f1c640c0850159298eb828cbc92d701fc9e48ce291b306c45ee48c5a6661b9e0d581ad17b50ade025804f05c90ac60e581ec8443505411088c505ce3204158896b0a720adc3738ca5073a0e2c1b2876118661b144b5970518de14e430a82f7196e508453188d9214a5c42531d70512d6191c29c853b0c660ce409692c51ffa305462a81ab14c615ec52f519b8a7614fc12382308f134fcc02785b50b7a0e2c8cd93f28dcf0b9c57a971315f50ade15882b706922b4215bc8c50442320417b838684433204462896b0b6a19142de86470a7e14f415b9207044247949b386e70f120e5caed82df03a203340e9802d023604ac1c255db92d62c7c65b4789918a0adc9b385bd0b6a25ac11087890a7214fc46c837b196e2c7cb6c82df28ae25acb8f972ea7e7191cba051e5ad7e236a3c4cc8104422c8415b88c512d61e248f28365194947961bd8abb140e25ac2da85bd0c8e14e429d853f0c6654f453281e127e60ce4866821705be01c403a945703da47929f9c331258a4fcca2b97272b3703d4a5e53f38b6a16f429d853f05be08c4038807503da30cc999cc11036e2f7a3c4c5bd0b6a0adc9038c8104422c844b586470c6623144b78789067216b41c382a716ae4fc4503896b176205dc61947898b7a16d490386450c8e14ec29f853d219a0cc416f82dd072e03340e981d12665088629d853f0b7a16d415b822105be08c403a8071118a320418d95db2b364fcc18281ed0b7a16d415b82df043a32044b5853917ca31541a081ad0e922994b9a8a5e8443231464082b70636576cacd93f30f1208849b3c5792e351e2629d8a0514c605b45d742218636320446282b1056e576c1c482d52b360c6c4b5827b0b7a16b46468cb718fa501c11082a728fe4d9c216844d195603c4236878905e9576e9f981690636320446285bd0c8e0de41c2559b87160e12a16c03b0a7e14f4046810d00594fce18d8c81118a25ac6528c3319bb0d941c24af9abb6566c4c546e78b6a16f416e8b1f19b90ade15882b7190229cc29c8af50a762be215bc2b70562320457d853915ea172432a853b0a7e08d4462896b04f60dec4d88ac1060a32946468c7d07360d9411d8c33285a3054b838c5503962f9407193f30dce0bd2b83c19720f550b60e4879d18aa065c5fe541592d632ea640c8c512d650525d9c1d302352c7e29d853f12d3092c11848c592d6327a27bc6470a7214fc31996bf066a0cdc993970685630abc15882b7872a25ac65242b192d616f432385390a760ac415b8377285a088c5d98a0509ee508c14b956d176e2c7c32a85c9060a30cc5e0819b20f513de15b82b10c8e16f41bb9705285a088c29d8539176625ac55c84f7163e0df429d853904462ecc5db86552c3e2ae227bc20118dd0ade29d853f055e08d415b8c8106ca31fa15bc2af12d614ec462822312d20ada158c2af12d614eca1688c5044625a415882b7a8220e6c65242b192d6323429d853904462ecc4b582b705620bac55c9423176e19e46198cb509ee2ebaa16c53b0a7e0abc11a896b18f913de27b8690857717bc15d496b869a4cbc4b5803f0c8a14e429e9331285a5cc41a9807700c20f242818948a21716b4885574b8692274aba2d74518bd5d2622690faa68f4d1c203840519f54d1e9a38d08ae8f34042af8c86ae8b313c2af8c6aa96f172432a94b723d55d0e200840719c94f9e29d853f27cd50b60b285b50b5a50b24b5d32f0b6a16b44b58165285b43ac30d496ba85a25aaba0d4112a7950b62da85ad265e094c30d496ba85a191431984aa918b25ac11188c4ae7f0cb41a65411830e06248955235a46a140ca08573d88265ce28f1d1e32e7706740cc8bf8ae730954b6e54218a7214eca108ab4ae6f14e429f9702ae6b1b148f557338a0602d2b98c5b50a7214f403c82532c860f22b94c5390a76095cb9453dfa7be0f22b97c5390a762ad4a638ab8ae5b2f0c65e842f197d5ca6208859295f3173457d972915f15cae8e78894ae5348fc3475727977a314413f8c4cae4b303c5ee81b1185d478e8f18bfaae47091c89f572180d6019c180571f991a31bc13f8bc0ae3b0edc255513d883e44f2b8dc5b50b5a186ab8cc53b0a7a13341f6571782aa)))) (q (q (q (ReplayFast.packedGroup 6 0x241e585bb0b6a02dc230881b007e483c26d863b0c8a325c08080e5008612544ca8c4309aa341c4f289e30376142c4bf822124221ad24cac009092a265429c89e7079618ec322853f09aa278c25b8c0d28c208dc0fe821718ed136e1e5863b0c8a126c08584db194f317c4f14c978b7616d4230853913ce508c4f586550b9214ec4f4868b0fe21ecc9114c738c8a14e429e86332dfe0f22600c24b05bd1f0e07c94bc8afb00242be87c318e630046324c91816e3292600c5b50a7214f424a849f087630041e4807318ae02d414b94de98e72ef48f1849f18c91f0e2be80090f86324424f8009016e32446528c9719c216ec2da8461194e002424a8ce303362f345e58c7317a5338e0048495180a30346038c7388a231ca670cca5092a18ec32284d4994f2f240cd8c02994b16d42dd853b1879325e0048c91188202dc61f8451187e16ec00485b508c21254621863b0c8a13546248c73896e31ca648c0b7007e14ec64890fb192e01941f9840f2e02483c080810b18be31146828c25036e46d264bc5ad0b7614e429e8ca497d700fc32285390a7a01dc03a806100de058c5f583c8992316ec2da80b708ce16ec29c85ad0a7a102465247c3816e00242da85bb0a761f0c61ec46321f51f0e2be87c297d725243228633078612a40ad9475025d1f0e2dd80090b6a02dc2308bc70c7619145f58c3d0936127c26a8c450f8610b467980090a7214f41e484111a0a14e429d84b716fe2e042bd8d108f87191431d84d5192e33bc6788c910f86519264bccfd03761d6c374878b28ca341261ec00917d616ec2da80b708c22f1c29c853d187a325c20783c9085a31140dd8cf319fa03943ad86e90f1651c264bc6330c8a12a261ec63b0c8a002407c84950876135405a94230a4233e468584b718792fae07c8cf519fe33245f58c0d0066343424a843b1a0e02d40a7829d052e31dc64b823f21353246072934928c606a4a948c24978f14ec22690fb03dd15f605b80090b6a16ec29d8bc70afa118c87d81ef0c76324460e86450a7600242da85bb016e118c87d84df0d52329c66bcd0d19e612fc6124ca78b6a16ec05b84631a1a30940de8a45038a335a648c0090b7614e42d6853d19225c04652c4470791324605b80090b6a16ec29d846321f632440f7c1ef19fe114467a4c918012125429d90fb0c8a18ec26a8c5d18be31ca641c655269d31ce290910b1879317e9fb8c5f096e12e460f4c5f99e212fc6114c5d82aa520a61ec5b50a7216b45bf8b830b92195434587f10f6645ec2a2457d978e010c05b80090c7616d42dd86450a7214ec6348bfb0066118c63090fb01ca114c62f90e918ca125463184d5029e12dc5bf8b810a5a315c3498b830b9219548f587f10f6615142be91b88d5314e429e808708761aa4a464c1d809a04446754c018c8a14e429e863308224f7a5e3c009178e2fae24f8d0c978f00244b5c5bb093e02dc2da853b08c643ec0f7849b0c8a18ec29d90fb09aa043401f85390b5a14fc29e8d0519e612dc5c089232256552c1e48079082234442af8231191107be229845519dd00266738c5d03de300424b8ce52ace338c0f78c01192230f424b8ce5227e2fac0868ce119d2329c0048c1d009a4fc45e384e7235625aa004c1ef180244fc5f58ce908a631cc2da85bb08c633940868ca701c218ec322813109b2247427380430a7614fc3c987990dbe1bd48bc8135046e002411880bb043e320a648cce119da33949f98503009a07bc600803b021644ac03e8ce9035e338c6538c9101de139c3c987970dbe1c549e481e717d6066465253f399d233b467281af183a5c440838ce326cf100c8da4ce183de33846004ced8a3a33b29aec10702694b3602592cca5230a9c1c45183821644aa89fc04b285933860a8849719c9329e67481ef180200ec2da85bb0a7614f42589711096e3074670804d2a520fc4b87912a98e707bc600803b036606d460e8beb009a50ca0f7c1ef194d31766398c5c99d714fc29e80392d89334eb6c861a997b091c164913e994b51fc5e34c9187e6100c1fb93f319c92ece04080e901411b3e165945c869705848c141ef823a00cc32286470a7e14f49f38c83008e32940f78c91047633ac62e814d19a61b3c15782b517d6012c65e834b007203cc042802d1766034a1a5ccbd19d64f9c64181ef192208ec023941700662f1c1a59290997b07bc64893e7190600cc0238ca5047633ac62e814d19c6505c66986cf056a2fac15786d10f0a0744918844d08e91b3ea0b86d10dc616ec2d686cf04f60d2c6768cbd178e515c5f59449187a54cc1b2844124771a4c1c34ceb99ce31ce2908cec94c703e438ec1612b49178e07a90da869714e429f827b04fe4d7463941ef99d64f9c6418ca5282e469401981ef17d60d2c5e3807f0bc6317407e8cd30e3a028413d8ce72e6e55dc63982af0472080c0d481c90a3e593c60e8ce529ce1b8a38ec1610336569461e45e383de2fac1a58bc727ce320c6528047282e00cc0a68a63033a31cc11c86d10e2a079c66981a92bb606b460e923b18790d2e0f78beb04a64f9c6418ca5008e505c01985b50b7a14e429f8633264e03ec6398239197a0a5cad98301187a0abc1728083069631740a681ad0da21b8c05d434b82c207b498d838b0bc60e1a0f7d36719d6329438e81ef18ba053437691a5178e) (ReplayFast.packedGroup 6 0x125402085ad093631cc2dd844680830024094849500fe313c02095b3001205740948495093631cc216807f017e30145fc850717b206b435486e90dbe1e2c38881e700b211bc648845118051aa603f81ad001204a424d853b185e4d24ba48c028a0f0024094849b017e2c745fe40bf808256cc07d800902ba04a4207849b00fe00fc2da85bb0c8a191c05f804b010a44ac080811b21f25c640d4845f01a902fe02095b301f600240ae8129081e01fc01f80bf0d4a2f942838009025203ec01f840f0d4a0104ad98c328a0f04140d690f8817f01fc0a6804d00a202fc283810321f21b9c46c4507801204a424a849b18e610b403f8c1f17b6303c1fb8506808303ec29f8539264e00240ae8129081e00fc1958c9f163a010435240bf80121aa4094404180a2013c020804d00fe1ad40048129092a33cc65f8009025212541fb8c75184a322411c80be8d53125467e432b801204a424d8495181105760048129092a126c03f93fd02ba56cc0048129092a330a0aec0090252125424d8c4500fd04a60048c77134a04a40ae823d0e324f9c63d93e718da5c1463f415d82521c640ae9413065633321ecc0f70d9d05769f38c6c8253002463b849f0252301c03f94430e322654481800918ee33ec0779347190a310c0ae86a917990576094807f268e510c6038cfb01de1c644ca890300661b343768d0919e24ddc38a819d27324e4c0f38c23020206a491c41298e32002463b9347132a240c03f815107b210b424f8771177e241c3698129180612dc60641299206054448386cd0dda1b4c0a88129033a2f2425b8bd2825316d42d681290c360c6c0ae4bbf98ee00249a38719132a14f429c83d9085a127c3b88bbf079201dc039890300fe0544354947f015e008403e8c870066321436886d3187e2f7437184b10976519c60781a90279321e6018bf917b211446178c158dd21e2c23a4bbf920601fc0a88c87180a00cc369477180fe1ad4a3f942e87b3002463b807f0ee231dc00493470e3226541ec890300fe05445df8c15120e01743c5849f08ee301260ac009093e10ec6028c0308a251fc5ec4bbfa68e1c644ca890300fe0544019805d0f161b4c23b8c86920f00cc01a8031177e2ee2481d3e713d10f6603f83d9182a321c237878b02a216d42dd845f0a06240c483805c990f33bc25b8cfe990b065c6494c15801201fc3b8c0dd0d6a50bc042948c87b3054427387930ee2305407780ed0d6a33bc64a83d9197a5d1a60ac4e70f3230f4a268cee932b00244ca8c768e33002463b8c87190a01fc38c93470a7214f424f8cad19562f045fe80ef087600cc1e484091952012436986cd09761bb460a9391183a30ca649c1052881321e2de85390b5a14ec29f8237196e090c120823d191a31bc63e82172e0a322a642c00918ee32b403f80e700621c649a389951952012436984b71969265629c853d132931dea8a807e977f2efca148bc0989f03bc67e4507835a141a622cc45032e3022626c04d230530f6201846f233e139a617c1ad0eb5300603196dc97f706ac5e34beb82a205246114bcb89761b4a4f4c049008e321238cc15119591ad607791c88a0f114438c407f8012141c03f86b517d65c6c8758cae93cf05bc4e446b58a0e148435a407f80fe00244f389e8978f041c8da49e9ae522f924f3c6b50a0e148c00486b50a0e279c32286330a4212a24f3c0f50096104430a85390a7a0f2401f85bb0b7a191c2d6853f02b644fc24f917d088e515c128808528460a94016812b2665141e03f800917be141cb948c548a0f5c6c283942718a9141e6358c61080a2fec2838bbd01d65c6c4f3814f18aa2c7463149e793ce313465e8c4f008e31ac12080350d9a1bb44f49369185d27a607b86cf18b1141e283947e93cf5c6cb828c5692d70cc4a0346b580121ad44b549a58a7214f420897148d6b104435a499588125c5235ac5b50b5a1ad24b5c5b50b5a185a03fc07f178e002235ad7390c3915f6680845119ed136e0b7881880ff15f403f84da8a0f10ec63244db816e00242da85bb0a7630f42dd85b5016e118429c800909b6104429d8593016e16d42de82550496324c64282df056a269226dc0b70b6a16ec652846119ee14e429d850680ff15f405b80090b6a16ec29c853b0796136c630807f08c23404283c9e90af6279a05fc1472a8101fe1e5807f01be14e429e8411079202dc2da85bb08c22f2c21d8beb10364c1412a824b12d6325415a8c8680ff0f2c05b85070d6a02fc03f896a817f02dc1e586b50a0e14e429e8411079210b405f86e1234a028c4b5c5390a7a10441e485b50b7616f42308bcb0876206c5f589a518024c1235ac4112e71141e20882af2e12321c15a97391929136e1e5857d016e16d42dd846109b6002463283cb0a7214f44f386b50af210442838c8313d51ad629d89e90b6a16b4ba2919b0c35136e2dd83cb0b6a02dc230857d0012136c4b583cb132a1ad427489e28d6b2794686863b0b6a335c285850d044225fc0e486b4932b34341e5863b0c8a341426a84b713c525ae07c863b0b6a191424a843b016a508c4f5852109aa1ab44f289e324de088226dc0090afa16ec1e585b5016e118426d896b092a18ec32284d518ba329a4b5c5bb0b5a111c639896b1a19136e2dd83cb0b6a02dc2308009103600fc2d6920f09b626542238c72932b)) (q (ReplayFast.packedGroup 6 0xf401f865e8703088c8e643518bb2176c43b42d7860a117200cc88d05ae220a00ac37d070205bc43940138026006433286e70eba09ec9de806900d60d541c18039007e3f6c6b9842f1fbd004e00c86650c6e1d7413d93bd071209cc00a8013246651141bb40198032193c3ae86cd245d00663e493bd0dce00644a5893d0a1611ec1a888f7231e59bc413435180324ef44a587c9127a142c1a8861111aa1a8c995931e8d9b5abc1a8c5790f921d749de801906a224c44a5864f245e1fa43fa90890d9244a43f58927109e0e7406882e729c90d4601f803d0af2429c9de80190dce19ec1a8850b08f648544ac85310ca205bc47b86a30c221ff497988d486a300fc01e8579214e1d749de86e7003224cc49e86510af644ec49c891f06a2184436688ca8f9300ec01f848309d212aa3aed3bd0dce00643ae91cf0d722234441864f2276487443d926f10fa089491f88888ebb473c43f46e78dce177435c890e8dcf177432880190d9e13a437387e9239e4ef443b89170b9a1a2a373c019211215ac35146cf8ca200ec01f84a70a0a243448b926f0b921a2c48491390fe2120c48287bb0956089431789150f921352308c3112a890d4600c92f502de239a00cc01906a2246c2eec50323cd0d4600c972b00d201ac367896f0c22236c1a885dc8d9f0064367861111b51b3e00c86b912ba1944b9586cd860a573a35cc03d007e19842ac445d8a6246b20cac2011ab9006600c881500d200ec01c8015002600fc03588790dce065409d835310761174317863f0c7a1d74b5f84ab0a0a0e1428f88090ea2394a22ec84f220e45dc35c884710be193ca8f4019902a21e442086e7003220fc22e8847109e107c284847b10121b3428087a9231a1b3a41fc069002a140c282884f107e217c327958d108e04ec8bb401980d20054009801900d601b4333866910ae0fb4423835307a620240c6884f0d9a3c1243cc03b007e4e0c736862f0c7a1ba43ae45598baa1562417c62f095520560d4806900ce07b4417881503521b9c43c48d9837606dc74c48c79bae06e46d54879aa32473c1c3482f8a0a20ba40ac1a90dce20bc40a88c710f2141446a48798616193cb2082670e921d84b5b481583521b9c417801500d204ec03583550ca614140d48039002a004c0c583851e82078440a88270d363abc6b9941b1e0520be035806906a620bc0d4801502761d7430386ad007600fc25386e70d72148c1c28f411fca06cc757482f807600fc33296bf0c9212b23b8d4fd1b991b9e37392e10ebb00ec01f87198c5e18f425646e98a3a12aa373c38d007600fc37386370dd2192425546e98c7e14748a146e784e60054009818d06f11b3e955883a8d9b05dc0b6883a8d6b39146aa8ef08d53348471e81991c6108e647782d711ed05ce11c81728cb717242e888828c2355141a4831111fd177601c803d05ae25744178201013e356a2b5c9090a16243222ec03b007e13a425342d78cb61772168c04f0096170c2db82e4811f023c2ec808f0eba17541688ed9008e3a9c22e808f0baa43bc74f82d71a7610bc43c891104fe150c75586111dc111762ed808e85af023c2ed804328ae36da168ced3045f1024b36408f808636dc0238ea70eba30a4613808f01ee08bc16882d701961aa2117c0431b6e023c07b8071008e3a9c3ae82330ada15ac30d408f808636dc0238ea70eba30a461386b5011e0b140f9822d0eba011c753822f0ad630a40218db70d6a023c22e82470c3508be3ae80471d4e1ad461480431b6e023c61386990589023e06b80250046023c04890f1045e0faa35ac0431b6e011c753875d1852309c16882c905ae0b14354c5c528a2186a283c187063254f21d8c0e529410dc6340868507090576146927a825308748e640bf80b204a460880bf00120edc2dd85ad184203945ed947f088214846164129817e04a400483b70b7616b4220947f19fa03945f841298252057400483b70c8a18cc28f84aa86570a5c1c4412982ba02fc1b885ad0b7600241db80dd0656056c00483b70b76191c29c85ad0a7e18cc094812f0d6a4c9c19a82972496555a1b8c15d017e16f432383b114c6021c08690df06e2064a1d8c15d02b602fc06e863b0b6a16ec322853b0a7a0ec409485070d6a094c367846309b20fc462f86a90d9a039467d46cf80120edc2dd85ad092e13c42209473015d1b365f7852317ed1ad6a1a8be301ca3252354c05701ba07b40d48bc68a0f2f740728c40876316b42dd8009076e037405f832b8042492c057415d817e016463080e501e22f7c6288c8118ad04a601c853f0a7a4b3205fc0bf025203ac02c8c610a46340a094c63b0c8a136409480bf01be03ac02c85b50b7631846108bed19f60cac67f845f02b90cae0e58cd482bb015c06e807f244e3102094c0bf01d6016431d86470c8214ec29e863329220ec463080790b6a16b430b8521254232ba05fc059177a2f5c2908bce80ff12e408381b923690166a1780bf01de1ad46408cbe80830ea41ea40098b6a16b4020861b00125ca40ae807f0656053401980090252125420785390a76164c11b824b00b243ec4f485070da21aa41fb8cfc8d530024094849519e5141e0ae80090252125424d8c73085a1e14655847707ee32a20aec04100fe02fe07780ed192901662dd85b508be0024094853b09d242fa020c0090252) (ReplayFast.packedGroup 6 0x22ce00990ba915f004c96c43e580260f92456c0132989229e00994ce8d4b004c35248a3802649f2450c0132671122e009848a8d4f004c353489d8026483a44cc0132259225600991a2911b004c8a44889802644ca441c01322a921fe009912a90fb004c871487b8026435a3fcc0130ff100b6009802c80f7004c03d48798d0a063a43bc14b179521ce11187b890df17e4af5486da63e1eb43ed485f8026190c18c831704da4b623dcd1150f7244a21f3c5fb07ce459406885c305c20b9423282f905f60f7486481e9026e076a42bc5310cb20c143e8484f8e9e0d1a423c509238d1a4633c86908b3700d48d0427d8b3609f2420c5db286d0aa62ed82a89013195440443b180860ec241fc5b72db51dfe210940887eb17b43bf404187ea010241dc53d2d9d12262449648904f199494e48158cca4a2a19ac66506690cee332833a866f199419b408f808a023a408c1c312ed153e332854e901b19e47a848098cf24aca403c47b246d201633295268fd719e4a7f47c98cfa572a3d6c65327651b6e32992f28ad7004c20982552345028e9e491a90ad5001e0e092c4800b10bc00386db01460014006801687ab06f40a38103097e0f54a124773aa164872224c013078e121c8aa913301521122373c1ad1b691b5e0b7883c8dab054433a46cd9dae114476c46b988220f1c2c9465f942228241e98a0a8cb70bdca2b429fab62486c12a85fb0842117ca61840d2db90a3e14f828f058918661c3838906ce0ce633283388c2316348ec45dd810a522a2cec1ab02690f563728773017a00341ea456b836a079a2abc68506224be226fc0d10c120e2c92243e78026182433583e70aee1674b41822b2292122c09c84de8a83145428d8a4e89670ad47d543cd890e06321a8c30504710c76734819d1b190a8e0128029032508060a5813480db1d648c686c70fea13fc2cc868e80d70ebca484069802601348db403fa0a2364c2179044807b1764017c5f70b16185a00bc037085e0ff49264015a3ba461c84b40138026005c00a86b9115d005601e8013002e227418580150b92195492c85dd1019005e035803d007e005c0348873252623bc00a91eb0fea1b243f7876f0e961fa432a8531100e19e4017954506060d0c1a086730cea1b5c1ce814b0476101c25a82ef0da501ae00a80170c9e551418194f9079901a6175801500cf17448ea868e807b184400b4015802e18449de88f7002622e4131801512de1ae44ac90c10eaa19441a84039885e411a00bd3bd0072235432780172d5e00e49de868d11a900ee2ed90e4802f00e42bc831d119e005446d8013002e01ac2bd82a311a500e69de8015002601a4033806b00da0d5401d88c112de00f42bc831d12be08048f588950fd2176c85c87cd11fe00e4173971286ff11ec27f403da77a00544b78657002a4ef44b7933b0ce500e601c803d23d10c7601e803f214d00ee035806906aa0dfc035806d007615042ab803b007a00fc35d8ff8807700f401f856b214e15ac32b86790bf200ec01e86bb27ca45c47c88cb91cb624cc487831d212e1fbc3b787d3212212cc809456b80d601b435c85578b260e0e333969486ff4ef4009803d007e22e41bf89590baa0e0c2ab89630af2474a1bfc06b00d20d541bf43518ede4ef43de89632b260d421bfc6bb277a004c45c801700d608b47c0927312c50806009803d04f60bac10097211f090d46009801700d60a8e1168e9a84731964972416b84464452091c19b1e01006633290b2802b00543ef856a802b15ac00a80190d9a0a8a00cc01506a215ac09185d70026006432897210c31048e44682a30bb60b9ca1c951904da23548e188f6802b0d4400a888d0bb615ac1a88039007a048c47b826d0d9a0a9a091c56b0be60d4401d8039007a00fc131936126c64d948a78627060e1f6c3fd88d50ea64a4c3d68959104e05ac1ce839f0ce60bbc0cc81230cbd005600a865b0d7a0dfc2b582390d9b0b9c3d3914e8473175c2b585f3007200f41538f9d04b215e411c86cd102253c446646cd8ad60c1c9b042398ad60d4411c8651150a19ca32dc56b00265c841a88019002a21bc32c85d70c33453c3fe876f0ce61ef42bc88890bee18622eec177115915ae1a88013277a22e21a8c56b0d720d44009802f0bba201443688af101a47ac3fa86c90fe21dec04f86550b9e581cb89839f0b3e17c417982f103c610ccb4884348bbb17743ef88828bbb17cc1a885cf0cb515ae01d803d0ad619942ee837b216517762b5803f25260d442e780130bba227447785f30cb719543fb45dd807e4a4c1a885cf00261d749af88ae8ad717742b585f306a2173c3fb45dd8caa195c366456b86a2173c00988990cae1ae445791eb0d121fa44599089224217c445188ad2d12089445343518ad6196c1a885dd119221dc35c890f0b92004c45085f3007200f4a8088df04da0a9c17394528d9f4af4350465b8ad6004c01e803f06a24e2c32d88a1222e243a32dc03d007e0d449c5865b2a320dec367859b0b2a17249e588ee8d9f00e401f925700261b3c36a82630dcd196e01c803f24ae196c43d913910fd1d7613196ec8dcf228c89c88ac8dab5bb40098039007e228492b86d50be2228a367c8e3227223aa2b5c5d100261ae42ee88a1121e1b3c2f984e90ad652ba366c6b9119d0e0e2ea83828cbf15e46968d1c8707))) (q (q (ReplayFast.packedGroup 6 0x11c0218dac97c7013c123807a97bf053c8064bdd92be395a36ec3fd0db92f6e0a681471d15247e025891e86670934129833297b32f6407380ef1add2f666a580eb1e752f5e5eb8bd901d603946894bd99aa6037c6e84bd781ce03bc0708d18979f3a4c0de8f74979705247114bc9a69a37246f44bbf849a094c19c4bb39c82389c0d88da6963b3afc78781b71bf52c0e32788b0954705345514acb84ea484c16f4ab581c63742559c3f720e12ac6028840900f521de0228876955706d40d88ee09547053c0a38e94953305240a88e288eef17648bf475b8f964c5c9b844458b5a16ec222404188a21d6c3bb8040951f074c9624a859f7208fc7c54a839506090c11d8fa095073e6411e8fbc94db05bc4e84a6385922846123822c941f4adc01649a58686052c33a4751813e4c22354c7510d5123660cc81971a5d231e45688d9035606bc6db48ad915a236446348ad9b7a39ec0de8ef287ab0fdc22783d48c9341fc229844f1c2100161fe80048247048c6b8432986220ca41e3d3bd13a10ca618889a513a6206419487e92112453c35191210d4226842f88205138e22b493a9165139214644bd4329941e0c4432486370a0647ac4e685df078e0ca2507c311212e27124f4c3bf0059269635d863f22d926662c38204932b2224892497788f6143427d496f84d2259e29c85e10b89258e24184eb09552586086931292bf053c0a88e3a8127023404982e092bb101c0a886d292b31544a66946892af05448d3494b822254ba4a4c3070cae53ba4a3d18f2b5123660d688d8927b092c0fb49399c663ba40ce8d42926f3d8c73781971e3907d60fa8230926704c48f881ab03623712498caf9146d24ae20c90c2916754ac45949278336066471f491f81ee01ea48dc91b1a4e03bc68d491b81d6039c72049179b3e3ca40cd8e74922b39e40cb8f7e92275164289851b13c92446285850f13c523be4778f4e921f3624732819d1eb10ade2d985ab056d243601b80350062357a484d0c703ed241674381b11b8d240e1118aca91ff0c14581488189f2107427d89c502da28a23c7caab277a2acc47f8a8311021e3c55a890512062a3a482caab0f1e2ad44848aa3120a1a8455892d30fae2a62482c7fb120a05a45558503226a1e3c55a953b29ea2a62484caab277a2acc48281690f1e2ad428590c486fb1994188837d2971241648293bd1565241e2cc862509f124163c78ab5155624145478503120e283c28993d11331241e4828a8f0a061e3c55a8aab11fe2a0c440838b14da582489b953b153124163c78ab5155623fc54188811207173c4818a0f07164c8453649038f1e2ad428991230d4523fe3c7816f156923beb718e5c91c715e498f48858f46557a440d3bd11020d341c48fd89103266447f878f156a220444288e31566193ca8e839d073e078c0768aab24da546c33988ef0ce923fe3c78ab502de2a0a3c7c6bb0f1d23de8778338909f04cc1a1455b855e156c111912f1bca48c406d80d91df6008403780f502763cdc0d58ea88f1f1e3c5419273156245644278a0f07221e1c536484fa6fe26623c7d17514da1a744278a99237a1e3c555484fa2ea29b442787eb141d213e9398ab104464ee455191150266213c3df478f95462ad435d860508f649cc3598ab1071e17bc1118a0f0a1a04cc3c7834707961d24912913523622a3a477c40711d7090c36948e78c9612941db800891c71af49ee48df860a19f423d81330fa21d2498043198632061c1b948db8ca25ab239cd0ef095e433239bc25104ae0ce238fd15b0fd112be2c3949481770cb43ce400b81c61ce439b871f0dbe12bc00580ba91ab09a4a0c48d386ee4e7c3238319115d1b76a43842f0db92346126833486b718ac1ad48cfa3ea50fcafe48b1883a4f6490e47b182ee56bc8c6806d0fea1ec2058d46b0161221e2b490cc90ab174c395877b013e42f2410c67d2a4910ee0188035006e00cc7268d1d0876392a3abc5cf0ead1fae1c791588f9b07a40f5807a8eaf00c401b9308850f0a1c9de896086470e2c1f34287806200d401988cf12560c8c44385d11042193c34587f10fe61cac385828704b622c44a393d72272069449b896702da3d8442a46b98d1e4414ace46238cae4d6a191c323040a15244ab835911a2188c4898947119e24ac95a87e90f3e567491489368c470c8c102854912ae0d644688657119e24ac2e7868b0fe21dec46943598bc209b41bd956d042642a4aad4323919e24ac46a88b10bea098c2a489570646234435c86230c4e0d643ab90a90fd6244a35cc54912ae2354458832311a2084c2f088cf125617d401b8009006200d435c87e926c6259c34186bb0bf218747ca96d51ac51ae62a4895725264b0434585cf0b221ae44894323806a00cc32b87cd060e0c8a46ac8d5040a233c4958947083e2084018803302ee0694382870d0f3e1fd427f87b18c4a1a322a4c5c923d61ec42a448d5919e24ac018803311aa23441bd952d062255b4afa885502d2259c76e87fb0e0e20840f0819e91ab00d432b92b50fde1d0c9ad48d3806200dcac048cf806200dc46989130b9e233c4a348d3806a00dca5b916312ad152601a80370caa1522467c41d0d1e449c21a48cd81d208ec8d98bb2919708cc11a807900560faa009c0131899232600994328f13004c3c448c18026504245cc0131291) (ReplayFast.packedGroup 6 0x186a625c5d9189539de203840320f9382e7058f1e9cdf39bc604cc091d0139d60dc8e8e9cdf06ac76740b181f60a340584e6d91064a7c0164e6b8972399e08191b48e8b1d143454e5582963a2a725c28d28ad392693789e69c83107c9ed4e3f845e4d4c85f4e398c7a129271bc3fb20d138d60b78b2c9c6729c43678ab69c63193c96b4e2f8b660b7a714d3150ce5389e32886729c47598488c869e9c3b19942544e15a76a186a709d5290ee109ae135802c9c23061caad8209115d1e8620f87a10fad37a64c2857b130d37862ed914c9bb716c42db861c9bb305bc51a42898bf60a2490d4dd7a8ae02cc045846298cf0d245a64bd1988e319c0cc8bd09b473cb46d1819b1cf1374613485fd05be0a9c30d81f129260cf4b2b90cc9b2739bc78e819b1b25373e8ef914e935b19ac4d64d2b9a56391c6ab819b1de534ae6e78e37033234aa6e7c19d032e351a666c11b2dae33341bc4dcd8bf254c26e4cedf2b9a3ca26e3c22f26a643ea6dfce7d1b7e06c47724dbd8826186a6dccdbb056a3aa26d6d69f176136ae209861e97730d245ab4461803a006c025804d031a2ee4462880a85130a242304da998f20e226d3c2f905f601ea680c38718f30bf417f807a920f1a3c483868c98d717ecac7845e83b7076c1b281d4818f17f406392e898974e0430d4c2b8bb2584a613d1370d1a1fa484487d697ab105c861418180120edc63c8c6b1a022f546258181185530166138e5a859b0dc46028384858f0b3416385769ab755cc6ad8edf0362386a6d0c1bb1b9d365e7398d9703363c82091c1231ca133a64f6816f138d028e04180a2984f06746bf490599d23942463c1971ca922b646388ad120a06cc6134d2988424822685c24115060cf47c2459d820e167262dcd2918b52166434962710b1340e6818d0b2ce9367e4c5816f12f5217e323885e800b03ac00240a381de028a68dd12f1a35339e0c38ce697bb05345ee48c782d2231a6c7c67d2be1362e04a81928b3b05242ce45418a1e1502225c14708952a660a68a9892b309444ac4d6f8bf64892464c04b1191122621384888cc7174c33146a786da1a9a000c14b0001358e32b97069abf14e4b66401781d6005a27bc04d09ed357632b907a9a53336c0d78c3a9817302c6948c669ab706cc0da8db49ab335240c74ca5a8d632926aac1db2a9204440164d5381da03bc7e74d4b8b7616d42314d498d0a4b72652cca5219d350e21094ac9a7f170c0fb888c89b7136c4194d2f86922a22488cd2f1222279428a89ee9a5f27dc4fe850913d90b661db800905b20b4c21e4d0f9a1a347468793a69a5b51fcb7994569a53065c6234211842231d2677c0ff19dd349e7318f57032e3c5a692cf291cea065c7bc4d1d9b3e3ca40cc8f789a374dbc11a83130669335668d8cd5035e06cc7424d1b9de23a5c0dc8f789a3334f469981b91aad33ae6758ef51d3a06e47bf4ceb99d606ac0d78ee29a273dec6d081991e5533c6678906a9a1706d40d98dba99af335c79f46498c92385483f4d0981ca03c46f545e58bca4eb2682c5030a552aae5558dd89a073a747bf81bd1bb533fe5fa921f21e933de07480eb1fa11ac667b86b0863b0c747ae416599fe059419b4cff866e48f419d4bc98396309246ccd5911b22f2471c4cf9871e2d4c67bc6b30c7e4bfa67acb93083e2eb2678c4551c2533ae74481b31e59324e6498199032e347a5e7cf2b1cee066c6d04bb397662f3c0ce8cea99df501403d4cedad923d72675cd3903623462674c19d1ae1339e0c483170059329e6538f5e90ff02a443f8ca499cb065c78d4ca58bce0a442e248c5918a5c925e4c19d1a912ad65e48ab491ab23549b782a697eb0b2c87a40d580420352499c2972aad1ad65fa86b48dcf329449986e723e1338e73b8f7b032e3caa259c4b31f8d3386aea838699af39440cb8f0099ab3ca40d58ede985f06344468c2e994f363c0ce8e6a8853515c3028463270e10a40594aab9556329c6dc4bbb9eae361c0cc8f1683eb43340fa833884af095c9bd4a0f97763d6a4f4c27901ad0ed644489e907690c666638319141d333613c802c99870d941c34c858d06046464295a290ff191c322887e97ff2ffc62b4cab914e0cda654ccc700592d2630296fd1691329e0d98e1c994b24cc7424c979caa06746bb4c95853239225fad1f71c6a0664694457d8afa2fd2649cd3f033a38ba5ddcd8b033a399a5dcd1e3177a5cec5dc81971775247e12a891e896712cc70440ab815202aca564c9186620a9a643c08707990aae870930f07090a6e2d685bd05550a36146829b0b8932161c7818c97b70e3c0ed4bcb97962f6a640c40b07dd31ee20783c898ef52040ed4c758cc24e72639c5b12b8d0ed601688830769313ea478661043131360ac9480988b012402380431bc130fe0198037006234925eccbd9187d2f6e5ed8e3a988308dc1198a8296930fb45a44bd981da2f6261fcbd901e203a46a94c2588ca102c6124c2f811a118a5e7cbcf1ba121fe08d887e981f303c0d581af1db130b61228c29a7d20cf25fcc04517f1309e0da8da8984b1814610c463183f119421383ec981f3c9c0d98e8297fb01145fe4c0d88aa3fea5e4c0ed17912ad655a8bc8981306ac0d98f1e980f3af40d78e7c979705345e54c0586c2192a55ac0f11569300e1d6802c97fb01240238ea297f3)) (q (ReplayFast.packedGroup 6 0x3e1431b96ef019a55d463984af06790c9625e826d0d0a0624564822116e22c6c5ce96c70fde1dbc1928af107160bdc8cb95092d0a4c7ca3f957518e615e4614432596e210642fa8b1b2d8e1fbc3b7931f0af2176c3fa86c90e861fc43bd86570b9e0e7c1ce82e7064a10d41db87c0864b02640ce8325054d1f062ed93e91756186ca6385f70f812b260c484bd0d0a2a043c495092aea0e2cb4282f7232e51fc3c486852a1231cc19e8c2d0b0e3e12544c5151fe12a06224894796222b8c49fc6572c1112f65ad8b8d16162df484b86570fde1fa4b04874b21122b741c5893f261e0c0c3519301097a4d4249fcb8d1616195cb048add07161e245ad90970fde1dbc136868503120bdc2ed91972a125a1498f947f2aea15e461682a6920711ec35c926d11622d8247fc79d21c201bcb0548f1924624fc61389448f832e245d78bad0eff1454a57472d81d64672393c25d2b0e1c9c34bc79f21721f9a2ebc72d2bd101ae03584648acb1f04af444fb8bae1af434b44c18be21302133d3bd04cd13060bb841f0a1e2cea246ca9f2bd22d82133c267091a13ec2b2826716ae1304aac8b2d16862d2c23d850b23261b1c4008b4316961cf628586a2898313ec2b28b5704ce2b3c5a18b4b08f6142c26092f10ff644d48c98b2d0a061cf2260cb4b0a1611ec30092f10ffa1fec3c6913523262cb428191f3244a0f2c26084e10a4e072c82c456584ce1dfc246c60507061aeca3b848d0396118c232806b1d31123635d947720e6159424686050a5a13c42798c25092e51fc0e886a9070e3404a98477f89f61dfa2dfc5fb2dde51fc2df484784462ada3f0d479054d1dfe0b78bb88e7b35bc85f877689f713ec35d864f0d1a1fbc3fa876f0d92548a2b2c6bb24e645642928bc90a5512363028683270e140c3bf922520e6033c6a183b7077e42fc00486670e7a072c0e88527091a126c4538eaa89f713ec1a482670bf6159456880d12ab2427c59785cf0c9e1ec634587338fde58543fa456589f60d2413385fb0c9e4c2c3f787f50ede1b24af192a70bb62a2227dc2670bf605bc27d80d1213e0f4227dc64f09f6582456344fba4da582456443d18c9e23c2133c7e10d764e0c939826707a22d0c59c8acf040a17b41e982230aca3e743db43d187a22ba43c38ba287a333d43c38f3a84cf1aec8ac969524e64e0c2fc84fb04ce2b1c1028b310bea088c327961f14fe176c1e88b252a8e45c417390cb0af21ccc7da8455267d0f46327961f14fe088c317909707a21fc43f78b3f0f762c1c2b195171601099e32787b10f0e2b8c0bb82668f632e643d88ae689f71aecb4a862f24e64e0c2fc84fb096a0814423959d0bda0f4c3d286c70f761fcc2b2918523d6240c2bc963e908f2b1442391711e564c2a27dc4b51592081459983d30c9e587c27d933f150223fc2bc857b25822d1a423cac5164617bc394909714fa0f443f887ef0bb62cd43dd8b0715fe47b225ac64f09691f863f088471f422e9a423d69f128e2d0cb398b38816f0f4c299847b2322211c7bf87a5016e09643dd8e3b05c9251eb4f81772332251c5c185f1083e2cee8c796b51a39251e8cc89468fc30d2459d906924de411a1add217175e15e41e9933e80db05dcb60806d0fc244141ad4b4589e614ba59dcb4d168a3f3c59d506b96a254341025069967a2ccc224c5152051082e2ef925d04161122823cc27166141162e88750a0532b348554ffb82de2b8279dcaef1e762b7a67acb9319ea2eb457b847b02ee142497e42678616099a7fcd0e707dd12d618584b529c13f3eace8fbd8d8e1fcc9854ec3a05a40a425c8ec29f574f840fa4aff8af22bfa7d0cb9516ae2ec479dcf3b0f524634adb4f9da26a56745a54f3b8a123cea2d2d1dd15e111262f38448896b169497684b50e920d0a7ccc5ef0e513e3e36d87a29f0b0bdc8cb96852a1251fc8668c72901b495c85f8d6e8b4f1984a4a435b86b656aa1afc17729e60d7a29ac47b0a1220348c844fb8446462c88a435f8d161fa43cf817709fa13ec2d3862b06bd11f629a847d0fa53e06b74956c901b1b1cb1245a38cae1a2c40687e90b46567a7bfc41f222256727bdc485253d3d8e3c4850707165a3466382d111113d8607294d726913d7e85b91929eb740e476584b920811ca6af48729257d3d460fc85de9e7705dcab54f3788f659ba795c5792c8939f631d8e7c9e4f138c25c87229e3f358c1cf4e3b843a4452649cc931c753c1605a90cf087210f42ec808b08813bee01585d5041a17142ef842a92cf523c10c860b12cd3b9613996589dc3193c76fc47b11613b76046909e9db308ac4464ed3860a5592755c3851a4d33967348ce51eb93a9e35a86930d5134769ff869e9273347424b8d2a924f24e44938d51032e348a751c385070e0c4c1048338922b24547964e3b9c7635340cd8ee49d3f3d746728e691d3b125c81e4c7798ee0762062d0ff01893a662d885b70c2d16fe2df84629b033c4472e819b1b013a569f6916e9d1f35cc729819b1e053a26abc91949a17342c7c7823f1f790aae1558c9119c13a0e77381b91d1939be7378f649d0339d47744e4395322a8c72146338c661914b8e80089a17090c685444580120edc2224d21806600c46904e7d8c66191c32288e6842308bc1088ab09cf716442c7807a82374e7c1b58279023600b273cc5b10b6e) (q (ReplayFast.packedGroup 6 0x44d4af48b9f16d213e428184790c4a49722a9d19906222e0c54e844908fb54f40b48b8308f64664b0c444988f6598456f91d704b60bac3ff87fb10061cac89a86c9074213e42cc8285033258da19fd19924fe55b41c581692cc21a7c3fd913529ea5984ab681692c6e2e0a192c0cd0cfa099c04d83110cca0c94110833f0892107c7e78aa9128a17443da87f10fde1fa43f9877b0ede1e7c385847d15d6141ca96953d02d213fc23c8625102a154c5b585032d1a222433686752b32138419893848aa7027c98481a5076e0474374871888fb1cac12d82eb2bd2430c9648b6b1ea22e82224c22106222a7c5c287b508f61fa43cf84492a7a05a422ec37f2abe105cb468b6088932a7c3da87f10e562b8412d82eb091a4b240fc85df17221954b0f433fa4fe0dec1ac956d0716073c0b4833f083e11244a1894117422bac32a91eb0bea1fbc3f486910e961dbc3cf826504c213fc315847f09021afc3c988db0cea26942c184e68893142435c903b0b9e17242818b74867f08845c28b9108f6172432a91eb12061fa440485e70a061e7c81d8ec706fe12fc19f841720563e9c892856d1ff10c96066826701360c440d48c2705ba49bc54a87b50fde1fa43a5876f0f3e5bec56d953d02d2193c192859f09fe18ac24084318cea10c43394325984e49bc16e845d15290b76613927f06b20e2c9378adb222e2dfa066c09b04ce03345d8832517162e6c89487fd10061d2c3b786c9089209cc1c585fd08fa17641ce95e305ce189cb2682dc88fb0c44a9e838b155a46645b79533013e3652224caad0fbe2bba192c26d24fe0dec1ac956d071607140c48aef2cc22e2c5cd894f23322ea443988c1175a176c2fb865121ca38a4711857909c20c9420cc5db2ab610ac9b783af0ae10336133809b06221a14066822108922e345ce8955155e1ed432787f10fde1dbc23e8af104e6141c1c5952d2a7a17f40b4818908322dc4b46850311123bec33a8bab0f7a13845d7959904560cc49c2883e88331ed43f9870b0fde1dbc3f887bb0e561dec32785d10cca106404f8435034a0edc08e85a31756198c2ea85532dbe2eba2d1c3b712aa5ae45d786750ce613842a184ab0502220c17393a288fb1cac2e8867905d6096cad095e9050602645b881f90bb2140c2ef844717aa2eaa224c359171a2e745d591eb0fe21fbc3fa87bb0ede1b242ed96b91c4e0e745d7857905ce52a2192c5030a4d03360668325089217c4550845d8c9e581a192cb7d152e5bec3da864f0fde1fa43fa874b0ede42243648325124a0e7433a86a305e60bc42728f26864b2a5c08fc64f0ba21a22066c09b04ce49fc1ac838b019a17c422496a3172d033656e9117170d026e133809b0cfa047c1c48239019a2e9c5908b9508f60c141a68653193a490cace40cd88fa466425e8389153a1f7c0668ade8473047c1c4826701360c9411c8a79161e2c542e886b884730c9432b92b50fde1fa43a1879f08ba56744788aa9060a587c11c8aeb17420e2cae992331abe339a22ec657153e2e142e8847b0b46587c0b495d315c10c96613832514ea2c243da847b0a161c7a192cc270cae4ad493687ef0fd21fcc3fa8921123a2a543a1876f0f3e1c2c36485d1060a581c78f859f0649047e133811f08b911f658996731619117604d867d08fa2e9c5908b9508f6176c182959d0f4611745198bb488fb026c8cc81fb83f62c4c23e8b0c83f7026c8cc81fb097b107c18286a3166e1ff43fd8743226a13e43128321032e53d223ec41f08f654dc89441fb8136466433e8b8308f61a8c3fe87fb259e1b6a08fc2670136047c0fd8b0f1f9e2c520fdc1a90cae4ad43f787e90e861d2c3b7879f03f65674184c309060a4c7c33a8431880e0d6e8da8342864b13fc315931f21220c7c19084070482048436981e5034603a41d241fba56a1fbc3b787430cae19f45c2847b263e15e4182935b08ba07e463a8b90823f099c04d8c27023e49bc584411f84ce026c6138657256a49b43f787e90ede42242ed931f229e15e4b318ada8137026c1c4811f155a2ec43ef80cd15dd047e08f8b8d16362e7455781fb15e20e2c7b1834d279a560c5b841fba14a1fc439595e9240a2dc40fd8baa823f047c2f8832514ee2c442e8877e864b17c432b81292252581c5504129adce1fea08fca972df62b74066c38b018f0d347ec409b81362c645d88b8b1736466489487ff0ffa200c3dd876f0d92031c5b7931f0af2485c5d496b92ce22eb2063cbb122521ff43a585db018e2bbc1c581292d09031e89487fd0ede4c7c2bc841910061b243ff877d073a0b9c06394a91759031e2f883d30f720ad422c409b8136031c0668b9d03f62eac08f91ea83f732841ad411f96361fbc3fa876f0d924c7c08f85791756531cb388bae819b09b434280cd0f12141c1c582f70bfa542441d9685240e590c212802d0af208ac1a68a8916222e6432b9430819b2b34066411f91c6485a066d129229e2b8a063c09b12522e345858657127e2b743c4850707160bdc2fe96852c8626542bc822b28622e2204dc679097a031c5b8895312a22c6c5ce85cf08325b1c32b83050fe21fbc6ae847d0ef61d0c3b78121023e4d6c0fc9091263e138c2bc824118ea2eac2a181fb086210d49cd809b0d7d031e1368325097a1a1454085db05ee17f43c4838b2a7a031c8ca85c505ba) (ReplayFast.packedGroup 6 0x4a6094834d04cb3f9c1328388861b05ac00882670d0a17ec98587f50d920c32187c46321ca4542186c221069a3f9c80883890bb654c417396d5074a35fc0ef819d0a5a125c72d4261adc25b1a0b5c2610022099c0fd816b02520b5e937864f0d1a58243f48ae721121a82094c1fb0bf604a455e8b170c9e54743678689073a15e42e395e0825307ec83982d702520c3c32388c1261d0b5e0fd90730bf61a1409485d923ea35bc406830f019e074429e85bd11a65244056861a8253195c16b81290d410b5e5b6877315d907ee1c5953f223a137c1c482f9212648ca0b5c26700220984110830f061a17ec16b816b1582193cb0f81fb14f10c960b488b082d74ad43f7865708f619e40b58305257505ae5bc841d02d50c3e2fd91f5101a4514a2b430d844241cc33c86850cda2ebc5788b1b0c9e531c182961f1756559455785d50cc211e442f864a84c30044133907304c2141c26f83099db24592130c26700220d34300844d04c20b5c327826507121a343f787f50ede1b24b0488a5115219cc33a839d1fbe0b761cf824326b10b5e58a8aeb0cae587c3468aa90fde1fd4142c5db2c29099630085db07a109861a6907304c20e247f28fe30a4214747a08fe1097212dc7578fdd0f3a0f8c72981971e06061c0c481cf1951098630081fb8bb607ea12fc2e71cf107ee3278733261505ae23d86790cae0c1495a85990fde1fd436387d30d920dfc2cb8f1e8023099c05b8010819b193cb0f40b7871e026e35d91588023099c04d80cd002205ac283838b03f62e9c5ca897308f6107c2848265062249fca9e8abb02d2062428087a50f661eec2fe80b716f620ec8b8802d0af246145db85872b3209845da40b78bfa2e9c23d8b950a12107c28087a90e1a1e94395877b0f460c6c4b8896d0cfa027c2e98b2b260e237405b81a508d6078c5db93bf176a14c4328841b0fa60c3c18681270dd61bc435f917904be07f4850426587161e2419282730d0a2dec1328abb0712575404f92da84cb5a1417b91972a1251fc7c28c732c620cf211cc2d7176907ee133816b002203340fd83112a7a05a411c8583170508e60b58267019a004411c81fa84c307e42e686510a8d08e6188953d02d2466423d8e41062211f20fdc011019a46640fd826682d70044066809b04ce098411c8ba7172a56745ca8afb0a12107c23d867d0f4a1eec0b58abb0aa6430c5bd8bb5277e2edc8c28579242d05ae3d287bb0f662bec4b98b95044209b41bd83592ada176c5da818902d62edc2fb90e504ca176c5bd94470e2e106211cd661233208e45c18ae905ba2a9c14285cd221a2e7c23c9263277e19b216ec41f2ada05a427e86c710024bc211cd661233254e4b308f810471098600880cd04c22e9c5ca959d0f46142423d8b210cfa0d3465986da84c30044066826117062c4c8cc84bc850b096c20f867d221a18a41a787d684cb17dc01e954705fa31e43e68b4484c30334008809b2cc24664a9c847b0cfa2c3456f92f10ffa1fec3a591cd0446215c5c993bf171d08e62248a9c8023033404d8267002208e4130826526160c44a9e8b85071649fc2fe8169083e1fbc3f487f30ede1e7c38584ff0c4a0a14ac99170850b2aa40b48b6b210e0a0e0ef95bd0a590996188953d02d20e2c93f87891f9e099436387f30611099623d845c84c3099c9378c27062254f41c5927f152a416c2819533216a2d62008c0cd0136099c141866505ba0a1420f801104c22bac55485f504b617443da86910fe22e843958d8f215a2e92130cfcf050900461338285083e06a493f837b06b255b40b481c5088e250c4a08aeb174214c42e491eb0fe21fbc3f487c90e961e7c132826109fe18ac23f848100221bec1a1940f1eb9111e2849040850b2e1429a8a9f0f6a2b845c28535153e096c17585d10fe21fbc395876f050a123404c864f0bb2111cac98e98888f140c22345a38bde4afa29ad27f06f60d64ab68b91039e19548f587ef0ede56f47ad43098f6a2a7a16ed26f184e2b6c16e96fb15290a0e066809b0b460a0c58a865703524c2c3f787430e961dbc184428385063f3c58742838a6a2b842e58a9f0ba24294175825b0fe21cac2468283240a07e42ef8b908b9711ec2ed92b50fde1dbc98f85790b962d842818e990c3e40f414b84468b974ad43fa86c90fd21e7c2e7955f060a3c7a2d1c0cd24de309c584893f15b516663f986572596165c3e3456d8bb2111a19fc3050b9e3572192c2b307123d8a159c2f70bfa551a04dc2670d0a026c18880cd064a0cfc1108ba7172a25cc23d8509083e0acc55d856d15f609cc283838b2a7a05a40c485010f461ea43b786c90b322dec2fe85d9107600b477d8bb50ca2578a2cccb95174e142423d841f0a021ea438687a30ede1e943bd897112da19f4332831b1656174c04f930711ba0694235843503c60edc2fe80b7176e12bc5da85310ca219cc3e98585061e4a5205bc5090cfa17b405b456d972a107c284847b0cfa154c5bd856d0f4a1eec8618bb5242e15e48c28ca1176d15b6ace8b948aa7175c8c942b3972a107c284847b24fe0dec1ac956d071607445da816915f614043d486c70d92142433e8e01207617d42818b7b0b960acc1ce433f8622466419f85532ce62a9c2b68ae92a7a05a42c1d4e323321a8a2b6c5f1083e19f434f87ff0ffa1fec39590c30ede)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x131a374ccf1089e114c70746b99546390c0a58e2088031ba435c9077080241823e0c483105e45da3dcc7970da2139c02380431bc51ece3d98f7107fe3da23d9c40307fa3daa374c4030dd11e9678388c71e891e263bf85370f12010c369850107fe3fd23c4cd151b4a06746e5477f97ba257c7a34767846a08cc011807101ad1d968da86d3008e3a822e5c5cb1ea91cce0a88e548b1f3d542c78f148e3f00ac01383eb00ee04ba38bd1770cd659e41f5807721c1165e2cb8e8c8e1b08bc26b467d810e19f2378c909054d1ba61fe840520c91b6e1fc83ff20bd1afe9b790fd22351ae61ff840720c51a461ff90208aab15547aa467da72a228409c81928ce33d3c78881971cb918a68d791208baf175c71e814f1ea917d620183fd2045177e02380431bbd175e0a8814d1cc1172eb108f148b4b389473f819b1a6d1666a1e8c568b2f38940ce8d368b1f06646c245839b063c4c0cc8f528acb094410a45559cc206746c2444988923c0a2a9d3e50021151e3ce849709b1012602480431be1150e23985348a6f3d1c72b819d1af114d66208fed1fd6257c280c4030da512f602380431bb91236274915e88fb3c0c72981971e8110e681b84bb1d91057607d815d087111e60cd8e6288d733e4133445d9cb63c3c0cd8d7e889306646b94307860e4f049be4447a302422c8a7441b8046164c03980ae883347741f1d18726150f460b78b3c86ff05bc567434fab9217ec13691451182111414b9654867b193c338406780ce2aba187c5a516990c3672c8f49033a35ea184d6a70a16143c56d4011a77a004217dcaaf15e22ebc7cc8b70850735a477e81991e710a066b994fb1e8107d635a836523f1004601d8011033f099c0bac38f02d71aeca3b4129a4062aec5d88bb716f62bec20e85d30a66096c2f78564807f453c88091c08077099c008803b007e0c443329073025205c4141828105f605d4184850701a2447426f82f92a7a05ac8b28465213e0b9c30a821d02d2109c446822b03e20fb42aa807718ee43ac0ef81f5023a0c340cf8b7724922dca0cfc09f033e1c2c3b3839c861b2a9c556850b166d0c265748a7115ae2bbc04f850b1b290bee8398ba715762dec5d8809f083a0bec57d850701a2447426f953d02d6459484f861502d222341bf822b03e21e8c5db87470ede55ea17dc2af05d635b4abf8d74850341cc094828307160a040ba8ae915ae2bbc16bc50b08f63d7c35142838a0654ea0bac5f30fbe05d45564281871641cc0948afb1576088495387650e5657a416b8b7a82eb2a9c8468a9082e317eca2b91f51bad019e04f8b70807f00ec0088267007e019c839812902d605c40ba828124de2b94327951b2e265484713428194d6193c3da951d0fde0e7c3b7828282eb453cb7d87fb2e6a1e3a0b8c5fb0a720b3c2ea93bf0b22163c8ed830f2b0a247c60f4067807e0044133806702d7034426f916508ca437474c4067802205ac01d403f84ce00ec18880110d0a41cc09481710f12141c1c580d1223a137caac82fb0fca54f48b2846505ce05a420b8427111a08ac33683ed217e205403b847918ee14840ba8067007e2a320b8c267002200ec0b8907302520a049378731114a22a4534864f2a36547433a8673073a0e7c203824305e6078c3694281a0e604a42fd828114d62b8c455864f0f6a54741ce85d10d121fbc3f482f305e20e7c3a5876f2112078c33a8f270d450a062f9914f0ffa200c3b786c90c9e578c2e387f6825355b4460812882e3099c01d83110cca0044110907302d6141c068911d09be54f48b284650c2a05a420b888d079608ac0f8866d26e6205423c817102eb4f649854171975e5bd45d5416b84ce088483981290cf219940b58aeb117e230c5788a7308f6193c3da82d70ba21fc43f787e915b21dec395876f0f3e14dc04f955f0cea19cc98495c302ea05c42728579076e0a04a4a8af485030ee42c285430d7e5264140416b84ce08848398129062205ac18480cd0bf60884554930b08f6193c3f787e90fea0b5c3b7879f0d922a4caf1955f0b6649c2184c267044241cc09480cd0bf60884226826715524c2c449889708f6193c3f787e90fea0b5c3b7879f0d92375c54986752bc60e741cf92152abe138c27284b9213e0bbc17681992372074c69c416b819a2aba094c5fb0d0a09b41bd956d0bb64514708403b82520044133803b02d50a163b786c9061900ee2fd830900762c4c57486530fbe453c55387fd050a200a01dc5fb069a0d3c8a787df00761ff44018cb50ede1b24285833c869f19ec55f8aef0ca60c1423d850b0d4632cc923403b8bf60d348a787df0ffa200c3b786c9067a11ec285914f0ff644d47f284f90712105c01d433d96322ab4186c65304cb176caf1416b82520044133816b174d08e614994de82d72c84329897304420d349018bb108f617ec1848afb1da62edc16b82390bb605aca9891c505fa162c63c87cd09e614b20b5cb210bf608e42ed897310be2dec132816b194605a436d888485af17ec2ec91f50a064514a2b959484cb17ec590897316f608e42ed826510be05aa132c16919ba557c64e8f8e84732dec1c48abb1bae560a0b5c26d0bb60ddc0b582e70c2a0a4c1ce8c7504721d8a0b5d3530c362ed42bc853110d904a60b5801104ce0c340948309069a099416b4309a0e6141c26f830903f5) (ReplayFast.packedGroup 6 0x32203ac01100ea04dc09c804d0a3a1af413b80530006184c30a860d03f60dc41c28da907120a4c145818906ce23041ef82f721ca1bc4457802d111255d41d7841483f701d43ce81fa80eb147400884d70d7a014c00186130c1a01d40b3834f00a20dc41c28da90712076c46083dd05ee512a1a7c07503f709dc14040758a3a004426b86bd04ee014c00186130c1a438408680cf093e01dc03a806f0c7218ec33596351dca1714905844d03f60b1418081db04f63f7c6f68fdb08e235ca13bc0530006184c30680110a3a0d3c0268c1d0cfa09da1a7c0530006004430694dd0c26147414b84d700a219f464f827680a7014c2a3834f0f3a4f0a1a7c54700060d3c291801100a618540f4863509ae03f48bb86390c7e495429a8ab12bfa09349b9822e8a8f000c02986bd06563f8a1a7c0110892014e29080531926014c00186130c1a1af41a7868504ee0cac5ff434f870a11f213bc0fb0ac9033e241854680a700442a980030f3a42c40eb81d5069e03dc025849709ae184c30a860d096206a48dd839522ee18ec335944b058a432c22680cf07c20d8c13b826d1dca00b4a7682370202163c399849f080224343b291b500a63b149ac8e8c869f17d4a2b947f069e0e522fac65b193115960ae955c83e707ccaf945438df20802001c6bd000514d624188e7094a59f426b44cb890612b221bc4372ae9085610a957c851f09b4b144215933e149a001c28f0006085466e8489869a3fba1d3c63525450dfe92995ad04690c5e1bf8afa851f000c0d48215069a0e9c291828f0f3a071c9e18389053a0d34542900f2006562c265428f842a0e240088003074e148c31a828f0d0a09b40f481eb254618d426b9177025e120c2528e7d062e19ac01090fb299602ba1d3c34d042a0e241478003074e1e74aa643a7869a000c0ea81d7074e5582224c4e90a4d0e9e02585db0d0a51fca3d917f084217ec293849b10fd0c5e3ce848309ae18d40289177094a19ac87d85fb2bfa08bc2ea8e7b0c350a3e1c28215800603261a68fe2809339ec90b40038d7a000a00bc42f1879000e00185030022148428e834d0092005c10a85fb20e60894064828f027204dc0e681cf29ca118c232963328f258ec6c5888d062e34fa147c4d70f82059c558822f0baa268a10ac0170022140c0018049069a14742909679009a04dc0e681cf11420e241c283690bb6374415386bf042a19ac1ef85f719de15ca10ac11b097a03fc5ec84b1042a43eca3c8c410f1108565ec84830962135431784ab094614d208dc0330062347a00bc5030a420044001804917b20d3428e879d21c2043424f917709ae01d403081450c7218fc31d866b002e11342fd8489023606240fd802d046609dc0fb821507120a3c0ed4215802212c47f08fdf03b3100c273919f08e9046e0c98edd2c69005e00885030f3a45dc335863f0c72000c870807500ee147426b84a1093e01241a685210e2e482c38f83a7054608c400b838906d2176c4b382a6802f43840a280750f3a005c91988fe802f07441b78bf92c5208547c38d731fb63f7c7db823f002d0126241851d0a4254cca15947f26da19f4039807100de438431980490bf6539411288b308c6164c33084ab09464dd41c2836709a2076a024d36d00de43843198071285619f42ed947f010e120c2589679114a04e40e795a7232e4a34136829d0092182c2e294d1075e55d441784d480930d3455a861b0e8e342c2fb8233097a07dc6aa83a7009243ec2a14049897a1dfc55a8ff11fda22fc7f540038a4201240ec90730c1e000c00880c9023604dc3ce8ea70d520e241c2826d10be0a9c987947903a6119208dc00300922f640ec81d50aa6075c9ab8685019e0344839860f0c16004425881a90a3a08948bb8483069a135c31a963b0c7610341f0845b058a43941b1811b04ee127c4d58565005a163c2c9890d02021ccc11b87650bea1a420ecc04900061484307860b002207641a68c9283b31e7424b81d503ae135c20696b322c218e4335920b07d61714012802905a657e406b40498a42000c35e81d90bf60d34a6f838900910766001834d192655e41a6851d000600443ce9177093e135c335871f00920e242ed82a7189e01e403a83eb005204ba024c4491e81000e44b8693070a00442a9850306e251fc29081d907160d840ed879d027214741c4829d054250ac31980030c1651ac4008049044a58ec69f40498c66120c454842b075e1352001c503112e1a4c0088385069a148428e947f03b61e743bf81d907162ad41c4829d054212c4a7294df0e8e17dc68580031b8e232c2008473097a1b4c46140038022225c34983850a060d341c4829d05421d1c685947f0a4214740ed879d096201241a6877f156a1e9445588c30a02000c45f48c39e8e3c240cb8e56917f14049f580351f1122ae7dd8df91ffe3e3401a909a912f1484281947f112e0752454c62f0c7212acaf3946b2aea4394a848394914b120c31b90f31b8e12aa450c34d050119f634286390cf9225e3ce834d08f9224e6b38e4f033a3cca442c4d709b219ac1f5486d8d0a580235cca990d71202622991b890030a4415085c48fa7100c03f46358c5e18d426c47c981ca1f1e229934888f3361c23c8f168157110c44480aa8997400c7858e59201237dc019814f0806010c07292b08003011400044c78996)) (q (ReplayFast.packedGroup 6 0xa9c46041819206004c2dd85bd012e060430a8cbd12860aac96281a903a6338413d8c3918b257745e242ab801211cc67d8005179906062de85ad002616ec04b81530c8e2a3c155405d8a5a191431d84d911b618cc14e891f0a7614fc29e805d021a44fc86f802d1a9601f41f88c5f030218548cd8c5512861ee20c0c53f0a7a0174086802d00fa16d42d6861b0a7a14ec322863b09b244fc6a583f118be503486f88db017e247c004803712d624843698b1f0f72318a02ec8db017e247c004803711c618544aa919b11aa250c02e86d103021e2c38a87e1113a23fc0d481e718c22ef4217847691ff02fc00480370b7a14e429d8de911fe11348dc8c0f18c123fe87a8bf505ee338244ec8db017e002401b847311fe5c2c36947e18a7214ec44e88ad03aa04ac3f08de891c7247c2da85ad127e186c322863b09b2236c05f8009006e14ec29e896b29222484a068c5f0d861b4c37a8c6318461674621429d8a5a18cc9f8829d0a0624ca14ec95112060a7449089670026140c0428d4b1252247c2da85ad258a06a430d86450c76002401b8b1f2d661aec5f084d511c62444a4f8c6892cf0a744a889211252257e28186450c76136446d891f001200dc29d853d28fe352c0ea88ad07e2503462f86d3148a07bc5f7495584a64d2a49fc32d127d25461969341246925162da85ad0c39250e65b823d18f90a7629c853f053a0cc410d4941820204fa466c009006e330461a8925178631c46478c7f07fe09fc02388cc927f16f42d69413252124a602c8c6101e231420c2cc57186a305c0d58009076e315cb968bc3030a30d2492cc5702a23302490cc8d047e31ba46dcbeb11b5240e4818cac923f00241fe83ff19f52476a148c9e91834b14460923a921312ec020490382a2315247fcc69189206645e948f18a7a14ec6a583f111e223fc5228b7d0a2631a247fc1e1148923c60f7854117e51ee65f08009006e01643dc86d30dc6239e6838cfb27922fba471c2210c8a18ec26a803b2a5222b462f8a51148a293c89d8a3a91b7318c0a58c1091ab011c0228c129197000c0f6415d81f60574b7748c7a6a63852461c07b07be08c245fc065180122ae2fc867c91534efc33e42f58cca04ac60192548017002c17a45f5a29617d4a489578914b0e1c67083112a7a27a2450c41d2d85225e332958888974c5c22548839bb2299243fca2b02de2932429cc971e8920be2ea90ee8a97152c30f46db88061b6a254c883095120061968fee8c1f182c307946a8fc30d3462a8c3303322f0225ec4bd1e111e966b28f3103323bda3c4cdbf0f12372c0db8e8a8f1306b40d58dae8ecb39e42a782a687ef182c307886c87af0fdc1eb926508e91c7e011801b004209bc45747178bb617e4a01955c8df33d9c73981971e411a4e06d95ff01b119f630f938f0c39196e71a8b7a8c2310142018ab28beb55e42b3914a8a93214c2a4885c897b3d1c0cc8d788513495c21090bf051111ce6318c4303322f32238c16f14510c6618c8189005910ee9db867487e739c40ce8f64869f053c2804003869a000a052c5fd1b4e4e32001c0a500060044282835c865713442324299871609cc8ca42158c3e187420685f707d5029600180a50f3a0d3c33e81c1042a0cac22e4215842a029433e81c903820d3c07e879d06ea1bc4747421580060e147f340a5869e000c008867d03d203f4052838905fa0a6410a91c520e621ec2b584d6814b1be4052834f0cfa0044001851f09ae014410a83dd0f9a0954ad882cf045e1f0210ac0112cf202961a7867d01fa07a40088003096206a48bb965d025e18fc274801d02020d7424f86930bea0e141c48da92a7a09ec1f98215202610ec8da8f0920023fdc6fa8d79085e114c052443b9d6e3acc69a8daf08a611c21a7c003202217d41c283890022000c33e834f08e607040f481eb04da147c21d4473869e000c239879d08b911ce1a7867d0a3e17d41c2838904da004400181eb03d210ee26b85db0fc2187a1a7c67d0a3e004400185f5071207a4258829d0d260d3c0e1873f08761c4c32d8fbf047e3e421a7c67d0a3e00442fa83850c22072498790f3009a04e41b8864707125b5c1a781eb038e07a434982a1053a000c258861f23b63a5403a85f710f643ec11b8473097a196e72d900d200e2f7c68485008c23004400184b10352196c80390131a123c3c75f86111bf51be6001903c8de309b493d4693825e140c010948a8d2330147a6467d8022000c1d7465ba8ae51fc159921b19311846083845326921b8c37c82010f96403472d8497202117d60018fe68acb397c6c1819d1ea5154e2418635255e135a2a3c4531c3114d631b84832cee43ca20ac4830c6a135c26c84ab075618fc66643af89d214b21a7c2a128d620041d7802c85173fec56242779f5a3f2210ac12f09d6008426b83dd01ad01d603a822c83f716cc8e541f38bf6427c30e4137826e1872064c5db019104de30f85f72c7503260f988d500eb184411a405387fa419a001c34d0022000c03a852300a6070426b80510c26183409b80c903f6061c0c4836711820da443683af005a1af4309838903d20bdc1498da907be1bc20fdc6bd070903260648fe2826f000c02980c929ba0a5c7f140c98a4201d603a80530006004406482150d7a149c66e84ed09de55246d440c980ea014c00194dd052e) (ReplayFast.packedGroup 6 0x24c285884d141a28f4428864f0ba2027c8908675073a0e7c2cf84e509c603b417891b90865024e4228a0b1092193c33a839d0ce60e7c07682f112b9023e0478ba717621434532408fa6161fc43f787f50ef61dbc36481fd14b621945218a1510d2193c2e7841d013e10cc33a867305ba0e72033c52d0126023c0ca86a30ff61b14985806728fe02cc05a802100de04f445685ad949617c41f84067832a1a8c3fd86c526161c1c89a8d2b023a128403385f107e216b45b78aad03c2069a0cac53f032a07f6b47930a811f14b4049844d02e234ac25080679a5654a4047819907120cc42ac890d00ce06540fe86dd16de2ab40f0924e83fb284c52e8a41013e355c6b08d9d1b3207f49ac41958c7614fa033d30b0fd24224351876b0a7e05b40f080671aad024e3429533032a024c322c5170a824664985864f0fd21e7c10d829b96fa1464523421ba4da544c5224093843654cc3dc818d000a05a4901878b0536535430986450126292c528967314b1024e04681690c824a6404986c11716596c577464582d24c2c3f4879f211245743228a472252293a322c08d25e2190494c809315ba44a457146419c26243a14dc5e90bfa0a6c360869f16de2e2c5d48aad15de24ac3ff429ba4d24c2a10dc5d50c82182c9154195aa0605a434285fb0c821f04086935502221ee41c4821b0f16065432283f30a1629420cad30b0fd21e7c14d95130a322d8c5cb8aa1032a2c423e0d503185d1ee608693550712243a3c5c76b14ca2e9c5d8850d0c751dae98587e90fe61e7c385876b14be296c5218a530ca23b7a3b5c1e10346019c4bb8aa9210e2daa320c0052a06175433089ab29aa190229fc53f14c91c5652c8a512c7228720c8ca5914a2064451a435f8c9e49bc84c835f14591b760b686c1a50a191a31dc63b16f514fe29f8a5a8c8f13f43e2841d16d119165b78ba9163206545564641a6aa063231dcbb1157607840b693068c675aac5db45bd8d9e2d5a2ddc9e124de275a23fc7b309f23ddc7b78f7508fe1bcc36e8e471aae4b14a3f88ac8b6b19d41a1950f236916b60b68977227a13f420e8b58830304340888180819f18dc31f80cf23f5166696291fa8afb591c440453f94864854529453d82da24c229dd669138914e66998e93085e3a4227bca23141a4a4c52a4445940e27844fe841d1162111427f447388ce27dc28689fc88cf144c28c89ee88c3281c4f089f713fa48348d884458cae195436389c314021fcc94987b51339098652d8a4304c2289a21bc60928fe24cc232949d05bd104e51d8a2d2cde293a1f9c5130d810fc652c8a51211a29021ebc3d707d7374c0da81b31b650f5e70b8f768773027c69b40c5816a555c03880c485570e5c15543a9a02e114c6fe437f99ca24cc46c42af9d0606bc0d98e7e83333c64aec81991b1102fe73780bf18123a02155c6a928fe0a72062d47f016602d416d802301890a7614e82ab1b423ba2155c1af036a370a14ece0b1ec90a6e1a68fe51fb63f847298fdf1d5e0ff4735422187e636520f7c39b19c10506a3f88ad028256d40a1400987fa002203aca1100e90616508837e830313a43e0403f8be600fa0a9d0851ff10306b298804817f06bc73a40bb8bb6217a04bc08b086d016634288d280270fe443b4009885e03aca43878308ed001600280090a465052002c0050c8239f2004c005002614ec29e8c6500b2025c295800909d22d02004c0051a1a34440048cfd07fa16d42d68cf30752113c35d861b08ea0f5c11087850f02157c3b586df19125214b918cbd0a320abc0608bf0812f001429c853b082651b465740138a4e0016002851f0026001628285b5000a012c2dd805108ce191431d96f9117e013429c853b012e147462f89351276248c2bd857c812f16d4002804b0b76014423386450c765be4356852d092e140c5fb942b03de118401d881a800b001428e85b50b5a025cb9e8616812f16d42d6938c800b1414002405d8d7a14b2021c1c72589001600280138a4218cc667894512aa32ea002c91f0086017405f80bb0c66054c00288c90301001600980090b7616f42cc8097030a1854b9b8cbd18da32fc5e18925000906163ce85b50c8e14e42d6853f030a334c19a41858b3250a49f388cc830300241db8c57197e2f0cb968be729b233220a9c91d053502fe02e8445008600241db863b0c8a14e429d853d11b6136431980bf227e352c1f88c5f02a6275c4f189f12e1a07bc1dc8bef17da4fac5f94153817614f429d86450c761364319804300ba02fc89f8d4b07e2317c89f86bb044200ec47840bf91b6061205dc043199d01f6875833480bb010c02e93f100fa004c0a9879d0a06021405d90eb09ed02ee00980851a96327c085863b0c8a16f42d6853b0a7a50a415280b500e60fac26a963c80fb14b402e93f1008616f42d6853b0a7e02fc03e80bb0c2a509c645894312bd02ee021805d27e201f42de85ad123a0a9203ec6450c76136432385bd06ee14ec29e9457118a352c0ea83f118be26045278a2d02ee30d202ec04300ba327c32385390a7e4c9c19d834c80bb010cb8d932f193d010e296829d0c66017400980bb0f3a01f41988181227e2f5c155861527c212c4021919b18d9010e481891f001200dc02186d308e6318a021c04317c911ce48f8009006e1b0c36986df11cd0aae19885bd0b5a))) (q (q (ReplayFast.packedGroup 6 0x12c400186a1224217c4143838b2ba20f9c0b48a9b25f62d72143c28726161fa4844914f0fea1b243f9870b0fde1dbc3f8877b14de2bb456a88b5067f0e7432781a711ba03b40f18284806f068c36940018aae19948fd812d26aa12c40d485db06f649fc949956d0ff254b468d81cf031207441078209065e135c2ef802d07b631e42c98ab515063f8420080010e661b4c01b8ec08643047401d84b1000619940d4930b0fe21fbc3f987f50ef61d2c3b7870b0d920becae8952d02d20cc40d285590c9e0c8404f8b790f222dd2190c78f0f222ae217dc2fb0c9e19d43398407073a0e7c07682432bca078c00087572b760a1218cccc7063107fe2bc94950f1d027689085f110fd004e04e8013096207fc19f8a4114b22174430841d086e292c2f887d7226e130428787ff0ffa1fec51a877d0e861dbc89a91910c5619cc2bc841314c219ac2ab94ab144a0f2c848831f08b2115c190824101ca0d3a21bc483279e298420986a10ffa1dbc98f9337144a0f2c332859909ad104e2bc857b0b4e29721dcc1a3286219d42bf86d2867f004c04e81ff26161fbc3f4874b0f3e422485c833f077228f46138a388773001424186a1224216842f88a4714921f9c3358a2b22ee2054098930114410cfe98587f50d921fa484487f10f76120c9e788590d4228fc1cf930b0fea1b243f490890fde1dbc3f8877b09620b360f281e30c9e1a8452b82870cea0e74a87828483ff02740098a6526161fd436481ff073d033e18880ce83ff07940ff42858ce623ac33a41ffa6161fbc3b7864f10d2219425886730cea15e44ae85850b4e297a0d1c5810ce506061a18bc70ce9027604e8013090607f40f08181073e2cdc3af851b21122e2c35093cf17590606289816d253504862898284813b02740fe8bb0813b004c0b682cd013a2dec5ca81e10a223bcc7b78f750302063421780871aad02760b681e10f6602745b08fbd227902760f0816d0962425c3f887ef0fd21fcc3bd87430ede1e7c38587572abe44f4adf81a30c4a18ac497811d013a47ec3328661161e2e448488121063e07fc36942cd800a05b400984830bf64f3c166833f16f607846188ee71dda3bac21781a31a7a1c14a3f85bf1266423c232829d115a5394039807116ae0d8426992e30b250cfe226816d096207843d98eef1dda3bac19f846d26161e143f987970e16139c0a795be867f49dc84b42cd83021f02142c64f2132544a141d47f016602d4456802100de04f2033ca6514860cfc513401380ce004c32241418bb609b402c40138a5a004c033814104c20ee41418309032a0d7c2858a2f1292288a141c005077217ec22685db04da02ec872930f00b2109c142819508260bdc1a694df086e2f6425e8283192600141a6956309421244a9482cd0cda159c2c3856917fa15243d287330db608ec8dc441387d6142c3988a1a87d71cc450c428594ca289c98587ef050a1fd21dcd56d061206541af850b069228ba1afca2d00da293a1aac5db04d20bdc64892ea8613294c5328a5b148611ec327853d11610986130968b07e509860fe8221974e14345d84141a26221e40a0821b800a145ca6891990c9e5424b048308828300140c7826d10f244c4a8181690bb617ec38f8de1115e0f340869355022212ac3268661028206440ca819905ee537c3b2854f086e54420ccc68d2c121fa450c9681143506465298a6514b611ec1304141800a063c13688791bc217ec2269503028251fc9b693411e95050600286b90bb61d9461f82f70c2a530420083eb17ae2aac5d984750f0a1e5c27385190a1a12e45d58b7112a614e42c2935880cf004c29680670332023c0a0853f043606420a0c1410bb634ac2c195290bfa0d7a047c08f0a7e16b410dc64f2052426410d8a46811f0504ab68d2b2a5222b473786930bfa104c0478220833300142ed818f226221e4a6890e52a12182c3068005031e44c4a6890e50bd2066429f83f10d9640a45234199a46206646438961010e4db4255818d00e201bc332811106aa3d2a0ccd3e9031e09b4a818641054e4a641bd93fb1fe1019e009852d00ce0ee40cc435f873239ba0ccc0050b1e14fc0c8835f070a06642df93411fc90d7e13d831b06be28bcb4e84f68b1f17ec2ed81410b07001469581992a520e144568e6f06624d141cc82d3054d0ee600285fb0bb602ec13690e52ada0de41bb84270772104c695947f1266539421b839a882754a435187fb226a104c5668a4114a246c452c4413800a1a8c3fd86c5226a1ff43b785db115a4d14a6f85792616104c98f8b18882705b432343b98a7e07f4110c9cf1761023e0fe853e80cf17ec3e08487021a4d5425586612262019ca3f969926da1194a72934122e6524486c839b1fe1019e48792990441004e2968067031e0e1c009808f0a2e46642a0864f26161fa43cf90b904362ccc54b8769148d023e1c3818f089a05c42c186a90b1e54a4157808f03224c2c3f4879f0826142c25c8a0d077228f2209ca2d2d82104a047ca3714b6290c50a886510d2353c39382f126b1004e0029037206257648128f190332332c0778037032e02cc05a955702e23994012860f00e63f0ca94903f07d23b2412180132059019e033808f0a2e0b762a08092811f1134047809381260fcc0caca510a162962049d30b0fe21fbc3f487f50ef61dbc84486c929ee) (ReplayFast.packedGroup 6 0x24e0d480cf1a56145c28d8092828b001434281a90bf605c469586a907120c44130839b03de10542e184d108bd046e000849d091e127c0d4913103fa176c136811b0bfa0bdca6f9469054e0a94a3f929905c1046e0028001093e123c24e81fd0bb606a489895030a5a059ca68923121ca182c30685f71b8e2ad40ec84b109ae06140889113188a063491c8145010e310429b8853023614020ecc0050bb606a489894d121ca17dc342849d091e086c002839b0cda49fc6a4834d1fc9059e002826d035244c4a8186850bf61f0408c81110736059c93f81d9069a51fc7a54167830a0e6c336927f069a059c11685710b0e4ed2116c40918f238fa0fec005035244c43429533045a07f42fe827303b259e4a68911322ce01dc141c5d50791076600284b1035211343e0811109ae1ae411785d5058a2f5c0ec41fd845a54cc0d4839b050659e408888ef24720e242ab8ff103fa144c28d8a9715ba5bec5c541fd83fa04a2141c005096254cc34281a9089a17ec3e0811109ae1ae4143822f17b217544778369058a07661eb81d9176508b600281a9226214b414194d124b608b48b385d5079201cc03b922722264d0c7a5422d835244c4a689533000a06a4a81839b11de0d9c1c48d5907ee19b42b8936f045a092419c4283800a06a4342852d0bf61f0408c8111050609cc1a7866d0b6217ec0d49131118e18541e583db08b60b242b843db8bf611942b782e4879706a494c83d90ee10d3e00285fb08be17143098e3e850706a42fd87c1022244c414185b10cda231c143c1a92b0a536c8758f4a850717ec22f846329b638fa110c3f30441099614e947f124d000600081a78d7614b20c0c16d2b2e2d2a0bdca49142e3e645044179800a17e4341815d2dde01cc03888aa819f54cc1414001800214b40d384b1019e281c4ef89fb083a05e40d48a6d02f627ac2f8850f226e1f5c88696c324be38a43fe862b080e1d2c3b7818082f7120c9e78a030d421ffc3fe87bb0ede1ef44ff85d5245615e430a91ed223a26ba0bcc9df13f6107425889890a26541cb6187fd0ff61d2c89a89df083a13e4315898902f605e40b48264819f069c2418001050e033c187c53b0b9e193c90e87e921120b5cb508ce885af4f3c06140cf8906033c16b864f061e0cfc4ec850f13aa546c33993cf0af227742d395350d110cfe32781a9096248743f490890642453c310953d02d20c8cb4989e48647193c90e87e90f3e1fbc3b7874b0fe21dec20e84ff0c5612042da4321a43a1fa4844914f06461882187c64f1c62546c33985c72de254d216bc2d712260c3c18cc9d90a2625f2187c5cf0c9e120c9e7830f0a261a244fc430f8c9e173c344898685af193c84c812d13b225f4a8387fb0d8a241a143c00113c2193c90e87ef0e961dbcba58001034e19cc2bc85a72bbe19ac2ab901522ee270c10e8131060a0d12132c47f03560d0a0d3c001034e281c0ffc9df13f60b5c4fa41a78002069c0ff824b9c9227bc25a89ca83ff27dc25a89d2834f039c0d3801383fe244400941ff8c9e029c90e87e92112453c310916509be54fc283838b223a109c446962f048e0c64115963d1f560e220d3c0e713c227f423089f70c9e487423d89110fde1fd422285fb0ede1b240b495430c420994953899c81cf039c053812d034b119c4c0850b130504b62e78e3081cf262c23984608027193c00990ab0ff61b1490e80a78b76276201bc5d10b9e264a009c9e513c648544ea40018026000c332803b23f604b49aa84830962000401b80a701ce19ac9e7917702620d240d0cb4b167217c4886862b0c51039e32d811d01ce4a4c0d08317229e1ffc3fd87bb0ea64774102950d169d039e1a48b4b150e081447a88f9083a174c04f86a10ffe1ff43fd88030ef61dbc38386c911ba10cc0d3839d01de078c178834f0771029e009803b0906000c9aa866523f604b4000803701ce17dc33583df095e1354053803b09064f3c00193550cca47ec0968037023a12c498587f50d921fcc38587e921121fbc3b787f10ef659a489085f116662c8c53e88e511c20cfa073d30b0fd24224061d6692d2d00de01d8bb9023a12c4001803725264c2c07385f70cd60f7c26a80a798f2537c2c6917300f63df41f280c3014e03fa073c0e7034317f417b835504d2537ca3f82df0496106c4b440e78fd242e43f887bb061e56dc8358ad0806f4c2c69787f10fde1fa43f9877b0e561dbc85c870b018a069c01b81e303ca198c8e88b4d11fa24045a888dd0c9e389c33a85850da503165b895b7165d00de0d381e303ca47445a688fd1202081446e864f006e19d2000c0130006199401d91fb023a12c4067855700020a1c19081ff07165744a9680c507ce05a4198890d07b61c143ed81a50342039c0f183cb16de24645bb8b5f226e0ee21e5c09f07950f6e844968687972ab454e841d0ded07fe8fe91210ffe07fc39a8a9116ee168c56b41ff8ffe1ff43fd88030ef61cac3dd876f0e0e1b240ff85d3013e57a40d38aef116e22ec0f181e5083a23741ce828508660bc41a7d137237107fe55b8a711c6654340ff4321823a00ec258800316f625b44b88bb7157604a404f838b2ba254b406283e702d2437c5ca81a51aee35346be8d790bda1c2423480ef089e078c36987bb0b021582143c0030076155c08e832126161fcc38587e92112)) (q (ReplayFast.packedGroup 6 0x276c1ac8036817705a400984b103520edc50389e113fa193c90e88b10fe21fbc31584810ef61d2c3b794c90cea19cc202835a8027027400989df13f627d420e850b2d8502764fb8a0713c23b844fe406d82d200042478019076e01b42588099013a244c9e780b30d421fec3628319212e27ec28989888167261c28989f8813b02744ef88a113f50276862812d13b10266503882d13c220c44fe85cf083a193c34588b10fe21fbc315877b0e961dbc21a94c906822694339867501d6101411e86d280db011c01a806d011f1fec351406d806a44d4033864713f5019e3629097014d011e23981a5131500d64fb8a0713c248544fe40218b6616e430b4019834e023c00083b7093e123c00c8021000600ec01a8bb902de36b432d80470ef21f6c97b8a8700ce18cc9e781a1026259e2033c7bd169e4b0410985790faa16f410e8841062d011e84487d70d422ce49e78632806b00ec25883b7006a011c327930b0fde1fd43b786c902de23b4474839d0ce619d41cf824303ca2572023c03b008e176c327868d0fde1fa43fa876f21121b24b529120808f4c2c61387f10fd21dec844806d008e411416b8b22808f0b5c53e4035876e4c2c3f887e90ef642e406285cf006a4c2c3f7876f0006193c1a486730af24b041178b5109aa1ef43358204806b34bc3a88c668043220c010818f076e4c2c3f887e90ef6422401a804700ce027435093cf14ad019e1cb8471124e173c04c9308808f0d2451b4035a6161fa4844830906be44a49378a47229e286c13482f71c7e032a010c3b7004229645208a13146a027c2e9825d26121a5c3bc4021831e0edc05d83870d52172c0b880b3016a555c6e3802100de00d409d9678806b04f41af8ec3096e10e200cc001093a127c0478019006a000c01d83112ada49fc1bd833b030e06240e782090aa600b201ac0350bb6011c5328a2500ce0fc418291210c521ff40988b070e19019e00285db0bd217cc2f885eb21ca28745258a61084e0bdc4634047806a09ec1db930b0fe21fbc3f4877b0e861d2c3b79089008e12c41a6877f00ce193c3398675080e139c3cd87990eea046c06a81091445035661380d48237287c084d14f26b605cc8e640d58b9e5324b54930880cf4c2c3fa86c90fde1dbc3f8877b148621944348a5b0c9e019c2e794c9261219cc0ce840501d60a141d24047a6161fa484487ef0ede011c32786730af2035407fc5fd0c5903561f5926f229e286a023c34d2406290c52d8a53144e064498585cf08f60c146b187e918a61eb201ac3112ada0d641bd833722624d0c1e440198002127c00c8389069a11f4a99828080330004247849f011e011c01d855709620edc00c95d101fe04248fe91210ffa200c3a5876f0d9200d44478ab7111629c41ce8847073e0bbc1a081e30c4e0ee201ac8030d921ffc094872b0ef6174caf4875115dd0066296803b0aae12c41db81692a66006466180d501fe04248fe8d91194e44843ff87fd0ff6200c3b791350d92046c01a8129a54e2b5a01ac72b0ef6027c2e988551a4635443a8803504fa053c0778aef129a561c17485008237223c5568ab7111629c4719866f29ea068c9ac8dce82134c2c3f490890fe21dec8a786a122422bb45378ad50b2a1d4207fc12926161fc43f787f50ef61d2c3b786c905f5035600283690312155c18885fd07ce59e4aba81cd10da184c07f40698782085a023c0d50aae12c41db80bb008e02ec98587f10fde1fa43fa877b0f761dbc84486c910b21a8451f82cd073d011e52c8a411426298420e809f0ba610d488486a08033175c00c88270aca34842aa8959049e43349a193310806139c507889300d21e4c023823d0b2e1bd428087cb123503560028685076e035405d82dd1a5605c405980b52aae496c012807300e201bc1e485d526a60d4caf386a31ffe17a43fd865f2da20fc205dca4314ca296c9858a150b9e02ea06ac0050a5a2054a8191312a660354661800502d204241b486850cda17dc08d84091c7e0fa42b78613058a0b9438a81218c9e066208dc5f70622046c9da83c90aea4d0c47b411b800a17dc2ea858726a621b42ba8a6308ca5342084ca4314ca296c7708a5281ab05a441385650aaa243c4a584030b2e12e48da8a4f147629440848b028177027c893930881270c741bd834d0d21023e0d48001093e023c0c7809301760bdc2fe94df01aa51fc1cb829c81ab001420880bb05ee09a42ed81a90d520a9c1c2821328de0e5c62d9508819717eca6f85db08ca117ca3f8427019502ee0d4839904c9024e0d483870555023e0028001093a123c24f86850236024c2ed826d0176023c2fe82f72a12537c1d68097019751a4153408f84da06a4047839b053a0de487a8dc721e5023eab681a9011e145c11081210a32251a05dc0052ada09b42ed8685035217ec05d8de10c964c3c213839b05ee537c70a935328d219b4153816728fe0caa049c0050d0a06a40a285fd0196024cb3c80d5016602d4af3802500e60a0a06ac2732baa1aa41c483610aae055c649933101aa48e20abc5fd01fe0be499e8c9281ff03fc16f90cd06724d0c0ab887c8197001413995d50bfa1a140b88d2b0d520e241b0826102ce1344232845f01961f3c2d884271c2a31ac1e289590b2201a419c4167800a22b426b822f0baa0b120a2c1a9028a0e6c14e92812ba9) (q (ReplayFast.packedGroup 6 0x176421085fb2436042411c93c6861334ac94c890e85372be45a642898006148428f84d704ce11ac986803a850f182430190fa816702cc36c427d800214a2109c6d5073d08261e7857f266d06b622587ca833b0cf43da4143809a480208ec0b30285030654884b514f5019e0d6803a80bb01749de8b6880bb01740338b25050e28ec34787ef0fd21fd43a590b90d925aea02ec0c100ce0c245b586830d0e171c2e485d116ca2a2c10986bb0bf20a244b782f700ba31ca060c067164a2c1432b80c10d362a2a060cb0501820c245b586bb00ce2c9432b866716ce1e1c56993f50af24bb43ee931e81830c24b4a8b6a80cf0c245b586bb0bf2193c1438a3b033a0e34569961f1516176c033811d04fa0c44ab680c104124cc4a0092a1053508263328ad312160cd49b782091f46226411190d316cd09f608e830916d61aec1dd411d86122dac35d864f033a0e34569961f1516176c341828714760d941bd8b05069a275c02e830508ba53dc08e954e833b0c245b586bb050e28ec2fc868304fa3fcc1a69331065a067486d911f13ad0c264eb951d050e53dc51d43038cae1a343f787e90fea1d2c84486c926021a8c0d9839e85f7195ca29839d0b2a4a0c3b042878d0e0a1c01d89d685f3000429342c5838a55b2144cb69164a10645694287816e0a1a13ec1a913ae07847a795691fb1036e940827d01b50a1e13389d684df0c9c3ce426b84de09ac4d3426f89624ef4162426ba7ca26c44d096692789086e09d8394836b475c285847b220506b6001837d04cd05ee0d482891a4905e621080930bf6176434186bb0436476a090c26f04d503de07b8dc51c3606bc6ea40f781ee06b40da8f2881ef3de4073c1bb1de1034e0ea81d70722035a067c4bb09723ffa052caf913a614f45a640938bf6118a048c0a5000213c424b8503019e034c939917502f202446128c810c9225fc51c809302f5034e06780a50d0a000424b84950a061a1c07380d3073603dc143816902410a1e1bf8ce5122a07ec6ed8ce1045a0a3207bc39b14b6294c521847b0c9e0c9437c40d389e213cc2708da70c3e4c2c2bc833c819f029400084f12552033c8ac9175012222b494c8770812349cc048807101ee22aa067c001092e125428192a9019e0e6c34380e71a0651fc88f40cf81a6000424b84950a061c940678687050e039a069c0d3000102960008687031e13c424b84f305f60c0c939915907261c946d382f901490c0e1cb86f91b3d0bee0c792a9017e22b41cb886f07260b2c9398dcd271a0be630f838721463f9a069d2a919d5024606c80d3004a02445a4429b853633aa174cdab11550b8682e8f6703663b4216ec5fb18410a3628b828d0a2e1504285851314890b5e2ed806680fb5614b81807c859b164c30b42b981720ae2164c5310cb2237a13ec091007d01762fc827d2c45000602e8000858b26bc4d389a12762547c4d442ab870a0d541c3429ba482340a146c54105350a26a9488ac850f447c947831c8507144c0bbc50f149505760b6817714690016002815c85030014144427d800a1c5a132c00510d9098600284c684bf00142df424f800a3bea125c0051e0902c600280b084730014146422d800a378210dc0051c9507fe0028ca483fb0014aae41ef800a32520ecc005190907360028994834f001456541a5800a10f20d1c005292d0686002968c833b0014b774199800a58320c8c0052aa105ce00288ae82cf00148a24157800a459a0a2c00529a905060029604827b00149d2413b800a5422096c005092504a6002944a82370014a654119800a2052084c00528d50356002945e8197001408c40c5800a0b1205dc00509a102ce00293a8814f00149d340a1800a43b204ec00525cd026600286a6811f00143f6406d800a1f92033c00521c900fe00285c4806f001432540018a06000201ac57904bd006617381e12a3a0e82009c0050d0a49fc9d2839a8003069c00c8001091e004c01a974b061e29b201ac01300325d2c12581fe8027000424e848f093e00641db8013006a12c4033803713be27ec03685130a1e26244f59543279e17ec3108a030d9e088c2bd8579007e27fc4cd937304720502036c41d0d465b0c3fe87fb0e961dbc89a91930c4a18ac240925f0ce60d0c2038bfb0de6391a01bc3b700ce0d5c327806d011e06a40628037013227640c189bb0b9e1c041828d5d0dde54749c8839e8133193c27a80992dee26d204cc64f067e0c0c9a8408f92260c649e785cf0d1202ca036cacd0d45019e2588a0713c227f42e7841d0c9e48743f887ef0fd21fd43bd874b0ede1e7c36494c9086a03ac3398675080a019c03681a912ae0e7a036ca070c9e278490e87f50d92262c04c81af073d019e20e919309fa18ac24086f31c8e2fec1a14035806a07fc01a806d00ce023a036c911034a550c053864f0ee6188201ac3b713ee281c4f089fd006a027428485cf083a193c48880470d16550c3f887ef0c421dec3b794c9086a0204075864f0ce6587c20280a10f0611d2009c001091e00640b4806d0352004c25880bb018a277c4fd841d2d86143c4f593cf140617ac35087fb226a13fc312862b090250c421d86290afe46d2062c64f018a27642e783210fee17c44f240c58c9e4b1c28780c513aa4f3c98e89dc818b12c40d48322806f193c1ab83290aae0cfc4ee94c70d12) (ReplayFast.packedGroup 6 0x502168c863109612d441e42bb8446478215bc8bd044625920a0c2d1056e050211cc1d5115a212a0a1c14300a2012c23282391035050e0a185051055050e028804b08ca206c15d883306be17c489087fd0ede050c40e851505d9050e0a184e125bd0d9e274814286bf012c026880b05de47bc45642ef80c2017c0f642ed857620cc2f88051009e0bb441185710b0e207c32785c924d50bb615d883300c2014403183d310e6203c26d835307163fa215dc05f00c20aec0f6880b0d76012c0268d0285771aec9c1915904d60e3c20c881884731ba483741758a3614445d840c9aae2301c0d981ab1e1900568de819f047205d49c18605002a46f4060868304d6176c8ff81fd05760bb43c38223138a274410982e701923e8a176c9f3140612d410242bba8024a849bd852c8473179400a41798b0e3a6a060d3e502f21aec939880c802b1aec00a9273047100569de93e50182005415d84b50426017215dc01501820bb435d9273275e29c415d8ab685db030400a860528aa0e44068866705de077c18583a30ec61d843a5875306860d04098821d03ba0b940b49266818305d406082ed002a084a177c0d118ee01dc16e42ed8c9e29ecb0f83611585084e1ce9157212d03060ba8b2d150e1aec0ba92732706081456785ef0e52274200ac16b277a05d41c8836706be005406084b5096206a4533887110ea193c84b82ef05da084a00ac35f02ea00549f28a7e802b0d7c1b3839106fa017400a8a6886fb0d9c334830b0c9e538497684e10e92120cb0e435f86ce0e440ba82eb06be0df49f28ac686bf0bcc17882eb06ce0e440ba81a909620df444f889b0c9e1ed4109c7ef0fea1dbc36486750ce6084c1cf840706bd0df61f191d086cf0e449de817506ce0bac5678ad70616474412e85d30eaa1d648c6874b0ede1b1c1a0834302620df45748aef02ea2b3c79b826a86fb08740ba8acf0cfe19a4241914715de136457b841d09c214cc2d4855d0ced0d9e1c893bd02ea2a1c538878707062ada11cd1f50842181434195b10d66486c8de8255264a08e440643618d764e0a1afc19f293d0d6e2ed82f72cce07c4152433f885e1cb219dc4d70c6a120cb3f925486573d3478781af20250ca632e84fa848b47b498f89be82f71ffc3eb414f9d9206ac7ac414d9a1e05ea059c0b3099e4aa2092c4531c05048e3178e38822f244ca2c89fd0a2227b206ac32f048900de1938036817b000c13540a183e2524a006c31b0005001e7ea80071fa613a40068ead000e3f4c28f8fd1092e39440508deb28fa335c79f80ef067e3c0408290f881433cfc7eb800d1d5a056405094811e01028e133803b25de000a050c14d032e028a003c00d1d5a013427080011fae001c25884b71f9a4f840068ead18ba3c047e884031fae326c728814f020a02846b880d51bd6342422981bb26921b8c377811702490286019800d1d5a31747808fd71fa2055467b819b014206a40f581c70e2637ac229934926d61b8c7e586d1046e2ac2050c00d26323ab2003c00d1d5a0134270800102aa001c0e09112800f02840068ead009a138400080bd1ae2048c9628007038e37aa091cf011fa2100c72881050de502f6780800d1d5a013427080011fa2100c7eb8c9b01aa37ac6848453010606ec60a80bc81430034756804d09c20004050833b1f7d045e1958fbe81430034756804d09c200040aa80a1038e4b14889812281430034756804d09c200046b88deb000e048c007c11103824a5a003c00d1d5a013427080011fae3f442298403258a001c0d4849f1e023f2c2178f60801b3f440508fd30806045c6f5800d1e7e0cfc7ea800100a23f3425d800f2369028605084971fa9045e02580a1001a3f5424b80008143003479f80ef067e394408180a1120a43e2050ce510206003479f80ef067e0d6c7e980a1032e43e2050cfd50142140ca3f40a1801a3c040818f3f01de0cfc87c800d1faa3f5c08b84bf1f9a102c258813119363f1419481db06d202849b6953306f64d047df40a1887e44c4050432984ce063a08bc00d1fae3cfc0778149067e326c3e586fb0dea1dd438881e71f8a0ca47e68fc9022e4a641b2800304ce1994130432987aa0ca4a38435bacbe00367e8800d1e02041c7ea851f1fae3f4c0dc84b926cd0ca66f5842d28fd00367ea83291bd600347e58fd10a3e127c7eb8fd31ca206f425c84031ccd0ca607a81c321b63efa006c35f1ca2051c7e8835b19360d8400681a31ae233dc7ea851f1fae0ca47e9400d9fa20d841ad83fd1bd6342423787850f021db436f83bd001a02f40de8fd686c31134a5a8deb08a63f5a1afcfd71fa20d6c1fe834f1bd634240de8453215d0d6e216842f0e7e35c21a7c10d03864c4219ed4eb06790cfe19f8ead03663f5a19fc1df067e01340008fd4867f05640d48fd7035e444c780433d899200da19dc0f90676436a043c10d010e52cc93f819286770cac001832d1f890cae0b080f91ca20cac78081051faa3f5c28f81ed1fa23f4c0d48003029e100c18d812700fe1bac75686df038e37ac68487c686573f5464d81a31bd603e47eb8fd108a6342439f842d1ca2436c28f81c11fa63ab40a78329897230f2192c3251bf240142288ffe864b0c946f8844f1be50c962298c0c819f033c75c43238d9a36da190c6ad05190c66115839a862f0e6c43782de861f))))) (q (q (q (ReplayFast.packedGroup 6 0x40e409f8ecb036e041c8208f5b08a621ac10040179d3a04fc765807f1e36041c02290390296100c02a80171b1a4e6c37a90411eb606e4100401780aa40f481c813f1d96052c03f8f1b020e127c81380171c0606dc1d886fb1eb6080200bc07f002e056409f8cd1014e515c0e593231eb6099c1be4055a07a40e40ac815b046e015402680871b1a127c81380df085a0354821887b074240ba06ac0d51fcd037e0ac849f204e01fc78d813f1d96177470180df205e10341d28fe681bf06dc4844087a07a021c217849f204d021e02a9039080604fc765807f1e36041c23b90411eb61e140dc854280ff40f409f8ecb02b2125c81c814b093e409c1a7850320823d6c701873f01be363200bc159027e3b2c258823d204e3a7481c814b00fe021c6c6903301d60d3c00b81252081037e06f8453002d021e086965d26260714043407f847a409c74e903907fe04fc7658f1b00fe410211ec159075a127c29240d58486090411e8fc51f2a3ea414a80d4874b410c120823d1f2a3ea41978c2c82b33a7400d413f827e0e9400d413f875e0e947ae815907660ed49f0813f1cd2040407790f8876b0ebc1d28f5d208206a40d7945b1e350ece1d783a5189a3a7a1d7c3af074b0e940e4901e874b0e947f343ad8a3e40f21d2d33d00e2436a077c0ef20650e869f7904087331534b6c40cb910e032a034c02b00d101d612a807487074b543da438182320e5a1bfd49f02a20524261437da77a27d44f389f713921aec32784190d364bb413589970fba564c9fa43678bb613cc27882390c350d8617b82692c5905f6286817c823b047495492c5270906fe35d81be86bf55d421583b3094906fe0df85050c0e1adc31786ac866f193c1b341bf837e2d2c9c18a2f0c9e0df20dfc33708f60d7c216938306c20dfc51a89d102ba15f43d4870f037d0dfe19b835f270648541b0c5090a1a28aa1afc361066e0dfc1c0818f06bd0e061bf8361066e193c90e95c10fde49cc3b782050ce615e42bd82cf14610dfe5a5864f06c228bc1bec9cb06cf5a3c90e435f8962274451a813302ba14344038e8709c24c6400d4337866e48849de8b42866f193c90e9221270628b43fa86c929ee2722187c79d22ed07662fc81d885ff1aec93f96ea85fb138421d42f58806101c836427d85ea261c13e82fd28b2089402342f5a77a262417a87e9211209f4350898a85fb4ef44c4827d13164b5417a42f98a42147417742f585ea425c4be42f58f6a47ac4ba898521524ad44bc41d9a4fe55b433286830bb605140ec427d8d7601ae9dc898100d649cc4c382f912fe0f4c13e9075210642fc17a42f9a77a2624341829f12fa4ee44c0806b242a260a17ac5a71bd109f64c0898712fe4e24887406b80d64ee44c0406ba77a262432785f924e61a0c25a897b22ea09acb0f897505ae260c2ed84b10a1225fca0191c5011e01aa00dc01b04f9082e00d820a85df006c17c412180360482048c01b0121000600d800085db006c17a42d18036230a166c01b0951012600d80488157006c05542bb80361f3215bc01b1cf50a0600d8e6c849b006c6664239803631e2106c01b0769016600d8058839b006c1f3418b8036526a0bcc01b0ad505ce00d88b88287006c0b941418036229a04cc01b0d4901f600d930480f7006c4514075803645f2032c01b0915018e00d809880c3006c44c405f80362252028c01b1119013e00d8888805b006c016404d803601ea00fc6bb003d012e3789396803f007c1bd85f90bb2187430b82551a0a03f48ba8300803f007c2fc9546803f0c44afa85f90bb2007c9cf956d06ee01d4ac2807d0b8643ac0bc8335049a0c044c684a30c2d007e8ac86650bb217e43418145003e199c0ec401f80361a0c2fc85d906de00fc2118145062257d468d801f1efa073417e82ff021a32ac9bd871d04f9007e00d85d92b0a43ac19b8335021a09340168301041a01cc166401d861e0a0200dc01d00c2017c00d94a30095006e00e801b003e1a1c0a1806100be014402681ed0a46135c01d404b8036007c343814300a2012c2328649009e210a00ec01d23de006c00f86870286013e1b3803a803b012c026837f00c2018c02f80650036007443383530f1100761bf8381003e0144025801d106a1ed43f49089224217c42328842803b007c1768837229e1fec36292b5107255b436b401b8bfe050c028804b009a4f9435d846522b205bc15b801b028200741b28d0300a2013c42d884b108620dc1e982231f490076028804f00960134456823906be216c15d883680370adc0a193e500961aec8ac816f003e1a1c00e801b009a062c45682d0856f050c9f286bb22b20bbc0b7c38f04cd007e15b801f277a007400d804b009a05bc0c588ad10c505be00f93bd0286099c9f2816e856f007c9de814300c2017c028804b03da099c23293e5056e24b200fd3bd00c2017c028804b003e07b4232892d016e0ade02f814300c207b4028804b009a00ec26b85230c91007e1c191ef277a050c028801f00960134aa4846517b6253c1c5892d12e600ec4d688bd056e143c4b292f10fb20df44484383a77a012c026838103aa218a1c0c04b009a22b21bfc04d009607521bec7fd0e961ffc3dd950d0702256c1ac88d682df25cc0b788fa8473012c026823886bf012c02681d5115a210a176c26905ee17f49034141871a) (ReplayFast.packedGroup 6 0x129c38c84e9210204fc98d903d179e4a6482d413f8eee5554190413582a2527a08fc5310cb20c14a7440f184725942074c0f101d2366a00cc019277a2e6a00cc11f051a04c42fd8047149e2e74a539553026a2e5c00c88a8826b04c40ef95f723d504c6048852a823f047c02e8a4f0d7a088419b8046823f2e7414682f90842233c0d083d0813b11e4a448d26807b04c408f826b013a26dc4dd803d13861f5c3fe87fb0ede1b149de89c10c9e17f43da898f05ee564cb214131807a270c04e89b5137626dc89d8130823f02744db89bb007a270c9de89c1023e44ec4da411f937602744db803d13864ef44e0850f02f644e43dd85c9137a42ac3fe921719421dbc2bc8244813b04c404e89bd23d61fa48448135298e26fa04ec11f1372193c01e809d05f2270cb0d82cf137e15e4a18411f937600f493789c2813b027434089c1023e04fc4da411f8eee027434086850b8216bc08f8149070a09ac17b81468293027434289b30eee57f434085c10b5e18c41b889c1007a270c0a382950eba00cc2e48615273a26f20a3c3b7138217eca6f82a50af2154464189bc813b047c2fd803d13864ef44e0813f136a10840b3809d136609ac32785f30eba4d8c2e487db041626f209fc5cf007a270c327921d0fd2422409a8689137d047e01e89c3131e4ef44e0813f023e26fa09fd6d3026b26ec01e89c3044a1cf44dc403d8d7600f200ad1070cce005201ec03d27ca26e43f5938324e626cc13589bf002a0afc4db403d93761a0c9f2803d136e49cc00e89b504fa26e4286921502634ef44e0401d8bb2007201ed3e513724ef44e0844d0c9e09f4286920d136a17e4281954722e20b9c2bc83f5137e3284333803d0d5e26f42e481310a5e3ff40ad84a7076e0efc92d854502060b1c3d7821d04d61cbc15c413189c213cc0ce8239131d049e35d96bc824b1aecaa341038aee54142b940fb81f6038c6b540fb9bce03a468b40f38bfa0d6a067c131019d03be0fa957c8143198405040eb8ca64d6a06fc3f905e903762e185f481ab06a42ad40d383fe07f2055c5d9088102861e282b72929021e93d824a80cf05e42924045a0ae3b4482a8f210fa6417200bc017008a019c66c80a680cf021c033800300fe01144008936810f005c02280f30142021c06880308143005c64c804503ae005ca2b8067052251fc2f380f319b2031404384d7010b148c82d4067808a406a02bc07909d605ca022c01728ae51fc04280f30156000c0e581d32ada02841ca801728fe02ac0e594570006179c16582d3008a0a94693832f1fc5011600b80570156072ca3f81d301a60b6416582d50006515c13d91e5008a019c74b81971c560cb475d406780060c6c0338f3d1eda3dcc79783fd01e2166c0a38f49065a3912033c19700060c6c03393291c9a0cb47c540678e361bd403340459f063e6c7528f351f5e3ecc11f80ed008a0524a5086fb00cf019c258859c81a7005c05581cb00063314605832d196102ae86a80a68133060404c4057802e0214079947f188e029c0e581d300ae028606080d280af005c62380a703963bc40e98e8502920114a2b80032ada06a4a3f839521620b5416c8eff1aa63be47be8f2301563c9411d81012942019c37d82ac806313a419d401780ae005c018800301423c5a018c0572b36005c02b8bbb006202861968f0a8063015c00b92c51e523354293801700ae126c9628e851de2052402280a11e46351401884e91e4a110c1fe842f067e28f42848a3a8143015c0af823709e201349a09560802f015c00b8bbb2e7e005cab0406782de019a00bc01700ae03d40ad82b0808720040014017802e015c05080d501ea056c06e92b900863b1c06f90db0a4606a4133903509624eac73b8bc681bf3f8c06ec0571002028206ac05701421cec5dd40a181420d34ab040a18142015a00bc0571a26005c050832d202102860ad80f5119502660ae8a58810f000c04392b904cd021e001826700ce52ecab6819f1149015e02b8d9280ff03d40e3971680af1ad40e5805680b709fc00540578d6a03d486d93c280ab4d040f64033806601540778f5c80ab00cc02a8e0301ca40ca02ac03300ae016c81c813f1d96334402a81a3014e3c6c0d48f5b178d01560198d8d01d640ca019c07f0132016c81c813f1d96005c7348103028e021c7f38033046e139c8da87950dda049c18d805527c633b202ac1a900aa04fc0508eca80673f9c043805b207204fc76580171cd2040c0a38033008a1b0c37a903d04020004050d0412c0606e407a8f1b0e3a407a043c05b010e40e204cc07f00b640e409f8ecb002e39a408186f3010f100c819407f80b604fc7ad405b827e3b2c00b8e6902060eb47ae80ef00fe43e402d8099205d016e1d68017208240cc18e808700b601fc7ae80ef027e3b2c7348103028e113c25f83d5026a380c37d947f0eea529204cc017075a0c7420580a101f602647f340a1810e001c11d8243047e3ea482180a11f29021e1d68f5d01de04fc76580171cd2051c0198045010e380c81980d510124102043c087206603561fe9027092a40f2043c07f075a3d74077813f1d96005c734814700660114a4f86c3063a339402a86f528ae000c0e887cb24fe12c4133407f875a3d7409f8ecb0366410202ac01719a2029c18e4017a066056400b807f1e36037407a8e031d3a)) (q (ReplayFast.packedGroup 6 0x2814299826d071219e43db87bf0e821d3c11e89fd01d63d8c0d4838b06f645ac01e821d0cae0c14ac887d1068a11ec00640eb8d0a08f43df874f0f6e1d0417b85fd04ca599c05392eb06c20dec0fc80eb0079099610e90cd239a434401e423d8f7e1d3c3db874105ee0e240f0821d219a4734a88837b00790786154884106f607e4311803c829b0bdc2fe8a0513da17b41c481e1029a5a14b33947b25d60dec01e8305047a27842e78657108207e43a2831e847b0e2432b827d0a6627f446f89f7298e48a450041e185ee09b41c5916b029b08742b1857901fd039e2bc83890caa5ac2052c14d1652039c0528b2f060e4cb41028225138a0044a8e94f71451053618381e114f617440a68665014a2cbc327922f0d12581c3f882050b4217a439585872bdd07860a683070c9e029459792c10af250c44cc414d829a29ec57e83070c9e039c0528b2f0bf60bec17394df26a615e4141414d95fa0c1c85287ef0e861dbc075931f03f215e4a6940e7814a2cbc5918307184e2c9a052c6bb27ca01740528a2902664f542868b26814b4f9413389c4811b09941778a5b03c2099414d82f909d213cc07380a50d0a05349818a5b03c20294afd8a5b0d0a0534053808c829b0a7405f80a72a521ad2052c18f014a3ba2073ca5b03c209947ab8a5b25320534073823c8537296c0f0826500660a9c5578f6725323bd414d837b2139099619e930b0fea1b241628aaf04ca57b2162c33d26161fd436495ed0006319c157c2c524fd0a9e1328a5b067a1744b47868e84cb27f4001803b054e1fc439a87ef0ede1fa485c833d23a22d3415783110aae2ebc2d1864f0ce62bc43de85792a5a54f45d58189039a17f42ea92290b4e55d413242af867a1744342838b15e227f400183110d1e000c3f887350b462ebc97c803a854f1ed419e42a18b5e17041538386821f3cb40878ee283170cb402a413f979e338c07c80af004a40f498d82a1027e14942078c7b0932062ca27901084232ac411790fb0b120842088c273250102360d4808d031a044408682e105f203ba058c60d0c2602c20d0c39703420e6a0a7c2af029e3c620bad3bd02e9051e9de814681334ef404c42aba77a0aaa01dd3bd00750fd69de8ea287e74ef46ec43f1a77a33821f6d3bd19850fae9de930e87cf4ef466e43e3a77a18621eed3bd2ba90f6e9de882487af4ef445b43d5a77a22ea1c3d3bd070d0f469de8aee879f4ef457b43cba77a29421e2d3bd15d10f069de8a4a877b4ef450e43bba77a27ea1dcd3bd13350ed69de89f487674ef450143b1a77a27aa1d7d3bd13bd0eb69de8828874b4ef452c43a1a77a29921c4d3bd140d0e169de8a3486e34ef4530435ba77a2b7a1a7d3bd15f50cfe9de8ba2867b4ef45d84329a77a2892190d3bd14810c769de8b6e860f4ef459642f5a77a2ab216fd3bd154d0b6e9de8a1285b34ef452e41b3a77a2bca0d7d3bd13fd06ae68c81ab035e06ca0d5cd3b0356351a16ad3bd07090a5e20284071c6d03962748000815b41e40728e1881134ef4056829701123382169c5f9024a095409342cfa77a0e220a2c60d0c260512165c0170dcd006634e8018858f1aec01942b98d76068a158c4ed07ba23cc0e384d683474ef40d1419f8bf61aec392819e855b4ef41c28032854b0e5c49b429593da28141e989f68243048493d4181a09a06047038455209503c62fb804d0b1a03c2031c66524fe018cab642918a6617ac41041b183623d0a143d66b2389019e2958ddb00ce3a6200cc1a90a32144c00c4283a86208120bbc7a70d4505d60bb817517160a0c5ca417794b205dc532427f86f600ca125c4cf0231091600793790035033e0678eb91d7a12dc75a41b19bde06c47584243837206ec6da424186225b2a11fd2c502224c4c077423d802e375211dcf0b2c96403a110c8ad0441059e2fe861b29be20bc0b3422183aa09f2085c10b044100de332803684430cf49f041b3836634c2100c06509a907fe28996c283fb08bc08d90fa80d301a401641f5836e3b92034c06925a106de12988d0835b058487581b703be06b41cf875f211244842f881f50e42271a0fac39f0ebe422489086bd006617a4183803d112e1a5430e41ad835a06de0b081df069a4a848758311294e09246e7826b2a7a0e2c9d082da835b077c5aa8a6c83470e1c019419f87261aca02ac16100a90676001803c832f065c0b085211afd00360d6800d0eb5065e0b08d7a832346fc99282cb0bb606420c0c453089e3812014d3bd030200a40019553294e01f402a845d006633747f9418180520154b2e879d1e1e3afc80390110a3e404c3e9900c821f06dc70f40298a420154807852100aa3fbc00185210302554ca53807d00aa065c9e180030a42148c0c081ed01ea554ca53807d1ffa1e74097810f0052009c0ce8465033e0fb431a9255072e0e6c1188273050e0b7a0cfc521294e180423185c3072e0ca41bb838926a60864b16419d86760a320cbc0030a424a3c7f141818d7606020cacdc5037a3a120c0c0032aa63ff4a53817ba4e622aa0bcc5210065059e2d58e2e82bf14846d14055800601520aed059037a38220acc3bf0a0612b20a8c9111fc905267f28eaf037a37b20a3c221032a299209fc4a702c6051c7fe87192d2a13a409f85db23b60a348404147a77a1c640018665099600ec5a98266827f) (ReplayFast.packedGroup 6 0x1d7c1ad9089044a1a841e740a58a1e1e82039c2f90c39015e0398056803b00740ec405f814a017a044d5b3011104f6242815881e709c4079413b87e603aa050c1bb0f9100360d4800c80ef01dc050413582de00ea099c6bb22d104c6011824e825304cc1da40918122051a093c311066904961ec828e823f43340f8866b07ca0802052c6bb01490146283805122c904763fe88030e961b241a0839d043a0b9c8b540ed8c9203b2081c2bb09da00ea076c277051503ae04c83a081cf03e412f409f85260ce204cc0c301364f941e586bb070a17e404c82d32a8e0e940c8847b270e039c284841f01d6097413182db05660ef204cc27d064203b4073819f02e20e1c16d809f031e02646a040ed84fa4f941e586bb074a063c04c85091e5903ae1d2838504fa026484a40e781b20f0206fc15d1d99037615782ee81b3193c98587f50d921fbc3b78675073e138404740d581361aec9f287eb02de0052067c38702320b3a066c01d22d9030e00e96948183000c00a40a5803a441a051c61f07321872043c03b002901c66e482430329005604380a300e200541d883bb014a107c060827d02fa1e8c3a5830b109d030635d809b0722030200ac0870572030c13e80870d760052061c0870352067a060d27304d60afc1d940138d76004a051c087014602969f2837c814712d40384087869201c6051808713a601c44e283c70c9e425c3f4908913965a241be82250185028e04389d300e227141e389c72276272a043c087078e193c35d9273002a08140d182ad138e17b49dc837d07a6402c2bc857b2b7101c603889d313960f1c32780a3040a02944e385f10a1e49ac2e48ca11399029603889d3010e0f1c327955904d617cc3fb85c922c62732051c07113a617ac04381a9078e193c40b8813286210eca8e84070b020e741cf80ed0269023e0ef82ee810f021c04d8071138a06fc1c9408793a609f44e583c70c9e144ca8383830ffa1fec89189910ede1b1405280e723d62732038c0710182271a038c6bb0bb2068c15985f9024a4f940938683089a04a4019844d0d76068c34181ef08465414324406b9fe61ac405181610d620d5c0d4905d1e42416c0359055038e383404187c90dc21bfc4a0817e80d7147c7689057097206b44fb405f8726026a02ec6650165013e18a831302820eac106401f8c220a5c06f9076803b026c1c786bb0cd2017c098838d0d56013c3338683003e021c00e806b00e209ac1dc805d076501c633386bb01360e341c7866900be04c434186ab003e021c00e806b0852006c954804f00660d940d589390a1a0c7404f82f480d7023c035401f81360e3c35d866900be04c400d92a9071a199c6408071003e0d347a583250781007e04d838f0cd21aec02f801b25520e34333801f00660d941bd8221115a023a038ccff01b201c4174408f86e20ef41908f9905b501ee0fd84dd0041017e04d838f0cd21aac35d804f0cce529caa9805f25424c6433e819105ba0fbc067405f80be19f202ec1330446168c3a68346809f1aec8ba86830cd2199c02786bb00f60e3c02e86ab011e176c16b80db210a03343248ada819b19a435d807b071e023c34186ab0cce013c02e85db01b60b5c84280cd01aa37947d88fb508aa29140de8fa327a63aa206ac64904462e02066d63b218e5992047c6830cd2199c35d807b0d560e3c027805d010f176ca01808f050d017616f8a0b010e0a7c02e8337132d021e5528a6904462a5405c80d51f461d9c6fd407b8d76013c334863f02d602dc03d82ff14d2282c9308a9480f704449188378809f199c334804b010e007c02e86bb0fd6013c03d82eb019a084c1da40cd9f320cdc19f408784f60b3c163407b878a0cdc135404f8796033450c404b8d7645d2023c2cf0065004e1c4864f0026278490e80470fea1b24024c2ef03be0e7a023c3890c9e004c4f0921d0fde1dbcade40138712193c00984e10cea1f7436280ea80270be400980470692274c34283890c9e0bbc0f481eb0092012c08d89ed009e2814aef82950bda402a027c2f90026011c4fe89f70692274c17781e903d6012c0278389009228042e48685023611ec2ec864f0cf217dc01f807b0246110c41f8087043a0abc08f803c80f7046c1db83c324b606943f182bb019e15e41298c4a809f4f84a4081c922be0de2023c4e905de0d240f589d300961a1408d8031001e07241bc837504de1232009c013245228042ec83890c9e531c8f58a050fde1fd42fb9614802709f42ec89fd05f227dc02383490266274c342813b0bee328450082c9007a199408e804f023201ec009917f2b2a046c1df945702124f1c06e407b93fa27dc17c834913a61a1413e813b19422804164803d0cca0474099804713da3b3c75e839b03424cc49a1883b1a520fa4191404f8bee1a142ec863d090e121403d811b007e040c02783191d9d04ee342827d13ee04cc02385d90712193c502866d0a66237c01e86650232047403d811b052a054c76b40eb87121ed48f5899d140217841c4864f2e960d6401e8661160e5712073c5030415032e06580ff05ee039a065c685019604f4075814c81cf4d4c0738a0081970e244f085cf01960aa40f0837b0e8600f43f792ca81970bdc2fe86850276176c0fc803d0cca0decab693750332032c07f41f98bb60e244f085cf0bfa195c3d840eb85ee))) (q (q (ReplayFast.packedGroup 6 0xa400c8ffd02aa36ea00cc00900c6012402e81bb1c1a00a4aa994a702f60024024806300ba06e40dd8397004e36ea004c029294e554c004809b0d7649cc0c888aa801300a407a81ed02c6566c03f801900120be41d340098092018c00c802901ea07b40b1807f09ae016405381970102566ca53805d03723b44716819103363b6c0fd8117001203141f0854b1da90066031805d009211cc00c816d01190176014805f02aa4b14aa994a700fa020c014805f00e20174050802780fe529c0aa8ffd26324a5c1cd802702260454139967b00360ddc118866b019d028600a802900be4b14aa98155294e01f40414071a0ba0be482c405f80e2012402f810e8107057c48b40718052178c024823b0052178c290901280c7018c01494a725423c3a031c0290096178c078404b8092012c02fc2f900e1012e17c80290a464b1498c804b0cca4a8a025d29702261aec04c804b2511017635d80cd0029016686a8cdb0052012461d81bb0372306c03f8be88053012401486850d060e5c62d402980b200a4024800101ed0166014804900b2147407b4059809200a4456805d0132012401488ad00ba006c0234029809200a496280628053029c014805900021ad400a405980be00a404c805d017e4f941cb402980be006c04182ef00ba016426682cf00520dda041c04900c70bbc675851d19a9017e024805f0106018c0a74083a5520bba031c04b0131017e02f852700be199402480b319a9017e17c804919d6017400040598c6e02ca025c01b059d00a62dc85c308be044200ec0990037006c00e834d00c63fca00dc01d069a012c3ce801b009200a4acd80dd019100a600d8049003a012c3ce834d00be3d2cb2e815b005200f407580131639006e00e804b069a017c1ab81a900060e2c05e80590036077c0e2815b025e040404180031b9e004a041cf0f1bf6020c065401b80b20e2c05e801d0006012c3ce81d5133e036c00d4059871602f400e8003033a012c1a6827b03a2072c05c879d1e1e3afc7a6801b2836125c24d8d7f1a5a51ea025c0b700b2012c1c580a103a6072c07980bd003a0d34136868504f604140918ebf1e9a08b4a0d8c991afd048e2db85db003a0d34342827b020a3afc7a680670c3a506c0028d7e820b00741a68bcb00be06a41ab82f90026453c40186c902461c440828dce82471bd437e81830a164d7475d410583ce48641ce40f3803a0d3407940a1809602dc02f8059003a0d341ab81a901e602846fd82f91bed03ce78780f185f23c2a050c08301e20be480180a10dc21bfc0bf81051cb103c60418e5b020a032e0bf87030dca0284803404b8092007405b803d00be012c1cd80cb01d7144c18183ba80b301640e880dc80b300741f380b700b207141c580bd016e00cc06dc01d007a02e600985f305de194c17e4059803a0f9c025839b01720be417b80f310de016205bc01d000601241a68685016e0be405c832b08ba048c0538b1c8173012400e834d00be03741228dfb037a3afa05bc01d000601241a6805f016e37dc0de8ebb024608fcaa640b7803a000c1a68685014e03749e1405f80be0be400e834d201d017e00e960e8097007434285f9016e012c02f86bb0266176c06d804904d60d3401e8cb91bf602e41d889e313ca193c46f40dd86ca1a14053812480c7007417c848880b309b4b1495110bb6537c128801d04324d4c031837700b2424ca3d967b062e5a6c05e40638bb65444a6f8251003a08649a9854f00c60e2c0e880bd22825a6a031c26d2c52176c34280a722820c5a00ec26d0d0a55b41bd90f704fe176c07596292a2249e403180dd014e03c416b94df00c200741c088872cf503c6136837b10de43da06ec27f0bb60dec075927900c60be4a88820f04da43dcab68685039e061c06e814326f600c409a815081d709fc30a860d05ee00741b380dc803b09b41bd90f7003a0e6a060c2031ffa056c41340bf817e075c024402f8bb600bc07840998182063c16a803301d6030402480990f3a053a075c099002a0be46934099855a0b54aeb80150182012407580990247055401440eb855a005406080eb186e3704053812302b6148423c412381d6370407a80c103d903ae00a80c1009206e4014815502b636c460c80a70b4902660dd81bd1cfd023e27492550246129c332830e80930364024407780ee175415b804d28761d1a024c0490bb2054c40186c90ffa1dbc0a682d901d6194499686750ce60dc427085790bee186c173808f074501260a682d901320ca40ab83a502a611ec40183cb0d92012204cc14d05b204ec04c80eb265a0dc41d2855708f60f2a04cc13b0642053416c809901d64cb41b883a502a6155c20e87fb028e49420abc0eb0cf6215c3fd8152829b053416d80eb02ae1f7c1de4157827617540a987fb226a1ff43b7874b02ae105c0ac83a509f21894315848108f610c20acc15310061b2404c8147009313a40244153813203ac35186a1028e05d41128370829b04ec1ac85e1065228cc07587630ffa0e7435082e726a60dc205ec0d9017a02dc01d826a817b02f418891530d0a0f44332814d25f20f3a0a6c26b069e05340f181e503be12c41eb83d50d424cb43fe87fb100606cc3b791350d920e74173815306b6143c20f820909f2189414241538baa17ec177861b1b7a13bc13085911165053659b839f0a1e) (ReplayFast.packedGroup 6 0x13a005c0330012001cb65831303d207ac00292c30022011400584790bfa147c99a81c900fe4654172833305a100ce00180088047001c1ca89268017001c1ca8d80800b002c0024021977e0c0200fc6b505f22362005c007008a002c00f802104e60dac1cd80030482349c0b280008043011400585b90b66001c1ca8275058601cc04e401f8b86170400d821a80170d8c1ca8269070d00162e185b90b8216cc003800505f224dc80d800903d6034c6c940058012001c002901b126e170c2dc85c10b6607ac0698bce800b16e42e085b3000e01cc00280210012249c12a8003002207a40f582bb0cca01d44b1400780160be400480112776007c00381fb21d63fcc022839506c600ca003c01f0016002417c80110962000c33281a9008a008c0008007072a004c03f849f1c1a412482a8cdf1e4200cc020826f0176413a003c00b0012008c00081eb00060abcb99800b004600040048003055e0f740e4828903960c441bb83310316004417c93bb09060464335801f017a1a140f584b10cca06a4003803706022fe411b825526e607f448684011e1e3afc0298bc7020e02b4916400780160004004828903d6007c00882f9277612c430f81f32c7621ec87d8237121a2fe400390071b72404c07480530a02151c021405382964032021c50100a646e2011c4970015007e00582f90e4a002400195d10345002e021815b008a016c01d84830006002c07c801f01ce51fc05a80af09d2023c01882af0046022c2928211039213548cb8639030a02c40c084b30515007e022805b0076002c00f8421012e023a00fc04300c6148c216815b008a016c01d8483000619940d4800b01f202ac09580571ef605cc090801f2a76515c01881c907e2013e80c901d1bfa405c788840307523d8200fc0f9000619947bd8121085a06a415780a90472013c1408f7d044e01741148013072a30ac03f90fb0302007c78e90511ec23822031c05b008a0d7401d405b80861f0c00540438072012496282ca80730bbc00bc04509d200ea005c00b0012005c001400b8012000c005856d002207ac2e185b70846109424180670282148c1768173040e07dc02e82472c85002e00480030016005e5dd832717a2005c33281d502160bba005c01700060c6c0d4815b03d6002c01c80fb1b0e37fc7e08fe3065e4d0c1a9887d1f2608dcb4d805a8073002c0ad90eb1fc5002e00884e9002207ac0058039000619940228331065a018c157830104aa010c0e4937309ae08bc0474063872a3fba01cc039000500de1608be307be432c863919707e1002e001832d064e0cc40088483008a005c3328a8500c600dc335800b070e54f405e80652c7608cc11a937300f200ac1e4808e80cb3ee46fb82b51f3d002e001831b035209ec15783552c5a0e5434c8f971c123f1c25980e30015018e34282a0803311942fd801880a313a41d34013872a004a026c4e90906221201ec01703a900e6ae882aa806b2044026401581b20eec02883b1008a0e2401c804900c60ee43eb87ff0e6a005415e826a802b014406c804507120eec1d887d70ff644d403287fd0ede00e40248513002a1a142fe827300d606bc2ea803f00e200f498f803502ed019606c83bb0762107c01c8049008a0e2428983b500ca4a1a038c0d9077601441d8806b035e17f400a868504e604c433285d5007e011401c80490712144c27492290aae450459b817703be0b9c07281a706bd01ae02280d90712107c3eb87ff0ffa1d0c2f8867b00c60ee429885cd0f5601ac03880d900c60ee41a8803c80e3011406c80150712155c99683b280a300e4032805080d703641da847b008a0e2401c80490a26018c1dc83db0b42096c34f87fd10061d2c3c686c902524ab426284e509c60e741a182f105e6189c1a38e290abe1c8a028c0150d0a014412c811b01b20eec1d7841d008a0e2401c81ff0091014606c83bb00a203641da80452c220e22028c0d9008a0e2401c80490776144c35187ff01b201141c480150d0a018c1dc805104d609cc08d83af0ba60a4411283b280730054035831101b201141c483bb0072014413582732a7a0e2c0b481cd07621f5c052862b0239014606c80450712018c3ef83b8807303641dd806b062206a4022838900c60ee41ed83ad076a142c01c826b0be60bac3ec92f1043e1ffc3fe88030e6a1e343b786c923120e8c070837f09c619dc1fd81b4807303641dd83b508f601141c4850b00c654f41c58169014a0ec4aac805109be03440b8846520a60ebc1158d95217e00e2035c063059e03641dc804507120d343ef8fd9071609aa032c1690011018e00d801480bf018c1a5805f1fb1018e02f80fd00c60c440fa90f680c7018c02f809b010e0194291803280cb018c0e081e901fa4cd426b81b71562120c0bc82e280c703040c7405f838a012407e941f0e3a0f640a4405d84a224f202ccbbf0e6e187a026d05d1c1a06f4768404b813e5b2a022c0d5018600a60c78008804f16342c5804c802702fc009851f0a42011200cc077045d004e82c80190092077405f81df0136009c01d801500d6244406880bd0036004c22380d90771009e00c804903ba009c00b8014804f02fc00d83dd04f209cc04280bf003201240ee80f501ae5b5c03284d7266a0f841b983eb1002093200cc1a90013002402580090092018c02e81b90376)) (q (ReplayFast.packedGroup 5 0x7ac0088311004e0adc19c8059281651e426b4013801a002c003805506220164950400d801a585c309860d000a001c34281450c2a148c005801300360f3417c8e1d0011004e07e800b000e001400182af030e070c188882700420ce45df836905ca07c4034400d801a002c002800f000e004c02494a700360be400486650622209ca5f833906d2085c2ea9353228245ac40880de8027002c00380050006070c14c80bd06220be419c86bf09650036003800502c24eac9d08e892ad202f417c84b304924a82005c00502b64e84006800b000a003c00881eb0062023c2fd91f30031002e00682f9000a59740f5801321be002a009c00724fe54b403d90f6801b00140ad93a1021a003ca539553008a4a840c69131012a024c026828d001a0be4809400d800a056c00793a101be0122003c045000e005c0144007800a0004003815b27420434007802900760a8c0c981c5012a024c026833b2686002e17c8ff2800f0264332800705f200a4951803a800f0014000800f0052071401d84b11ce600347684001808a001400382f900720124122800105c1002616780c68003001c01c800510f2000424b82f925320024053830901ca0242004c00700720be400282450ee20122003c00708920042003c005000e04349888007258a356c0244007800e001400d8009266252c40774009800e006c0048005104e0f8c1f6800506d20c34ad9945729621afc8ca806f001612cc05e400b800a012488981b080130d341678fe2800f00140c780990cca4a940084005800e00142ed8045003a00ccab6801300120be469386b5003e17f407f800b002200f4293813904ae0fd460581090059002e00482f900660014009956d008a001c1524009800a176c00380090bfa0bdc1598073027d00260198005002655b402285db0046002c1ca91db2c560022009c0050066001c004801103d207ac01282f90a3e00bc009823921d60ac429a804a8027011400280332ada009417c8725002601fc1ca801d0bb6476c09b821501d900960048011005600ca00ec005003a0094004801101ca0024008802b8cca001c952402580120014ab68025008a001c0f58037015e00ac17c8725072a365a015c0370cca00ac0128007027e148c16640378cca001c09e401f800e0e5449b400b800a001c9fc8023011219c2002c00b070e0b3c188800507e2007c0038009002254f40e481eb004201440f481eb000e1484144805910f6187a00fc007003e515c00582cf070e00240ed82ef00221324125400b80120044003800b01ca349a005c00500664b0c00480450352001c0f596cb0c86002ca2b931b00da10b41ca901b0a3e) (q (ReplayFast.packedGroup 3 0x7141b2836d06de55a4022839b001200340058665104e049cacd8167062e221c0968738801b006c003400b800a000c0e280072ad20d94ab780468013001c002800306ca017a001c00301fa004c006800b000e0014022801b00120c444138021067201641b485fd001e06240c381c30022040c08f82e4801f001c002800b0026006c004882706d2003418880590672000c07e80210cca3ff40b185fd000e006c3428005297e085c2ea93bf007e185c2518061095500260018005059e017a001c00300920034009800b000a003c00394bf003600241888339014617f401a4003801a187c009800b000a003c003800303d2) (ReplayFast.packedGroup 0 0x150002001c34280050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31176 : (runProg 6 (evenMask 217) (s31176,get4 s31176 0) p31176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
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
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h31 h32 h46 h60 h64 h78 h91 h96 h104 h106 h109 h111 h112 h120 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u28 := (R u60 (R u32 (R u27 Z1401 27) 32) 60)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s31176 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R (R Z7718 u28 28) u104 104),(R u1 Z5 1)⟩,⟨Z882,(R Z4893 u78 78),Z882,Z882⟩,⟨(R u4 Z1834 4),Z6138,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2844 117),(R (R Z6998 u30 30) u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4165,(R (R (R Z7850 u46 46) u64 64) u111 111),(R u1 Z180 1)⟩,⟨(R Z1097 u30 30),(R Z5107 u109 109),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2102 57),(R Z6414 u31 31),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7179 u31 31),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z387,Z4419,Z387,Z387⟩,⟨(R Z1229 u96 96),Z5331,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2321,(R Z6666 u104 104),Z2321,Z2321⟩,⟨Z3445,(R Z7342 u64 64),Z3445,Z3445⟩⟩,⟨⟨Z621,(R Z4742 u78 78),Z621,Z621⟩,⟨Z1544,Z5720,Z1544,Z1544⟩,⟨(R u60 Z2675 60),(R (R Z6839 u30 30) u31 31),(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3689,(R Z7490 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4029 u78 78),(R (R Z7742 u30 30) u104 104),(R u65 Z28 65)⟩,⟨(R u27 Z926 27),Z4941,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u117 Z1900 117),(R Z6210 u104 104),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R Z2911 u104 104) 120),Z7038,(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨Z249,Z4206,Z249,Z249⟩,⟨Z1122,(R Z5157 u109 109),Z1122,Z1122⟩,⟨(R u106 Z2181 106),(R (R Z6496 u28 28) u30 30),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R (R Z3233 u31 31) u59 59) u64 64),(R Z7217 u30 30),(R (R (R Z3233 u31 31) u59 59) u64 64),(R (R (R Z3233 u31 31) u59 59) u64 64)⟩⟩,⟨⟨Z452,Z4519,Z452,Z452⟩,⟨(R (R Z1311 u28 28) u30 30),Z5417,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u112 Z2496 112),(R Z6738 u30 30),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3495,(R (R Z7369 u31 31) u64 64),Z3495,Z3495⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4770 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z5806,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨(R u53 Z2729 53),(R (R Z6880 u46 46) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3735,(R Z7586 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,Z4078,(R (R (R Z7767 u30 30) u64 64) u111 111),Z88⟩,⟨(R u4 Z986 4),Z5000,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1971 u104 104),(R Z6270 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2939 121),(R Z7076 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z306,Z4250,Z306,Z306⟩,⟨Z1156,Z5207,Z1156,Z1156⟩,⟨(R Z2210 u59 59),(R Z6550 u30 30),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3319,(R Z7249 u30 30),Z3319,Z3319⟩⟩,⟨⟨(R Z544 u91 91),Z4617,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z5554,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩,⟨Z2560,(R Z6769 u30 30),Z2560,Z2560⟩,⟨Z3564,(R (R Z7434 u28 28) u30 30),Z3564,Z3564⟩⟩,⟨⟨Z732,(R Z4797 u78 78),Z732,Z732⟩,⟨(R u106 Z1746 106),(R Z5986 u28 28),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2750 117),(R Z6922 u30 30),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3801,(R (R Z7648 u30 30) u46 46),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4115,(R Z7803 u104 104),(R u68 Z161 68)⟩,⟨(R u53 Z1036 53),Z5049,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z2026 u104 104),(R Z6326 u104 104),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7132 u30 30),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4377,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1179,Z5267,Z1179,Z1179⟩,⟨Z2242,Z6602,Z2242,Z2242⟩,⟨Z3384,(R Z7290 u111 111),Z3384,Z3384⟩⟩,⟨⟨(R u68 Z589 68),Z4701,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1474,Z5662,Z1474,Z1474⟩,⟨(R Z2634 u59 59),(R Z6803 u111 111),(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3615,(R Z7456 u31 31),Z3615,Z3615⟩⟩,⟨⟨(R u32 Z761 32),(R Z4848 u78 78),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1802,Z6050,Z1802,Z1802⟩,⟨(R u117 Z2786 117),Z6964,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3861,(R (R Z7692 u28 28) u30 30),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3974 u78 78),(R (R Z7723 u28 28) u46 46),(R u1 Z12 1)⟩,⟨Z895,Z4910,Z895,Z895⟩,⟨(R u68 Z1848 68),(R Z6154 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2848 117),(R (R Z7005 u31 31) u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4170,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1102 u30 30),Z5114,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2123 121),(R Z6434 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7187 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4478,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1245 57),Z5364,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2412,Z6682,Z2412,Z2412⟩,⟨Z3455,(R Z7348 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z639,(R Z4749 u78 78),Z639,Z639⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5727 u109 109),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2696,(R (R Z6845 u30 30) u111 111),Z2696,Z2696⟩,⟨Z3694,(R Z7515 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4043 u78 78),(R Z7749 u30 30),(R u65 Z32 65)⟩,⟨Z947,Z4967,Z947,Z947⟩,⟨(R u117 Z1913 117),(R Z6224 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2926 57),Z7048,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z264,Z4219,Z264,Z264⟩,⟨Z1126,Z5164,Z1126,Z1126⟩,⟨(R u106 Z2185 106),(R Z6506 u28 28),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3246,(R Z7226 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z466 u42 42),(R Z4524 u109 109),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1322,Z5526,Z1322,Z1322⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6744 u46 46),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3528,(R (R Z7392 u46 46) u111 111),Z3528,Z3528⟩⟩,⟨⟨Z705,(R (R Z4776 u78 78) u109 109),Z705,Z705⟩,⟨(R u1 Z1663 1),(R Z5826 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2736 53),Z6901,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3741,(R (R Z7596 u30 30) u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4087,(R (R Z7775 u31 31) u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),Z5007,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1975,(R Z6282 u111 111),Z1975,Z1975⟩,⟨(R u121 Z2944 121),(R Z7081 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z316,Z4266,Z316,Z316⟩,⟨Z1161,(R Z5227 u109 109),Z1161,Z1161⟩,⟨Z2219,(R (R Z6558 u30 30) u111 111),Z2219,Z2219⟩,⟨Z3339,(R (R Z7254 u30 30) u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z551 4),(R Z4641 u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R Z5561 u109 109),(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩,⟨Z2585,(R Z6778 u64 64),Z2585,Z2585⟩,⟨Z3574,(R (R Z7440 u28 28) u46 46),Z3574,Z3574⟩⟩,⟨⟨Z737,(R Z4817 u78 78),Z737,Z737⟩,⟨Z1761,Z6002,Z1761,Z1761⟩,⟨(R u53 Z2758 53),Z6934,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3809,(R (R Z7659 u31 31) u64 64),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4119,(R Z7818 u104 104),(R u68 Z165 68)⟩,⟨(R u117 Z1053 117),Z5064,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2031,(R Z6338 u111 111),Z2031,Z2031⟩,⟨(R u121 Z3037 121),(R (R Z7136 u30 30) u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4389 u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1183,Z5283,Z1183,Z1183⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6618 u111 111),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3390,(R Z7298 u31 31),Z3390,Z3390⟩⟩,⟨⟨Z599,Z4706,Z599,Z599⟩,⟨Z1481,Z5678,Z1481,Z1481⟩,⟨Z2648,(R Z6818 u28 28),Z2648,Z2648⟩,⟨Z3619,(R Z7462 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u112 Z791 112),(R Z4854 u78 78),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1813,(R Z6068 u31 31),Z1813,Z1813⟩,⟨Z2806,(R Z6976 u104 104),Z2806,Z2806⟩,⟨Z3873,(R (R Z7698 u28 28) u31 31),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3986 u78 78),(R (R (R Z7729 u28 28) u46 46) u64 64),(R u1 Z18 1)⟩,⟨Z903,Z4916,Z903,Z903⟩,⟨(R u68 Z1860 68),Z6174,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2898 120),(R Z7021 u64 64),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u65 Z214 65),Z4184,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1110,Z5136,Z1110,Z1110⟩,⟨(R u106 Z2169 106),Z6462,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R Z3183 u30 30) u46 46),Z7194,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u65 Z424 65),Z4491,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R Z5382 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2416,(R Z6694 u46 46),Z2416,Z2416⟩,⟨Z3469,(R (R Z7353 u30 30) u31 31),Z3469,Z3469⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4754 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1599,Z5742,Z1599,Z1599⟩,⟨(R u120 Z2705 120),(R Z6851 u31 31),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3722,(R (R Z7521 u28 28) u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4047 u78 78),(R (R (R Z7756 u30 30) u104 104) u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z967 u91 91),Z4973,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1945 u46 46),Z6236,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2931 121),(R Z7058 u30 30),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z277,Z4233,Z277,Z277⟩,⟨Z1130,Z5178,Z1130,Z1130⟩,⟨Z2189,(R (R Z6520 u28 28) u46 46),Z2189,Z2189⟩,⟨(R Z3260 u111 111),(R (R Z7239 u28 28) u31 31),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z493,(R Z4590 u109 109),Z493,Z493⟩,⟨Z1331,Z5533,Z1331,Z1331⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6748,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3538,(R Z7412 u28 28),Z3538,Z3538⟩⟩,⟨⟨Z710,(R Z4783 u78 78),Z710,Z710⟩,⟨(R u65 Z1700 65),(R Z5837 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2740 117),(R Z6907 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3778,(R Z7617 u64 64),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4091 u109 109),(R (R (R Z7783 u31 31) u46 46) u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),Z5027,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1984,Z6302,Z1984,Z1984⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7117 u64 64),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨Z327,Z4293,Z327,Z327⟩,⟨Z1167,Z5234,Z1167,Z1167⟩,⟨Z2230,(R (R Z6568 u30 30) u64 64),Z2230,Z2230⟩,⟨Z3353,(R (R Z7264 u31 31) u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z564 4),(R Z4645 u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5576,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2602,(R Z6784 u31 31),Z2602,Z2602⟩,⟨Z3589,(R Z7445 u30 30),Z3589,Z3589⟩⟩,⟨⟨Z745,(R Z4824 u78 78),Z745,Z745⟩,⟨Z1776,(R Z6016 u46 46),Z1776,Z1776⟩,⟨(R u53 Z2762 53),(R Z6940 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3835,(R (R Z7677 u64 64) u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4133,Z7825,(R u68 Z169 68)⟩,⟨(R u117 Z1062 117),Z5071,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2053 u56 56),(R Z6362 u30 30),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z7142 u31 31) u111 111),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z4402,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1193 32),(R Z5291 u109 109),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6634,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3417,(R Z7303 u46 46),Z3417,Z3417⟩⟩,⟨⟨Z606,Z4731,Z606,Z606⟩,⟨Z1495,(R Z5686 u109 109),Z1495,Z1495⟩,⟨Z2660,(R Z6828 u64 64),Z2660,Z2660⟩,⟨Z3642,(R Z7474 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z840 65),(R Z4870 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,(R Z6086 u46 46),Z1817,Z1817⟩,⟨(R u53 Z2820 53),(R Z6985 u28 28),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3877,(R (R (R Z7702 u28 28) u31 31) u111 111),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3996 u78 78),(R (R Z7736 u30 30) u31 31),(R u65 Z23 65)⟩,⟨Z914,Z4928,Z914,Z914⟩,⟨(R u53 Z1874 53),(R Z6196 u30 30),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2907 120),(R Z7030 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z228,Z4190,Z228,Z228⟩,⟨Z1117,Z5142,Z1117,Z1117⟩,⟨(R u106 Z2176 106),Z6486,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3206,(R Z7199 u111 111),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z431 65),Z4507,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z5395 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2420,(R Z6725 u104 104),Z2420,Z2420⟩,⟨Z3475,(R (R Z7359 u30 30) u111 111),Z3475,Z3475⟩⟩,⟨⟨Z654,(R Z4762 u78 78),Z654,Z654⟩,⟨(R Z1603 u96 96),(R Z5791 u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2724 53),(R (R Z6871 u104 104) u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3729,(R Z7567 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4060,(R (R Z7762 u30 30) u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),Z4991,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1959,(R Z6258 u31 31),Z1959,Z1959⟩,⟨(R u121 Z2935 121),(R Z7067 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z301,Z4246,Z301,Z301⟩,⟨(R Z1150 u31 31),Z5186,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2196,(R (R Z6529 u28 28) u64 64),Z2196,Z2196⟩,⟨(R u112 Z3293 112),(R Z7243 u28 28),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z532,Z4602,Z532,Z532⟩,⟨Z1338,Z5540,Z1338,Z1338⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6758 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3547,(R Z7423 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z718,(R Z4790 u78 78),Z718,Z718⟩,⟨Z1718,Z5958,Z1718,Z1718⟩,⟨(R u117 Z2745 117),Z6915,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3787,(R (R Z7639 u28 28) u46 46),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4103,(R (R (R Z7791 u31 31) u46 46) u111 111),(R u4 Z156 4)⟩,⟨Z1023,(R Z5034 u109 109),Z1023,Z1023⟩,⟨Z2003,(R Z6314 u31 31),Z2003,Z2003⟩,⟨(R u57 Z2955 57),(R (R Z7124 u28 28) u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z332,Z4309,Z332,Z332⟩,⟨Z1175,Z5257,Z1175,Z1175⟩,⟨(R Z2238 u111 111),(R (R Z6588 u31 31) u46 46),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3373,(R (R Z7280 u104 104) u111 111),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z581 68),Z4686,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1469 u30 30) u31 31),Z5654,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2611,(R Z6792 u64 64),Z2611,Z2611⟩,⟨Z3595,(R (R Z7450 u30 30) u111 111),Z3595,Z3595⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4841 u78 78) u109 109),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1790,Z6030,Z1790,Z1790⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6944,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3854,(R (R (R Z7688 u28 28) u30 30) u31 31),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4143,(R (R Z7836 u64 64) u104 104),(R u68 Z173 68)⟩,⟨(R u117 Z1069 117),Z5087,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2083,Z6394,Z2083,Z2083⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7171 u64 64) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4415,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u120 Z1215 120),Z5306,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2316 u46 46),(R Z6650 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3425,(R Z7328 u46 46),Z3425,Z3425⟩⟩,⟨⟨Z612,(R Z4735 u78 78),Z612,Z612⟩,⟨Z1499,Z5701,Z1499,Z1499⟩,⟨Z2666,(R Z6834 u28 28),Z2666,Z2666⟩,⟨Z3671,(R (R Z7483 u46 46) u111 111),Z3671,Z3671⟩⟩,⟨⟨Z864,(R (R Z4878 u78 78) u109 109),Z864,Z864⟩,⟨(R u4 Z1827 4),Z6106,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z6989 u28 28) u111 111),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,⟨Z3881,(R (R Z7711 u28 28) u64 64),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R (R (R Z7719 u28 28) u46 46) u104 104),(R u1 Z7 1)⟩,⟨Z885,(R Z4896 u78 78),Z885,Z885⟩,⟨(R u4 Z1836 4),Z6142,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2845 117),(R (R Z7000 u30 30) u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4166,(R (R Z7852 u64 64) u111 111),(R u1 Z186 1)⟩,⟨(R Z1098 u30 30),Z5109,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6418,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7182 u104 104),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4469,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R Z5332 u109 109),Z1235,Z1235⟩,⟨(R u112 (R u106 Z2385 106) 112),(R (R Z6670 u64 64) u104 104),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3446,(R (R Z7343 u28 28) u30 30),Z3446,Z3446⟩⟩,⟨⟨Z622,(R (R Z4743 u78 78) u109 109),Z622,Z622⟩,⟨(R Z1548 u96 96),Z5723,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u60 Z2680 60),(R (R Z6842 u30 30) u104 104),(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3690,(R Z7497 u46 46),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4032 u78 78),(R Z7743 u30 30),(R u65 Z29 65)⟩,⟨(R u27 Z935 27),(R Z4944 u109 109),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u117 Z1903 117),Z6214,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2916 57),(R Z7042 u28 28),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z250,Z4210,Z250,Z250⟩,⟨Z1123,Z5159,Z1123,Z1123⟩,⟨(R u106 Z2182 106),(R (R Z6497 u28 28) u31 31),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R (R Z3234 u31 31) u59 59) u64 64),Z7220,(R (R (R Z3234 u31 31) u59 59) u64 64),(R (R (R Z3234 u31 31) u59 59) u64 64)⟩⟩,⟨⟨Z461,Z4520,Z461,Z461⟩,⟨(R Z1313 u30 30),Z5521,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u112 Z2499 112),(R Z6739 u31 31),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3498,(R Z7373 u46 46),Z3498,Z3498⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4772 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z5809,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64)⟩,⟨(R u53 Z2731 53),(R (R Z6882 u64 64) u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3737,(R (R Z7587 u28 28) u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4080,(R (R Z7768 u30 30) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),Z5001,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1972 u104 104),Z6274,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2941 121),Z7077,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z309,Z4251,Z309,Z309⟩,⟨Z1157,Z5223,Z1157,Z1157⟩,⟨(R Z2212 u59 59),(R (R Z6554 u30 30) u46 46),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3323,(R Z7250 u30 30),Z3323,Z3323⟩⟩,⟨⟨(R Z545 u91 91),Z4619,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z5557,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩,⟨Z2576,(R Z6770 u31 31),Z2576,Z2576⟩,⟨Z3566,(R (R Z7435 u28 28) u31 31),Z3566,Z3566⟩⟩,⟨⟨Z733,(R Z4798 u78 78),Z733,Z733⟩,⟨(R u106 Z1749 106),(R Z5990 u30 30),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2751 117),(R Z6923 u31 31),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3803,(R (R Z7649 u30 30) u111 111),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4116,(R Z7806 u104 104),(R u68 Z162 68)⟩,⟨(R u53 Z1038 53),Z5050,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6330,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u121 Z2981 121),(R (R Z7133 u30 30) u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4378,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1180,(R Z5277 u109 109),Z1180,Z1180⟩,⟨(R u60 Z2250 60),(R Z6606 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3385,(R (R Z7291 u64 64) u111 111),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z590 68),Z4702,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1475,(R Z5672 u109 109),Z1475,Z1475⟩,⟨(R Z2635 u59 59),(R Z6805 u64 64),(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3616,(R (R Z7457 u31 31) u46 46),Z3616,Z3616⟩⟩,⟨⟨(R u32 Z770 32),(R Z4850 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1803,Z6054,Z1803,Z1803⟩,⟨(R u117 Z2787 117),Z6966,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3862,(R (R (R Z7693 u28 28) u30 30) u46 46),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3976 u78 78),(R (R Z7724 u28 28) u111 111),(R u1 Z13 1)⟩,⟨Z897,Z4912,Z897,Z897⟩,⟨(R u68 Z1853 68),(R Z6156 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2890 120),(R (R Z7006 u31 31) u111 111),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u65 Z208 65),Z4181,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1104,Z5129,Z1104,Z1104⟩,⟨(R u121 Z2125 121),Z6442,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7191 u28 28),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4480,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5365 u109 109),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2413,(R Z6686 u64 64),Z2413,Z2413⟩,⟨Z3456,(R (R Z7349 u28 28) u46 46),Z3456,Z3456⟩⟩,⟨⟨(R Z646 u78 78),(R Z4750 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1593,(R Z5730 u109 109),Z1593,Z1593⟩,⟨(R u120 Z2698 120),(R Z6846 u30 30),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3696,(R (R Z7518 u28 28) u46 46),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4044 u78 78),(R (R Z7750 u30 30) u46 46),(R u65 Z33 65)⟩,⟨Z956,Z4968,Z956,Z956⟩,⟨(R Z1919 u109 109),Z6226,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2928 57),(R Z7049 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z270,(R Z4221 u109 109),Z270,Z270⟩,⟨Z1127,(R Z5166 u109 109),Z1127,Z1127⟩,⟨(R u106 Z2186 106),(R (R Z6510 u28 28) u104 104),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3255,(R Z7235 u111 111),Z3255,Z3255⟩⟩,⟨⟨(R u106 Z476 106),Z4533,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1325,Z5527,Z1325,Z1325⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z6745 u111 111),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3531,(R (R Z7394 u46 46) u64 64),Z3531,Z3531⟩⟩,⟨⟨Z706,(R Z4778 u78 78),Z706,Z706⟩,⟨(R u65 Z1689 65),(R Z5827 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2737 117),Z6902,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3756,(R (R Z7601 u31 31) u46 46),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4088,(R (R Z7776 u31 31) u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),Z5010,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1976 u104 104),Z6286,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2945 121),Z7087,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z317,Z4278,Z317,Z317⟩,⟨Z1163,Z5229,Z1163,Z1163⟩,⟨Z2223,(R (R Z6560 u30 30) u111 111),Z2223,Z2223⟩,⟨Z3341,(R (R Z7256 u30 30) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z555 4),(R Z4642 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5564 u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2598,Z6781,Z2598,Z2598⟩,⟨Z3575,(R (R Z7441 u28 28) u111 111),Z3575,Z3575⟩⟩,⟨⟨Z739,(R (R Z4818 u78 78) u109 109),Z739,Z739⟩,⟨Z1765,(R Z6006 u104 104),Z1765,Z1765⟩,⟨(R u53 Z2759 53),(R Z6935 u28 28),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3823,(R Z7666 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4120,(R (R Z7819 u46 46) u104 104),(R u68 Z166 68)⟩,⟨(R u117 Z1056 117),(R Z5065 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2034,Z6342,Z2034,Z2034⟩,⟨(R u121 Z3039 121),(R (R Z7139 u31 31) u104 104),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4390 u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1184 32),Z5284,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u106 Z2270 106),Z6622,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3412,Z7299,Z3412,Z3412⟩⟩,⟨⟨Z602,Z4708,Z602,Z602⟩,⟨Z1484,Z5679,Z1484,Z1484⟩,⟨Z2649,(R Z6819 u30 30),Z2649,Z2649⟩,⟨Z3620,Z7463,Z3620,Z3620⟩⟩,⟨⟨(R u112 Z793 112),(R Z4857 u78 78),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1814,Z6070,Z1814,Z1814⟩,⟨(R u53 Z2817 53),(R Z6981 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3874,(R (R (R Z7699 u28 28) u31 31) u104 104),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3993 u78 78),(R (R (R Z7731 u28 28) u64 64) u111 111),(R u65 Z20 65)⟩,⟨Z908,Z4919,Z908,Z908⟩,⟨(R u68 Z1864 68),Z6182,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2900 120),(R (R Z7023 u46 46) u104 104),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u65 Z218 65),Z4185,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1113,Z5137,Z1113,Z1113⟩,⟨(R u106 Z2171 106),Z6466,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3200,(R Z7196 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z427 65),Z4493,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),Z5388,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2417,Z6716,Z2417,Z2417⟩,⟨Z3470,(R (R Z7356 u30 30) u104 104),Z3470,Z3470⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4756 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5745,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R Z2716 u124 124),(R (R Z6852 u31 31) u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3725,(R (R Z7527 u30 30) u46 46),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4048 u78 78),(R (R (R Z7758 u30 30) u64 64) u104 104),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z968 u91 91),Z4974,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1948 u46 46),(R Z6250 u28 28),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2932 121),(R Z7059 u31 31),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z279 u78 78),Z4234,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1132,Z5181,Z1132,Z1132⟩,⟨Z2190,(R (R Z6521 u28 28) u111 111),Z2190,Z2190⟩,⟨(R Z3261 u111 111),(R Z7240 u28 28),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u27 Z512 27),Z4598,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1335,(R Z5534 u109 109),Z1335,Z1335⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6749,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3539,(R Z7413 u30 30),Z3539,Z3539⟩⟩,⟨⟨Z712,(R Z4785 u78 78),Z712,Z712⟩,⟨(R u65 Z1703 65),Z5856,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2741 117),Z6912,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3780,(R (R Z7619 u46 46) u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4097,(R (R (R Z7784 u31 31) u104 104) u111 111),(R u4 Z144 4)⟩,⟨(R u68 Z1013 68),Z5028,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1986,(R Z6305 u28 28),Z1986,Z1986⟩,⟨(R u60 (R u57 Z2950 57) 60),(R (R Z7118 u28 28) u30 30),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨Z328,Z4294,Z328,Z328⟩,⟨Z1169,Z5249,Z1169,Z1169⟩,⟨Z2235,(R Z6570 u31 31),Z2235,Z2235⟩,⟨Z3355,(R Z7269 u111 111),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z574 68),(R Z4647 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5579,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2607,(R Z6787 u104 104),Z2607,Z2607⟩,⟨Z3591,(R (R Z7447 u30 30) u104 104),Z3591,Z3591⟩⟩,⟨⟨Z748,(R Z4825 u78 78),Z748,Z748⟩,⟨Z1782,(R Z6018 u111 111),Z1782,Z1782⟩,⟨(R u53 Z2763 53),Z6941,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3837,(R Z7681 u64 64),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4134,(R (R Z7827 u46 46) u111 111),(R u68 Z170 68)⟩,⟨(R u117 Z1064 117),Z5072,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2054 u48 48) u56 56),Z6370,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R Z7144 u31 31) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z4404,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1196 32),Z5301,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6638 u46 46),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3420,(R Z7304 u111 111),Z3420,Z3420⟩⟩,⟨⟨Z607,Z4732,Z607,Z607⟩,⟨Z1496,Z5696,Z1496,Z1496⟩,⟨Z2661,(R (R Z6829 u28 28) u30 30),Z2661,Z2661⟩,⟨Z3645,(R (R Z7475 u46 46) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z849 65),(R Z4871 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R Z6090 u111 111),Z1818,Z1818⟩,⟨(R u53 Z2821 53),(R (R Z6986 u28 28) u104 104),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3878,(R (R (R Z7704 u28 28) u31 31) u64 64),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4008 u78 78),(R (R (R Z7737 u30 30) u31 31) u46 46),(R u65 Z24 65)⟩,⟨Z915,(R Z4929 u109 109),Z915,Z915⟩,⟨(R u53 Z1877 53),(R Z6200 u31 31),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u120 (R Z2908 u104 104) 120),(R (R Z7031 u46 46) u111 111),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z237,Z4197,Z237,Z237⟩,⟨Z1118,Z5143,Z1118,Z1118⟩,⟨(R u106 Z2177 106),(R Z6492 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3209,Z7200,Z3209,Z3209⟩⟩,⟨⟨Z436,Z4510,Z436,Z436⟩,⟨Z1288,(R Z5396 u109 109),Z1288,Z1288⟩,⟨Z2421,Z6733,Z2421,Z2421⟩,⟨Z3488,(R (R Z7361 u30 30) u64 64),Z3488,Z3488⟩⟩,⟨⟨Z657,(R Z4766 u78 78),Z657,Z657⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5794 u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2725 53),(R (R Z6873 u64 64) u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3730,(R Z7574 u46 46),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4066,(R (R (R Z7763 u30 30) u46 46) u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),Z4993,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1968,(R Z6260 u31 31),Z1968,Z1968⟩,⟨(R u121 Z2936 121),(R Z7071 u28 28),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z302,Z4247,Z302,Z302⟩,⟨(R Z1151 u31 31),Z5192,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2198,(R (R Z6530 u28 28) u64 64),Z2198,Z2198⟩,⟨(R u120 (R u112 Z3298 112) 120),(R (R Z7244 u28 28) u46 46),(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨(R Z540 u91 91),Z4604,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1339,Z5541,Z1339,Z1339⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6761 u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3548,(R Z7428 u104 104),Z3548,Z3548⟩⟩,⟨⟨Z720,(R (R Z4791 u78 78) u109 109),Z720,Z720⟩,⟨Z1724,Z5966,Z1724,Z1724⟩,⟨(R u117 Z2747 117),(R Z6916 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3789,(R (R Z7640 u28 28) u111 111),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4104,(R (R (R Z7793 u31 31) u46 46) u64 64),(R u4 Z157 4)⟩,⟨(R u53 Z1027 53),(R Z5035 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2016,(R Z6316 u31 31),Z2016,Z2016⟩,⟨(R u121 Z2977 121),(R (R Z7127 u28 28) u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z333,Z4310,Z333,Z333⟩,⟨Z1176,Z5259,Z1176,Z1176⟩,⟨Z2239,(R (R Z6592 u31 31) u111 111),Z2239,Z2239⟩,⟨Z3375,(R (R Z7282 u64 64) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z583 68),Z4688,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5655 u109 109),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2613,(R Z6795 u28 28),Z2613,Z2613⟩,⟨Z3596,(R Z7451 u30 30),Z3596,Z3596⟩⟩,⟨⟨(R Z756 u111 111),(R Z4843 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1793,Z6034,Z1793,Z1793⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6945 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,⟨Z3858,(R (R Z7689 u28 28) u30 30),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4146,(R (R (R Z7837 u46 46) u104 104) u111 111),(R u68 Z174 68)⟩,⟨Z1076,Z5103,Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z6402,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7173,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4416,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u120 Z1218 120),Z5312,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2318 u46 46),(R Z6654 u104 104),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3427,(R Z7331 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z614,(R Z4737 u78 78),Z614,Z614⟩,⟨Z1531,Z5707,Z1531,Z1531⟩,⟨(R u60 Z2668 60),(R (R Z6835 u28 28) u46 46),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3675,(R (R Z7485 u46 46) u64 64),Z3675,Z3675⟩⟩,⟨⟨Z873,(R (R Z4881 u78 78) u109 109),Z873,Z873⟩,⟨(R u4 Z1828 4),Z6110,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z6991 u28 28) u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,⟨Z3882,(R (R Z7712 u28 28) u104 104),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3907,(R (R (R Z7720 u28 28) u104 104) u111 111),(R u1 Z8 1)⟩,⟨Z887,(R Z4897 u78 78),Z887,Z887⟩,⟨(R u4 Z1837 4),(R Z6146 u104 104),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2846 117),(R Z7002 u31 31),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4167,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1100 u30 30),Z5110,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6422,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7184 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4470,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5354,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z6674 u46 46),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3451,(R Z7346 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z623,(R Z4745 u78 78),Z623,Z623⟩,⟨(R (R Z1549 u78 78) u96 96),Z5724,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u60 Z2681 60),(R Z6843 u30 30),(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3691,(R Z7501 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4041 u78 78),(R (R Z7745 u30 30) u111 111),(R u65 Z30 65)⟩,⟨Z940,Z4950,Z940,Z940⟩,⟨(R u117 Z1907 117),(R Z6218 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2917 57),(R Z7043 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z251,Z4217,Z251,Z251⟩,⟨Z1124,Z5160,Z1124,Z1124⟩,⟨(R u106 Z2183 106),(R (R Z6498 u28 28) u31 31),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R (R Z3237 u31 31) u59 59),(R Z7223 u46 46),(R (R Z3237 u31 31) u59 59),(R (R Z3237 u31 31) u59 59)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4521 u109 109),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5523,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6740,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3505,(R (R Z7384 u46 46) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4773 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z5810,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨(R u53 Z2732 53),(R Z6890 u28 28),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3738,(R Z7590 u30 30),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4085,(R (R Z7772 u31 31) u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),Z5003,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1973 u104 104),(R Z6278 u46 46),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2942 121),(R Z7078 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z310,Z4252,Z310,Z310⟩,⟨Z1158,Z5224,Z1158,Z1158⟩,⟨(R Z2215 u59 59),(R (R Z6556 u30 30) u46 46),(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨Z3331,(R (R Z7251 u30 30) u104 104),Z3331,Z3331⟩⟩,⟨⟨Z546,Z4620,Z546,Z546⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z5558,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨Z2581,(R Z6775 u46 46),Z2581,Z2581⟩,⟨Z3570,(R (R Z7438 u28 28) u104 104),Z3570,Z3570⟩⟩,⟨⟨Z734,(R Z4814 u78 78),Z734,Z734⟩,⟨(R u106 Z1752 106),(R Z5994 u31 31),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2752 117),(R Z6928 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3806,(R (R Z7651 u30 30) u64 64),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4117,Z7810,(R u68 Z163 68)⟩,⟨(R u53 Z1039 53),Z5056,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6334 u46 46),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7134 u30 30) u111 111),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4379,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1181,Z5279,Z1181,Z1181⟩,⟨(R u60 Z2252 60),Z6610,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3386,(R Z7296 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z592 68),Z4704,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1476,Z5674,Z1476,Z1476⟩,⟨(R Z2639 u59 59),(R Z6807 u28 28),(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3617,(R (R Z7458 u31 31) u111 111),Z3617,Z3617⟩⟩,⟨⟨(R u32 Z772 32),(R (R Z4851 u78 78) u109 109),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1805,(R Z6058 u28 28),Z1805,Z1805⟩,⟨(R u117 Z2788 117),(R Z6970 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3866,(R (R (R Z7694 u28 28) u30 30) u111 111),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3982 u78 78),(R (R Z7726 u28 28) u64 64),(R u1 Z14 1)⟩,⟨Z899,(R Z4913 u109 109),Z899,Z899⟩,⟨(R u68 Z1854 68),(R Z6158 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2894 120),(R (R Z7008 u31 31) u64 64),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u65 Z212 65),Z4182,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1105,(R Z5130 u109 109),Z1105,Z1105⟩,⟨(R u106 Z2164 106),(R Z6450 u28 28),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7192 u30 30),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4482 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5371,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2414,(R (R Z6690 u46 46) u111 111),Z2414,Z2414⟩,⟨Z3458,(R (R Z7350 u28 28) u111 111),Z3458,Z3458⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4751 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1594,(R Z5731 u109 109),Z1594,Z1594⟩,⟨(R u120 Z2699 120),(R (R Z6847 u30 30) u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3719,(R (R Z7519 u28 28) u111 111),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4045 u78 78),(R (R Z7751 u30 30) u111 111),(R u65 Z34 65)⟩,⟨(R Z964 u91 91),Z4970,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1924,(R Z6230 u64 64),Z1924,Z1924⟩,⟨(R (R u57 Z2929 57) u59 59),(R Z7052 u64 64),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4222 u109 109),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1128,(R Z5170 u109 109),Z1128,Z1128⟩,⟨(R u106 Z2187 106),(R Z6514 u28 28),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3258 u111 111),(R Z7237 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u106 Z482 106),Z4548,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1326,Z5530,Z1326,Z1326⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6746,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3534,(R (R Z7396 u64 64) u111 111),Z3534,Z3534⟩⟩,⟨⟨Z707,(R Z4779 u78 78),Z707,Z707⟩,⟨(R u65 Z1692 65),(R Z5830 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2738 117),Z6904,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3763,(R (R Z7604 u31 31) u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4089 u109 109),(R (R Z7779 u31 31) u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),Z5011,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1977,Z6294,Z1977,Z1977⟩,⟨Z2946,(R Z7091 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z321,(R Z4282 u109 109),Z321,Z321⟩,⟨Z1164,Z5230,Z1164,Z1164⟩,⟨Z2224,(R Z6562 u30 30),Z2224,Z2224⟩,⟨Z3351,(R (R Z7261 u31 31) u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z557 4),(R Z4643 u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5565 u109 109),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2599,(R Z6782 u28 28),Z2599,Z2599⟩,⟨Z3577,(R (R Z7443 u28 28) u64 64),Z3577,Z3577⟩⟩,⟨⟨Z742,(R Z4820 u78 78),Z742,Z742⟩,⟨Z1770,Z6010,Z1770,Z1770⟩,⟨(R u53 Z2760 53),(R Z6936 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3830,(R Z7672 u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4122,(R Z7821 u104 104),(R u68 Z167 68)⟩,⟨(R u117 Z1058 117),Z5067,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2051 u48 48) u56 56),Z6350,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7140 u31 31),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4391 u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1187 32),(R Z5287 u109 109),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u112 Z2273 112),(R Z6626 u64 64),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3413,(R Z7301 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z603,Z4729,Z603,Z603⟩,⟨Z1485,(R Z5682 u109 109),Z1485,Z1485⟩,⟨Z2658,(R Z6820 u31 31),Z2658,Z2658⟩,⟨Z3635,(R Z7464 u46 46),Z3635,Z3635⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4858 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1815,(R Z6078 u104 104),Z1815,Z1815⟩,⟨(R u53 Z2818 53),(R (R Z6982 u28 28) u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3875,(R (R Z7700 u28 28) u31 31),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3994 u78 78),(R (R Z7732 u28 28) u64 64),(R u65 Z21 65)⟩,⟨Z911,Z4920,Z911,Z911⟩,⟨(R Z1865 u104 104),(R Z6190 u28 28),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2903 120),(R (R Z7026 u64 64) u104 104),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u65 Z219 65),Z4186,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1114,Z5139,Z1114,Z1114⟩,⟨(R u106 Z2173 106),(R Z6470 u104 104),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3204,Z7197,Z3204,Z3204⟩⟩,⟨⟨(R u65 Z428 65),Z4494,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),Z5389,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2418,(R Z6720 u28 28),Z2418,Z2418⟩,⟨Z3471,(R Z7357 u30 30),Z3471,Z3471⟩⟩,⟨⟨(R Z651 u109 109),(R Z4757 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5752,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2721 53),(R (R Z6853 u31 31) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3726,(R (R Z7530 u30 30) u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4052,(R (R Z7759 u30 30) u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z969 u91 91),Z4977,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1949 u46 46),(R Z6254 u30 30),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2933 121),(R Z7064 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z280 u78 78),Z4235,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1135,Z5182,Z1135,Z1135⟩,⟨Z2193,(R (R Z6522 u28 28) u111 111),Z2193,Z2193⟩,⟨(R Z3263 u111 111),(R Z7241 u28 28),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z515,Z4600,Z515,Z515⟩,⟨Z1336,Z5536,Z1336,Z1336⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6753 u28 28),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3540,(R Z7419 u46 46),Z3540,Z3540⟩⟩,⟨⟨Z714,(R Z4787 u78 78),Z714,Z714⟩,⟨Z1706,Z5862,Z1706,Z1706⟩,⟨(R u117 Z2742 117),(R Z6913 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3784,(R (R Z7631 u64 64) u111 111),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4101,(R (R (R Z7786 u31 31) u64 64) u104 104),(R u4 Z153 4)⟩,⟨(R u68 Z1015 68),(R Z5030 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1995,(R Z6306 u28 28),Z1995,Z1995⟩,⟨(R u57 Z2951 57),(R (R Z7122 u28 28) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z329,Z4306,Z329,Z329⟩,⟨Z1172,Z5253,Z1172,Z1172⟩,⟨(R Z2236 u111 111),(R (R Z6578 u31 31) u104 104),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3357,(R Z7271 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z577 68),(R Z4648 u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5580,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2608,(R Z6789 u46 46),Z2608,Z2608⟩,⟨Z3593,(R Z7448 u30 30),Z3593,Z3593⟩⟩,⟨⟨(R Z753 u111 111),(R Z4838 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1787,Z6022,Z1787,Z1787⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6942 u46 46),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3840,(R (R Z7684 u46 46) u64 64),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4135,(R (R Z7831 u64 64) u111 111),(R u68 Z171 68)⟩,⟨(R u117 Z1065 117),Z5077,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6386 u46 46),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R Z7167 u46 46) u111 111),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),Z4413,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1205 u56 56),Z5302,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2308,(R Z6642 u111 111),Z2308,Z2308⟩,⟨Z3422,(R Z7306 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z608,(R Z4733 u78 78),Z608,Z608⟩,⟨Z1497,Z5697,Z1497,Z1497⟩,⟨Z2662,(R (R Z6830 u28 28) u31 31),Z2662,Z2662⟩,⟨Z3647,(R (R Z7476 u104 104) u111 111),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z851 65),(R Z4874 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),Z6094,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2822 53),(R Z6987 u28 28),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3879,(R (R Z7706 u28 28) u104 104),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4016 u78 78),(R (R (R Z7738 u30 30) u31 31) u111 111),(R u65 Z25 65)⟩,⟨Z917,Z4935,Z917,Z917⟩,⟨(R u53 Z1879 53),Z6202,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R Z2909 u104 104) 120),(R Z7034 u111 111),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨Z243,Z4198,Z243,Z243⟩,⟨Z1119,Z5146,Z1119,Z1119⟩,⟨(R u106 Z2179 106),(R (R Z6493 u28 28) u30 30),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3211,(R Z7201 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z440,Z4517,Z440,Z440⟩,⟨Z1296,Z5407,Z1296,Z1296⟩,⟨(R u112 Z2492 112),Z6734,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3489,(R (R Z7366 u31 31) u46 46),Z3489,Z3489⟩⟩,⟨⟨Z663,(R Z4767 u78 78),Z663,Z663⟩,⟨(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R Z5795 u109 109),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨(R u53 Z2726 53),(R Z6875 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3732,(R Z7580 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4068,(R (R (R Z7765 u30 30) u46 46) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),(R Z4994 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1969,Z6262,Z1969,Z1969⟩,⟨(R u121 Z2937 121),(R Z7072 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z303,Z4248,Z303,Z303⟩,⟨(R Z1153 u31 31),(R Z5200 u109 109),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2202,(R Z6538 u30 30),Z2202,Z2202⟩,⟨(R u120 (R u112 Z3304 112) 120),(R (R Z7245 u28 28) u111 111),(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨Z541,Z4614,Z541,Z541⟩,⟨Z1340,(R Z5551 u109 109),Z1340,Z1340⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6764,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3550,(R Z7430 u46 46),Z3550,Z3550⟩⟩,⟨⟨Z723,(R Z4793 u78 78),Z723,Z723⟩,⟨(R Z1734 u42 42),Z5970,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2748 117),Z6917,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3791,(R Z7641 u28 28),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4113,(R (R (R Z7795 u31 31) u64 64) u111 111),(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),Z5045,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2022,Z6318,Z2022,Z2022⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7128 u30 30) u31 31),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z334,Z4311,Z334,Z334⟩,⟨Z1177,(R Z5260 u109 109),Z1177,Z1177⟩,⟨(R Z2240 u111 111),(R Z6594 u31 31),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3380,(R Z7284 u111 111),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z586 68),Z4690,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5658,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2620,(R Z6796 u30 30),Z2620,Z2620⟩,⟨Z3613,(R (R Z7452 u30 30) u64 64),Z3613,Z3613⟩⟩,⟨⟨(R Z757 u111 111),(R Z4844 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1796,Z6038,Z1796,Z1796⟩,⟨(R u117 Z2784 117),(R Z6960 u28 28),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3859,(R (R Z7690 u28 28) u30 30),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z175,Z4154,(R (R Z7838 u46 46) u104 104),Z175⟩,⟨Z1082,Z5104,Z1082,Z1082⟩,⟨(R u57 Z2097 57),(R Z6406 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7177 u28 28),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4417,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u120 Z1221 120),Z5328,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2319 u46 46),(R (R Z6658 u46 46) u104 104),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3441,(R Z7332 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z615,(R Z4739 u78 78),Z615,Z615⟩,⟨Z1533,(R Z5717 u109 109),Z1533,Z1533⟩,⟨Z2670,(R (R Z6836 u28 28) u111 111),Z2670,Z2670⟩,⟨Z3684,(R Z7486 u111 111),Z3684,Z3684⟩⟩,⟨⟨Z877,(R (R Z4882 u78 78) u109 109),Z877,Z877⟩,⟨(R u4 Z1831 4),(R Z6126 u28 28),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z6992 u30 30) u31 31),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,⟨Z3883,(R Z7713 u28 28),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3919,(R (R (R Z7722 u28 28) u64 64) u104 104),(R u1 Z11 1)⟩,⟨Z892,(R Z4903 u78 78),Z892,Z892⟩,⟨(R u4 Z1838 4),Z6150,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2847 117),(R (R Z7003 u31 31) u104 104),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4169,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1101 u30 30),Z5113,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6426 u104 104),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3158,(R Z7185 u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u1 Z398 1),Z4471,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),Z5362,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2391 106),(R Z6678 u111 111),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3452,(R (R Z7347 u28 28) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z637,(R Z4746 u78 78),Z637,Z637⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5726 u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u120 Z2693 120),(R (R Z6844 u30 30) u46 46),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3692,(R (R Z7512 u28 28) u30 30),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4042 u78 78),(R (R Z7747 u30 30) u64 64),(R u65 Z31 65)⟩,⟨Z944,Z4951,Z944,Z944⟩,⟨(R u117 Z1909 117),(R Z6222 u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2918 57),(R Z7047 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z257,Z4218,Z257,Z257⟩,⟨Z1125,Z5163,Z1125,Z1125⟩,⟨(R u106 Z2184 106),(R Z6502 u28 28),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3244,(R Z7224 u111 111),Z3244,Z3244⟩⟩,⟨⟨(R Z464 u42 42),(R Z4522 u109 109),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1320,(R Z5524 u109 109),Z1320,Z1320⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z6742 u104 104),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3527,(R (R Z7385 u104 104) u111 111),Z3527,Z3527⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4775 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1659,Z5816,Z1659,Z1659⟩,⟨(R u53 Z2735 53),(R Z6895 u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3739,(R (R Z7593 u30 30) u46 46),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4086,(R (R Z7773 u31 31) u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5004 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1974 u104 104),(R Z6280 u46 46),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2943 121),(R Z7079 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z315,Z4258,Z315,Z315⟩,⟨Z1160,Z5226,Z1160,Z1160⟩,⟨Z2217,(R (R Z6557 u30 30) u111 111),Z2217,Z2217⟩,⟨Z3337,(R (R Z7253 u30 30) u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z548 4),(R Z4629 u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R Z5560 u109 109),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59)⟩,⟨Z2582,(R Z6776 u111 111),Z2582,Z2582⟩,⟨Z3572,(R Z7439 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z736,(R Z4815 u78 78),Z736,Z736⟩,⟨(R u106 Z1755 106),Z5998,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2753,(R Z6929 u111 111),Z2753,Z2753⟩,⟨Z3808,(R (R Z7656 u31 31) u46 46),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4118,(R Z7811 u64 64),(R u68 Z164 68)⟩,⟨(R u53 Z1041 53),Z5059,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2029 u111 111),(R Z6336 u46 46),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z3036 121),(R Z7135 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4386,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1182,Z5280,Z1182,Z1182⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6614 u46 46),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3388,(R Z7297 u30 30),Z3388,Z3388⟩⟩,⟨⟨Z595,Z4705,Z595,Z595⟩,⟨Z1479,Z5675,Z1479,Z1479⟩,⟨Z2647,(R Z6808 u30 30),Z2647,Z2647⟩,⟨Z3618,(R (R Z7460 u31 31) u64 64),Z3618,Z3618⟩⟩,⟨⟨(R Z780 u48 48),(R Z4853 u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1808,(R Z6062 u30 30),Z1808,Z1808⟩,⟨(R u117 Z2789 117),(R Z6972 u30 30),(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3868,(R (R (R Z7696 u28 28) u30 30) u64 64),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3984 u78 78),(R (R (R Z7727 u28 28) u46 46) u111 111),(R u1 Z16 1)⟩,⟨Z901,Z4915,Z901,Z901⟩,⟨(R u68 Z1859 68),Z6170,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2896 120),(R Z7018 u46 46),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u65 Z213 65),Z4183,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1107,Z5132,Z1107,Z1107⟩,⟨(R u106 Z2167 106),(R Z6454 u30 30),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7193 u31 31),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4490,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z5372,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2415,(R (R Z6692 u46 46) u111 111),Z2415,Z2415⟩,⟨Z3467,(R (R Z7352 u28 28) u64 64),Z3467,Z3467⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4752 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1595,Z5741,Z1595,Z1595⟩,⟨(R u120 Z2704 120),(R (R Z6850 u31 31) u104 104),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3721,(R Z7520 u28 28),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z35,(R Z4046 u78 78),(R (R Z7753 u30 30) u64 64),Z35⟩,⟨Z966,(R Z4971 u109 109),Z966,Z966⟩,⟨Z1937,Z6234,Z1937,Z1937⟩,⟨(R u121 Z2930 121),(R Z7057 u28 28),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z276 u78 78),Z4230,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1129,(R Z5171 u109 109),Z1129,Z1129⟩,⟨(R u106 Z2188 106),(R (R Z6518 u28 28) u46 46),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3259,(R (R Z7238 u28 28) u30 30),Z3259,Z3259⟩⟩,⟨⟨(R Z487 u78 78),Z4551,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1328,Z5531,Z1328,Z1328⟩,⟨(R u112 (R Z2506 u104 104) 112),(R Z6747 u64 64),(R u112 (R Z2506 u104 104) 112),(R u112 (R Z2506 u104 104) 112)⟩,⟨Z3536,(R Z7407 u46 46),Z3536,Z3536⟩⟩,⟨⟨Z709,(R Z4782 u78 78),Z709,Z709⟩,⟨(R u65 Z1698 65),(R Z5831 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2739 117),(R Z6906 u28 28),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3775,(R Z7608 u46 46),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4090 u109 109),(R (R Z7781 u31 31) u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5021 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1982,Z6298,Z1982,Z1982⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7097 u30 30),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨Z322,Z4290,Z322,Z322⟩,⟨Z1165,Z5233,Z1165,Z1165⟩,⟨Z2225,(R (R Z6566 u30 30) u64 64),Z2225,Z2225⟩,⟨Z3352,(R (R Z7262 u31 31) u111 111),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z561 4),(R Z4644 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5575,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2601,(R Z6783 u30 30),Z2601,Z2601⟩,⟨Z3579,(R (R Z7444 u30 30) u31 31),Z3579,Z3579⟩⟩,⟨⟨Z743,(R Z4821 u78 78),Z743,Z743⟩,⟨Z1771,(R Z6014 u46 46),Z1771,Z1771⟩,⟨(R u53 Z2761 53),(R Z6937 u31 31),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3833,(R (R Z7674 u46 46) u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4126,(R (R Z7822 u64 64) u104 104),(R u68 Z168 68)⟩,⟨(R u117 Z1059 117),Z5068,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2052 u48 48),(R Z6358 u28 28),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u60 Z3066 60),(R (R Z7141 u31 31) u46 46),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u4 Z352 4),Z4398,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1190 32),(R Z5290 u109 109),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u112 Z2275 112),(R Z6630 u104 104),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3415,Z7302,Z3415,Z3415⟩⟩,⟨⟨Z605,Z4730,Z605,Z605⟩,⟨Z1487,(R Z5685 u109 109),Z1487,Z1487⟩,⟨Z2659,(R Z6823 u104 104),Z2659,Z2659⟩,⟨Z3641,(R Z7465 u111 111),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4868 u78 78) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1816,Z6082,Z1816,Z1816⟩,⟨(R u53 Z2819 53),(R (R Z6983 u28 28) u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3876,(R (R (R Z7701 u28 28) u31 31) u46 46),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3995 u78 78),(R (R (R Z7735 u30 30) u31 31) u104 104),(R u65 Z22 65)⟩,⟨Z913,Z4926,Z913,Z913⟩,⟨Z1871,(R Z6194 u30 30),Z1871,Z1871⟩,⟨(R u120 (R Z2906 u104 104) 120),(R Z7028 u111 111),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨Z225,Z4187,Z225,Z225⟩,⟨Z1116,(R Z5140 u109 109),Z1116,Z1116⟩,⟨(R u106 Z2175 106),(R Z6482 u111 111),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3205,(R Z7198 u46 46),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z430 65),Z4506,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R Z5392 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2419,(R Z6721 u30 30),Z2419,Z2419⟩,⟨Z3472,(R (R Z7358 u30 30) u46 46),Z3472,Z3472⟩⟩,⟨⟨Z653,(R Z4759 u78 78),Z653,Z653⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5790 u109 109),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2722 53),(R (R Z6855 u31 31) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3727,(R (R Z7535 u31 31) u46 46),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4056,(R (R Z7760 u30 30) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,Z4978,Z970,Z970⟩,⟨Z1957,(R Z6256 u30 30),Z1957,Z1957⟩,⟨(R u121 Z2934 121),(R Z7065 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z281,Z4245,Z281,Z281⟩,⟨Z1136,Z5185,Z1136,Z1136⟩,⟨Z2194,(R Z6526 u28 28),Z2194,Z2194⟩,⟨(R u120 Z3292 120),(R (R Z7242 u28 28) u104 104),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z526,Z4601,Z526,Z526⟩,⟨Z1337,Z5537,Z1337,Z1337⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6754 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3545,(R Z7422 u64 64),Z3545,Z3545⟩⟩,⟨⟨Z716,(R Z4788 u78 78),Z716,Z716⟩,⟨Z1712,Z5868,Z1712,Z1712⟩,⟨(R u117 Z2744 117),(R Z6914 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3786,(R (R Z7633 u28 28) u30 30),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4102,(R (R Z7790 u31 31) u64 64),(R u4 Z154 4)⟩,⟨(R u68 Z1016 68),(R Z5031 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1998,(R Z6310 u30 30),Z1998,Z1998⟩,⟨(R u57 Z2953 57),(R Z7123 u28 28),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z330,Z4308,Z330,Z330⟩,⟨Z1174,Z5256,Z1174,Z1174⟩,⟨(R Z2237 u111 111),(R (R Z6586 u31 31) u46 46),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3359,(R Z7275 u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z580 68),Z4673,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,Z5586,Z1447,Z1447⟩,⟨Z2609,(R Z6790 u111 111),Z2609,Z2609⟩,⟨Z3594,(R (R Z7449 u30 30) u46 46),Z3594,Z3594⟩⟩,⟨⟨(R Z754 u111 111),(R Z4840 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1788,(R Z6026 u64 64),Z1788,Z1788⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6943 u111 111),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3841,(R (R Z7686 u64 64) u111 111),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4142,(R Z7835 u104 104),(R u68 Z172 68)⟩,⟨(R u117 Z1067 117),(R Z5080 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6390 u111 111),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R Z7169 u46 46) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4414,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u120 Z1212 120),Z5305,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2310,Z6646,Z2310,Z2310⟩,⟨Z3424,(R Z7321 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z609,(R Z4734 u78 78),Z609,Z609⟩,⟨Z1498,Z5700,Z1498,Z1498⟩,⟨Z2665,(R (R Z6833 u28 28) u104 104),Z2665,Z2665⟩,⟨Z3651,(R Z7480 u111 111),Z3651,Z3651⟩⟩,⟨⟨Z859,(R Z4875 u78 78),Z859,Z859⟩,⟨(R u4 Z1825 4),(R Z6098 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z6988 u28 28) u46 46),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3880,(R Z7707 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4028 u78 78),(R (R (R Z7740 u30 30) u31 31) u64 64),(R u65 Z26 65)⟩,⟨(R u27 Z922 27),Z4940,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u53 Z1885 53),Z6206,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R Z2910 u104 104) 120),(R (R Z7035 u64 64) u111 111),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨Z248,Z4199,Z248,Z248⟩,⟨Z1120,Z5147,Z1120,Z1120⟩,⟨(R u106 Z2180 106),(R (R Z6494 u28 28) u30 30),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3232 u59 59) u64 64),(R Z7212 u111 111),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨Z446,Z4518,Z446,Z446⟩,⟨(R (R Z1310 u28 28) u30 30),Z5411,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u112 Z2493 112),(R Z6737 u28 28),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3491,(R (R Z7367 u31 31) u111 111),Z3491,Z3491⟩⟩,⟨⟨(R Z673 u30 30),(R Z4768 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),Z5805,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨(R u53 Z2728 53),(R (R Z6878 u46 46) u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3733,(R (R Z7584 u28 28) u46 46),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4074,(R (R Z7766 u30 30) u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),Z4997,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1970,Z6266,Z1970,Z1970⟩,⟨(R u121 Z2938 121),(R Z7073 u31 31),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z304,Z4249,Z304,Z304⟩,⟨(R Z1154 u31 31),Z5206,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2207,(R (R Z6546 u30 30) u104 104),Z2207,Z2207⟩,⟨Z3317,(R (R Z7247 u28 28) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z543 u91 91),Z4616,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u27 Z1355 27),Z5553,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6768 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3563,(R Z7433 u64 64),Z3563,Z3563⟩⟩,⟨⟨(R Z728 u31 31),(R Z4794 u78 78),(R Z728 u31 31),(R Z728 u31 31)⟩,⟨(R u106 Z1743 106),Z5974,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2749 117),(R Z6921 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3792,(R (R Z7642 u28 28) u64 64),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4114,(R Z7797 u104 104),(R u68 Z160 68)⟩,⟨(R u53 Z1033 53),Z5046,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6322,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u121 Z2979 121),(R (R Z7131 u30 30) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4374,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1178,Z5266,Z1178,Z1178⟩,⟨(R Z2241 u111 111),(R (R Z6600 u31 31) u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3382,(R (R Z7287 u46 46) u111 111),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z587 68),Z4692,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1472 u30 30),Z5661,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2623,Z6798,Z2623,Z2623⟩,⟨Z3614,(R (R Z7455 u31 31) u104 104),Z3614,Z3614⟩⟩,⟨⟨Z758,(R Z4847 u78 78),Z758,Z758⟩,⟨Z1799,Z6042,Z1799,Z1799⟩,⟨(R u117 Z2785 117),(R Z6961 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3860,(R (R (R Z7691 u28 28) u30 30) u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4158 u109 109),(R (R (R Z7841 u64 64) u104 104) u111 111),(R u1 Z176 1)⟩,⟨Z1088,Z5106,Z1088,Z1088⟩,⟨(R u57 Z2100 57),(R Z6410 u30 30),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7178 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z384 u104 104),Z4418,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u120 Z1224 120),Z5329,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2320 u46 46),(R (R Z6662 u104 104) u111 111),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3443,(R Z7339 u46 46),Z3443,Z3443⟩⟩,⟨⟨Z620,(R Z4740 u78 78),Z620,Z620⟩,⟨Z1535,Z5719,Z1535,Z1535⟩,⟨(R u60 Z2674 60),(R (R Z6838 u28 28) u64 64),(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3686,(R (R Z7487 u64 64) u111 111),Z3686,Z3686⟩⟩,⟨⟨Z879,(R Z4892 u78 78),Z879,Z879⟩,⟨(R u4 Z1833 4),(R Z6130 u30 30),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2843 117),(R (R Z6997 u30 30) u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3884,(R (R Z7715 u28 28) u111 111),Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31176 ok31176)
