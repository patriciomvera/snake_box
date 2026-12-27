import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s37686 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490145) (lf 90117) (lf 90117)) (node (lf 125906229469349) (lf 15435874400) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369543875) (lf 1022431476434206768) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563297027211302) (lf 6789194535126662774806) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1646737) (lf 12483354682) (lf 1646737) (lf 1646737)) (node (lf 103915728511141) (lf 9371873825534146887724) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832771213) (lf 6124958620587021942796) (lf 14832771213) (lf 14832771213)) (node (lf 62129454063665) (lf 846766896878944292) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 8926216246) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286613) (lf 1144030862041284692) (lf 33538930286613) (lf 33538930286613)) (node (lf 46734814781461) (lf 7010429358823966933006) (lf 46734814781461) (lf 46734814781461)) (node (lf 141304358887615) (lf 1153043562209460272) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10404369013426501148682) (lf 12080037940) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 855786745484361882) (lf 1022424877485293588) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12765696389844702937114) (lf 8191029990041315360788) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3440941) (lf 8191327250706466537534) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (node (lf 1035920284480454790) (lf 9297933719155262193694) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127007486189767) (lf 140752723574840) (lf 127007486189767) (lf 127007486189767)) (node (lf 893003) (lf 1153024868766679062) (lf 893003) (lf 893003))) (node (node (lf 13624270987) (lf 786439) (lf 13624270987) (lf 13624270987)) (node (lf 12819243179) (lf 113257214492726) (lf 12819243179) (lf 12819243179)) (node (lf 52232104501263) (lf 6051225687487578062860) (lf 52232104501263) (lf 52232104501263)) (node (lf 1859795) (lf 6936804525309719674918) (lf 1859795) (lf 1859795))) (node (node (lf 117108257235091) (lf 113258624057422) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973625493) (lf 1144039658134208608) (lf 101716973625493) (lf 101716973625493)) (node (lf 990909030104334484) (lf 675618016410648590) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3178761) (lf 990899682509619256) (lf 3178761) (lf 3178761))) (node (node (lf 6375596055) (lf 737334) (lf 6375596055) (lf 6375596055)) (node (lf 139100905971885) (lf 1022435872735952918) (lf 139100905971885) (lf 139100905971885)) (node (lf 52232909938767) (lf 990888684977258516) (lf 52232909938767) (lf 52232909938767)) (node (lf 3473723) (lf 140750642544708) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1155205) (lf 3219847) (lf 1155205) (lf 1155205)) (node (lf 12416524453) (lf 927828390697353246) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 124807321288766) (lf 5973286981) (lf 5973286981)) (node (lf 1958091) (lf 6936768489915630878746) (lf 1958091) (lf 1958091))) (node (node (lf 9961593089371192508422) (lf 17046741118) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1071953479747289230) (lf 954865383100809274) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131405532684431) (lf 990888684440387596) (lf 131405532684431) (lf 131405532684431)) (node (lf 17248755897) (lf 7010609521500759752752) (lf 17248755897) (lf 17248755897))) (node (node (lf 118207768879251) (lf 125351842578439) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104703966975552176150) (lf 1022418279878557708) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881991) (lf 1153012773601722382) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178773) (lf 7674701321951836094524) (lf 3178773) (lf 3178773))) (node (node (lf 122606218043535) (lf 139650460008506) (lf 122606218043535) (lf 122606218043535)) (node (lf 69823216672799) (lf 124804905369626) (lf 69823216672799) (lf 69823216672799)) (node (lf 139652943691934) (lf 1153024868632461332) (lf 139652943691934) (lf 139652943691934)) (node (lf 3227975) (lf 1153043564893814872) (lf 3227975) (lf 3227975)))) (node (node (node (lf 335889) (lf 126452897726469) (lf 335889) (lf 335889)) (node (lf 1417261) (lf 86868935573534) (lf 1417261) (lf 1417261)) (node (lf 6107521091) (lf 124809335406672) (lf 6107521091) (lf 6107521091)) (node (lf 2072813) (lf 140747823972378) (lf 2072813) (lf 2072813))) (node (node (lf 3288473613) (lf 1135001673023848492) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 8412679181188222074958) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473473078722576) (lf 7674701295563557027852) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141304224653501) (lf 882802290967740464) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 466969) (lf 10604118046) (lf 466969) (lf 466969)) (node (lf 94905178124558541550665770) (lf 1022413881966198798) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691792317210438565960) (lf 7674701296663068655630) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3178785) (lf 8191327249606954909756) (lf 3178785) (lf 3178785))) (node (node (lf 11476967587) (lf 138552693194836) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 1022420480646676518) (lf 1597507) (lf 1597507)) (node (lf 64328477483045) (lf 140747421319188) (lf 64328477483045) (lf 64328477483045)) (lf 3490135)))) (node (node (node (node (lf 548871) (lf 3424613) (lf 548871) (lf 548871)) (node (lf 8412526037914533249156) (lf 126459138850916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 124806381764656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 127008761233574) (lf 990888685111476246) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 7379454317793767374980) (lf 13825531982) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304812916909) (lf 9371972904725949218860) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906414733) (lf 8190993956846249820172) (lf 15906414733) (lf 15906414733)) (node (lf 13577312605488242360368) (lf 1153025969217847332) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10403111059) (lf 138547391594550) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337380) (lf 117655261151318) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308434414017740820) (lf 666610817155891214) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140754602934462) (lf 7969840217733447778360) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 86871821664394) (lf 117659824472116) (lf 86871821664394) (lf 86871821664394)) (node (lf 8389107771) (lf 124809334915092) (lf 8389107771) (lf 8389107771)) (node (lf 16913244372) (lf 6936714443421567451156) (lf 16913244372) (lf 16913244372)) (node (lf 3424565) (lf 120959030591550) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 1026907583170396190) (lf 3825541159) (lf 3825541159)) (node (lf 127008023109831) (lf 1022431477239513148) (lf 127008023109831) (lf 127008023109831)) (node (lf 909387) (lf 855766399552307222) (lf 909387) (lf 909387))) (node (node (lf 1155085) (lf 15301927012) (lf 1155085) (lf 1155085)) (node (lf 16040468647) (lf 1144031961552699446) (lf 16040468647) (lf 16040468647)) (node (lf 114912858300559) (lf 1153006176397639692) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389566565) (lf 7674701309857208188966) (lf 8389566565) (lf 8389566565))) (node (node (lf 954846693886673028) (lf 117656670388310) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 828761849185206420) (lf 139646433362016) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 52232775721031) (lf 7010456380421731205134) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293449) (lf 1153030368606601272) (lf 3293449) (lf 3293449))) (node (node (lf 17044242358287) (lf 917558) (lf 17044242358287) (lf 17044242358287)) (node (lf 138551150198956) (lf 140752723296278) (lf 138551150198956) (lf 138551150198956)) (node (lf 52232909873183) (lf 6936804515414115024916) (lf 52232909873183) (lf 52232909873183)) (node (lf 3350935) (lf 140750776762438) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (node (lf 3959791659) (lf 9298086841542593069086) (lf 3959791659) (lf 3959791659)) (node (lf 7047159881) (lf 1022435875822960708) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 7010609509406131847194) (lf 1663147) (lf 1663147))) (node (node (lf 13892722831) (lf 963857190736281630) (lf 13892722831) (lf 13892722831)) (node (lf 1450033) (lf 102262098362426) (lf 1450033) (lf 1450033)) (node (lf 8781587041621250719886) (lf 6936804511016068513804) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1769656) (lf 7969840213335401267248) (lf 1769656) (lf 1769656))) (node (node (lf 7895918115861830975622) (lf 138547391594608) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655861) (lf 1022425976460066828) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 7674638246268285353998) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293461) (lf 855787290273235004) (lf 3293461) (lf 3293461))) (node (node (lf 999886538786652302) (lf 13825212494) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325151) (lf 1022420480512458788) (lf 17114325151) (lf 17114325151)) (node (lf 6510288977) (lf 855765300040679444) (lf 6510288977) (lf 6510288977)) (node (lf 3359055) (lf 140752387375198) (lf 3359055) (lf 3359055)))) (node (node (node (lf 598057) (lf 10603446279) (lf 598057) (lf 598057)) (node (lf 33538124849165) (lf 9371972897029367824414) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663115) (lf 124809335472216) (lf 1663115) (lf 1663115)) (node (lf 7584211047) (lf 990888686051000356) (lf 7584211047) (lf 7584211047))) (node (node (lf 5436219409) (lf 927840488345157684) (lf 5436219409) (lf 5436219409)) (node (lf 3691405331) (lf 113257214591054) (lf 3691405331) (lf 3691405331)) (node (lf 1728595) (lf 7969885229540465754124) (lf 1728595) (lf 1728595)) (node (lf 140754468831420) (lf 8191246178216592326704) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 12416393367) (lf 11543167020) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124557991190806554) (lf 1022425976594284558) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12691792317210438467608) (lf 1153030365788028942) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326241) (lf 1153043563014766652) (lf 3326241) (lf 3326241))) (node (node (lf 8338730055520019054755) (lf 125358687682646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 1022431475763118118) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280612) (lf 7231817313704694988822) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277145)))) (node (node (node (node (lf 286739) (lf 3457383) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 15435956326) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687883331) (lf 1022420481854636088) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454243913) (lf 7231952421693516349462) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1812062219) (lf 14228185172) (lf 1812062219) (lf 1812062219)) (node (lf 130303739076749) (lf 8486430114392524308532) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963874826322060) (lf 6789068428839538032652) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 958515) (lf 120957285761060) (lf 958515) (lf 958515))) (node (node (lf 14161240211) (lf 102263507599418) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447603) (lf 7516979290) (lf 103916265447603) (lf 103916265447603)) (node (lf 121510330785941) (lf 6789077437138304417806) (lf 121510330785941) (lf 121510330785941)) (node (lf 17249059068) (lf 1153024871048380472) (lf 17249059068) (lf 17249059068))) (node (node (lf 837756402512576650) (lf 126455917625396) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4094074925) (lf 1022401787874983958) (lf 4094074925) (lf 4094074925)) (node (lf 69825498701915) (lf 990882087907393556) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408183) (lf 891820485338775620) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 1144001175226859550) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489772093574) (lf 124807187071036) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1007659) (lf 8191291199919214952470) (lf 1007659) (lf 1007659))) (node (node (lf 95117487743115) (lf 1089648) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819194023) (lf 138546787385398) (lf 12819194023) (lf 12819194023)) (node (lf 131406606508239) (lf 1153011673955860492) (lf 131406606508239) (lf 131406606508239)) (node (lf 7852564533) (lf 6936804530807277813808) (lf 7852564533) (lf 7852564533))) (node (node (lf 1237015) (lf 8926265434) (lf 1237015) (lf 1237015)) (node (lf 34638441930791) (lf 15234719848) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232641470535) (lf 8191048001141289992206) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244301) (lf 990910677626060856) (lf 3244301) (lf 3244301))) (node (node (lf 52231030431767) (lf 116560715481146) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228341791) (lf 1022418280818081818) (lf 4228341791) (lf 4228341791)) (node (lf 69825364353055) (lf 990893083023835156) (lf 69825364353055) (lf 69825364353055)) (node (lf 3547567) (lf 999920077514719312) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3359103) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 963857189192777758) (lf 11611234467) (lf 11611234467)) (node (lf 14027399365) (lf 140752723673156) (lf 14027399365) (lf 14027399365)) (node (lf 8389533805) (lf 990906277566218266) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892837519) (lf 1134993976576671774) (lf 13892837519) (lf 13892837519)) (node (lf 7583703085) (lf 9371972912422530613306) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 8191183108030599725068) (lf 1712209) (lf 1712209)) (node (lf 1007675) (lf 1153024870511509552) (lf 1007675) (lf 1007675))) (node (node (lf 1253401) (lf 102265185058846) (lf 1253401) (lf 1253401)) (node (lf 11511025036863824265240) (lf 1022439170599796748) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 972895731106496662) (lf 990893082621181966) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3227927) (lf 7674737350748855124028) (lf 3227927) (lf 3227927))) (node (node (lf 253977) (lf 138552290541646) (lf 253977) (lf 253977)) (node (lf 516157) (lf 1022431475628900388) (lf 516157) (lf 516157)) (node (lf 843875) (lf 990906277163565076) (lf 843875) (lf 843875)) (lf 3490127))) (node (node (node (lf 1384583) (lf 11543085063) (lf 1384583) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 1144001175227334686) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14832771275) (lf 140752723837016) (lf 14832771275) (lf 14832771275)) (node (lf 7449927759) (lf 7010591500505180471332) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456909) (lf 98964972765236) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 1144027563506270286) (lf 12148170915) (lf 12148170915)) (node (lf 14430150867) (lf 990910674673270796) (lf 14430150867) (lf 14430150867)) (node (lf 69826975096895) (lf 8191291214212866113584) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14564139161) (lf 117659287601196) (lf 14564139161) (lf 14564139161)) (node (lf 103916399648923) (lf 124804100063246) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384969) (lf 999920073085534222) (lf 14564384969) (lf 14564384969)) (node (lf 3260709) (lf 7674737351848366751806) (lf 3260709) (lf 3260709))) (node (node (lf 88255274378863047984037892) (lf 139652339056726) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 124805710676006) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 129757741858980) (lf 693636812966674454) (lf 129757741858980) (lf 129757741858980)) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1138821) (lf 1138821)) (node (lf 10847144912192706764806) (lf 17046683760) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 98531217821732469624815622) (lf 1022431476971077688) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 828744801788035094) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10403029131) (lf 1089626) (lf 10403029131) (lf 10403029131)) (node (lf 8707655931444491223180) (lf 1135006070466281524) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 1153002877862707212) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 6789194543922755797030) (lf 811091) (lf 811091))) (node (node (lf 10182836929063844724740) (lf 1135009369605242938) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996995733) (lf 138546787516506) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510330671253) (lf 7305586271203111387150) (lf 121510330671253) (lf 121510330671253)) (node (lf 3416479) (lf 8191210153817619808312) (lf 3416479) (lf 3416479))) (node (node (lf 4228112411) (lf 12482723894) (lf 4228112411) (lf 4228112411)) (node (lf 11658900734477227950124) (lf 1022420479572934678) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 53332690001951) (lf 6936768486617095995412) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309881) (lf 1153035866970128452) (lf 3309881) (lf 3309881)))) (node (node (node (lf 106501) (lf 3539315) (lf 106501) (lf 106501)) (node (lf 11342766245) (lf 9297996769550045495326) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 1022431477373730878) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 999881587628425238) (lf 1941731) (lf 1941731))) (node (node (lf 774698310208405636) (lf 16912523388) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040386703) (lf 1144040757645852726) (lf 16040386703) (lf 16040386703)) (node (lf 113813078204559) (lf 7231916387398939181068) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523800631) (lf 990893084902883376) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517438318590189256710) (lf 8926396512) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 65424633159703) (lf 1022401787203895308) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038389123694614) (lf 8191093037137563779086) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3211535) (lf 140752253812792) (lf 3211535) (lf 3211535))) (node (node (lf 105014032031887) (lf 125356808634426) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341855) (lf 1022431474957811738) (lf 8523341855) (lf 8523341855)) (node (lf 140202699514015) (lf 7674692292762348781588) (lf 140202699514015) (lf 140202699514015)) (node (lf 3293509) (lf 140751447851088) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1630343) (lf 3473791) (lf 1630343) (lf 1630343)) (node (lf 1532075) (lf 86868935524382) (lf 1532075) (lf 1532075)) (node (lf 1663051) (lf 1022439174492110918) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 120956614672410) (lf 8389500973) (lf 8389500973))) (node (node (lf 139279) (lf 954857687928700972) (lf 139279) (lf 139279)) (node (lf 11879686313) (lf 954876377143345230) (lf 11879686313) (lf 11879686313)) (node (lf 62128917192777) (lf 7674692288364302270476) (lf 62128917192777) (lf 62128917192777)) (node (lf 1711436586065756220) (lf 8191210149419573297200) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 5972893719) (lf 10603937822) (lf 5972893719) (lf 5972893719)) (node (lf 1531963) (lf 1022399588314824718) (lf 1531963) (lf 1531963)) (node (lf 53332287348809) (lf 7674692289463813898254) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162395) (lf 8191291220809935880252) (lf 3162395) (lf 3162395))) (node (node (lf 794641) (lf 14227865684) (lf 794641) (lf 794641)) (node (lf 499769) (lf 124805576458276) (lf 499769) (lf 499769)) (node (lf 1859779) (lf 999920073488187412) (lf 1859779) (lf 1859779)) (lf 3342673))) (node (node (node (lf 1384581) (lf 1089590) (lf 1384581) (lf 1384581)) (node (lf 97318390292621) (lf 9371756731943835041836) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832722061) (lf 124809468772446) (lf 14832722061) (lf 14832722061)) (node (lf 1958119) (lf 828752498369429540) (lf 1958119) (lf 1958119))) (node (node (lf 1204243) (lf 102263507337270) (lf 1204243) (lf 1204243)) (node (lf 837768498751226002) (lf 1144027563506401358) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14430134419) (lf 140746884448268) (lf 14430134419) (lf 14430134419)) (node (lf 14093884496544902398014) (lf 999920075367235632) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 50031738707979) (lf 126455380754476) (lf 50031738707979) (lf 50031738707979)) (node (lf 855787295844221098) (lf 1022408384810631188) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 977398781112287384) (lf 5682272796012252938260) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3260711) (lf 8191291221909447508030) (lf 3260711) (lf 3260711))) (node (node (lf 125905692565667) (lf 917594) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940559313576148996) (lf 1022420481317765168) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 65427989127239) (lf 990882088041611286) (lf 65427989127239) (lf 65427989127239)) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 917600) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295834821) (lf 1022435874480783408) (lf 14295834821) (lf 14295834821)) (node (lf 131407143297191) (lf 6936768487716607623190) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1384601) (lf 13825064965) (lf 1384601) (lf 1384601)) (node (lf 97318390243469) (lf 1135001672419639340) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906513037) (lf 6493893502061884063756) (lf 15906513037) (lf 15906513037)) (node (lf 13577312605488510992464) (lf 1153024869706203172) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403094675) (lf 125353251864630) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 117654187360342) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 7231790287708884205582) (lf 48933972254741) (lf 48933972254741)) (node (lf 141304358756543) (lf 140749300367408) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 102815008776339) (lf 102266661453876) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548349) (lf 1022425976996937748) (lf 1548349) (lf 1548349)) (node (lf 12765696388194831515674) (lf 1153003977911222292) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3457325) (lf 972881980096708670) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 7600869293167915466782) (lf 1384489) (lf 1384489)) (node (lf 118211393151171) (lf 1022421581634715708) (lf 118211393151171) (lf 118211393151171)) (node (lf 892971) (lf 7674701301061115166742) (lf 892971) (lf 892971))) (node (node (lf 11476885643) (lf 1106016) (lf 11476885643) (lf 11476885643)) (node (lf 11879669903) (lf 116555749425206) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644900102929465414) (lf 6125012663782550487052) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1859763) (lf 828753597881057318) (lf 1859763) (lf 1859763))) (node (node (lf 117110136283283) (lf 113258758275150) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996881045) (lf 1135033558256894048) (lf 103915996881045) (lf 103915996881045)) (node (lf 990910679573102740) (lf 1153003977508569102) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3211529) (lf 882806689014251576) (lf 3211529) (lf 3211529))) (node (node (lf 4228112399) (lf 786486) (lf 4228112399) (lf 4228112399)) (node (lf 103916332548268) (lf 124809334931478) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825364451415) (lf 8191147083631627206676) (lf 69825364451415) (lf 69825364451415)) (node (lf 3506491) (lf 1153035867104346182) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1220741) (lf 3375485) (lf 1220741) (lf 1220741)) (node (lf 12416589993) (lf 8412643126002923978782) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 140752723623998) (lf 7047028805) (lf 7047028805)) (node (lf 1958059) (lf 990888685379911706) (lf 1958059) (lf 1958059))) (node (node (lf 9961593097067841052678) (lf 17046683655) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1071961176731369614) (lf 963872582355566650) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 131406606491791) (lf 8191147079233580695564) (lf 131406606491791) (lf 131406606491791)) (node (lf 2097368) (lf 7231970450385677025328) (lf 2097368) (lf 2097368))) (node (node (lf 118208171548823) (lf 1135032459349426276) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407757334) (lf 1022420478901846028) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881943) (lf 6789194530728616263694) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195157) (lf 7969849227131725791292) (lf 3195157) (lf 3195157))) (node (node (lf 122608365592727) (lf 116562057658446) (lf 122608365592727) (lf 122608365592727)) (node (lf 12819325087) (lf 1022408385884373028) (lf 12819325087) (lf 12819325087)) (node (lf 1144036915261587614) (lf 7674701299961603538964) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3260743) (lf 122060555485278) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598033) (lf 9060614149) (lf 598033) (lf 598033)) (node (lf 33538393350181) (lf 1134993975838244894) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521035) (lf 1022439175163199568) (lf 6107521035) (lf 6107521035)) (node (lf 16980484269) (lf 1153012775078117412) (lf 16980484269) (lf 16980484269))) (node (node (lf 5435957261) (lf 98965106638900) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 963883577471844430) (lf 3959857203) (lf 3959857203)) (node (lf 14027448521) (lf 990896381021896716) (lf 14027448521) (lf 14027448521)) (node (lf 141304224522429) (lf 1153029268558086192) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 729113) (lf 138549069316126) (lf 729113) (lf 729113)) (node (lf 94905178124558541550665754) (lf 1022418280012775438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103971162662587912732344344) (lf 990896381156114446) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211553) (lf 1153040264479834172) (lf 3211553) (lf 3211553))) (node (node (lf 12013838499) (lf 139652204838996) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 1022421580158320678) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 6493947550754970746902) (lf 57731139018789) (lf 57731139018789)) (lf 3178841)))) (node (node (node (node (lf 155659) (lf 3457381) (lf 155659) (lf 155659)) (node (lf 8412526040113556504708) (lf 15301738596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 140749300326448) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 8191147084731138834454) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1138699) (lf 14227767301) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 9371981911925203976236) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906611341) (lf 1152999579327774732) (lf 15906611341) (lf 15906611341)) (node (lf 13577312604388730732592) (lf 7674728330355460833316) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013723795) (lf 927843786745823290) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 1144031961552781398) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510599237843) (lf 5682272792713718054926) (lf 121510599237843) (lf 121510599237843)) (node (lf 1153061708313116862) (lf 990895284463042616) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 102265185853586) (lf 12080332852) (lf 102265185853586) (lf 102265185853586)) (node (lf 33539064504365) (lf 1022439171136667668) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 7010501419716539875348) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 140752253861950) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335435) (lf 3506545) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 1035914782559354910) (lf 7046766631) (lf 7046766631)) (node (lf 7896134315035445444742) (lf 1022435875286089788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909355) (lf 1153025968278323222) (lf 909355) (lf 909355))) (node (node (lf 9887652990688889487364) (lf 15435874311) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819243151) (lf 7516930102) (lf 12819243151) (lf 12819243151)) (node (lf 122609573945543) (lf 6789140486433576091660) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389566549) (lf 8191210143922015158310) (lf 8389566549) (lf 8389566549))) (node (node (lf 7822230218758660702340) (lf 117656670437462) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 846776247694688404) (lf 9371981942711529554020) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 52232775720983) (lf 7231817309306648477710) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326217) (lf 7969930289725995352120) (lf 3326217) (lf 3326217))) (node (node (lf 34636696870935) (lf 16912449590) (lf 34636696870935) (lf 34636696870935)) (node (lf 138551150149804) (lf 1022407285701640218) (lf 138551150149804) (lf 138551150149804)) (node (lf 69825364451359) (lf 7010591491709087449108) (lf 69825364451359) (lf 69825364451359)) (node (lf 3375425) (lf 990910679236673616) (lf 3375425) (lf 3375425)))) (node (node (node (lf 122887) (lf 3473789) (lf 122887) (lf 122887)) (node (lf 3959775267) (lf 954849989938020382) (lf 3959775267) (lf 3959775267)) (node (lf 13490512069) (lf 124809335308356) (lf 13490512069) (lf 13490512069)) (node (lf 1071986468854513834) (lf 1153024869035114522) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 10671480971) (lf 86870479028254) (lf 10671480971) (lf 10671480971)) (node (lf 3288703017) (lf 1135009369001033786) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297806) (lf 7010591487311040937996) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1024123) (lf 990895283926171696) (lf 1024123) (lf 1024123))) (node (node (lf 963853893275631750) (lf 94568603549726) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772813353) (lf 1022431474018287628) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609976533143) (lf 7969786151448175050766) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326229) (lf 1153025970828460092) (lf 3326229) (lf 3326229))) (node (node (lf 999903581552459926) (lf 125358150811726) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139650796044446) (lf 1022421580024102948) (lf 139650796044446) (lf 139650796044446)) (node (lf 1585320401457315920) (lf 1153025968144105492) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408207))) (node (node (node (lf 79791760605869320014184452) (lf 10604306462) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90671650296583557193433100) (lf 1035914783230836766) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893198019) (lf 999917871176597592) (lf 13893198019) (lf 13893198019)) (node (lf 8523751535) (lf 792723701350400036) (lf 8523751535) (lf 8523751535))) (node (node (lf 9731956877) (lf 954862085975212084) (lf 9731956877) (lf 9731956877)) (node (lf 3959840803) (lf 1144027563506221134) (lf 3959840803) (lf 3959840803)) (node (lf 5839167571) (lf 1153030365653811212) (lf 5839167571) (lf 5839167571)) (node (lf 140754468700348) (lf 891809490222497840) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 14563877015) (lf 102266124582956) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559987) (lf 1022431474152505358) (lf 105016045559987) (lf 105016045559987)) (node (lf 12691792317210304249880) (lf 990906276760911886) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3178789) (lf 140750105673788) (lf 3178789) (lf 3178789))) (node (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 1022435873809694758) (lf 13624729795) (lf 13624729795)) (node (lf 107598382910851810972958756) (lf 7674539171474529533974) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3342681)))) (node (node (node (node (lf 548883) (lf 3211625) (lf 548883) (lf 548883)) (node (lf 10846928731713944436742) (lf 138553901154406) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 56630687948871) (lf 1022421581366280248) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243881) (lf 7674674279463350894614) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 2885902347) (lf 14362386518) (lf 2885902347) (lf 2885902347)) (node (lf 130304812884109) (lf 9298086853637220974644) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062970472298791052) (lf 7010429357724455305228) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 974947) (lf 140752253648932) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 102263507648570) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 138546787385434) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510599237829) (lf 6936651389728249266190) (lf 121510599237829) (lf 121510599237829)) (node (lf 3162371) (lf 7674701319752812838968) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 12080513076) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 1022407285433204758) (lf 8389107765) (lf 8389107765)) (node (lf 53332690034719) (lf 738671709728833556) (lf 53332690034719) (lf 53332690034719)) (node (lf 3424567) (lf 1153030369411907652) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (node (lf 3825606697) (lf 7600896314765679738910) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489704943750) (lf 140752723607612) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 614443) (lf 1153035863883120662) (lf 614443) (lf 614443))) (node (node (lf 9731940491) (lf 917511) (lf 9731940491) (lf 9731940491)) (node (lf 11476983951) (lf 139646433230902) (lf 11476983951) (lf 11476983951)) (node (lf 122609573945487) (lf 1153012773467504652) (lf 122609573945487) (lf 122609573945487)) (node (lf 7852433461) (lf 7010591507102250238000) (lf 7852433461) (lf 7852433461))) (node (node (lf 47832447000599) (lf 125353251864666) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638441930775) (lf 1022395190134030348) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232641372183) (lf 693632414920163342) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260685) (lf 8191327247407931654200) (lf 3260685) (lf 3260685))) (node (node (lf 87421577519247) (lf 117660227125306) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341883) (lf 1022420479841370138) (lf 8523341883) (lf 8523341883)) (node (lf 140202699579599) (lf 828743702276407316) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195205) (lf 120960238551120) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1171591) (lf 3383707) (lf 1171591) (lf 1171591)) (node (lf 12550774955) (lf 9371909846634584522782) (lf 12550774955) (lf 12550774955)) (node (lf 14564270277) (lf 1022431477910601798) (lf 14564270277) (lf 14564270277)) (node (lf 7584194605) (lf 8191291202118238208026) (lf 7584194605) (lf 7584194605))) (node (node (lf 7600770206283894702214) (lf 810742499852582956) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7583703081) (lf 1135009369001164858) (lf 7583703081) (lf 7583703081)) (node (lf 53331750412361) (lf 828739304229896204) (lf 53331750412361) (lf 53331750412361)) (node (lf 2072701) (lf 7674701315354766327856) (lf 2072701) (lf 2072701))) (node (node (lf 1677910037) (lf 113260301500446) (lf 1677910037) (lf 1677910037)) (node (lf 12416622761) (lf 124803965845516) (lf 12416622761) (lf 12416622761)) (node (lf 999917328870719638) (lf 8191183109130111352846) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3277079) (lf 1153030368875036732) (lf 3277079) (lf 3277079))) (node (node (lf 253969) (lf 139651802185806) (lf 253969) (lf 253969)) (node (lf 4228325425) (lf 1022435873675477028) (lf 4228325425) (lf 4228325425)) (node (lf 811043) (lf 8191291198819703324692) (lf 811043) (lf 811043)) (lf 3178833))) (node (node (node (lf 1646727) (lf 11543830572) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307602444) (lf 9372080983420424912926) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027415693) (lf 124809469722718) (lf 14027415693) (lf 14027415693)) (node (lf 8523735119) (lf 7231952429390097743908) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940557) (lf 1026919680013271092) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 1035941171509903438) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 999920072951316492) (lf 14295916739) (lf 14295916739)) (node (lf 69826438225983) (lf 1153035865627951152) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 11543461932) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 140752723230734) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384921) (lf 140752253468686) (lf 14564384921) (lf 14564384921)) (node (lf 3162407) (lf 8191246185913173721150) (lf 3162407) (lf 3162407))) (node (node (lf 88255274414891845003001860) (lf 786522) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 140752723427366) (lf 1613893) (lf 1613893)) (node (lf 125909249589412) (lf 1153006177068728342) (lf 125909249589412) (lf 125909249589412)) (lf 3473755)))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 1204357) (lf 1204357)) (node (lf 11342766243) (lf 139654889193596) (lf 11342766243) (lf 11342766243)) (node (lf 98531217821735768226848774) (lf 1022435875017654328) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282160193960214593576) (lf 7674692293861860409366) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 11476770955) (lf 737287) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 1144013269855240244) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232238784583) (lf 5682272791614206427148) (lf 52232238784583) (lf 52232238784583)) (node (lf 811059) (lf 6936768496512700645414) (lf 811059) (lf 811059))) (node (node (lf 10182981044251920580612) (lf 963883578881130574) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 99517816152213) (lf 139646433362010) (lf 99517816152213) (lf 99517816152213)) (node (lf 990910679573217476) (lf 7674521152677973508110) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3514795) (lf 855785091249979448) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 13825065014) (lf 6375596059) (lf 6375596059)) (node (lf 103916399665325) (lf 1022424877619511318) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701903) (lf 7010555462912068419604) (lf 69825498701903) (lf 69825498701903)) (node (lf 3359035) (lf 972885278631592004) (lf 3359035) (lf 3359035)))) (node (node (node (lf 172037) (lf 3252619) (lf 172037) (lf 172037)) (node (lf 11879653543) (lf 9371783745845017919518) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 1022435875420307518) (lf 5973286983) (lf 5973286983)) (node (lf 1941707) (lf 1153043560464629782) (lf 1941707) (lf 1941707))) (node (node (lf 1171471) (lf 16912449543) (lf 1171471) (lf 1171471)) (node (lf 16040583311) (lf 138546787516470) (lf 16040583311) (lf 16040583311)) (node (lf 122609439694991) (lf 7305703363693911605260) (lf 122609439694991) (lf 122609439694991)) (node (lf 7986798679) (lf 8191183127821809025072) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546404981246148614) (lf 1035953267547095140) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93694038668630720082395158) (lf 1022407284762116108) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610110882003) (lf 738668411193950222) (lf 122610110882003) (lf 122610110882003)) (node (lf 3244303) (lf 999900279326097464) (lf 3244303) (lf 3244303))) (node (node (lf 122606218076303) (lf 126456320278586) (lf 122606218076303) (lf 122606218076303)) (node (lf 34638576148511) (lf 1022435873004388378) (lf 34638576148511) (lf 34638576148511)) (node (lf 139652943757518) (lf 990895282047123476) (lf 139652943757518) (lf 139652943757518)) (node (lf 3342661) (lf 999920078051590232) (lf 3342661) (lf 3342661)))) (node (node (node (lf 139271) (lf 3506559) (lf 139271) (lf 139271)) (node (lf 1400971) (lf 1134993975838195742) (lf 1400971) (lf 1400971)) (node (lf 5302214723) (lf 124807858159686) (lf 5302214723) (lf 5302214723)) (node (lf 16980484325) (lf 140752253567002) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473615) (lf 94566926204972) (lf 3288473615) (lf 3288473615)) (node (lf 11879686289) (lf 954876378217087054) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192721) (lf 8191201122429109239820) (lf 62128917192721) (lf 62128917192721)) (node (lf 1711436586065690684) (lf 855780693203468336) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 204821) (lf 10603986974) (lf 204821) (lf 204821)) (node (lf 34638710399003) (lf 1022401787338113038) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287348761) (lf 990895281644470286) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195163) (lf 936852083566051388) (lf 3195163) (lf 3195163))) (node (node (lf 1297089471254298640) (lf 125358553464916) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 499761) (lf 140752723410980) (lf 499761) (lf 499761)) (node (lf 1859747) (lf 140752253517844) (lf 1859747) (lf 1859747)) (lf 3424597))) (node (node (node (lf 1646725) (lf 442375) (lf 1646725) (lf 1646725)) (node (lf 103915460059301) (lf 94564442882092) (lf 103915460059301) (lf 103915460059301)) (node (lf 14832771269) (lf 140752723886174) (lf 14832771269) (lf 14832771269)) (node (lf 17114718415) (lf 7010609514903689986084) (lf 17114718415) (lf 17114718415))) (node (node (lf 1543675923) (lf 113258623778870) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 116555749474388) (lf 1482805) (lf 1482805)) (node (lf 963886882651390098) (lf 5534689832924518449166) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 14093884496544365527102) (lf 120958091067440) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10404224882845061103626) (lf 11543642156) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 855787295844221082) (lf 1022413882368851988) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 52232909905947) (lf 6789077440436839301140) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309863) (lf 936853183077679166) (lf 3309863) (lf 3309863))) (node (node (lf 125906229436579) (lf 16912449626) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115941660810297348) (lf 846773495223779376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 738672809240461334) (lf 57731273252903) (lf 57731273252903)) (lf 3375457))))) (node (node (node (node (node (lf 548869) (lf 3375461) (lf 548869) (lf 548869)) (node (lf 6641602578041397330052) (lf 16912449632) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15369576645) (lf 124809335144496) (lf 15369576645) (lf 15369576645)) (node (lf 130857387704518) (lf 7010555464011580047382) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 1646745) (lf 13825515598) (lf 1646745) (lf 1646745)) (node (lf 130304007577765) (lf 1144008871808598060) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906611397) (lf 7010402336126691033100) (lf 15906611397) (lf 15906611397)) (node (lf 13577312605488510992432) (lf 990896382632509476) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013707411) (lf 126452763508790) (lf 12013707411) (lf 12013707411)) (node (lf 33538661720085) (lf 117655261102166) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308436063486623812) (lf 990873291411587086) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 140754603065566) (lf 7010609525898806263864) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 102815008776331) (lf 113261777895476) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094124085) (lf 1022431474555158548) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825607806998102042) (lf 1153006176934510612) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3506477) (lf 1153040264614051902) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 927828389891850270) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173379) (lf 1022424880169648188) (lf 127007486173379) (lf 127007486173379)) (node (lf 909411) (lf 990896381692985366) (lf 909411) (lf 909411))) (node (node (lf 13624369291) (lf 15301910628) (lf 13624369291) (lf 13624369291)) (node (lf 12819243175) (lf 1035945568885194806) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929465358) (lf 6493947545257412608012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1728691) (lf 7674692302657953431590) (lf 1728691) (lf 1728691))) (node (node (lf 117110136316053) (lf 116557158940756) (lf 117110136316053) (lf 117110136316053)) (node (lf 846777897163571364) (lf 1144040757645852768) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1761367) (lf 6493947546356924235790) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 990900782021263416) (lf 3227913) (lf 3227913))) (node (node (lf 6375596047) (lf 15301640246) (lf 6375596047) (lf 6375596047)) (node (lf 1135011022429913260) (lf 1022439171270885398) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 52232909938719) (lf 792714905257377812) (lf 52232909938719) (lf 52232909938719)) (node (lf 3522875) (lf 140752253927494) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1351813) (lf 3391869) (lf 1351813) (lf 1351813)) (node (lf 828759099802173604) (lf 8486430102297896402974) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5973352521) (lf 1022425980218163268) (lf 5973352521) (lf 5973352521)) (node (lf 1859787) (lf 8191147086930162090010) (lf 1859787) (lf 1859787))) (node (node (lf 10671497359) (lf 17046757502) (lf 10671497359) (lf 10671497359)) (node (lf 1071961176731336846) (lf 102261024571450) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8781650092566125297862) (lf 792710507210866700) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2097336) (lf 7305757426680649449520) (lf 2097336) (lf 2097336))) (node (node (lf 118208171532435) (lf 1144039658604183652) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730988573316399126) (lf 1022421578413490188) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441649815) (lf 6936768483318561112078) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227925) (lf 990896384243122236) (lf 3227925) (lf 3227925))) (node (node (lf 122608365592719) (lf 117661569302606) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325179) (lf 1022413883442593828) (lf 17114325179) (lf 17114325179)) (node (lf 6510338137) (lf 990896381558767636) (lf 6510338137) (lf 6510338137)) (node (lf 3293511) (lf 140752388325470) (lf 3293511) (lf 3293511)))) (node (node (node (lf 335897) (lf 10603446277) (lf 335897) (lf 335897)) (node (lf 26941055082509) (lf 1144001175227203614) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695947) (lf 124808529248336) (lf 1695947) (lf 1695947)) (node (lf 1941677) (lf 6789194542823244169252) (lf 1941677) (lf 1941677))) (node (node (lf 401425) (lf 837768495663366196) (lf 401425) (lf 401425)) (node (lf 3959873587) (lf 9371909873022863589454) (lf 3959873587) (lf 3959873587)) (node (lf 14027448465) (lf 1153025967607234572) (lf 14027448465) (lf 14027448465)) (node (lf 139104127525053) (lf 7969885249331675054128) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5973155865) (lf 139648580960286) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550600218) (lf 1022420479036063758) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691792317210438565912) (lf 8191210130727875624974) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3244321) (lf 999920076172542012) (lf 3244321) (lf 3244321))) (node (node (lf 12013854883) (lf 14362034262) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 1022424878693253158) (lf 13356277955) (lf 13356277955)) (node (lf 64328208785445) (lf 6789095455934860443670) (lf 64328208785445) (lf 64328208785445)) (lf 3211609)))) (node (node (node (node (lf 286731) (lf 3408231) (lf 286731) (lf 286731)) (node (lf 8412526040113757855876) (lf 138553766936676) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 47834058006599) (lf 140752723509296) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243941) (lf 1153018271696814102) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1006739467) (lf 14228168788) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 837768493180338228) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472298791108) (lf 6124985642184786214924) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 974965) (lf 7969876235535350530084) (lf 974965) (lf 974965))) (node (node (lf 14161207443) (lf 954865384510095418) (lf 14161207443) (lf 14161207443)) (node (lf 93091568007182266614972436) (lf 8486529212276024311894) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311307530437) (lf 6124994650483552600078) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203706269886) (lf 8191201146618365050936) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 102265185853578) (lf 12080382004) (lf 102265185853578) (lf 102265185853578)) (node (lf 68723570860085) (lf 124804502716436) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690034775) (lf 7231862348601457147924) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522869) (lf 999903577860980798) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3539313) (lf 1597579) (lf 1597579)) (node (lf 3288670245) (lf 86868935229470) (lf 3288670245) (lf 3288670245)) (node (lf 8486430125394151096454) (lf 124809335242812) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811083) (lf 1153030366324899862) (lf 811083) (lf 811083))) (node (node (lf 1206973497100812292) (lf 15436144742) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16040583345) (lf 125351037239350) (lf 16040583345) (lf 16040583345)) (node (lf 131405666967751) (lf 8191093036038052151308) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389566517) (lf 1153030367398641702) (lf 8389566517) (lf 8389566517))) (node (node (lf 954862087049461892) (lf 117656804655190) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 846777897163456660) (lf 1144039658134306916) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 65426915254343) (lf 7674539167076483022862) (lf 65426915254343) (lf 65426915254343)) (node (lf 3178765) (lf 990906279579484216) (lf 3178765) (lf 3178765))) (node (node (lf 34636696870927) (lf 17046683702) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564735) (lf 1022408385213284378) (lf 1564735) (lf 1564735)) (node (lf 69825364418639) (lf 7231952420594004721684) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408193) (lf 972891875701358672) (lf 3408193) (lf 3408193)))) (node (node (node (lf 188423) (lf 3506557) (lf 188423) (lf 188423)) (node (lf 3959775243) (lf 963857187716382750) (lf 3959775243) (lf 3959775243)) (node (lf 14027399367) (lf 1022439174357893188) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 8191210137324945391642) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955787) (lf 1026907585519583262) (lf 113810124955787) (lf 113810124955787)) (node (lf 62125695672361) (lf 8486529196882861523002) (lf 62125695672361) (lf 62125695672361)) (node (lf 8781650092566125265038) (lf 7231952416195958210572) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1040507) (lf 8191201142220318539824) (lf 1040507) (lf 1040507))) (node (node (lf 963857191877664902) (lf 98966650126366) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3825655849) (lf 1022435872064864268) (lf 3825655849) (lf 3825655849)) (node (lf 999917878962176198) (lf 990888684574605326) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3162391) (lf 7674728343549600366652) (lf 3162391) (lf 3162391))) (node (node (lf 999903581552459918) (lf 126457662455886) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228358201) (lf 1022424878559035428) (lf 4228358201) (lf 4228358201)) (node (lf 1859683) (lf 1153029266679037972) (lf 1859683) (lf 1859683)) (lf 3440975))) (node (node (node (lf 1187975) (lf 11543085061) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 9371981904228622581790) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893197963) (lf 1022439175700070488) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 1153018272636338212) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456911) (lf 963869285229969460) (lf 11879456911) (lf 11879456911)) (node (lf 3959840787) (lf 113257214640206) (lf 3959840787) (lf 3959840787)) (node (lf 6107603027) (lf 990906276626694156) (lf 6107603027) (lf 6107603027)) (node (lf 139104060407996) (lf 1153030368069730352) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 12416393365) (lf 113261241024556) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559963) (lf 1022435872199081998) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564384981) (lf 1153035863346249742) (lf 14564384981) (lf 14564384981)) (node (lf 3195173) (lf 7674728344649111994430) (lf 3195173) (lf 3195173))) (node (node (lf 55528894341157) (lf 14362214486) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 124809335062566) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 990876590483390486) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359067)))) (node (node (node (node (lf 548899) (lf 3260777) (lf 548899) (lf 548899)) (node (lf 10847144904496058220550) (lf 139653412798566) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98530627489893313900199942) (lf 1022424879901212728) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227529) (lf 990893083158052886) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5033385995) (lf 14362001415) (lf 5033385995) (lf 5033385995)) (node (lf 6936768500368374268044) (lf 1135006070466150452) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970471896088716) (lf 7231790286609372577804) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 974931) (lf 1153043561404153892) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 1026922978548154426) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 139646433230938) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510599237781) (lf 7010438366023221690382) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195139) (lf 7969849224932702535736) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 138550545711156) (lf 2080595991) (lf 2080595991)) (node (lf 8389107757) (lf 1022408384944848918) (lf 8389107757) (lf 8389107757)) (node (lf 53332690001999) (lf 1153011674492731412) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178809) (lf 7969930296323065118788) (lf 3178809) (lf 3178809)))) (node (node (node (lf 7158066364012550996100) (lf 3473779) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 837756398552432670) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 1022424880303865918) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 999920073622405142) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11610988683) (lf 1106032) (lf 11610988683) (lf 11610988683)) (node (lf 12819193999) (lf 1035953265466703926) (lf 12819193999) (lf 12819193999)) (node (lf 131405666967695) (lf 6789194529629104635916) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523800679) (lf 7674674293757002055728) (lf 8523800679) (lf 8523800679))) (node (node (lf 47832447049751) (lf 8926396506) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 1022398488668962828) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 1153006176531857422) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326221) (lf 999920075904106552) (lf 3326221) (lf 3326221))) (node (node (lf 105014032031895) (lf 12482986042) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228309023) (lf 1022424877887946778) (lf 4228309023) (lf 4228309023)) (node (lf 122609976598687) (lf 1153022669609173012) (lf 122609976598687) (lf 122609976598687)) (node (lf 3227973) (lf 140752254009424) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1237127) (lf 3408255) (lf 1237127) (lf 1237127)) (node (lf 11611234443) (lf 86867861782558) (lf 11611234443) (lf 11611234443)) (node (lf 14564335817) (lf 1022435875957178438) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 1153035864151556122) (lf 8389501029) (lf 8389501029))) (node (node (lf 1187857) (lf 94566925910060) (lf 1187857) (lf 1187857)) (node (lf 7583703057) (lf 1144016568390123578) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434569) (lf 1153022669072302092) (lf 62127843434569) (lf 62127843434569)) (node (lf 1711436586065756268) (lf 7969849220534656024624) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 204823) (lf 116558836432926) (lf 204823) (lf 204823)) (node (lf 12416622745) (lf 140752723214348) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 828740403741523982) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 7969930291925018607676) (lf 3293463) (lf 3293463))) (node (node (lf 794655) (lf 117661971955796) (lf 794655) (lf 794655)) (node (lf 516153) (lf 124809335046180) (lf 516153) (lf 516153)) (node (lf 1876195) (lf 1153035863748902932) (lf 1876195) (lf 1876195)) (lf 3211601))) (node (node (node (lf 1187973) (lf 12080685108) (lf 1187973) (lf 1187973)) (node (lf 97318390292645) (lf 6862999537914772619308) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832722117) (lf 15235514472) (lf 14832722117) (lf 14832722117)) (node (lf 17114718439) (lf 7674674287159932289060) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027202705) (lf 1026919680147488820) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 9371981930616901648462) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 140752253452300) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902529118) (lf 990910677089189936) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 50031738740763) (lf 11543511084) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276699) (lf 1022401787740766228) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368585) (lf 1153043559927758862) (lf 14564368585) (lf 14564368585)) (node (lf 3211559) (lf 7969930293024530235454) (lf 3211559) (lf 3211559))) (node (node (lf 95119098552483) (lf 15301640282) (lf 95119098552483) (lf 95119098552483)) (node (lf 55531042054213) (lf 1022418282294476848) (lf 55531042054213) (lf 55531042054213)) (node (lf 1062975421309026468) (lf 6789140491931134230550) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 15503532199) (lf 6862963501421172195358) (lf 15503532199) (lf 15503532199)) (node (lf 118210990497987) (lf 124809335210040) (lf 118210990497987) (lf 118210990497987)) (node (lf 909421) (lf 990895282181341206) (lf 909421) (lf 909421))) (node (node (lf 13624254603) (lf 1106010) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 9372080995515052818484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523106831) (lf 6493929530858903093260) (lf 44535523106831) (lf 44535523106831)) (node (lf 679987) (lf 792724800862027814) (lf 679987) (lf 679987))) (node (node (lf 83418980840614172431630340) (lf 963883579015348302) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 1144052852273938522) (lf 103916265447589) (lf 103916265447589)) (node (lf 990910679573217428) (lf 990874390923231246) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3547567) (lf 1153025970560024632) (lf 3547567) (lf 3547567))) (node (node (lf 2080563215) (lf 14227767350) (lf 2080563215) (lf 2080563215)) (node (lf 139100906021045) (lf 1022425977131155478) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332689936415) (lf 7231916391796985692180) (lf 53332689936415) (lf 53332689936415)) (node (lf 3391803) (lf 140752253911108) (lf 3391803) (lf 3391803)))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 12416524455) (lf 7822347315643144585246) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 124809335259198) (lf 7047028807) (lf 7047028807)) (node (lf 1941675) (lf 140747555536918) (lf 1941675) (lf 1941675))) (node (node (lf 9961376916589078724614) (lf 16912539772) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 855780697633505422) (lf 139646433361974) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 131406606491847) (lf 7674638245168773726220) (lf 131406606491847) (lf 131406606491847)) (node (lf 7986798647) (lf 828759095439196208) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546408279848181766) (lf 1035953267681312868) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104730989123407855654) (lf 1022408384273760268) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 6494001589552452780046) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260687) (lf 1153043562746331192) (lf 3260687) (lf 3260687))) (node (node (lf 122608365592731) (lf 12483166266) (lf 122608365592731) (lf 122608365592731)) (node (lf 69823216705591) (lf 124809334964250) (lf 69823216705591) (lf 69823216705591)) (node (lf 122609909481630) (lf 8191201126827155750932) (lf 122609909481630) (lf 122609909481630)) (node (lf 3162439) (lf 120960775422040) (lf 3162439) (lf 3162439)))) (node (node (node (lf 335879) (lf 3539327) (lf 335879) (lf 335879)) (node (lf 12550758563) (lf 1144001175227154462) (lf 12550758563) (lf 12550758563)) (node (lf 6107553867) (lf 140752723689542) (lf 6107553867) (lf 6107553867)) (node (lf 1941733) (lf 999883786651680794) (lf 1941733) (lf 1941733))) (node (node (lf 5435957263) (lf 1026915281966759980) (lf 5435957263) (lf 5435957263)) (node (lf 97318323159184) (lf 963883575995449422) (lf 97318323159184) (lf 97318323159184)) (node (lf 12396644407632502259728) (lf 1153024868095590412) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 14020088513050675347516) (lf 1153025970023153712) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825410069) (lf 125354929586206) (lf 3825410069) (lf 3825410069)) (node (lf 34638576115739) (lf 1022407284896333838) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287332425) (lf 8191201123528620867598) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244315) (lf 1153035866433257532) (lf 3244315) (lf 3244315))) (node (node (lf 2617548835) (lf 126458065109076) (lf 2617548835) (lf 2617548835)) (node (lf 466993) (lf 1022413883576811558) (lf 466993) (lf 466993)) (node (lf 1876069) (lf 999880488116797460) (lf 1876069) (lf 1876069)) (lf 3490133))) (node (node (node (lf 1253521) (lf 1105974) (lf 1253521) (lf 1253521)) (node (lf 95119232770189) (lf 9297996777246626889772) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027366541) (lf 17180721251) (lf 14027366541) (lf 14027366541)) (node (lf 2089199) (lf 7674692301558441803812) (lf 2089199) (lf 2089199))) (node (node (lf 1812111379) (lf 116557158711350) (lf 1812111379) (lf 1812111379)) (node (lf 33538661834773) (lf 116555749523540) (lf 33538661834773) (lf 33538661834773)) (node (lf 1744981) (lf 5682263785514463297550) (lf 1744981) (lf 1744981)) (node (lf 115457101795695841518534718) (lf 140752253747248) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10404368998033136959498) (lf 138550008840236) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 855787295844155546) (lf 1022418280415428628) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12765696389844703002698) (lf 7010438369321756573716) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3375405) (lf 1153035866567475262) (lf 3375405) (lf 3375405))) (node (node (lf 99517413531813) (lf 17046683738) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940565910847266820) (lf 1022424879364341808) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 108203214782563847118798918) (lf 7010510428015306260502) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408225))))) (node (node (node (node (node (lf 90119) (lf 3391845) (lf 90119) (lf 90119)) (node (lf 8412490009117514285188) (lf 17046683744) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369674949) (lf 1022439173015715888) (lf 15369674949) (lf 15369674949)) (node (lf 130857387704486) (lf 7231916392896497319958) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1646761) (lf 13825064967) (lf 1646761) (lf 1646761)) (node (lf 103915728511117) (lf 1026915280557473836) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832672909) (lf 7674485122781442850828) (lf 14832672909) (lf 14832672909)) (node (lf 13577312605488510795824) (lf 8191210142822503530532) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161191059) (lf 8926396470) (lf 14161191059) (lf 14161191059)) (node (lf 64325524299797) (lf 1144031961552732246) (lf 64325524299797) (lf 64325524299797)) (node (lf 12544308436063486623764) (lf 8191020979543525720078) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 140754603065534) (lf 7674692312553558081592) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 837756402512576650) (lf 116560312827956) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4094124077) (lf 1022435872601735188) (lf 4094124077) (lf 4094124077)) (node (lf 16980353237) (lf 6789140490831622602772) (lf 16980353237) (lf 16980353237)) (node (lf 3309873) (lf 999920076306759742) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 3288670247) (lf 86867861487646) (lf 3288670247) (lf 3288670247)) (node (lf 127008023044291) (lf 1022425979681292348) (lf 127008023044291) (lf 127008023044291)) (node (lf 1007727) (lf 8191210135125922136086) (lf 1007727) (lf 1007727))) (node (node (lf 7453250302387237781643) (lf 15301640199) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879637135) (lf 117655261069366) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644899552838074382) (lf 6789095450437302304780) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15168323762) (lf 1153024869840420902) (lf 15168323762) (lf 15168323762))) (node (node (lf 810731505810817156) (lf 1135023663256404052) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 846777897163571348) (lf 138546787516512) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 48934106587207) (lf 6789095451536813932558) (lf 48934106587207) (lf 48934106587207)) (node (lf 3260681) (lf 8191246182614638837816) (lf 3260681) (lf 3260681))) (node (node (lf 6375858207) (lf 15435874358) (lf 6375858207) (lf 6375858207)) (node (lf 138551150198964) (lf 124804636934166) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364451407) (lf 1153018271562596372) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309885) (lf 1153043563685855302) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 927828392173748254) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 1022431477776384068) (lf 7047094345) (lf 7047094345)) (node (lf 1859755) (lf 1153018271965249562) (lf 1859755) (lf 1859755))) (node (node (lf 113810124972175) (lf 927828393717252126) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071961176328683662) (lf 102262098313274) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8191291231262545068174) (lf 1153018271025725452) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17181638840) (lf 7674692308155511570480) (lf 17181638840) (lf 17181638840))) (node (node (lf 711652314142883974) (lf 1144039658738401380) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1515577) (lf 1022424876948422668) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 7010555459613533536270) (lf 122609976631447) (lf 122609976631447)) (node (lf 3277077) (lf 8191210156016643063868) (lf 3277077) (lf 3277077))) (node (node (lf 855771350710796430) (lf 13825163342) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140200551866527) (lf 1022418281489170468) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510338129) (lf 8191210134026410508308) (lf 6510338129) (lf 6510338129)) (node (lf 3342663) (lf 17181671528) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598041) (lf 10604290078) (lf 598041) (lf 598041)) (node (lf 33538393350157) (lf 8486529181489698734110) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663171) (lf 140752723771472) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 6936768495413189017636) (lf 1957999) (lf 1957999))) (node (node (lf 663569) (lf 927840488210939956) (lf 663569) (lf 663569)) (node (lf 3691405347) (lf 113256140849230) (lf 3691405347) (lf 3691405347)) (node (lf 114912791167120) (lf 1153029266142167052) (lf 114912791167120) (lf 114912791167120)) (node (lf 140754468831452) (lf 990900781484392496) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 10268893333) (lf 98967589650476) (lf 10268893333) (lf 10268893333)) (node (lf 94905178115550791936065562) (lf 1022424877082640398) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691760790363645214744) (lf 1153025967741452302) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3277089) (lf 140752253845564) (lf 3277089) (lf 3277089))) (node (node (lf 12013887651) (lf 14362083414) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 1022425978204897318) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 7010456384819777716246) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227993)))) (node (node (node (node (lf 548875) (lf 3424615) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 139653278580836) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 140749300523056) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498665) (lf 6936804516513626652694) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812045835) (lf 14227767303) (lf 1812045835) (lf 1812045835)) (node (lf 130304812884133) (lf 9371783757939645825076) (lf 130304812884133) (lf 130304812884133)) (node (lf 990906280788394124) (lf 6493920523659648335884) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 958547) (lf 1153030367264423972) (lf 958547) (lf 958547))) (node (node (lf 12013756563) (lf 963872583764852794) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025196665124454420) (lf 1144031961552912470) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311307530389) (lf 6493929531958414721038) (lf 119311307530389) (lf 119311307530389)) (node (lf 17249067261) (lf 846777891995222072) (lf 17249067261) (lf 17249067261))) (node (node (lf 102264984453258) (lf 125356405981236) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570860077) (lf 140752723279892) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034767) (lf 7674584206371291693076) (lf 53332690034767) (lf 53332690034767)) (node (lf 3359031) (lf 1153043563148984382) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (node (lf 3825541157) (lf 1134993975837900830) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 1022439173821022268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 990906277297782806) (lf 811051) (lf 811051))) (node (node (lf 1206988890464952324) (lf 917509) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 16040468623) (lf 7516979254) (lf 16040468623) (lf 16040468623)) (node (lf 114912858267791) (lf 738667311682322444) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852564565) (lf 1153043561538371622) (lf 7852564565) (lf 7852564565))) (node (node (lf 954862087250813060) (lf 117656670568534) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339772796951) (lf 1144052852273938544) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106488855) (lf 990876589946519566) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 8191291218610912624696) (lf 3195149) (lf 3195149))) (node (node (lf 52228882882575) (lf 113262180548666) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341815) (lf 1022413882771505178) (lf 4228341815) (lf 4228341815)) (node (lf 69825364418591) (lf 7674674278363839266836) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522881) (lf 1153040265822011472) (lf 3522881) (lf 3522881)))) (node (node (node (lf 319495) (lf 3539325) (lf 319495) (lf 319495)) (node (lf 1417387) (lf 963857188119035934) (lf 1417387) (lf 1417387)) (node (lf 14564270279) (lf 124807723941956) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 1153030366593335322) (lf 7584194661) (lf 7584194661))) (node (node (lf 13892706443) (lf 1035914784774340638) (lf 13892706443) (lf 13892706443)) (node (lf 3288702993) (lf 9298185936127558189114) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092016033906830) (lf 990893082486964236) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1007707) (lf 846773493948710960) (lf 1007707) (lf 1007707))) (node (node (lf 963857191810515078) (lf 10603642910) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825639465) (lf 124809334849548) (lf 3825639465) (lf 3825639465)) (node (lf 999917878962176150) (lf 1153018271159943182) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3211543) (lf 1153029269363392572) (lf 3211543) (lf 3211543))) (node (node (lf 999903581552427150) (lf 13825343566) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228358193) (lf 1022425978070679588) (lf 4228358193) (lf 4228358193)) (node (lf 827491) (lf 1153030366190682132) (lf 827491) (lf 827491)) (lf 3457359))) (node (node (node (lf 1253511) (lf 11543814188) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 1134993975838375966) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027415749) (lf 124809066119256) (lf 14027415749) (lf 14027415749)) (node (lf 8523735143) (lf 6936804524210208047140) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940559) (lf 98964972716084) (lf 14026940559) (lf 14026940559)) (node (lf 12550840499) (lf 1135020364117311566) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 1153035863212032012) (lf 6107619411) (lf 6107619411)) (node (lf 2089087) (lf 990906279042613296) (lf 2089087) (lf 2089087))) (node (node (lf 14563877013) (lf 116559775957036) (lf 14563877013) (lf 14563877013)) (node (lf 103916399648939) (lf 124809334865934) (lf 103916399648939) (lf 103916399648939)) (node (lf 119311441764505) (lf 990910674807488526) (lf 119311441764505) (lf 119311441764505)) (node (lf 3227941) (lf 990899682912272446) (lf 3227941) (lf 3227941))) (node (node (lf 88253503491431971867082756) (lf 138552827412566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 1022439172344627238) (lf 14161633475) (lf 14161633475)) (node (lf 129757741859012) (lf 8191048005539336503318) (lf 129757741859012) (lf 129757741859012)) (lf 3391835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 16912449648) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 1022425979412856888) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227497) (lf 8191183113528157863958) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9597722763) (lf 14362402902) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 9371972909123995729972) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472298741900) (lf 8191020978444014092300) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 974899) (lf 140748495061028) (lf 974899) (lf 974899))) (node (node (lf 46732801155093) (lf 102263507779642) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996995749) (lf 1035953265466703962) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311307415701) (lf 7231799294908138962958) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260675) (lf 990896383974686776) (lf 3260675) (lf 3260675))) (node (node (lf 2080595983) (lf 139650057355316) (lf 2080595983) (lf 2080595983)) (node (lf 68723570810925) (lf 1022418280549646358) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701911) (lf 6789194534027151147028) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277113) (lf 936856481612562500) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1089541) (lf 3506547) (lf 1089541) (lf 1089541)) (node (lf 7046897705) (lf 837756399626174494) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 1022425979815510078) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 140752253534230) (lf 1958125) (lf 1958125))) (node (node (lf 11611021453) (lf 16912449541) (lf 11611021453) (lf 11611021453)) (node (lf 12819161231) (lf 1144039658134208566) (lf 12819161231) (lf 12819161231)) (node (lf 122609439695047) (lf 6936768482219049484300) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523800663) (lf 7969822198936891752496) (lf 8523800663) (lf 8523800663))) (node (node (lf 84022336846697872777953286) (lf 138547391594586) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 1022399588180606988) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 6789140487533087719438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162383) (lf 120958627938360) (lf 3162383) (lf 3162383))) (node (node (lf 122606218076311) (lf 12483035194) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341879) (lf 1022425977399590938) (lf 8523341879) (lf 8523341879)) (node (lf 140202699579551) (lf 7010609506107596963860) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260741) (lf 1153043564356943952) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1368199) (lf 3441023) (lf 1368199) (lf 1368199)) (node (lf 1400995) (lf 1026907583170691102) (lf 1400995) (lf 1400995)) (node (lf 972891882211819716) (lf 124809335324742) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7315693613) (lf 999920073890840602) (lf 7315693613) (lf 7315693613))) (node (node (lf 1140973581) (lf 837764097616855084) (lf 1140973581) (lf 1140973581)) (node (lf 11216124826914660876304) (lf 9372080998813587701818) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192783) (lf 7010609501709550452748) (lf 62128917192783) (lf 62128917192783)) (node (lf 14020088513050675347516) (lf 990896383437815856) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825410071) (lf 117658348077086) (lf 3825410071) (lf 3825410071)) (node (lf 101716906541208) (lf 1022398488803180558) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287348821) (lf 7010609502809062080526) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326231) (lf 990906279847919676) (lf 3326231) (lf 3326231))) (node (node (lf 794649) (lf 14227816532) (lf 794649) (lf 794649)) (node (lf 516145) (lf 1022439172210409508) (lf 516145) (lf 516145)) (node (lf 1892579) (lf 8191327227616722354196) (lf 1892579) (lf 1892579)) (lf 3244369))) (node (node (node (lf 1253509) (lf 12080701492) (lf 1253509) (lf 1253509)) (node (lf 103915728511147) (lf 810742497369554988) (lf 103915728511147) (lf 103915728511147)) (node (lf 13624713357) (lf 17181728988) (lf 13624713357) (lf 13624713357)) (node (lf 16040911055) (lf 990893084097576996) (lf 16040911055) (lf 16040911055))) (node (node (lf 936845489248256140) (lf 1035926879402246196) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12550824083) (lf 1135020364117442638) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 1153043559793541132) (lf 14430134467) (lf 14430134467)) (node (lf 14093884496544902529086) (lf 1153040263674527792) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50031738707987) (lf 125355869110316) (lf 50031738707987) (lf 50031738707987)) (node (lf 102816351084699) (lf 1022407285298987028) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368537) (lf 140747018665998) (lf 14564368537) (lf 14564368537)) (node (lf 3227943) (lf 990906279982137406) (lf 3227943) (lf 3227943))) (node (node (lf 99517413499043) (lf 15435874394) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953868501719538221060) (lf 846773493613166640) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 6936714444521079078934) (lf 1892455) (lf 1892455)) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 774706003769131038) (lf 15503515811) (lf 15503515811)) (node (lf 118211393167559) (lf 124806918635576) (lf 118211393167559) (lf 118211393167559)) (node (lf 893027) (lf 8191201127926667378710) (lf 893027) (lf 893027))) (node (node (lf 10403045515) (lf 1089632) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488437388) (lf 102261024309302) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232238784527) (lf 1153003977374351372) (lf 52232238784527) (lf 52232238784527)) (node (lf 111830139851395718072385586) (lf 1153018272770555942) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182981059645284720644) (lf 113258623877198) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103916265447573) (lf 125351842578528) (lf 103916265447573) (lf 103916265447573)) (node (lf 972894631594852500) (lf 8191029986742780477454) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3383707) (lf 7674728341350577111096) (lf 3383707) (lf 3383707))) (node (node (lf 4228112407) (lf 14362001462) (lf 4228112407) (lf 4228112407)) (node (lf 139100906021037) (lf 1022431474689376278) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701855) (lf 7674638249566820237332) (lf 69825498701855) (lf 69825498701855)) (node (lf 3440955) (lf 1153043563551637572) (lf 3440955) (lf 3440955)))) (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (node (lf 11879653541) (lf 7896134291938117009438) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 1022439173955239998) (lf 5436416069) (lf 5436416069)) (node (lf 1958115) (lf 1153012774407028762) (lf 1958115) (lf 1958115))) (node (node (lf 81605370651179753903570950) (lf 17046683653) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1071961176731369638) (lf 927843785336537146) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 122609439662223) (lf 7969786150348663422988) (lf 122609439662223) (lf 122609439662223)) (node (lf 7986667575) (lf 1153022671488221232) (lf 7986667575) (lf 7986667575))) (node (node (lf 87421443301523) (lf 125353251962980) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407855638) (lf 1022413881831981068) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 7305658328797149446158) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326223) (lf 140749837238328) (lf 3326223) (lf 3326223))) (node (node (lf 105014031999119) (lf 138550948364346) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705567) (lf 1022439171539320858) (lf 69823216705567) (lf 69823216705567)) (node (lf 139652943757470) (lf 846758100785922068) (lf 139652943757470) (lf 139652943757470)) (node (lf 3211591) (lf 140752254074968) (lf 3211591) (lf 3211591)))) (node (node (node (lf 204817) (lf 113258757996549) (lf 204817) (lf 204817)) (node (lf 12550758539) (lf 1026907583170740254) (lf 12550758539) (lf 12550758539)) (node (lf 5302214667) (lf 1022435876628267088) (lf 5302214667) (lf 5302214667)) (node (lf 15906676909) (lf 1153043560733065242) (lf 15906676909) (lf 15906676909))) (node (node (lf 139277) (lf 94566926385196) (lf 139277) (lf 139277)) (node (lf 1466419) (lf 963883576398102606) (lf 1466419) (lf 1466419)) (node (lf 12396716465226540187664) (lf 7231979437793722482700) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 141304224653533) (lf 7305793455477668479024) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5972893717) (lf 126454441230366) (lf 5972893717) (lf 5972893717)) (node (lf 32439015923739) (lf 1022408384407977998) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287332377) (lf 1153024868229808142) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277083) (lf 990910677894496316) (lf 3277083) (lf 3277083))) (node (node (lf 11208532131) (lf 14227996756) (lf 11208532131) (lf 11208532131)) (node (lf 1441185969646010416) (lf 1022418281623388198) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 64328477483077) (lf 1153043560330412052) (lf 64328477483077) (lf 64328477483077)) (lf 3424599))) (node (node (node (lf 1384593) (lf 12483338298) (lf 1384593) (lf 1384593)) (node (lf 103915460059277) (lf 9371783753541599313964) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906611409) (lf 17181728872) (lf 15906611409) (lf 15906611409)) (node (lf 1958095) (lf 990895283120865316) (lf 1958095) (lf 1958095))) (node (node (lf 1812127763) (lf 117656670355510) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286629) (lf 1135023662652325972) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972369429) (lf 6789068429939049660430) (lf 48933972369429) (lf 48933972369429)) (node (lf 141304358887647) (lf 999895881279586352) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10404369013426501148690) (lf 139649520484396) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 846779546229620890) (lf 1022420479438716948) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12765696389844703002650) (lf 990874391325884436) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3391789) (lf 990910678028714046) (lf 3391789) (lf 3391789))) (node (node (lf 125905692598437) (lf 15301640288) (lf 125905692598437) (lf 125905692598437)) (node (lf 14295802051) (lf 1022425978875985968) (lf 14295802051) (lf 14295802051)) (node (lf 108203214782563847118798886) (lf 7305658333195195957270) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473761))))))
set_option maxRecDepth 524288 in
private def p37686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e6a851c6cb21461b5a890c5032241450629e86a6a27f083c15f480b83da202a89ec85d2141202e32b85cf0d620e4417083490bd21e2e184880b10521e2a404c249070e435a3c0c809107a1e0289dc2e106920cf2803d0070d3d44e61128bf0a23f447c035513785460aac1c0513580d6447c05751339ff21eaa898c043008e147c2aa85ca8fdb1fb442987fb0b95203e407883d0f9944be414880a8e6f012c41f8737017d44b633785fc8e4b20ec392806a8ed31f640ed87a90ed1440e035910303dd44ae404883d109144a60b48088a24f15042a281cea21f443c2b451258fc61d3641f874ca24720443f94831908e20c434f510d83b644343a85121a242046c3f2874390821d0a890c4410ad5447e885872295cb03ec09c4adf95be16342c7859115c92b7e56f8af10b422c2a56fc5a30b4e2b7a88ecae70b5a2c0a575cb070b2a2baa56ec5970b362b72397c16b028d06060c0872ea23710bc2675119867e215c3c9c83d0f25445e3588833907a20cc34f47e790761f9a88ac761222720fc39b511183b6443e3f3910d90761d92885c8410e5d442622a86c2a20f1cbc420874e95c3168c2d38ae0a20b01ac0f891038eda1c8a880c56b0e4f01ac39387e8a1ff1f9c41d87d6a1fb014c163476f90761dba87dc945128e022287cc0ef01113f3e7e783dea1ef05c4044418d8ada16220c5c18d0052062a87acfd30d56188436a50f386ca43a42c250f1845a07ba877c659072a1b6a876c2f705ea424284cc67d213143ae36782e502ea3fa42bf90e98f4a1ec43fb50e78cea1c1a872c6d1077a42d2871c249049607ba3efc83d0fbd1f4640187d0a1c303d404450df8f621e92408c8291021418636883bd20c12146428879b0def1b3437b869706c143767fc8842a1af1b441d79060a01f1b441d8817521ae0d8c319900ea1b713bc2c6857ca1b31b440ba85930b01435e1d88fd0a1ab1a8c32550738ca641ca869c8470ff91f2642188530f9141962e89064a1a31ad433786f4a19f03b406950cd882617f2842c80121091d6641f8758a1971c9c03547998ff21e62864c4ef0a6d1c7e38f877c903b19ac37a4635903a18d2863c6cb0d6e1be238cc7191089418e367885110aa1c7c38c88430fde418c31086daa18b096432550c381a2132a860c4070919429e85387dea17f0f1485ec67d0e1942ee42987eca10b1b3c2c0857f0c52421237dc6cd0df542e633986faa16f211442387aca16b1ae437c48018d96214442a871f0e32210c3f790b48e371c6c40050b58b0215fc310868f0da942ce084814ea16319ac35c86f4a15f155c29b509b8cb2426c37a50ad89e613d401a50ab878e1c32854c7ed0e3e2084343421b84360b1a853c83d10ad4296236846b0069428e83490a18d9a1ad433786f68c031744300509f8bae19dc214860aa13b119483c509ba0d21b6a84cc3c50e0d1fd638d87f4a12f169c36690950daa210c38f87ed10a21eba84ac5a708ba19cc366868d0d1e1bd47fb857ca127211c3f7509188d2119c01a4ff79fee1fba847c03103114236353908b814a0fbc0888034a1130b443425087a0ce215a842c6950de9420e2ec85db0069420635b85ad0de941fe342907d908a211c411507b9f9a208283cc665207941de33590758d9a1bda839c2d10d0d41c62ea865b0be141be068825907860b0a836c259058541ae2ea865f207941a682e8850a0cf20f4407481b903618d2832c4130c01418e367857d0d1e1b62830c2e506c11bd636686f4a0bf1fb482ec8531085416e33c8220a0b319e480b505780d61e5c393c81f0e4d41561f2842ca0a7011411c81df041102e60208287017141463a1818190821d8a0bfc181001605fa827c107020a1a9a826c2ef06f1412e352854ca09314ec3535047808605b404446038bae180c325504583be081a821c05907d611942155041847608e414b503f896e0fac215503d84a6192a81dc67720731194325502d849e40b281bc057047a022281ac103024d40ce33e83caa063040c0b68126a05f113425584e6a05b19e4160502b850e0b72814c041203d409e2eb86a6a04b0a3480c502386560d5a810c31d06ad407e0818321024d40763328296a0370db40c35019808202e23b6c8410ed9405602b9014a02f08e480b4001801a00040f7865703e5405e02b81df04414056110801d0111404e0078007000201ac20a87210f7b20fc3de46dd8e3e210c36e50118d961e6c3d1871f0e36210c3fa857f0b021a3c31086dca01f1a742c1500d8cb61ba2805c6cd0d720f0437e5009a0121b74421871f0f3620bc1b0862f0d3d402630f86230d3e0d84803c833107a1e7a802c1010259400e03e8578a003102c7ffc4eb0aae14d27fec67f099d3fee2b8854c9ff3214c3cd4fe79fce172a7fbc71910a93f662e786b10cae3f627fac2ef06553fce0e582ab03913fc62ab85ca8bdf17542f74fef86fa3fb631e86ec9fd71d4441d873a8f5f1b34339845d0dea1a542be471d8e3a1eba7f4c17506d13f9e7e687fa9fcb1b6c31183609fc7100401a4fe184063f7e2ea84070be93f763568659072e1b5a7ebc3630d223f5a7edc8550f3b211c3ce4fd983da17b27ebc3650c461b5a7eac6cd0fda1fbc38f87191086215436a861d0de9206e423881a9fa71b3c276857c9fa31b3c0ba83649f9f1eac7e6c85310a13f2e03e808305b9) (ReplayFast.packedGroup 6 0x19fc32551df84a60de28eec2ef0d4d476e32a86a90da94766129904ca3af09748eac25f2159474e04d9018a3a307dc14b51c389da470a8e7c3b92171473633a8704a39719641ca86d69fab3f542be86210c521b5483486f4a3931acc41951c38d563f5c7ea857d10aa470a853d0a70a6d471e3d887d68ffb1ff43fd87191f9a1b5430e86f4a38b3f342be91c38c521bd28e0c6c30c0a15542058534a37f00ac17c51bd881618128ddc7f50afd46e683486d6a36f19e430251b583c608128d9c3e5085544b6896884ca36306746b951af8fc220ba8d6c675089e18128d5c4f10a3546a642686d4a34f413c8d2c315024d468e849857ca3430fdc3d4806aa33f113c36144058cba10142f7519d906221528cdc259058d466632d85eea32f04248cac169028d464e1218356a3231c8c3bd8212a31f0b0c1628257044146361158724a31705b4093518984b20de28c3c2e306c546168278126a2b7456c780518384060c928c0d05f0dad45fe32c86d69faf424c38c8fd6a2fb04ec8bdc74d0e2d430632e90c0a2f319843735177813e034a8b1c67d0e09458632e84070bdd457e82f86d4a28b198437451358cc2161c373512d8e36172a88dc587081143d60cf8d22a1e708fc10650f188ba15f2877c109028d43ae33d87048f9b1f34871c7df0a69131e32084c6a1b70f9421750cd8e261c5a85ac0392269426e36890f2a0571b2c84d4fe58d963f92133c24904cd408616d915ea03f008488d4fe9877643aa7ebc6cb21e92b963658fd690a71aec86647af8b4e1eba423c6d11fd121062e89162907f0134572483d8ba244b241dc6cd228920e601e90e2906f1b3c86d4835807a43c2414c6cb21dd209e0b483568437095c10d481f8d9a42d240cc16d203d20561209020900f03c481543658da20d922f3c5cf0bcd046601d81188bfb17442fe41f1807a07c20f9c03d03e507be01e81ee87f300fc1fc43f7807e0fda1fdc03f07f502ae01c80aa815b00e405640af807202ba09dc04d027504e60268138827b013409e4137809a04da08ec03b023902f602580bc8183012c06040bf809602fa061c04b018508560278214842f013c10b4213809e084a08fc03b023d0ff601f83fc8433013c10c411b8076046a20bc051082d10660288418882b014420a441b80a2106a37cc6cd0df117fe2e885fe8eff211c3bf4803908e201a394c8530e511e3e429878e802f207c00b47b7903e1eda3bcc81f0ef11dc640f87708e67207c39947c3903e205239ec81f0e791f0640f87c28f6b20ec3da477790761dda3a8c83b0ea11d1641d87448f6320ec3e0478d8f621e323f0c8030fc11f7640187dc8c6b20a431a47db9052209a3c4c83d0f111eee41e87da8f531ea43dd48178f5220623f5c7a90fd51f663d487d88f8f1ea43e347f98ff2205a3d3c7f90f4d1e1e3fc87868ef71fe43bd471590821c523d9c8410f651d6e420875a8e2720fc3894773907e1dca34fc8390d3d20be41b869e8e5720d434f4729905e1a7a035c72b00d51c8e394806a8e431c8c03547178e4201aa00bc717002d1c5638a80168f4b1e943d8885d0df945362d583bf02ea0d8c34e86cd06ca18cc34b862b0dfa1fbe42a88470fde161285cc6cd21710d86368836086d31b441b443638da20d8a1b3c6d106cd1b5636586d48db71b2c36d46fd8d9a1bf22c0c6cf0b01161636785848afb1b3c2be457f8d9e15fa2c1c6cf0b0517a62e785e88bd7173c2f545ed8b9e17b2050c05301411cbe02a872ea19f014c867505b80ae416a05cc0f10171415602c9054a0df19fc83750b380aa42ca840c673210140fe02c903ea08b08e48225031808640c281ac043206940a60b69028a00b0264812422180ae0882217c059085d10ce02c8432885b0164216442b80b210aa218c0590861081e022820683d3176c0f443f18bb20fc2096c043025904a60218128824f010c093460b8bae182a7eec0432009052602a8148829701540a5414f80aa053a0a6c0550299034e02980d28257010c095414780aa051a097c043025d17c62ea85f08be717542f946098bae1822303c5d70c0d18162eb8604840b0114102420d808a0832104c0450411082e022820a8813011c2044fd18d963f722fac5d50be938fe0299160963b1b2c58e4cb1808a4532133c38f02ea40447e8426384ce098c65847138e26005a6a0ce3f032e35028bacd77032e39828b9c42f0bb20fb435351718d4e044c8b4516f8c8e097c12e86a722db13dc27c8034a2d73d742e48f62a2d3191c8b4512182be00fc89051698c8a029c84151679d363ac419a8e02a2cb3c441ee8ed0a2c719bc2ff516181de12a4050515f849e03bc07982c1202e0a62050c0a101a54576029805705812c4e32b81ed04d9296e589859f0b22296a589cb130b56298a58ec6cf0d9a2c728adc3dd1e7945662b686c6a23700b4236911aa2af13c428f51558ae615428a9c6c30d8a45460b88356a29f1194265514d80e20094104513d8042008c0c450d392c60754502505d8f4a1ec489e46dd8d961b72422d0d310891e6e365905c8e3f1c7c3cd514b8d52195436bc6cb0dad23e61db83b311f1235e1ca838911ad1e0e41487829fa711747e95149808601147fa50098d7e402236cc6cb0db1451e13b864aa28b13bc2d1857ea0bb1b5c428d05d10a11f3e41487cea287168c37a46dd8dba)) (q (ReplayFast.packedGroup 6 0x1b0c362854526614e7e0f282f8a73b414c9c5939b8cbe17ba964c16b25914e660808126a72f0f9420453958f6e1fa29c9c5490d4d4e463b1874302314e3e11e8220a71b04040b3814aa717077c102538981e240629c3c2f504ba0de29c2c65d080217d29c1c66505394e0607880f509214dfe2778584a6fb1ae483a537b848208329bcc39322954dde0de85c0a6eb147c243851ca6e70e74374537189e21a9a9b7c6b709de3f52429c4ef26d917462e88852a6db1b549b5d05f21e14da633d85b921551fb63f690f0a6cf472c83e9088a6cb0b8435f8728a6c7496c3f8536189ae117433686510daa212c42187cf217612940cb8580a60f08c4983535f82d205328a1c6b722854d762c386eca077175c81d535ba1be217483a5359876e41d29abc60d0cd242229aad0750c560d829a9c2d104d94d4608884faa113194c844435f8c5e0d7c418478da5320b843c652a38cd60ecc951534f8766092495045ad882642042d688590f9e128a9a6d0f10fea213436d5133a2660f7a9a5c2d107bd4d261d9934784920d828eac6a5264247541bf4fe18cca3f8299ed33d10b14d161778ff5064a05b409453438406197c14b48039006208a9a0cfcd20e94cfe14f829b03ee095401a533d8fb61a1299dc6ad071a1b5a99cd07b0de94cde1c486daa41f197c90753358d561b52999d32d0e5d4a16017802902824a12931c42f0856410c931533182d24cbe0a5932d821a042c353532b812e03ac80c92a52653119433f92f6a64f1f1c39f425784ae087c33c82bea64b140c07d811c892f18dc3208490891f125c31d848ea647122c23c864a8ed3039c3b484dca6430bd412e837ea5eb10dc1f1811b25ea0fda98fc2b925ed4c762fd8214a637197c2f8531981ce1d943eb81db09ba064c24c92a4a073102432e9038a62f1dcc10953158072038c38b531381be00e402680fb26231c843a1811aa61f18f43248492a61b00bc015818ea6170c8409544cd8f8e1d5a263c4c709991e1e33a870c85af1c8c3c382d6a61317247e05307809e00f40ee8611042a1dcc3b587170c2a07c2982c08d26074afc05e53019dda12846a752ff81e6139a97ec1370022084a97dc22b2169453e33d914ea5f318dc3208492a5ef199491652f58f521d2a979c6811f91184601e86110c1a4412978c08700fe139a977c60d07f11cde0488736a5db042439752eb8a2a4ba68278128a0ff194483f52e7887a1c92972c6510d5a0e4c36b52e38c76192414b52e18cc61bb296fc4730906192a0abc22f007a01340ab90caa5bb057c07d852f02754b6e28686a6a5b3054c07d81af02364b5405f52d7821e02641b8818ea5ab1d1439d52d3821e1a9a968c0fb02354b3e0f18208a59b0c6c09352cb8232002c05552c98a8a052a963c65d0be14b162928578a587040c09452c181fa046a95fd2b701554af6255854b08554aee0518188a573023405f80ad256f442c39c52b58cbe192c13e85f0a56704649328138a563442c05652af811a0302956c10b02954aae28a8128a55303fc0be81390ea21d72953c08f015605f43ac872ca54b025c07580d28def3f347fc86f6a5471b4434986350f42216437b46938d261a6c950d075253f3f6c1b0529d847e082283fd07f0da94a6e1208206a5330b8494bc3490611482e2c8920aa52b06740aa928b01fe1cec3a88138a52703441e5529189f61a9a7aacf610b8e3d52947c61d20e91a5e34b8360a51b03fc09b528b812202fa6c6c03b007e00f46c65289888a3192943cc5517d617ec637461b8e461fe430d42678b26099a77acef50b923bba942d16d0a9d20f635a90a1210e20f2941c6a50a9d4a060898034a1b7112c86d41ef83ba07ba93fc283040d49f61828bd117a62f342e49120a4f72e341828bd8a4f30e141c8896aa4ef17bc20290da94eb0e541c4839314e9435612c867f21aa0dfa93ac2ef24e709641bf52718cb21b6a937c2ef06fe49b632386a6a4d705bc097526984a60df2933c11924cb1d0c3a752638cee192a930c0990311497e04f8188a4bb1e24185524b876a492a92dc2e12419496611890caa2ff1aac8bf5257815649563998746a4a70b8c1c28362a4a326f48f1897aa49f09641c05249a1964922926d1250acd492e09a86bf248549263f48566a48f198c1cf86e8a48b04240a4524386920b8419f4ae582ea0ec41c48ae4a4830754593523f8cc61ba291ac7f70fea437c42d9234a47b19dc2148604a47707b435885e8a4730f0440f52378c660da291ac3bf0df61be4315869706d148ce35586d8a463093c14d522f849e0b0a916c24f0c9548ae0ba8366a45307b41844a878caa1964543522789da15fa912c2030655488e177916f209948861b886a6a43f0754501521d8daa41a437c521b853a121c2fa5219a2de0dfa90bc65d0bdd4856316857ca427025c01a521182ce051a907c2030be148362e886bd1065482e40086f8a413097c1be52078d5a1b62835d06b21da0de2902c72910851a6634c8634a4071c9439d50af89d642ba900c649053547fe1728362a3fb05ac0a6478d8f1a1a7a8fdc4650b7947e631b8706a3ef19f43834a2d945a0754557508d8e02423481e51f589e214728f9c3ff0a3547c61778326a3df0db40c551cf8b62473a8f6c28f0c9547ae10191e98cbe17d28f3c65d081147961ce86eca3c70e1c1248364a3c3) (q (ReplayFast.packedGroup 6 0x8843b55409a8362f1c608830516f91daea2582832836502c130913928122e345c08b7916fa2ddc2f1804f03ba1b040f894370ed61db43b98721263a039c5c1940317095026240941b220a0c145d58bc701fa1b0493e53f781b22daa5eec6a305f60c9c1a386c128664feca1b944b27ee2f745fe8bb517ca039407e804f2811512e240941697bb50dca0593f717ba2eec5d68baf0a06013c072940c97bb03f41ed8bdd1806013c9f781d92811512614e94230535511e35083f30a06147c4ee54458a2a5072a21c0e3015d2a462fd8a90a8830c040ae8118a87f054ca1ec0fb026d50ee3ed87f2a82f504c627843f18c944e6a0b913917b150e618281eea20b502c6188bc916fe30945f08c29282e504c0ad85e3009e07740739104a86f058c0ad8b86a86b191c2eb85db27f950cea0585d70bb630c45fc8c1117662dfc612823501ca090482e815b01fa110c17d81190e8e432c027822117c150c61ec8c1ea85f0114020829ca85b0f645a0541f8c8e1a8c2ea85db05360a5c9d6941ea8570f64618542981be509e04780aaa84b509460883db17e950961ec83dd17f1508e2ea85db25395086229911aa83f0c9c104541d82ce0404094541ba8362dfc17f8b76a8370c041818bc8a83330a42e48c2aa82f08c41158bc2a82b00fc01e8bcca827111c2218c46a207077488152fb8bae4a1c5f58b4d11564beaa06d40d0e41504606f80e71695503e39287210e624b2e3a192caa81b1d0c08f540b807600fc5c04af38c7e19142628af31715502601d90cb0e8e0462a03c32120b9501663285c918dd500e02c86470bae1764226842f09020a7414d8045048203d49db93d30111500602793ff80962d7a9fed04104414f866208b53178206649f053fba7f630241138bf0a7f708d41158bdca7f330241ed8c30a793113c9e453f787b62dea9fad3f518be171463153f58b92171c63653f3970e17245c253f18ea604e2579c5d7171a2e145bd8b790d022e0c24d85fb15e54f8606f808f27c14fbe07e9120a7db31843408c04a7d705540ad8ba127322e1a9f4cb830a063112892c139224a158a9f3c10302594f963f4856aa7c740d403793aca733059c9cc53e1815606060c081daa67b17542eb89931322263c4cb83dd07aa19a4850864f267941762ea85db20b94f7e5d88bab06062dd29eec4af08594f6e0aa8138a7b301440268b9ca7af0f745fe53d58052049a9e9c16927a31a842eb85d90aa2153c255842c8163010435093d10aa601540a280890162420a9e8c63f0c8a175c2ec8059085a022406384caa79f07544b053cd8bae176c11053cb98c217246344c7198a2140c63853bf838a31ee25992a496ab1634453c4ef0afd1ea62ea85d9226a10222bdd3bf0dc615ec1d085d50bb609845aa808100fe035410486c327562dcc6c681d717b631fc62885d50bae110c2f1823114162824453806b0c221ea400a83f896e717542ec851308112d5633183a10af64efc37185d50bb61b0c9d581d903ae2d540438435233e114c1048d8d18fe31746288bdb00a20f8c11885e30e421ecc1fc4b5583aa076436185d70bb24f2c62e842d2792126463d85c718ce12042578b5525722dca9e5c6c50d86454c32385d700e201e411e8243276e120463f8bf318ce30342fd868114214f262eb85d90a8210ba43ac87510ee02229e3cc710b92319a9e2c1bd03154eb602193aca7832f645c68303183d4efe33186e70af60e849df8c750baa17649d793c10d8231a42e48c6113ba4f0c5c485031896114420453c382da04ba4eec5d50bae27744ef53c18d924ee460e926b05022e241818bd4a77f075c0ec81d50bae176413093bf0d8215d42b685772772307463a842f050e0a0411b93af18ae2d3c5ea83490606014421e80391712432c093875301f2040409b8ba2a77f13f40eb81d90d42175c2ec851b0a3a31a42e48c6108a211f45a780af0e621f9c63a86c90892462c2b381010a4a2e8c217852f18ad0ff603587a907f927764ee860d13b54ef62ea85d713ee18344fa53af8baa175c4c989910c1a263a621c8550f3a0d8a2bdd3af0af61b8c62153bb978e178c60a53b9983a0f7460253b1940218345014c4398ea4ec46218a02a76317544ff4c438bae1834500457ba76215ec62153b782e24ee40444c438766310a2bdc3a10af64eec8a9457ba77a4edc2bd86630dce1bbc1cf863f0c8a4efc9e080d1090213229e0c6ef073e0f2a9dfc5d70bb210bc2da83caa77b4edc2bd86ef074218fc35086470d46175c2ec842d0b8216ec0e181bd0aa215b49358113277a010414380b522ba420a9dec6630bae4edc2ec842d0af61bbc2e081c30d4216ec2a8856d0baa102431f86450922408427353bb8c8e198c36293b985b2090414c53b78742021404383570d894ed63b98716a0bb0904104457b875a31ec1d0898d2762175482e89ff0af6215c850505d8bae28022bdc6b105c61b341c185cd0d6a20cc2bd905d06c515ee2bd89f2a767056c1159312a23b1bbc56f911c984330841ee8c0ca7630e7c4db53af873e26dc1d0863f131a281c38787070e0a0eb42c589f3275e494c3d187f50afe13b489a89d8a75f05d41e4895aa75b040c04c9082a757145493553a98fee437c1b153a781ea139a9d0c04d2742348a393c7270ac54e9631b863d05854e8e2b387c10fd14e865b980511ad2) (ReplayFast.packedGroup 6 0x1c2e33d870aa923003c056548f820649f2973c05125cd52361779048a917006c0118088a913078c17c548780320084044431386261a9aa42c43909361372a34c1b728d14b2e88592caa90701f403f831106ad520602681530e2e4c443a684fd258a04eaa3fd32d26ed51f622a84ab0a8210aaa3dc05107c64682a3cc24f1f9551de1898208a8eb04ac18a86a6a8e706849ed54718cee181aa37c31f23154b060ad92c0a8db04440c7546b863e40c204ec09b013a192aa34c5432489519e22a816b0a8615e2a32c49f28c7069405f538b84724e2aa30c49d017d517e0d4928aa8bb020c0a6531180764c42a2dc9b9131e0e34506545987c617ec20b524582d64912a2bc95312b2169c4b2545381d64062a26c4a9096a192aa24c43707c610541fb87b30f7d50c633d870ca843119433f84c4a80716cc85f46f78766092437b53fd8b6643aa9fcc6b9076e0d247e7907489830e8497044b98972130432553e985460abc32553e1836e49129e2c52f027109ce07e8303023109ae135862304e54dde0b5854302914bee01e8159009a112492c52ab82aa03fc0ca910d026d028625d80a0a4fb05bc9555105897e10aa801c0812005414611281dd03e530ee25f917697bb13c42b6851e93bb499408d40058f82432c00284148f4f076c828811a8ed7112c25f91b28c2300fc22090ca8af7024405e44e389c60f641ea8cd689c733241e88cca8733304c1ea8c22816302c407c80230cc615ec374870f0c8e50bc37686450d42175c2ed82610b0e18443b5810917ba1b04a1b91050482417411082fb06aa0e64240847b28060a6c2a89381011210d427185bb0f4e518c4ee93f925f62de42fd8b828f4f16ec2ea85d7140e4ec488e8c7887331b4c331857b0dda1ba405885870c221c3c3b58bdd01f21b04882905d06aa0bec12085db0bae088408480230d4217542ec82611876446c225855107321e9c50093b113ce4a1c93dc52f174d30ee323942f0c8a098424880b70112115c20587a78baa175c1cc8a0713460edca244399a86e4fd49f9941902321d243d3839907a20d649e28c3aa20b191c351829d0656121c24094530baa175c93d93b127e649f4a0c4bdd8c8e1a8c2eb85db064e50cc24384810b864ff4a0486a3064e098488293af28611dae07c80230c7e1a8432386a30baa176c1bf81130ed60a6c14b8487286a4ddc5ee8209010e020c3648579028a0f2c15f476b8c8e50bc130876b0d8205a4121943727c2120423d80f5053a50cc044943505f610d49f493f916f22cd4027822b01be42d29fcd43702321d1c39993f92837037c05753f9968e511c5a653e18ed61b0435185d50bae09849f082fb06560a0c9fc9437289e4fcc08c87470e6650a45a585c916994f8612188268ed71a8c1939433090e1dac99e46118cc615ec37685870162008c374870f0c8e50bc32286a30baa176408186110d8250849d5816f064a07f49f0848108aa0a6c9c08088a7c31a8c9d583250c8a4f82609c3d907a2304a308c647283a50bc2eb85db04c21b249e1835302da0c8414b829d044203c424384810112115c205941b27ea5064a26841f0b8218441e88c3b9876172461c461185561842a26c4570816506c9fa85d70bb210cc2df84bf0c22071aa0dc6a30c8e0dfc50389b7076651329f0c4910b870a0ca1240b18cc615ec37486ed0b0e517ca2b86630af61bb4374870f0b0e517c9de81fd0c8e50bc31f86450d421a8c2ea85d70bb61764130832706aa088436080b122361144225848700e60a6c841945d210650dc32286a10c8e17542eb91690b860aac9f053bd8c8e50bc2ea9433196202d484140b181621a8c323837f28be50bc32285d50bae1b24120905d05f60d549bb829b09224e04a0193bd27f34ec49f4cbc127f22e329dec5db0bae088432286a10c8e4ef42e1908300e60154456889127a24a1c2ab8896a77b176c2eb82210c7e1a84323854d02963fcc1e593bd21fa138c04453778482176c2eb822128364172058d45f0c8e50bc31f86450d4617542eb93770536120405a9083031e0624039807100a601640378cb106f206f42648327075a02c4360945aa6ef517c323942f0c7e191435086a30baa175c2ed8261050608fca11938109220c9ca0182210d820d54a1b94612106022404f843509c60b1c1d693770a9a5164a3189dd25f64a1ca3293e8a5f7175c4f581d90aae4beaa32d463250e17ec2e28beea77b4f3ca3193bd15be31345c5944718d9518e63785c518f1518601090fd227a0f0c0c7545f8c8e50bc31f86a3052e0a7424380b5210601cc038805700de43f4094832b28be063c1e18188a8bf03c43b58874a8bb027c26482c7075a4ddc2a6945ba7ea51664f38a011392104ca2453e1a7ea4ec49f05457825a04a4190816f0d91506e1418bdc8b87029ca0d81470aa2033c2e15455813e420a9fcc15b04c203f408c87470e6650a49fc828316a549ee93d8c30a8a74ebca02898ca7634ec44ff545181b24a52308c3ad280244e42ea85d708ae102ca26940527ea070ca288bd1188e2fa45b58c5f0bc6077406c81630c2151462ea85d701ce17245e98c4917d62e842f181dd02aa184650586111411513e5dd85c9177151362ea85d72893281c4ff8a01276220f2a19c64728914cf69d7933d183d1fb627687eca837032c053476b8506175c2ed94090486)))) (q (q (ReplayFast.packedGroup 6 0x1d8c76284dd03b612640cd842b0a963b3209fcd9922a20424720841f1d9e043c764844929c600ec992813f196e023c5fb8451028231ee95887208283008c00d803100a2012c7628d45095e03bc215814101112fde20f91511d9e043c764844929c6366499280f90046006c0188ec30a064c44028804b1d8a351422684af01de022495e9285085504fe6cc9151083e3b3c0878ec90892538c99280f90052008c00d80f308fa3b0c281931100a2012c7628d45089a12bc044813f01a5107e0878ec91b3252f420f8ec522a23b3c0878ec90892538c6cc80f901ce036406f94931d8e351465b85291d9a1d2e0e08c7a883f03548a8810f1d92366401494bd0e9605040a2948b089a107c76380d317ed52f62818ec31d96536423d94cf196d1d2e8a881091c8236649608ecf021e3b2422494e300621d2c3f594bca9471134257842aa2a33b3c0878ec90892538c6cc932501f200c4701804d22a23b0c281931129461494295852f1d9a3b145fdcbfb089a0a7aa51c44929254546701804d1d9e043c764844929c6366401d932501f2528ca62811b22a21d04763874d29ca20faa62c44929460134765844900764c94a6c847b196e3b1c06f85c9296b432c3f48568a947013401d932501f200c4292852b0a5e3b34762844b08562fec24c84ab0e4a4c4476387d70aae1372a49d4c5023546be76083331d61454607385c90e4d2fee21584ab220a3b1c5fbc0dd1a89043e76791511d8e111c073810f1d8a113c2aa94e31b3200ec992803129be10ac24c8bf71c0604240b58e412916524c6a2804b296a480c9454bf781ce3b1401d932501f200c45fd8bf7009a1c5c86593110e9a1d1c08c86b329463b348828d45296a04e409b84eb0d7e14d417091aea947039ca5154df81ce15142a08e031d9a528e2e394a2a927039c6cc803b264a12fc0638ecd0b8e528c7018545292621a4a3e54a3809a0684a3ed0cb0ece076a8a8c10f1d8a113c011801b0062454407784af011210b40b886791d62181c15b83d51d8145466cc810f1d8a00c422794e31d9e00ec99280f90046006c6a2804b296a03648a8808902d605c47018eb10ae610ac24c947d1d86110c38b90cb0e9a1d1c09b8349023151f623e92b9196d45465fc932d1c0603cc65b808d01b252d4018947d1d9a113c07c9151093210ac292947325621d3a8a8c0bf25b21cec27e87512006149441f410fa9c63b3c6cc803b264a03e4028843d021e3b1c22a91511c0604240b58e412916035407792e72622351439d84fd296a4a2c25094671d9945466cc810f1d8e1154a718ecf264a03e4011801b005e2fe4a72915101aa037ca5180d9011232dc09b8d4502e21d543a78eb10ef61d0c08c82fb0606399c102827d25be0ae4a6f5151821e3b1ca728d991d9e10f402894e300764c948a854e5832600a40d094b51d9a351425980ef01a5537e74d85fb0431454638b874d01f2454409b54dd893a030a8a8c051264a3b3c21e94e31b3200ec865874701f2046417d834922a23ac2087c051264a3b3c21e94e31b3200ec07390cb0e8e4b9c398810f02e23ac4a6e8ec301ce538c6cc80f9005e046417d83031cce081413080af29be32daa6ecd9900760144767843d264a538c07387210f665372087cd9900760144767843d264a538c07387210f66043ca4584531d8653761f183f900a24c94767843d29c6366401d80e721961d1c07c802f0bba178c733820905f60462087c081021d53060ca81da821f2fe4a6e8051264a3b3c21e94e31b3200ec07390cb0e8e1c5c3a694c1021e3902a60c195258220fca40c4fd2589043e08781111b323b3c21e80e7290204c4205802f17f25394a609166a9cb408c1898356a90300ec99280f9290152c6071911f2961538e6cc8153296d538624c849b093a3b346a281c101a5537e2438ecaa9bb4cb470154db8a263b2aa6cc503090e3b0aa6bce4129ab044408794d4a97b52f42b5429f81ce3b1a14ac2950c7a0a7aa5bd4b71c0553565fc86a6a9a73904969c11125a5534625784e6a99f038c76354a38262008c00d80d5011205c4758916706660364a5154cd89023b2aa65c4cd083153267f58136a64b4c9475882371d9d531e5fc81070d4d53163a587eb0acd530e0149018a64b4c94111802f1d9e08ac74d94c1844252fe82d8604a64b088c0178ecf0462399ca5f8bf9209e4c9410282092976197c127844b053602dca4553259b323b3c1188e67297e2fe417d831309f204447209325297352e47645325a96e380c03480652982112c2268ec31d8e140c992874b0fd617242b554c1a96e380c0328061044603e4018948b085612640648d4528be1cec3a28118a97f0d54111802f1d9e08c41158e671d36081410494bb0442197c12794bea7234e440ed54bf853611dc30154bd8b9217147638ecd089a12ac21554bb840a4e6c10454b98d823b42a51d4a31a8952de5fc932ca96b06740cb8e0302123902a59c4530af152c607180aca95f023c05654ad8b6650c2a48c7d70faa1ec48859491295710e420a543d82aa0654886813893bb054c4ee943ca95308f41ab54a7811a529606b80bea9470adc76054a1a65a05229dfc0df01b232dc9df8d44a93f113c215549d8212052aa4dc499095e3b141f194998a661052a4bc1012591524e0c9819b0342524aa4ac1010295524e70192451c81) (ReplayFast.packedGroup 6 0xee42d586faa347450c27785a323462152a8ac38712dd4d16177934502063fd494d8326a68b0bbc9a28207010609040948326a3a309448e855138cf2181aa88c2592099031e06384c6aa1f04040a4550da6be05340b38326aa170b940ba84ef200e47faa84c6b91f9a3fe483a862b21ad541e32a86a90bd154163328494aa0753cc99055018cd60e4416893f8a9ff0d241d78f04a9fb0e2436b88431ff20ecc35c90d70c5646e2a78c8430c5653c284dc5ab02ea1bec37c862b0c521a5484d529d8cca4e0c94e829aa9e700ac0178188a37346e483a534785c60e2c9a354478aaa511aa60c65129e5486e32e921a8f4f056c3d3415781c6055aa3dc43728f551d60b69474a83f18e4a0f400580a20012a1ac63928694d362c7934ca56b175495a517380b245ca9adc6b926b50fee21d83faa5a3194496842c583520b1237bc3870ded2fde07f8bf6a87b03fca1e53bd82aa5302989c66527794a1603b9284a42305549894631820248422d6c6730b590d7e318835ea6c316749b052778cba49da349c6250d2553de17294f6a6fb19ac9be54e782d6539a139c15d04e5050606e8140a8c30374a30546581ba5192a2cc44328b14f160ac93c4a8730894a1c53eb82c64faa1ccc347073153ee0ad811aa573035c95c531d84564c7291cc59f247153ae07894ea9d8b0e7476247f988d21fe2a3bc24128ed07be11281eea86718e4a194c3b837630ea985c16d2615174633885d0a57b113495e52af81ae4aba93fc23f24fd2a1e3288a8690831ad4420483f82a620fa40cc0431031201e1218806a8a7025ca2953a180964e829cbc44b272d2dce2298b72a6bb19849ae51b3889646ca82ac44b20a941160229044a9f319fc06882c6a6b70ef49ad9060a9ef09241de8360a9eb06740d08d52a9330bcca4c54f3a3724df2835c2530cfa0f1483554f19ff20d82a77c3a10dd153b62d38580a543187431192a0a1ef090c87b54eb847e0a0c16e5395847e08121fdc15907c614bc1fd93950acd53a641887910679539e29f814aa58f05b49744565a58e10222b0c56100ce1592a72c44d095610c2a71c5ef040d5386043808105b9537e11585e303e307740f840c1801e0302a6dc0ef096653660dd9176a9af18ec26554d58cfe1322a69c03f0f6a1c9400483f6a99f03c45fd54c98c86192426754c780fa139aa62d10b1a8952f615a864aa9730f7470754b7832e15ea39ac16f0e6a04a2a55c6370c860a5aa4dc0a50146192aa4cc2f1006952463b181daa77f15042de53258cfa0f24383531785e20bcc85252d185a2472c83ed07d0d0d479e2ec85d70d4215348b3c44d08590b16a2f80ff29910af6162864305793b2632d86ec9d8b3fb482647998f321232761c1f903d13a6e8f384929c83420c1f286a705ea00d22f6c84b225e17b265bc5d90baa10225fdc099203127761de89a29027194499d47f9816a095405347998cca4064247479583da399a3a4c0fb13b91c8e21f83e30936526214fc15325a1055ea42849b2921043ea5b8bf9021e054c8278d98823b0c0c1a893170f29043e65b8525021e021c5fd8ec900623b3c08e949b0472399c0ab85dd0bc63b0ca6d840882af32dc29294ab1d9e04740878031010e526c11c815700c653547208e67085e17dc758932517f218644098743209e09cc6cc415797f2534c0878087196e14947678bfb1d92020c0ab84431d86536c2bc4157821e00c40438cb70a4a0474a4d82391cce00f421785f71d9e01349928bf921961c8c3a387f90c3217742f18ec30812413ca62411d9d9e52ac7588cb70a4a043c043808317f63b2499280f917f23b1421e85331d9a3a6c11c8e67209e3664181857909fa04743a3874902ae1e641a883331d824efc14f4e9b9d8a18247678e9b0bf652ac0989167134d52ae5fd94b8a93710aca38842e9a8b0234a4d4bfba9ae32dc2958ecd0a5e3b14018810f010e149421584ab1d8e11148828d4509322fec0268131264a03e40d4928b0e761d443928137007a399c120823922cd3f7e32e8fdea937035c056549384fa192a958c01503e145461f194aa996f535c07c8173032a4f6c3aa87530ef61f048a88d45297a3b1c9588063196e526ca494cb781be32dc098810f00fe4c945fc94c7277e3b041ea8eb1047a090474d8e67066e53360ee8212a98f00a406981cb05760ad496f549b8966526c76652b1a97a3b1c026815501f206549ed875322a23514087932525623b0c01f90cb086e3b1425792f0a98b366427e92c0a97b01340aa80f9032a4f6c3a9874f22164c940738ecb252a3b0c24394af196d4a5601f843f2195454606c9295093203e40ca93db0ea61cf43a7910b02aa01340878087264a00c4a1e8bf71d9a4544762842b0a823b242e486111d8e524e76192b188f63b2a8a8c09102823b1c05694cd196d2fde04880d902aa065494a92a90b1e50f239ac023003605bc22a808883030604056441f889e02220a0c09128c1043e0878105298d04fe047803901ce05540268c7a821f107c8a88ecf021e3b24a718d9901f204fc76385c90282448476141418b9204247208449264a03e40a093110f4e0144025819b1d8a3514766854b0ed505062e4844900764c9401481410102112c76292e729c21f5c26e41419d9617240848e41089200ec992803129b232dc04780ad0e621cd488592e70fb2)) (q (ReplayFast.packedGroup 6 0x1e82001d12500061c9ab1dc38712fd575e07d9310a1bb4374404500989de402284dc3bf2135560635195d6aac7110cac054e78cba558a70fc3891c3d4dbe2c8936ea50b01bc94246018d6a180291dc6572475043608694e6a8ef078ca3b4e4180b239023c5c657247607b43c5563982b64c42317c7f10fee20cc86f862f06cd58de26884928e131c148198708ac6b196c2fa56338e3e0d82b18c0d11ff958be33684d70d0558b63348682ac572094341561d81225872959c0fb256558a61c48a1a95fb2bec2c88afcac4f2c9c2c88b18ac4b44ac36a5623870a261ab10c3850611587e1c28994a46f1e748499236ac3b06a4954561b89ae1a1ab0cc66b0d0548762c8921ca24b05648924345809e01341a241258a3614742018124a46f48dc2c256178c821252b0ac6d10492194c31a55f585ca1b442c884ed2be92bc6b0385a715e104960928088ac270fcc29054ef8cc653bab06c67f2c19584633f922ea29b1124392509ba29a3f6c84d47a3a1be21743d187f509de168c37e86290b09583e09a8deeac1b0344160560b8b224392b04c59b09ae172ab03c6730b4e1bf2ae5c2e5077a572a394c24f0581174e13a82850c950b9e2e982e70e51577e8b690912bbe00d29a0d2a12371187e276861ea51f19fc916414f8216053a36ec6dd06c1187e947861f0c4a4d0436a54c18cd65302b02c7890611580e0dd925eac03194436a50478486411a902c5cf240a476aaffc42307e157f6335867315d957ee02a8053038d497692e8848abf309249ad55f782d2052a9a1c24f268557d687295cd10ae189441953e7a7ce04b417b837aa09b0e74826863d26e54a3e365883110662154424928e907720ec7fb9142a4470e7491155f38cd6450aaf8d49b031d573636786f510ae573442a47818f022c4a565cacb14c157be41987f10af957b605d82c6900b3fe440255eb8e0e1c2433d85bcabd31b5c3109526abcf03440e750e3a1c6215aaf2c6430535578e1718692abc321243dd8506a51f4a3c36a55dfaa66577620083f08c0319bc30055db8b46293a8afd15f1fa557663278634abaf17548228324abab078c35347858fba1e12ae9c6f70ef9574675b8f14aa1f0c5c353481b8f3a1a6c40d5235808a010c195416782ce543a6a3ce05033a351a581d5d112e92b2e0ba85ab246a15fa546c5af16052a0e5418a8d07262b2aadbd5b7140957461ca8a04ab9f169c7e955cd9066485684992148d271b3434955cba54253f2adac6d10f3a56d2ae4c5a32385571e335865123714d069a08842ab8b2814ae1d1db13fd36466ca86e31b214d5616f86ed07060d82578cff721e11a7e3cf8af08d271a4c34f883321be2bc642b93548d2718bc3494ae795e216c42d58ae695e32c542d48af095070e241c28a9494ef29dc54a8391150529de1c9839514ed57067b18f4f0a063702adfc5ab238556f679c83dd1df956ee33e90c49473526c51c55b98b6e1c22adbc3931319563eac78380ab6b1a6c41855b38b6e42aaad8c4710c9556be1d88364ab5b43a491355ab88ca1242ad4c1c70e060722933c0fb02a6499a8bdd17b0271569e1e495a58b7250c2accc39d2b31555ea4d9556ab47135c7d555a1870e25d2acfc3c52311567633a8604a45b198c058922cab2719f4ac947ff8fb61ffaacdc5b70e19564e2db95928beb011c02285f4ab330f14a8855978b1e3f4aacac67d2b270f2438655918726265a804c3890d960ebc1729008ab1f094c1d5469b8c5e1a6c1b0558d8e261cb2ac5c17513f9562610f9512ab0f0e041be82ef075556169a58eb8ab07197424855818bc60fe2abfc4470e4955f633f84caaaf709641e1837ca16f0d2485b557985de5462abbc34907bd437686e91caa0af415c1a8557583d609b2ab9cff921760e24807557180ae016430553b58c920a623bcc2130ef21d4a9a5c3d51dad42de8e590b726950d0e19f834305ce013c9da8214aadf02fcab6d11503b5060604780df030155ae07e8118a4cf499c09b539181fa056c9c8534b872a4d2aab4d0e924a5559e32b912f0f06559c13783f30152123aab3c6570bcd47fe1d791feaacb083c2ff5563880217baab0c099031d557e204848eaabb00a4094555b8fae5212aacc0e72879555e969818ea2670e1c8999346a9ff0e14a7f55558cea181aaa9c72526315546276845d0b05553e31d8649053955360228041052953d63b281da8f5b1eb41ef4e1f870e25f26aec465092528e69698190944328e41c38a209a270f646ae8e1f034a344a6aec1a1033a357270bd4f51c2e0694688554b82da4b0aaa4c25305de0e6c1bf51d987364762aa3c4ed0b5211742c25545878a09641be554388ee1224325524f878a493a759cf0507b63aca401c8030d0955061a386c8aa7f18dc320848caa7b114c2044fed9fda0dfaa9dcd5b033a3872847c02d211d54e61e19510aa6f265c1c8897eaa6b01ac3ec84dc825705bc095553380b2109c01a479587221e52a98c0f317f554be82282bf2a5b0b1ca8ec23f2a3954ae327860d26ae200c91d4eb787aa3adaa94d2d303113ade1eb8eb6aa4f13b42c1552580aa014c0e744fb81ea0b721f7c3ef09f5412e825872f0aa5548e329826eaa43123c24980472121547e36784ed1061547607682dc9fc719742f785f103f63f8a861c67f2185546e1db937caa3309641e18380aa2f) (q (ReplayFast.packedGroup 6 0x1ea2542d3dd01622514b9385d50bae1ea4040808708a2114c16e8a152e6a4a1c2e48b21150a2ca430682d118111ea69ee80b10f52202e4d685d5233e25fc4cb880b141d1ea64a28cb727ba17542ec935d22361ea4350831f0d821472b9ad72d18a55cce24c9054ae631c4463b5289a51211242238c5ea5134a24637572f887a10ec637572d98ca17ec5f4572b837a0b1a5f9cbf318fd17b632a86a90bda476ab94c44308923122b6dc16d2db55c9e2eb85db271d5c962168c44ae4731142f18bceae43178c5e9850316ed2fce5f985fb18b95c0eb8f9518adfb1a8428f851b063e4fbe37183aa928b176c2ea89450482081c05893dd8e224d1663f919fadfa2862884cbc127de2e32810c24309f5251650c96fd12892f6e61886e318e92cb6371871096571b0428d4945928a313c5958bd90d4217544f18b2d0e2202c437197030a420c7c4cb4b2d928a313c59589e326ba1c42595cbd90c8e1a8c2ea85db09fa2cac618871101625c0cb1d899713824d141bf4b2b89fa2a245c685030d8231ba544c31f278529a62818b8c928f31fc62885e317b525164a285d70bb6090c11086450baa176463f8c5117b62fcc2f186c316562c842fd81d518ba29a48cf8947085a4f2486149458c7e191c2ea86390bae176463f8c5117b630342f18945165a2cac34082d10d86319c54481712212408481b8bf3058217ec9ee8c5cae3f060c0c29082adf75bec601571d82d2522c8ca534792fe0e1c4e04805a47620149a3571b81e25c66a439018addb17542ed96ecae2f442ca0d4c7198e22e3ab8ac207063a0a6a5d8cbaf07ba2ec2b89cb912e2306745ad570f97562ebc1328b38ae1b2fd45e3826516815c2e1f9851eae132d8c1ec8b64ae0f2f7c2fd8c16ae0b175c2ec8545085d4f4e5e185e317c943ee28b96f6928f17544a3894501ea090c35185d7089a43ec87b93d322e55c0e4bf81ed141d5c060e09376adff033426556fd8baa175c50a860d141d5896b1285e695eb19a43368af486130b8c1c68308adf72dec2818bfc9517191431c85d70c9e123426886830d1619a41688a8aadf319a4354907eadef114c65b56f58d023032b79c7110d895bc60809168addf17542ed82812ddb08fc10353eda7da31d2b75cbd50bc6312a88fcb47176a037c0ad911eadd3002ca7d54558212515273fc301060639fab73c45509cd43e622a90f8adcb194484b56e38c1a20f2b70cfb50b8e3f12b6fcefd07ae3e2aac7d58f06f5535e31b94d6a4bb497436b56dd8ada1b0ab6dc31f06ad5b666b684a11f453e9e7db8fa7093a35d2b6bc67b08ca133ab6ad0d113755b4e227845509895b4622792c90a8a00c421556cfad9e165c2d18b10ad9f2c242c88b04a2771ae41db913a9247015402c85529243248c4908034aadf0234ab756cd87b60f5c7a5441f80b2107ab65c46507fe57faaf6c20f2bd9448e8919064ad9305a49f0523787664d1a060c06b0e4a1f1c39d80c1082d359617086b3069253a23d1c1971ac90da62d184ef0f4648dc1b488550c561bf2abec4652af95b1e3c4869ead8b113421756c38d6e16bc37e56c18d221b5a832c6bb20c95afe27586b70d255af635a86fca39313b48e456bb88da033426755d98b9e5762b19c6532c664d4ab5cc8430db54a7e35494fc8f370ecc3cd96b90d224a7ab5cd0750d1a1e6ab5bc3bd26f95ad632886d6ad671fd442d87f721be0ecc34b425d85ea09741c056b1813a02e2b57d38919c95ab6710819d1abd41963389064ad5713bc2d186b71fa953b622e94eca44b1e2494c518387365524177922523063f84aa554f1813200d29a0c69d0d2a1a3c1c483b325424d04a7886d6ad53072c04f81cead4f58a44e056a5808a010c1944aeb95be2baab51c325258e0caa7bac5c71ee94076129839b20395a860279102ad3f05d4915869d0afd5a7686f8360ad37192424656999dc6178c736569788165672138c27101c209b2b4ac0e501be09ba8e2d0bb23893fdeacb8ff72cf528be1db8a2ead270ee41db894ead23108c262568f8cca12326b8cf87034635c2b46c3b7103d5a2e83486faad1316a4b4346978df61be43158696ad0f46047e9506189d64182a42c5a7217141862ab8504a00f1b34172900720c1471e8a891c7290957d635c95f4ab931adcae456858cd61beab41c60d0ba14cd626b9335108a3fc2b16c60d2c595a062ab8ef6acff1ae4ae5460180a2013c300567d8816083c300567b8ce6169c37a566988ba59a2aa3c1732a8d59e683d9074acef1c3c9fe56758cf61312b39c66b0b5e1adc37a5671898a482e227842ea35315b42de5085a4aa0a7a400c801210a482c37d87f50d1a18748d4566f813e0642b36c6a9239559ae6ba819d1c7559a633991a2a1d716e487556678b2e599635b881cacc7135c32885cb108a1b52b30c64b03ce0be2b2fc5912385597617086b31061596e2c4848ca6b31ae49ac565987064d72b2bc4f10ada153ab2ac70f22c5594e26284c901a216fa881c22522054bf63a8877725f9594604680bcac9f0a1ca67564da65a051ab25c453008e014c07690f6ac9314fc35356479dee369c2818ee2a5c30e7c9704f1d87ae3c72b22c0f105b9590e11d82c6ac83526c0c44017802e1d7c0bd56059fa20e5c0f696051091478612c91e0ac7f13bc2d090f0ac7b541c89591daa23f447ca1451258fb6) (ReplayFast.packedGroup 6 0x2f940a38b9b02a64494027803b0d46175c19881b1010a05c462480df0e42505c21d93d115a10cc639c80d50e42505c077833116cd06c65f281471736054c89280fb009e00ec31f864703622ff415f8c1316ce038439084350e9e1a8c2eb8c3b0272149497e9173189a31140e28439081e103462384b3148930ee61d81a11899304e07087392ca206bc61d8c4c8363051c5cd873903622d9c06b8331833a59420d8c1b1055630d20d8cbe5028e2e6c0a99125009e1dd43a7803b066e084ca1f81dd035606c45e68bb5189a01148c894db06621c820a3c147186a447c5fe9345168e43f46095345a23e2ff41218169022a1a8c2ea85db24fe201c81150fd8e72051c61a911f17fa43f421a816917ca013c01d80d72ca2064c0a685711892057c9a250fda7ae090c0b480552e3a02240c981bf00822d9c5a390fd2ca14f5e2eb85d9010203b407a80f116ce311c5a392af09321274b92511f81ca2f9401d8c4f17b6056c8cf4c118d02313a0a3cbe5028e2ff4113804f0076313c5ed815b01ca1c820a3c3ad17ca013c01d863f0c8e090c0a387a90e0e1c346088c4f0d8208ac624815f0e42035407382dd188e098416394db0e96447a0a3c14718a14d168928720828f090c1d6816917ca013c3ba803b0bae304462783570d8208ac624815f0e4203540738c472042051c8ec8c450bf608641de89ba828f191c2eb85d9089a522c21694f9028d44961158c4e987730ec0ce8b66987703940ca8721176a536c6238c3b22494bf629285d70bb214ac2998c4924163112940c19d1825467e027822b0e4146461208c4f2e52504c21e80f5083e311255bcc23023b04745f2433181c6311a08ec161156e04748cf8229009e17542ed833124fe508c5a382fb0072415a198c04f179a50540ee9190823b467c08e80430452013c32286470baa176c19a8331173630d402a81010c62420c0c981bf036a029c5b38bb524fe058487e857b282a480a8cfc22918222e6c19a8c111736019c0318435189e505c21e80f5188a139c8178499095e31345b381af01864bf439d51258872311287ec0d918270aac5b3411d868e2f1c08e833517362e045e681dd02ba502c114804f156e304438b8773042a313c2fd8c451826113c3644c138bae176421797050a4a152c6248c4d0b8a52d2608cc4f17b710d4b94843d2e0a31125e3c6a32dde0c9ca11411d970205741148bcd03ba047255bc0e5156e2ff25ccc09727112ade1ec80d901be30945b38b47151f025c05c4a7fa80e41745c082fb1033056c08c421796ce035c054804b0326004453f8ab7036a06f45cd8c4d01f605545c088190e761ddc10b8a8f17c9206604685d70bb25194a528c47093212848b38c44842f00e43b782171032305210bc7510d46175c1148335042e1c9409e84350a4a103c568d17318892ade07c8bb501fa03fc5c08b9b008601548b44819a8d6309440c9031179a0bec13481ee953b08a419a8212951f5c9c61193d7182929fe31f8a3b8c8e0b1c61182c28733304c1cc8c10901706540cb8b589007014c02b82c68f534f740588ab710060eb43d486a30baa175c5ed8a8f10165a941ce89bb15a229fc1da8a3b178e2e64b778a9c9733191c2eb8b99184653e460f970720aa4eea5ccc63f0c8e2e641614bc787aa200a547cab710060eb43d486470d4617542ed837915a229fc87e820b178e2a3a87ec63f0c8e1a8cac083252dda0afa86ecc1f06622fc25edc803075e2ade9a28711156e200c3d48c1f079a2f6c63f4ab78bae2ae42ea90dd156d200e40189aca1bb183455e480390064d12820c6450c724e0424894870171308e2eb85db04760882590cb2100ae18fc32383c321fa2c82401c8030e21308635490dc9733514cb864b218d465c0a54ec6470c7e457435086a30bae176c2ec901706460b0415f83cb019606fc0dc92809537010c2ed85d9013e040c01a4a8b86da0e9a53cd58b12c9200e401880b15161ea461086e314f12a2e1ce80b10f521a8c2ea96ef06521b1436486e321f625fc8cf8a191382283c5459125101129e63d493b8901702c44054803ae6e200c6118a9d164254dc05887a90d46175453c9507064929e65478a79152e20243d08a9b0fb64d5a590c80318462a7405887a91642202a54ec7a918222a741a487a9132e2c86351864706fe304459085d72d4a0c94193971f202e5ce254ed53720822e643d48c11164217541e58193036a06fc5d994252e12024415280d917c202f439d876f2b222a5c54e8a8f28461aa45e490dd03dd564635185d50bb65a94192832724fe5bc2820d5370f52304432386a30baa18e42eb85db066a2f84110901720820c945e48c3114f22a5c54e8a8f0bc24372a9bc7a906923042590c05500ae2c82401c8032b2202c4a9b5591ab22286a56bcb95174e17ec5ce4803918a1a8cb9b864710060dfc56b86d32d4d2b5e35186472e6e200c1bf87a9064a58a456b80b12a0f5bb4a1248039006541ab14d63b016258a2a83c7a90d465a9419381032106027c2eb8325202e18fc32382c12dda02c450d48038f521a8cb5283270206420c04f85d7064a405c0f5863f0c8e175450782c10caa0b2450c919f0cd2200ca8357398c622c82b9bc5d714292f1e1a481ed178d446e9d6806d17f52c865cc833517c12a1626e90ff0ad52516042808706ad1ea64a28a850896))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8488580ad169d4016b978c550892316a633c16302aa2e825ffc52f0e4d2d863408b61093a2ffa5f3c051009e2f9a60dc16302c2306a628c1972ada52da627c0e727ed3136390913907320a94a124c4b893a1da2624c03b007a2dda623cbc118ca2e9caac8c4598de49ec62d4c3b876626ea61ac4af20a9309687b86c4982b014c5b74c1398ca127462d4c11877a1ea25fec15325652f960a995d6979b31a42978ba28fa70e3c36b473781ba02ec31f86450bae415486d8499099613742a587d310161cda5dacc7f2dea319a5cdc47b008e18fc32286a10d4617542eb805920aa436c9cb9169099614642a58112973331cc62b853317452b7656e911c97031aa432a962496cf0154084813a968f5c9c3644b2b8a4a16f2568c6e30b1129fe2279704949f04e43ab87eb0ad12916350805500b21542496c0532425159e14c83aa828f4bec9f24011989629fc5278481168e037c01c8011170224b462481630b1213f40a38c4f0d92159ca0382311799159e62480111702175c62786c9089229140b690cb0fd2159c29294e5188a14bca4a8b9a949f293c6284a7f98a22b4453f81470c8a18e43818c35149e312c2c4849107a20f541eb8c25182a2ff414396fc95a329fc568870f18a12b460088b81125a312a55bc10121052a6eaae901894ff31443888a4f8baa175c62793b1149e2ff453f80b10d82408462485c9188d29fe55b8c14949f00445c086a107b60f746128c150dc62cac544492d8a2a162240cc5151511085e0809700828f312c62680111702085c0a3948f1031051e0a3892d09022d1a496cbb5042e051c62680111702023c496845502de14542bc8525033631443608c1502c200445c08515288a16245cd870f255216443d4492d842e313440cc5c5189115860298a9a842f085c3508c4d028e2064496854d23ce12bc5b3892300222e04021854f0202420c04584990a4a13f46248481168e035c2b0873b28c515863f38560925b312441a8c450a52279a41ac5d70bb25b1240cc217189a00445c086a1283a2e6c2a792fd13cd085e0a38011170214542408b4702de11542bc8525291e2ed406f943d288a2e6a0a3cc4d188e24b40738147176a085c5cd92fd2879085e6268147176a066c49680111702040410b927d1891085e62380e702c6444441a4147925a311c62680111702010c081948f1892058c40c88350fc6444c3a6814700aa51548418b67011651920a3cc4d028e00445c081030d422e6c2a7821727b524b662385c71899085e4968a4f02762a6c10b8b46906b311c6268011170211142b492fd103204045cd4819989a00445c080430c7e19142eb85d90a4a4bf42948b9b188a01540b384332dfe420a0a3c0111702010c0d081a517362d9c02a94548277176c2ec804129e104763a0911301d30364a5b4011802230541ea83dd186a2ff4152811c802304ec88580e915a22ff40728b9902b6051c3b6874307ae0f6c61a8c2506da20645fd900504c202c45e683a705f620d400881189033051c5688bfd07b630941eb8c3506da03940ad813b0e86442c3238639168e206405592cb00160bec53f829907452f6e24c8414973303cc0778b4716ce206404680aa95a3051c09d87430baa176c5688b470082026493f964f179a3094182815b023203e407d908300aa2e6a568c0df0276442c05780e9066309848104147976a051c5a380e90276442ca148261103240845fe4147976a03f4522813b0e86056c08c82fb20ba2f3419881470462313a198c0e90bae176421a8063189e2f6c21e8b9b066231143a9842d0e7a1264257945f16cd29160278a44828f2ed407e813b0e86056c08c82fb20ba2f341828c25028e201c5fe414782b62ed401d80e50e4a1cec0a394b716cd2916b938be4828f00ec0ad80e50e4a1d945da804101d2045435086a30bb617640298097006a044c3a58c4d0336076c2e28ad081d304ec3b6803b2e4e2f9402780e9028e2ff4113815b07ae291461a4ad198921b046284a45988e3044a0b87250e76191431c82d707b6098440c8c51184a2d1ca298b67296e2ed41b6848d0dc60ea240cc5d50bb60984132929b1799051e0a38b6710322d1ca62813a9033051c5b3813b0eda5c9c5f280e9009e505c01d85d50bb649fc5e682251032593c5da809102b6065c392873b017920662ed85d524fe2f34121972717ca04ec3b68743022a1a8c612832b060a50e4130938901322ed407e811902a6209c5cd440d81fa20620a3c13b0eda5c9c5f280e90e86014c0a38bcd02b606c40208097210603e45478c25060a04620d8c6450c7212420a3c053048604ec88585d50bb6011482e820724fe0bec1308b472596509c0a98bb528aa2e6a074cc470baa176c07480dd01c62ff45b38b47151e49fc5cc8c25179a0984a1c413bae4e2f940a38b9b02a6449401d804f0e9e0cc439080e7188e06c45a3874f028e0cc45cd8be50eea1efc09d8455089a31246228c4f0a5e005698e85fb002a106209dcbe5028e2e6c0a991250076013c3a783310e4203ec35185d7027631249e89173188a4b7420693c482772f940a38b9b02a6449401d804f0e9e0cc439081150d4205c409d85250af21204290413b81f6054c41f813b081b0cdc61a928101ca2ff2198cb9b0bae176421a9417189e10f4622842d085e12ac2578525189a2d9c0d7883e8363) (ReplayFast.packedGroup 6 0x4fcc390910b015a002c98841258022048423d9289000a2d045a686c9068e15ac29493c718be039c2ea85db010a021c20192c3286e4fcc390910b0e8602b4057800b04c2046410382fb17a609a49f79418800b0044090847b0ac600143648011024211ec94488610a521c9c0b187e900761c84035910b0e861f1c008812108f621842e48c5327ea058c02386a1090e2d2c09280ad1a8a002c0078b6b29f6014ca2a81bb0aae15445ed85bc8fd300142e486c90022048423d928910c214a40b1834727e61464243816d123a15ac5a584e18e42442ca57408183264d7a002c011024211ec2b18121002211ec94486c90e4e2184002852902c60d1c42f8a850ad61fa4390806b22161f64a57808117062edc28c954a810311ec5918519280e05b465b891d2586020404384e1093a2eac5ad8681175e0b741538261260e2eb2591c499170a2dd4270849d09361a045ab8b8b16f6205e07694d88fd314a40b183470ad601ac3ec87eb102e1fa2542c4870021217e090801108f64a24364872710c2001424c852902c600ec390806b0e4a442c3a187d90fd6205c3b287e3090e1fa60b1801108f6175c5a58b4909c212743408b33167e03b412182dd054e15a413080b1167a104c98386190bda2c8a3f1c1210022506c0ed80ad1a8a09840c9808b001653ec08c84fd05f60e4465b80810d86034c9f78b64800b14a40b18347002211ec023800509fa32dc0398487282215ac390806b22161f6426e8c53169652bc5dc80ad1a8a404c5b5852f28aa2e7a2b5c03b007a00e442f8b348a535c9c5f3400582c6004423d80050fc62a142928163002211ec02386450c8e314c02885290a5e318c5cf816927c22ee45228b85090e2adc2b580a68fc7004423d8563890e5042002c1630ac61f8c3de800501ce03946278c531802106c153972c800b158c3f490ff000a314a430c011024211ec2ea85d720aa436c9cb84990a4a13f4243886128222d82430c1210022175424393970a3211ec9fa85c927e621845a54b6182c6158c87f87eb169600e4450806a8e4f058c008812108f617542eb8c65280a039c393905521b64e5c24c852509fa43fa393c011024211ec63280e7280a058c9448c5b00a22d045a980390e4201ac392910b0fb21d940ed81930e4e32dc04080ad1a8a13740458b710932034a393c1630022048423d940516822d4c63280e72512316c02880390e4a1d940ed81930e421d0c36484fd0a321c9c5c68525188a53ec0b480f902912d0600884870241291607e9310923b2e149618bb890c300442ea85d721b64e5c2a584fd24222e7a092c011024211ec9fa80df0152175ca27812518a6415425f8b9a824b023c01c92e70e6202b2090c8610242175c2ed891d00fe03d41108124923b2d1c5228121024b2d3c9fd8121222204940b185d50022218422886a1196e147402385d70bb600e448e93d121b640145f38721216a442c13080ad1a8a022c0478c152106048c081820b2e1d291609281210baa175c6118b6100aa016452288ad1152225c56b8c450a5e183c5a08b4896c31a84008886108a232dc28e90470d912d06611812502c6004443084510d4232dc28e85d70072037c48e93d121b640145f38721221602b46a2808f16de15845de491d81be00e40b18011008e2adc04580ad221631d45f68449233d0496350801110c2114465b851d02422d3406f8b612216247401c8c6f024a40149438beb1682467a5b0c0ad1a8a023c5b6856117752d065a686470c72175c9f58c1b063e501c14e8c2b17a609a44bc412590c204845a6891d200a31bc62a805101be00e400884510d4232dc28e804700ae2d845b680ef0ac20a9c5dd8c03011e08d405690fd0e624e645a0812496c3037c01c85d70bb6351439882211683088c11e8c1b25cd247600885d720aa30d4255849916da31b40d292b890c318e409086450925217e59d9407168115ae292852f0a522e7c63181c102cd0486008847d0242051e0738c60824331d42ea80110d42051c28e9397286e11f494493cb18d22e2462b803b00a204845de8b670aa22f342b541218baa004435081470a3a4e5c62b8c6908fa3184a1b812125124f2c42f88610a4a14a4639886316de07040a64863832e312a430c01108fa4f2c9448147286e31842ea86a10a3a4e5c62b88610ad231a2430c7e30fce444c98c911d16dd15ae2ea85d713d615ac4f4485f97462f34a1e456b8c1e52d20a3c121002211f431f8645188e15849618b67275a13f402c8a450992051c5b88c45182624720a3c05916ce319c94493cb028e1f643f5856b18be2db462a849d09b9051e322863f00b2132402b804916ce319c94493cb0bae051c9fd806b10be218c4308b612e69051e5b38c670baa176c93f8146988f0484008847d0d92501c623812f273213f49f592892796447a623c6a30c8e1b2418f837f0c721bb417d9407002211f494485d70bb6311c5dd8bab1766058c01e835304422eb40279103072a0e1c4df4c47802211f49e585d50bae4ec46234ab780aa2ada623c01108fa011c2ed85d918de311c0b180550202314401a809716e1311e00885d7174e311ca1e852521b5048600880470d420214041806f00fa32dc092851d024244968c586c8a23f31d40a3cc6917aa051c5d150ff888a137487f8562a23b065c0a0511181ca037c59f50fd98ce)) (q (ReplayFast.packedGroup 6 0x3e400582a70bb6175493f805b00be018c0308005007e18fc2e68499096612bc294871518b62e9c5f88bc117b22cc41f18ab70556066c0ee8b8d0e1a31043d486f10de61cdc08c87410e8e1ef43ac87130ee2105404a80930002414429885a30c6a17940bf835d0e551cde5c685db0baa49fc5ec83052782201c61847158bb6002c2ea927f012e014c020908301f2053424c84b3095e14a439b819b0e291cde1538005175a2eac5db945903ba1f14393c77b26391c562ed800b0baa49fc04b80530082420c07c814d093212cc25785290d460a9c030800507e618fc32385d705561c341c080d10f521c549e985e32e4651645e585fb0f8a26ec3bd83bd04311c562ea8a570b22297a2b1c005007e17542eb81dd0bc61c540bc8b168a531a8c00582a700b6001401f86470baa175c5f78bd7177e2e9462c8c7903ba14a41f185e30bf651645338b170f7e06fc38a838102f22b32294c199055630fa0a6c00b012e014c02090830bb6175493f80f909020532008c011027113761f18414829b002c153805f00c22f545f68bbd03ba06541558c3d066e1de409b41478262017c0318005093212cc2578b9918ae04e41f180118ea61f0420a400b81ca039c8888c0109023012002c00b002200145b993b90d8231da033c223046a08dc118856317e9019688587432dd202b2005c065002200145b996f709fa002c5a780df029a315c0a3806717790536008800516e601945a786390c8a124c22985d720aa30d49e4970509322dbc6398ba3035e4ae20a3c011000a2dcc0328b4f01be31d4005815b007610f40a38b6f1a8a1cc488592e7233e08dc5f697271839051e008800516e6019463a8b4f00165bdc27e804700a60a9ca2a8bed27662e8a092c0df00cf4b0492a94ae80cb00440028b7321f62e2403380652c9e004400296f709fa2dcc09285290b8e2dbc5de8c7325824f243a08c5722264472092c15b00ca593c078801108fa0014b7b84fd16e6114c87d80470d421a8c0298097054e420c07c811302d65c140448be718ae088c0929311087210f4632412583b2019e008847d000a2dcc0a380652c9e004423e800521f604945c28b75029a2d5c0cb87270e7e444c3ec876103b6019c26e8737093a2e0a393c1970022001487d85d7223a4a2cb998b82829b176c2ea927f0022001487d812516ee11f45c280652c9e312422980470d421a8c0298097054e592c8418b7916fa044c027822502c25c145c184392aa50496032964f01e2004423e80052dee13f422990fb008e18fc32286a10d4604940298097210603e408987a702d65c140c980d3098a150c0a6412580ca593c07885db0baa49fc008847d000a5bdc27e8453008e049487b87270fae1f8c5c885db0baa49fc008800521f603c4023845321ee0194b2793df08fa2ee435183290c7e19142eb816b2e0a0224264823b175a2edc5e0849d15211f8e07e81970f4d1f5e0ad8011000a5bdc27e845316c62d6c5b58b5d16b208bcb828b6900a210e4522472780220014b7b84fd02621f5a092c15b00220014b7b84fd00aa016409287270faf03ec3d3880b2e211c9e5ce8b59172210e4431406581e2176c2ea927f002211f40028453008e002c032964b0e4e43da092c011024a0012393c6450c7e0164264805700920154627815b0022001487d86a306562dcc2eb8c570e4e2f446148b6b173e0c140ce92b311ee104c474472780220014b7b84fd16e610e45ea8ba317da08945f240658016056c008800521f6176c2ea927f18925bdc27e8b732812047c3a3806503b214a42e38bd5183a31cc11793c918ae01442b5c439219514a6008800508fa04965b98c60824310f48654065802211f403280e70241019600880052dee13f4005815b0bb6175493f90fb2812047c3a1874508fa0e641528065024330641ec8c2880cb0194008800521f63124223919f189a4c649ff4065a856307a005c011000a43ec5b98b88800b1b24002800b18de08acb938bea801700143648529000a002c11581250d920044090847b168e2fa42e480648ac7191c2ea86390bb62f14b8a905c80cb158c0328061044617542ed8b7927f62cf489c8b9520ba081c17d826125961d8c0ed819d033e2d7c1558be28ac7019403082230baa176cb938b79167a44e482e820705f609849fd92cb0ec6076cb9391392dde2f841e88be303260a948cb8bad032e0aac5af400b824a0014032806104461b24008812108f64a2432385d50c72176ca028b8d0016417410382fb063a09846188b4116a60a6c96587630fca076c0c983d11882158c9af85250ad1158e5d3819d05562dc2294c00b0baa176c93f972727f5049600286c9280e002eb939138800b1b24008812108f64a240028c5f00161464243816d169a4b0c5dd813f283a2e82005c005024a3154364852900160044090847b18be039c6379289286e2e1c01d92e70e421d9439887d70e86121c26e8b4d09321f8a201c193232904960058011024211ec0028c5f01ce1b241a392890baa175c82a939709321464243943709ba15ac3eb88a10e49002e0028011024211ec94485d50bae4fd45a08b4d0016436c9cb854b09fa14645d0921127e5002e3648347168215ac0028b4d0022048423d8c5f01ce4a24294800b196e04945dd813f295e2e843988725283a50da005c011024211ec27e8519286e) (q (ReplayFast.packedGroup 6 0x1cdc0f688670ac61abc2e780190d9a01dc0218045008e01e41ab89070d720d243c68d870a0239ca433c26100321bbc03a804500f20b4416e8e6d1cce2cb473447e580ee01d403c807b10e91cde02280470e6e17cc47947378032010402287e510c6237449f824f0cd61cdc4a183690cc60e0c14c82c927f2240a39bc0190e6e4b92431c045008e17ca3f2c045008e17cc00c893f2a02240a39fc66b211117d67e8912b1fb1158e2b1888d0fca17d439f47e5808a3f7c481473f911a158c3f2873f127d1f9602280470fca218c4a191e911c1218e00c86510e7e2374a8d88550e324b944798561266e24523f2c0190fca546c42fc8550fd31c6441447e5808a011c2f989428e7f01147ef4715809a2f922b1c7e50ac6476c2fa88b88ac7006447e873f11fa1f9442b88550f121e7438a88d90ac61fa448647158e2a59b4493471590121c540f682e10d620e4494b45638ac61584493937911d51fa600c8041008a202446c824f124a19ac327929f124e0da433183a107060a6447582c927f11f963f280190fd21ae4023804317ba210c7e688630cd6217c37a486380321ae44218fcd125e24e42cb886290bf217c49585911251218e1db86f890bf165c2d189308fd3011c0218bdd10863f3400c88ff120e19ac8a189008fcb210c7e6801911fa1cfe35c8925076e41da38ac8eb121a1c548a4473790863f34a8d89028e2b23ac1ce890c8e2701348be45f580ea0104023807b0b0e198438a401f8e26125200cc73f0032230200dc5cf222d006633e873707924c94ad395950e1e22e403a807b09ce007c023804317ba10ac27e801d003224c448f89350cda135c00d863d049e17d446d89330d524b4200dc93509ae01dc021801b008e1f9447788850296240448883af1b86388c7b68f7103ae03ec97a47e589ae19b402080450d5a4b94968884b11b61f6c34382c90e55006600e858b008e010c5ee87e50fd2096442f88850031007632686550ca217d449f40198036006400e801f10c61ab4433892110a624ba442c25900ea01e417785612a320b740dd82c290cf1f943f492e51086213485d871b10ce24ac48d84d7269a13a4898486780ea01ec2738041008e13bc2be857f08b205cc24886652b0d218e47888e711da2186277934c90bf01dc03a8043008a01e403d838307263fd443a47e9808e244c4858917121e19442778853269a1ab435488d711ca47ac48a47e5808a3f7c3f287f5109a476c99b8651127d1f96449963f11091f8e27787d98ca24d323ebc6510db51f1686c86332d3d1efe35285208f030e24b0f47798d4a147a39fc73f11811dd69d4857e8ee31aac328915e8e7f1cfc44646f18ca21bc239fc07700ea01ec44f87372b264c94ad3857911261c3c44284e70aae22c42c495a28e6f227c0ea88668e57199414c4715892a123c389c46509cd1bce1ce91488de3165499a45e5922a58d448c45cd920658d44844563873e0da22b0c39b229114c604680d7260514a691d838b0f010da61278663285d0d761f1806b28f61f1c27e92c508290d6e2f192b12ac507ce07781f28663060c17b951883e71134a6841ad835a15ea0bfc50f0d4d05362c889b4828f597c4da40cd84f2474a04ac6b91331018e1818dbe80bf008c093405b81621622006c0410bb61764496400b800a0fcc2f193d327760cd45c9400180c6035400280df01b2002c000941116660a9c5a98b3d001a2d241f185fb00b62cdc02f8b3901fe065404a8419099a4f6a04ac00d169214cc2978b51169a12ccb73405f800a00345a483e30ac2536c59a8b51034214cca65883e80b7037c000800b28222d4c06c8b33054e2cf40068b490bf6017c029945500b5017e00285d50bae011449d85e31675016e06f80011672002c06c8b33054e2cf4a088b53001a2d242fd80050c7e191c35185d50bae016cb778b3b0bc60aac5a28381033226ec53381c10e1a304455a405b96720a9c59e8b530c8e1a8c5a1837f00b6017c1558b4480bf175c1ad8199137625442fd80cd00c22d2202dc2a7167a2d4c02985d705562d141ad819910fe26ec4a890830bf6051441a8b488003002c0738001189e2a3c61482ab07a230e2008c05f00c60042000c0d9000212045b7400180020036257806080030004240805329b62d9c0208097210603e40068ba318e606840a3400d8d422d9c2a9800b00a605cc020809721060a9c86781832b2a1ea40068bed18ea17ec62b400d8bb6002c2ea927f000a0fcc2eb89bb001a5bac63a400d8baa175c55a8b0d162e0ef435c82e506d100060298041012e420c00582a70bb6175493f805b0d46175c0a68001219e0aac89b809500c205fc3a5800d2b2a2f0c5e78bcb0f5217ec61d417f81f200142eb8b9117262e545ce8ad703ba0f8c98e89bb0ac61dd2030c5d70bb2459a006c005012a178c04b80010016433c029804121060a9c2ea85d7156e1d2c0a29595106a1ea40068b8b16f201845c1400d812e433caca87a9000a178c0c980530082420c07c82a70baa175c0068305151e30bc5f08c2700c32b842fd8b16801b017c03085d502321d043a387590ee241440f98bad17de0034570817c812b002c04b82ab029a014c020908301f20a9c2ed85d524fe017c0308ba717e22f646208ab7171a1cdc08c87410e8e1dcc3b894cd03de0cc486e4001829a014c02080972106) (ReplayFast.packedGroup 6 0x2dae7f594a68fff172c3ff868296cb03d420284e696c73a5c74785fb1cc509ae01c803d05a209aa5b0c389076641d442a879d0e321b643488fe496bf1bdc3be891296bb0edc57845d18ba2421c8404b598b5e04d48538b5896b7405c2f8412ba09e04aa5acc5af20152d5e36d905f2c7d06ae07f81ab02f51f3635d84130ce2168422e84ef0f9a128a00cc01921f12c8600c8b2096a70064b8f441f8032107a5a8c0192bbd2d3e00c9222969b0064a994b4b80323f8a5a3c019262d2d1600c94989683006487b4b3d803241aa59dc0191c812ce600c93b6966f006499f4b358032475a599c01923a92cc600c9218964700648b64b1780324232586c01922dd2b8600c9170959b00648b44ab78032422a55ac01921d92a4600c90a4951f00648484a85803242b2533c0192105295e00c9036806b006401a408980320222510c15917fd287666e82651d0525263509613000920c62e786b105c220c236ac6230c565a2c36a494380321154870493f834643d2429c58d10a515ae028856a92771b3c8e4406581be01921adc23106b524e60b792e8926f5c8400249358d4a412a499c03d2d4124c63559688925f1ab4b02492d8d56457a495c6ab2d0d246e354891a92332464002480fa1f6203a187c5b5061d24a632a929e8fa719643e949278c82181a007c153001d229607788a489bb10dc26e40a788da029a2f2c44f0bc9249627b95fe924313dcb65491f81ae594248ec6d12a15246e365920492330454a234917996e40e248ac2e32c41244e329935292230f749a5490f876e5422486c03f28f5158e2c88fd4823351942e391151181003e07d8118800f534c39880ad000e003c2b1490b8506533a2b5c0e70ad506be0d7815301f614cc20a93f0921328841c483951439241e1ea8f10920b1c643ce82e32676188c1b04903873e3b22480c661207523fe0cb8d1c91fb1194a6a48f989e223e247dc4f10ada147247cc05900aa15b42a848f39dd20f7479348f1a6561322477c16f25d523b626184bb0c9505260e1814891d70ea41d58371065123a62a191fc90571f4441548e781de139a472c4ef15e1238616e82612609237e299943c82ff05bc0bf92e889c300e427048dd832a04e246dc0d918a123661c9839512cd105639e87c1017e003c20a48d7847a209a46ac16d2349234e21f803f01ce058439048c1834a076a45cc03901ae1c5a458c47d0902148a452c4af01a5203e28b816f08a615e48279475261613dc2b24805897e4a923c5c5fd101e128a305c0d10cfe0f0c8cd430f803219fc214860b2c625aec10f90a522da05142a9430981be52ba138c43f088e3e42136c38b04920b8c0f686b10cae212c4248843225e1e0c3c48ff91fb209b41388309061e0d9c221823302ba2912294c6b107160924294878b07a6201244fc01921da431244cc02d0062063a449c3dd1e39223622083f6910b199412a80b5053121fe04f818e90f305a4b26486f836a465a433c03d24b1218e179832a8fcb056409c40a784b6033c05347378c421b6a379d0bb1ff2403a30fc0191849186600c80f51849179e00c80552251037606e94dc8bcb15149648031085d1736199943e8b071aac8c095268ac700fc21f91a08ac318dc321829c8a13192424845019da2331c1348e6c87eb1b9c33183a286d31ac4914406380c63c3c1828db2822f0e1cafc4079a21e076a031c2ff00c5011e35585a72d0d0116170801a808720748349600808318f4248403789424ae200ec6010c3100662b18019008e010c01b91eb0ac201e400e89091292250c48c86b92a36173c35782e510cd007602180370ac2158c00c86ab003a010448b94fd120d010601b8019049e158c02088431f9a2212020c6ab00820114b5a8383270501e601b804307420da201bc86f0086158c00c80370d5e1aac2e68079022e179437982ef12925a941a1c34700f5045e021807900321734afc866b10c624fa03cc383070e45242f2403790de010c00c811705de23e401b838710fd00de08b807910de045c16f804305de0d0c43c80372c6a158c00c86b92bf2546c48a88550b9e547c4884343808600641a195f9120d01e602180190cd60d0c03c890686870bbc48b407980321ae433582df0ac601e43494037806e00644848919070e57e43358948822f00644378037008648d443c86b90706158c45c96350de6229443f85cf0492401c276889880f70edc1688fcf2a3501e62768934806f00dc1ca801912020edca608934806f218c1ca8019006e240c1db94c1127d00de2b191cb108642ec00c95cf2b92212c3ed803711fe23ec4839357247a241201bc5630032572427691cb109e1c7442190bb10921e4c3dd83950cb2010c17d80370d720edc8dc861f2cbe56fc851862905be160cb52834707be0b3c16593910a12141c1fa816306860134a5a40778d720e24ae540438ac6006439b85cf0d5e1f9402188d311aa1ae417088db2a3e2154a8d88de80eb3f3c37d40438fca1cdc03b807906ae22c4446885910ae215489787db0f121e4c43c807700ea01e403d887500321ae4327866b0ac61abc2e786cd0082011402382e1069244ecb2e80430a02045c73985e7199a4c1c18280e127f1010e3278043008a011c6c38dad0616178c1c1868505925532446c019110b546c43c46858cd61a12433c8552a3e24da3f2c7e50722)))) (q (q (ReplayFast.packedGroup 6 0x27d47fb9329139536462f084c10d461a9418982df0b9e161c6c889f30fc627626c8c6a305be1b242aa96092652173c4e189c70fc71abca8f46578b2227922f0c5e1135a195c38fc70f29dd197e5a3928e8caf17844d481eb029a0f3c16f896904920e1cb1945e18d461a9418981eb029a178432b870f0d89195e50c825b12fd1786a77870f1432080c507864f140e2314260814d0da20bc417986a305be2a3c2c389e313fa13b435792f71aca4a3c3338a1513a6183490684d72c55096e124838710121c7c489414d85de197c4df8999079e1a9435182df136e096c38789c1137a1ae40a688570f26178432b86c9068e0c4c19e9071041e26e430695131375195e17783cf1332053442a909310b21f6c32f89bf0d461cfc4b583a126ba26d44d895cf265226ba2f0c2ef079e26644db865f137e096c38789c1029a215484989bd0cd61ae444082f305be17844d88661136a16442768ff7244e57344d781730d5e26e4838919916960c5c3768615890e029a2f0c25b0aaa0bbc4db865f137e1c3c4e089bd0ada26cc4da859709fa0bbc1e78999029a215c3ef88590fb619ac35c86cd0cbe26fc16f84ef21924d748b08319062e0e844dc896b0b9e195c168873f10661a1c30b86150bc2136c38a8d9084b70bbc32f89bf226a096c17789b50cbe26fc4d887e30d8e0c448a247e3936e458c2c585550fc626bcacb90bb0ff6172c26b89bc8fc71f8c4db425b85de26d44db83cf138216445ba87f51cf626c4276857d0c5a096a73dc2ef0cbe44d44df425b879e2dd43fa82ef1332053442a86b90cbe26fc44082df2b9e547c4d786af228a198433f89b9062e096a32fc2ef0cbe26da739c3ff0069197e17783cf1332197c4e0814d10aa1c64739414d903e48e42cb8951029a26ca739c82923b625ac90789b88fc743ac3f1465f85de26dc32f83c90fc539a64a88e41a6c226f232fc2ef136a266416f867d1c825694ac989af136626dc22e86bf09de20dc48d87f51372213432f882912d5197e17788810cbe080c12d4e4185de26dc17787e29c4726dc3f1c1d512a10f3e17787e3137a26646e283ad076e2704ad295952b264c944d789b50b1626cc4db84ef079e1c3c4df43cf89ae19b4328934d21e20f3c854414dab2605344e047e39b8a0eb471195a52b2639a472083af0712266c4cf89a913461f8c4d04e699b8a388c731c70f264939061d789aa8f93135c336845d09461f24b00425b85e20bcc3518a8f270a192c12d8b448f9b266c4d189a9133e26844d384d70f99388e1d783b3135937166e283b1075e253a6e2c2ef12a20ed44cc4dbf871e092432c96c106c136de2c8968d0d7220c442a4db3964247826c3ca8f20f12c4e2ea865f0c95227e351889e87a7489c82f917e87170e2c12482e31fa2210c7fc836110921e24425878306d20f4c5894d658cf248b200cc05300311ec606b81ae882f0f8c3d887b525de105a697c23f05020b72692c1e70d4d293e07f8445149d146e352851a995b08dc01d815d25cd325e322863f0991144628885888147027c05182c298e700eca0740158ee61ef400a4c6d81f651ca632c3b121b205d4ab445d18b5a1a042e84c6182aa058c29b4bef8b522fba62fcd25033a378a62cc6bf1359315e2ab96670b2e3f9a62ace851e2e0c0c6e24c538cfe594a61dc02b187531460f28220989f06540ce8d2e989b45cc5ff842e989718e43734c4993ce168c4f94aa58d721ad435b8aa4988f071c0e580d10b75311635c8968988303b40444c3fa5a6306a58ac95b14ab26dc0ba89f2949b293452a8a651616169458a4c3d992e33441818cac987700a417c4c398b2605d4ad6922a986b1abcafa4c2f9fce5a12614c1e30415309696986a7183746fc0c74a978c7618dc0298059099d2a3635786b3152d295660d8a8d14a9306e2d595da8b63515c2d585b1138d30669848fb6908f0b941248846982b1abc2f4426984d22c1e2f1897694bb135c4c24a539c8e39543408e60949b29342cf85990b262c1a526ca4d14ba16345294a4d8b2e16445264c118b8e17147d74c058b8e38ca601c63d0c6e200a600c6b906792b7e11b813e95bb2b7c56e4bff806200cc17c4bf5a90e522c0c74bef82ea2fb66f7819d1a612bae04380830af12b7656e8aeb16292fae2f184430c352fa615a8e3f0c952f96177839d1fd92f8e310868f0af92f6e73d8f05060636da400cddb24d63efa1dfc3bf0b3e05d44004bd985e2081a5ebc4ed1ac92f3635595e897970b8c1c2836097871a9c28d83f300092f063879144977f01f41ab4bbd8c1a48ea5ddc2f703060dea5dbc3b70d720e24172890f921e4a845d7c843266d2eb635982e32d7d1e6e1ca82490f352eae171801a974f0c741024ba584a23b0a5d1c31f27312e86047817a973f090c1208294973703eca204a4f82b2293a482c0e3295d0e361c689048c4b18a431295ee973326e41c78a0c972b03fc0d4817c972717543534b9196ea16448dd466f8b2219ba5c5c03b02b6039438b4b8782de145ca594b8581fe14ac46e4b7b81ae55b448f4b7983964a4c0e446fd8d722dd43fa85910d9a13b42be86290c5a1bf4b2e885496ef15042dd4b758b22216c337d6850cde284437d86672ae216443379685142242e437c881f0d6e2a84553830f145919be33796bc96df092433582d12ba6548a5b6c5c51ded) (q (ReplayFast.packedGroup 6 0x131c235842e9d9f039c0ed87650ece1c942b582709ca7394c0d08dea9beb01346fa4d4981ca3522705c67d231d378e6f1819b1c153a460ca819f03423932700ce0107ba0f5c7594e7b87ba0f5c6d54d979b2e0f646cc411f9832047a6bdc15b1af5348668d86811a4139e61b586a69cef0b4485a4e07846a08b41198e111cf137fe1688530987330e477084371dd530e6221843d1dbd001e2688dff18721c540038c9c9bf738446fd40078e2a001c7034e6fa84a0b441ed86a712ee3c3c61485e31cdd39ae614820b1c33176c3534e1184464e741134dff887e111c7704dfb845e08dc7354df987b20f747634dad87ba0f6476743eb87d610aa1fec03d0bc6110c1fe48b99172444c9574d8187ca498a6aac6a72b76598269bc29f1aaa08c469b8d81195535566aa8d8119a532466d68f23192238426fac051009e37fa686c04f009634326d2ce7704623cda6c4c22f046e3a4269dd423047e5754a5d4caf80ae08ec0444c199b4a37d41828e0e89ab36c426a82ff1b7513561ec8d8886970d2c26c844709aa32bc1818cd31c3230646aa4caf995e34ec6fd8c19833a55ba1a5cdf900ba0d2c60c8e19046237d260cc29f0e8e30646aa88671a6d30666c08cce869708bc11b834b1bf6306469d4df98e2a37e41818e149bf31c546fc4df79cf20c047404da586020c0c6fb4d139a26385a6cfc259078a0b1a6cecd4f033a3832684c1951c1930660ce8748927f24fc6b3819d1c5530466088c1899fb39ec2a84ca1994233f2681c03b2819218ea71886299ff4b54206491d923a1c0c7c84cfb81ce3bca620c0531881329e06a8c8700a60222647ce470612331a61ccd9f1b4a323c6cb8c391b3930566518cff1a0630546844ca396f6135c95c4ca1832e065467d4c9b9946326c6538ca1153b077454e4c3982c2305611b8443000d297e81f959c946b305461c81a3033e342a513c3370e91287e50f8a63146a297c6108a26a10756943885081a06652f2835d06b1f7210f47d1506b888e10e47d4504b9a9e4ae46634ed3847e090c1964d818e8e1ccc6a24cbd81be039c65e4d7f95223ff2643c0df01ce03646434d059d6a0f547694015887a0052648c4470e2932366c08d051af637446bf8c8d0b8e3762646cb7b144e324419a8c8ca0733b0c39d5037883e5b5c2734e059d7a0f5476d4e019c020f547024d819b0233ec0d08d069af705840aa8d7aa01f3be42e38eeea00f014c07580889f232d7c62f4d4981b2039c6a44d7d9afa3e4467d5005847e090c1944c8381be03646414d9b9b2e0f546cd491d982a317a345c6bf12391a26345861d0d113fd63359619154a59e27f6c08f24ad1f8e5a683f08143014c05084bf0fc503de06480f69cab0b241ed91649af339540ca8e3299fb33f40ce8d789fd706746f54fe781ee02227decfb30b923ef268cc1bb2cdd2c1e0258d1884cb09945834fe5a57e529a7f1c1e915090fb68d9842b07da1482510c04d14413f660d2819d1c7136060d2819d1b0135f60ce81a31af93f562ed86390d46538c194412180a204827e7c071040d099e1dd82669f5f2524364857711f652827c8c19f1a013dc636485770ada052a79dc5970b1a27f2793c15b258229143a380090f6e0fda78ec04d00761c5438b84fd0e9a15e4292883e9e2f20fc932829e9d4700fc8d04e9d863205fa74cc49d02824c9c26e431b86361a9a113ce9d1d3208d41138ea29d333a7474c822b1d793a76114823704663a72738c301060a39c2774d0190cba0272761c2372afd39ee0db854c80230f8c0084d91a41200d26b4cebb1e5e1a0479d4b598d6e2d6268fc4ed1721345693c8983070e259a61ccde7033a34a260ac199032e065468a4b5f832e06540cd8d1e835f12840d74a1d929a07544c640aba10a02aa3d8c4a10f611f8e1f88b448cbf353c24e8eec8c2b3e9c24f849b1ad117f611782331cd9140621f800684c714041318a1c8bd319ec2d996908bc3178426085e90b0e277a2f4c5e129de280c4d4870f14321ae42f489cf1fee27e22f4c5e1116a197a2f0ca030bd217840a689a912f625844fc880921be2174b059325143117a62f0814d05be25ec1248387226a277c61c89f88bc305341e7870f135225ec5018a1910123f6c7614203829a0f3c2f082030bd226a44bd880921be21747618a028bd3080c2f081eb029a1f8c5af88570fbe1e4c42c87db102244bc2f0866b04061a8c3528313062e07ac0a683cf05e20b7c35c83450c2a411410386c9010e020c111855504b621b44bb89750c9e17f44b694710bd225e22fec66b0932135c97886870bd70f6c1ee8f068bd318342fe96190bd217ac60a944909b61364347835d0b2e04cc29b46158bc2080c18b81eb029a196c764858704b6080435c83cf05e20bcc439897512de25cc2768ff7172225b40b994e30c2a2d2a5afc2030bc207ac0a696b70fc719ac4b48249070e2d7a101c5e1079e1f8c4d1820310aa19bc4d042038fc626a41e785e113461a8c352831304061ad435b89a7133e48f4364899b0aaa166c26b8c2e8407080c3f189a5135217841e7907710b61c6c6c847e3879e05342f0820309820b7c35c8e7b1406282c2e78ec310aa161c4ef87e313f13b0e45a90e5247242842cb859b12c228444f6830f139d39ee2f086b9029a080c26096b710aa216c38d8d9113fe1ae4351858713b6) (ReplayFast.packedGroup 6 0x15d437f870303d2144c28a84fd0c9216e42328665092212ac2728d97050209dc4018b410c9615dc3518005195e0ca489c91fd1af600044868b83179e305c1818a1c9b2f19240f484650a26199424884b30dfe1c0c91746498dfe1c0c32484e7274e03bc9174c37921a30dc1ea8c16910b1a9c74088851689192637f870303d21b8c289850b0cca1244324864508d2119c3538803168a2ad41d34b37966e05fa6c7c5d90c8a37c259bc3191c1d0a566cb83dd07b636a20f4cd8f052a07a433d86c10e1e1c3459b851708ca0fac99488352dae00340918d050556509214ac1e90e0619ec3608d8f08ca0a5428b83eb096636e4917827907324b7a6dcc287245d325e9e48c969b1f07a459b85171a331194a824b3783d20a564a4932884fb363c72e41e9a2c209f437f870303d20a542bb92f1003248ba1f5c0b5016e1e6214ac27d0e0607a4360828a851f0ca41f5427d83d215dc2ba827d0a2e0a3c97f8665207e0a52147c1e90d820a3ca1281e904fa0a3c28b8f9125c65a3a14ac2951fb23e42147c57704fa07a436093b91d3909f60f4857512920a3c13e92f109ce4bfc0368665052a18ec14d849503c24b6c1ff820905e62cda13ec6c103d215d42bb8949217a0a3c68c87011b720c9c19687bf04fa550a6dcc0b70cca02d438089491b7209f4658864b2a860224233852103ea13d401a4db98e02252497192f69a3318ec6cc45eb9f664ec42f5900e851f252485e87010e1e1b04147828d1b721efc5f7c3291a090a3e85e870112921c3c2ba8bef04f60a3c3258d052a1e07dc27a850d091e139c0368a8e9a0b42fc1d34befa17a15d40f486c117de0ca417982f10f7e3414273806d110a39ca682ccd91b312fbe66c89490e021c3c83c83a68517363c68283d71eed07a636081e90e060a2c5f78d1907323e4268cc1e90e061bfc2bb85751a3203c413c88031b270b640444d1985162fbc8468d18945328ac3068a289a3307a42de87030dfe0a2c5f7954f0a2e15d42bb918502fe413c99791d905e2364caaa8d190c7a0a8caab81c69b270b6c6574d198dfe1c0c40185bd1d423c4c6328d19019656a268ccd19058d319611d8c5097df145c2ba93a7050e123a10bd469042e2b32466d03507d50a2e0f486ff0e0615d49d3870f0aee2524466828b047e174ca7582751006123c96d83e7259e11a45a2428b8dfe1c0c9d39087129203c413c828b013a32bc401864b08ee1efc7f18520919b25242ba93a7051209dc143864b1006123c96d83e7156a11a46c943ebab1e0e9a0f4c5770aea2fbc0f4850f0a2e0fac28b93a729d6123a1f5d495217a4e9c3608c6501e209e414583eb119a1a8c322832527aa1e62466c701230a05fc827809d0c964774178818f151e0f2446688a3119f135c44448cd9c622334467860d1f65423631c8647053931969d3848e8bdb0f240c541e98d8215dc4a490bd0e0215d45f7870f0bda03c4141827905160274657832d0c96116423b87bf0a4207a454283c9078a220450e889d11463194435508b865a0c1450e45ed8aea25249d3908703d608fc2e98469091e119c1f992db259e2d1445e85ed1151421eaa78d98a10b25242bb932e97df15dc144828717de145c81fce9d202b191424a4e9d9d3a46125f7c949217a1c0414485750aee4cbc1e482ab1e1e0f1416d82d90112220444e888917de21aa787d2d306da57c26d6cdad1e1e0f6c75e4fd98c72191c14d4f9182de413c966817e821f0264081818e8183089c0878681018118ee31d92009ea30224a45913d2156063a782c6372bc93a963c089ba87d746b41f54ea1889e10c2740c27b23d9399e96d848e9c7305ac9974e0f82de4612702ce391c0937de04c946c9b7309fcaa143ebaaaa56741f586029b3319942494d93968a0e9a6accb4506512bd61ee83d51db12b3e0f286a694fb19ac57a4a7594ea0e14567879514f92ac633e82c082bb0574556ce671d620c0c6cc406380c637dc6c94a9fa35e380a53dc34929fe29ec53a839114f929ee7078f05066e3a821c5caad153e29ec1c58ab085230a44a494cd98c764ed254acc4d2dad2a4e6d08eb91d9629d41808a9309ae2a523d8cdb91ea23d6c70d8f591ab2336421e87b082bb1a0474040c19a7e3d6c7528f071eb23d446dc8d5902ba10f42fd84a10076036c0604f13806a2a141f84e5d9cba3c4c1e88f069b1f56143408e38860b363c1828db9060639f273dc16b2939366e73d8d9a9b1f0c1418082ff1b1d3b0e2e38f649d03018c7404a4582b6291273ac6ad2d6936be76194f4860b39d46d783051e0d34fe028804f009634fa76fd423047e0a048da86a6992b00ec01f803919293866a5d92cf1c3139761ea83d91e812c1e0288b069c730f5c1ee8f1a9bf74bc427d4df1885e59d26d2ce071bf532f60728cbc9a67171c26c8dd90e2a38d2604cc09032a066c71c4c099be2068472e491d96be24746998bf98d0238c25e2c455003d2cfe263844f1dbd09a60028295167e2fe46048269178909c621c82709b1336246d24f23844640541134f1f8c7a5a6a709c15502c2384a533c11314cd34ce7ec8d329dc355546264e53ab2a4a92718ce53032a066c7184de9a7164e6c829411f853e047a686c04d1a1934ae695819d1bd13ad670b83dd1f21342e0d28d0a9bf337e478383db1d6939be6fc8f1f1cde3ad276fc67b0996))) (q (ReplayFast.packedGroup 6 0x1b0404583c923fa1cd2110d0bd0157044c009870f0d82022c38186ff0732088405592f6844302dc57583992dce09847508a2929d609e499195431b1a16f472e8d8904e2088416381c11af637d407387210eda1ecc5198f6f1d0a0d6c7c44a3387a20f547854a298b120a2a13bd3cd058d08866118c6504424bdc13b86a6944b2d14193420984124b3c019802f2521232e039806f0af1200e193832d0d460a42089c08b0026044c0b78b870af201cc22a866509221914aa7846908ce04ac82781f70069044e00986c12006022c08984552dce15e4401947926522f1c9c148038116004c80181130cfa5b9c2328fd925ed044e33280132006044c045867d0e1a1c3c360858903ea4c3c6cc96f70536119471c82ab2b2a1cd668985d28227022c38186c10732004c801811326525b9a204c4e3119636b2089c0130e1e162400990030d821bfc381808b04c21554332930f03ea366440184530156119423385790b7a10240a88e5d0326483c59e87cd09c6039c057910b0ec6076c26b89af29fe2612045c013011602c4b7b864520062bac089816f02521cd45144113811602c431f8a330e1a1b0400985d7144a0a342ec920b0c8a1a8435183291482115497f8579099e05ac0068a8b0225290614380b10b124fb2519c0130116289414380b12dee191438190030d8228fc519816f025228a60148a28947f12049dc4a33851a02c432286a3051e0264514c5890f312896045801301625bdc32286390b121252511c16f2585232e22390b49193013458348c7a9e6062c1cd82088f0f2d7c324cc4f1bd90d8e6048bf906c50fa6149858907d50a4e22983e90ac9022e1499595011642fc0c543ef8872111c77542938026022c96990030e061bfc127829329b20b1c97b8803151e0fbc5674293a5a616e4b01922f05125902045c67d0026022c13f82870e1e1b04324870322ba42fc13f82930c9602741468467127235641d346498026022c13f82930c960a341438aeb0e1e1b0438680ab057e24e4628828e811719f4045463b87ae0f7466545d392a625544ab895b0de2258a045c0130e1e400c04585d32dce162468c45d38026022c3878589091d0a162e982850c76385c11b8c08850b1d843b191130ee6442c3b687b3015e326c14280e90452320231dc1db09ae29045218a49144a28cc5118a3f0d6240222e9c2711bea1c9438b90b50e761dcc64d80e916be32242e38ece86c70d8c6f14497a1961d9c1ee81db0b8e35a21b1c1a1032a3912142cccd19560d6c6694277805e0fba0facbc5091d07a6144914683c736947038e6504623af2060cced0a6235aa055d1ad14bd022e009870f08a615e4037808b0aca119c97b408b9d020f9c204920f074e2ad4927401383d2145404584810a2613f42ba86c10aee02ac0fa80c10132199423c80b703c617642eb863f000a502ca258d8f16ce10ac7a88d7b27b200041118721234224343a180131706305ca208c2683c719f413a40c183ea02ac0f485130d8215d428a808b090213f406085d90bae1a8ca258d8f08560c9c72981e328124ebc4c28c1316e1078e00086a3064e50d45e38e112626500457980f92c7103060f4808b08f2030438092f6818307a428586a70116144c387939b015607d423c80b50aee1b0428a84810f0e1c34a1892691d42199c72983f1039a528451a81e3168a0304a5582c9143a434c356907f145253fc4a840c1850603020f1c497110103060f181cd196237a47898a1d21a636b41c980c084eb40f4aab41f58e0602ac360839903d2022c23c81f481571c3c2bb86c10aea07a428a850b011613f414680ab04ea4b5c35383290c7e2a2c386427589fa07a428a808b0aea1b042bb870f015609fc14682750e024c8c3518bee84eb07a4045850b09fa145428985750d8215dc38780ab08f202d414683830f0e1c34a18828f1d4218fc72983f1265e073451a8275168a341213ac8d1118e2324465865116ad02ae146827f050e1c0c37f93230bae1a8c9e4828f28d235ec05b8f23000230dc002408b81165554ace91ad0cca410c1278602811709d40f4808b0a2614542ba86c10aee1c3c13b836323e23b4c196832703ee0bcc6208bc7050a3dc405587010ba6555c2328a8f2b522204689849791a2231c46488cb085f19441c48b5686c709dc0f485130116142ca198d3b0ac20d8a13bc08b1fb218ec78292f684eb09dc37f8703011607a4289850b0a2a1b04217832d064e2f1c2e9827503ee0bcc4018a8e885f50cc69d8363aa9e4bda13bc08b1fb218ec0fac6ff25ed022e0f485130a2a0e0c371864901160a0414482770d8215d42bb80ab075a1c04682839b06520b7c35182f305e24cbc787864b151e014cad490d30ca20d8c5af886a81571c34a1893a7092d022e32481e90a26142c28a84fd0cca022c36085750aee365c38680ab0bb21a8c322842f065212440fe8019206e01b406a81f5079247ba0fac0050bb62b3407c822127f634fc0fa815b2c724bd42218c5a83eb00145c18b7d02c22432055cd972a1e336497b408b8c9207a433286e30a26142c28a84fd04c21b041d385752736094c14c8e191c2207d46588da91cf22a2c1e3836b0c8a00148fe9173000235ec0898f13121a022c5c18b9d01562d226d4c70d28624bc424b436391020d8c86f884f0db622f26cbc6370c8618fca8782988c93) (q (ReplayFast.packedGroup 6 0x1e27e80130aea1b042bb870f22c2001c28b851501564bfca2982171d3a3e440bf8e0f209e0bbc9978275016601fc5fd95a9029a08348698e3102b902ce17794532e32591403680d501662d140c783e12b52247448481e31eb63c1c70d8e7d1e9a3b1c7098233009a00f422191a084eb15d497f8f1f28a61c0c37f827500fe2fecad491a884eb514cb2282c2842f18e4322848c8157001c28a85170aee004c24796e725e20064036811f02fe383c82782f1151e125431b80ab05de085c2f6870c842f004c00385170a2a123c978857700325b9c036811f1c1e413c0bf82f1151e12546fd8703274902ae28b8515023e05fc70785771d3a458438786c1015652540e4814d21a6344c0aec94b12ba30844a7411f8c724052055c7030b7a071c0808217265d00be12e8326800f00bc003811f2b2a062a020c8d912fa0e444ca4007a2c21b040098041000e514c055832d064e0bcc178904529d60974aaa80711d420de404d8ab08157001c0098041005e45842bb86c10aea02ac2858479091639ac08f815d2b2a528468a827682bb004c735945325fe07240ae9389005219f46aa908b281209d20aec1c91cd628740ae83048157001c00994530aea4bfc020802f22c21c3c3609085039202aca7590bf2116083668981e392123b0c50f40ab805e004c0039453210a15d497f8041023e1c3c36081c9123a37e41048a92800f010401791610d8213f4009855503c60cb419380ab03d6411412e955504463b4c9788ea1197a37d46bd814d0f9a0d8c10685131bf232541388497000d08362f58d3304b625d20f1c0130d821c3c0178041023e42f438083ad22c215dc2aa81e30a16144c7358c951a2a09dc71c8d7b041a37ec15282ab0792321caaa87cd143a3a848698305050a1ab485b4277a8124ebc618420d82ba345473796e725e2006423f847100da07245708a1d05be1a8c869864b0ca21ab412386dd1c45078e00986c1005e010408f90bd22c215dc2ba84fd12920fb471c8d7b1a2a078c6fd82a5055643cc1e48c87143a1ec41a58c8c83c734548b081e325e2006410681c9143a344c556820985a2252a0f1d161091e170c6fc411f805e42fa020c209005f458438786c10aea004c38186ff0082102408f8bfb25fe0264a67807f00da078c6fb82770a26122c0c7802f10c6057472e42779bee252429084892aad078e04c9387150a078c2de8b5326460ddc35341e392920fb49698378823f004c360870f0e061bfc020840922c2047c193825d25e2397400991610d821c3c38186ff0082102408f832704ba3b4c8f886a504ed047e204811f07d215d4204811f03c6135472e847f284a555a26ac94925a6555c43f93a483c74e1c0f1894907da4b4c72e96e700da0de40c285bc86f32a3c7398f1283c7142c0f1926d06f1078e35183771cba11fcad8411fa8d2458426881e3102e43cc08f827528121354247850b184913562688c871af613f4289834b09a90fde3518c3e823f1344643916121e635ec27e825923120b1c632959d2366527c1f0908f032609d42718c1500ca306408f87630e921d1c0ed83490f6e136469b83f71921078e268916103c6170c247850b02b9170e286815c83c7134465e94691af6458427e93870416170c0f180070d0238122e1c4d107e6144c1ff8005261e4b4c1618053013e00d2204d161075223ac1b9952e86f7252473340ab864e0bcc7b840418082004c360870f0e06022c8b080ab06f60fa66fd8e5c815702ac193437b86f6144c28580130d821c3c381808b008216f48b0857709fa39ac0f18e5d2dce035407795a907d2345495686a7000a30c45bf8bb308863c9a1f4cbbb02950dee4a480130d821c3c381808b008215dc1bd40ab81564bc412e437b8e0616f472e96e701de4cbcad4428fa70e2eec6c840418b7a1bfc381870f0aee1b042ba80130082514cad4828f06b74e24b8d809b2c850a3e04591610aee4214285932f0d460c9cac7815c80831c0c2de95fb09a2004c360870f011645842bb855506b6142c289804104ee0a3c1938ed304b90a3e38184d10b7a57ec0208d3b04ea502499795a9051e0a9caaa4277a2c21b042ba801302ba0cb419390450d4609dcaaa8430808301041bd435b80261b043878703011613442de86ff22c215dc2ba85551292123c98783ed0a1a4b6cac3959d04ee54bc1968275265e0a3e19695a9054e29ec3e64277ab3a13448b085770d82004c2aa8cbd02ba0cb412e814d265e1f340f59045044635ec6fa825b081105767358d1502ba09d652e898c80832ad4020837c84bb2f64196422186da0ea2104c70f0026044e85f83a8815705341e78e1f1e81022e1d4808b0c8e561a045c3a907560bbc12e958723ba4b6c147863d166a17bc7e740138226004c04586c1015649ac49c86a30b860c92055c1130026232c575870f0d82022c055867b08ca088438196d30af205ac13b820904ea507c41a82ab2dad09d6232866504e9082633d8465256a453c155820884ef19ec05a827704f31a8c3508a6684ef119497b42218cf6119495a870f0e1a420c2c4822109660d6c13c827725bd0d6e3608803147e0a4450e8a3318a9088623283eb2dee4e5c478420991962bac33280b5283e4b4c104832d25c60a5c81e83e904a21a9c5ff803484131994148820923a22a3a055c221022602ac72980130e1e) (ReplayFast.packedGroup 6 0x1a046ea4399863e1b121c5cfb51dfa1a047e3437b9a56065c0ca8d1686970d2c69a819d1be50de6b4c8f0286b71a9c362831122a50d2e0cb81951a450ad662f8197032a343a13ec0ed0c3d09d684c83a884bb0eac1d48bb523b905766848e46819f192462788fe8167001caf540a3ab0e0ea2045c0072649018e72b81951c6900be1bd850b0a2606c43534013862e46d2003c02f02de004c271800700c619ec009802f02de04a40188107020a409c90584c50c8a24e2031c08b002709d4017816f0a2e14542878013020640d40c5818923ba026408f4013805e028c0b7870f0d821154003851504ea143c28b81670cf6004c031811309ca032493780b30906514c8e990192076407a059c12309ca02cc28a851703ea047c54b817f05e2029c1bc84af04b9032609391850052406408f40638e1e1b0422a816f0cf61c0c25584b309ca018c16e835b00e2086c0538a3b209e0de2031c50f00c60ea406491d3284a4b7a064c5150a2e4e940fa40a3805e028c003850f02de09d433d8103206a062c89e94f3211e06241778a91013e409c90584c8814700bc28b85150026001c0518509091d028e017816f0e0609d428785150a2e059c003867b002615d4360870f00c6123c10b932b0ba628d41d4852080c7561c32391dd1c1d00be13a802f0146062a017c0c90e1e1624064827d08aa15e40b5801315d6001c33d80630e1e1c3413a88cb0d820d2c85f80cf056a09e4a26865d075200bc68a8f651c3a434c0d0815c8697001c03180c904fa11540098275217e5b5c2bc816b15d619ec387870d0d820ea4869834b2aaa10941588917242e1e1c0ae434badae2a5493b802e84fb03243878063000e19ec00986c115d61c3426a8085217e11948a784c5056e55547709277075200ba064c70f00c6001c33d8013019242fc1d4827d08aa13ec11d8ed32aaa1c341558a9484fb50c415282ab2aaa2cfa064c27523fa09d400980a3075203242ba834b0902001c031847f08ca19ec38685770d82029c13e805304f2420213ec063000e139423282750cf6004cb6b9037106a192c158824503d6344c13e434b8026028c064800700c6458428982750a1206c471c836304db057486940c9800e19ec031870d0aee15d4360827500263ebc13680a301920064257959d22c20adc12281eb04fa30240ea93b08193014c33d870d01920adc044824503d60d8c13ec9511296096c4a7426d8d8209d47d780630026028c8b083a904bb434c689815d82ba2542051d0bf00c7001c12e801320062bac16e82750e1e018c381867b0316162405184b320d9028e9f692d30146062212ec27500c6001c12e84b308aa062c381867b0aee13948368caf23350976387827500c6001ca79818b248a05cc381858b0cf6004c360827d192e09b4969818925760b1ca4d823b0c9a097428585130d4e4774a5d83710696434c6be8a1d11b230640cf819d1aad0d2e86988d90db6210c85d8959114e255a12ec013000e018c13e826d0e0609d4a6786c1031609741bd83711cb90976009800700c609f4136867b0e0609d464b92d325760b1c11d94f3227a2a44a678c87248a1b046bd818b09fa0e2c860837b2a5e0dc412e8d7d069628721c5c18b21820dec247837104ba0fcc4a68963129617d44ae427dac0612eca2992d30c7200141f9849084db001c031827503161c0c33d906c80c71c0c00382750026018c38790030b122bac36082dd04da12cca338a3512960b44ac2426d80c6022e009900315d60b7438786c10b121c0c1454063800e09d4009806309a212ac259826d0a261c0c2c585550d821c3c045959d242e09f451a839928fd09f64b1895b12be257432886690c1a1ffa136c94900c6001c25984ab04ea1c0c00985770d821c3ca50808b2b3a28d413684fb22c23b4c4ae894d129654ac4af426d946a1482050c4652181018e27e800704ea1c0c00985750aee1b04387808b2a8a09f4285851322c2018c0508c41054e3b4ca2e8a1d14f60e2c0ea894e8143551433d8c9706b647f435383e9146a0b7ca97895d1296258c4348951065a28748ed826d0a51018eaa2800704ea1c0c33d80130b86033ca2980c903620fa4353952f0142018a2e1d54504ea1c0c00982bd208a0cb4031427d80261c0c360870f0116001c13a95450aee15d47d7827d0b8628d462082a71da6287453d81d51345174e995835a8b87258c4a884652182057213ec70f0d82004c381808b04f9018e72e8063143914864a5894f12c60e541688a9e8a13514c8a744e388aa15e226ac57908ca5b4a204c60d12f10fb6247930f08ca114c48b83e509890a162328661092509d6ad38007850a10241f6800720060a14204870f0d82004c13a822109aa45dc39a44d584ea565224bc48f2dee114c244d2d304ee063a204c013000e400c1428bfb000e09d4386863720065b9c32084930e1e16221f6c1b524890a16003870f0b120a121f4c63d0a110a1600390032dce0a1471c8377adee085a142c013000e09d4387900315d60b74b7383771ca656a414243778026001c13a870f20062bac16e96e7091e114c13b959501a60a1648e85d284ef123c01684691d35018e1d282770d02018a13bca75155909d6003870f0d821c0c009858920062bac16e96e705150836334866d1399078eb54818f039502ce28b85d51f2217ca055c0652921)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdac1d683830746543c0a685f1170646dc5138a7d0d0e1a0c16884089707208c410879d1f9a1a5c9aa824912fd2df6ac9871096e3071c2a181cc96d72cf47e24a9f9bbe2a7c79e449f96ce35cc7e2849f1f692d9e67a8ddb1ae62d9c71b4037806e56f25b3cb6b107d2bce0de96de91273c04980904a892f3b7470683331d7d09b6449826d1db907d67068bfd1b4d00de2b6803683c303bcb734037806e06ecaca80370e221b842b881b3037607840fa4061873e01820fac1b90515078604f805301de5b9c57984af03ea154c65b829316460784a2643a5898e0e948a04037806e15b451140378ada00da1d2c6450c7e132a030c3a5031d00de01b806106da0ddc9699561006e01841b68496910b16d426344898d4e0f3c61f4061806e15c403081090a7e0ddc91095610911018601b8571039e14ec1bb922109124b5c82440378ada2d9c01b85b508aa2dc4038807f08ca0184211853d095a2df43878a8b044207f444286a306512df61b687110dc22bcc00f8cb72aad2dc601b85b516e12ab61ee8aad199d2dc62b984e508ca107c7fe4b67806e16d4893806096a70dc45a986a680c311947fe4037806e15040de845525fe4bc422a80608c77199466c849480c30af48db918f20b6416436e80330ac900de22a92ff03260184893863b006d2d5e53a8b3d96ce2cf44e98591138d2cf62c7859b13f918ee556863a806f330477c8d4d006e3b9a030d6e701aa115497f8193036a018458383dd167a3be46a684a11dcd018622a806107920db444c842d0e2219845ab4b67940e27242d389f296af19e478746499f4219247714b079c2a35446d88f371e4a2c1c79a4ab19a9a3bbc773849d15612cfe0488b9487db4be41f64b3d9a9a368495c8cc3193a331465d8b07887a06ba57ac4652a7e13121f7c3ef0ed12bcea9880b125a602645fd839f031d2b3e0b0900f1de23bfc4508dae95633ae46a68da11dde3bec025928b007640e2556c2d107ba14c46a84aa59de6126c7764a9f86063a5254bc50f20312a567db92f31e012a4e3518b36950b366498780a294f7056c6514a7595ea3aec1eb8f1894cf318c603868118f1297e952945314bb11949474a49a0ee41ec3424a458bb2175c322863f2ce128fe51f8e5094873d641ec8f2e94830b6c6c9465780aa072443541e58cfe53246bf81e505810cb61968a071e7627c2196cc491e76195a17ccda31bba1a046e94203865a080c19341e7a9120be40f38296947f390c3408e5883ff07fc98d4a3ba63607fc1468fe6946719ac5528a29a6721a1a513c64f0ca625da204c40912ed018e031819b034237b241ac835032a066c71d427d80a609f250fc1a50342348a30ac6152db23e9a4e6c3a9074e0a3419443f587ea0e9a484c353063a0a4c1ad48ff81ca320a478d0032dcd23ae0ad81551b05232e221843d1f25218e0ad81611b6920d66f981a11cbd022e1b583a6800f022c0039162902f38340cf8edc90173ce41ea8f8a90070ddca9447ffa6525bdc68c47cd9dba383474f8a271b4d190e978835a8c6f190c31b82991b2e52223dfc18505ea00d23b8c09906e2061a1d2c0b125a502ce18883a48117022c05980072132062a39ac6ad10a519368738e0a8c931a047cc45c3850e09d2294ce1f12d60e544df427992c625644aa877112a503de05a82790a1d02ce05980f708aa15e400381710d89143e332827f0c9503de05980070cfa1c1c045900315d619340b8841f0a1e03dc47e85bc8a1f02cc32681710af2114c045848f0b121984ad585bc89931cd4781437b8b120e2a136c3d51d7d082635186a115c103de99582ab176902ce00380b30a2a31dc2bb80f682ff202cb8940f782fe1b12059c08b0b7a001c05980f709ca15dc2ba86c506a602240d4c86b03aa228a07bc08b0b7a02cc259857708ca19ec003913523fa03dc104864d23260d5c1208b9f213234540d4850e84131394232867b0902120c4a4809d25ee406207bc3a70756199481e87f904f201c48a940b38aea022c2de84650cf6001c89a8209016609b417d91fd01ee325c26480590a520d2c6a4837b265224246af8dc11c9633fc2bd437b966649ba136c08b0b7a119433d80b323fa03dc26485770aea001c84c864d189a0d5c11e955481ef014c995809704f102ce10485770aea02cc04585bd08ca19ec003913509fa00bc35186a523fa1f343df82fb24de029c07b8ed305560a941508ca705ba192c036865d168a0ffc13686490b860dea07bc0f70d8a0d4c290886b01111f363328d990a2612423dfc08b23fa08242bb80070c9a464c1ab852104822e7c287464d800e1b12104c0b3011616f4232867b000e44d43df87cd005e001c8fe864d100e0d4c2908bb506b64b6c28583eb04123bf2326c02f226a193413a47cda1320e9a3dfc4650cf61a8c1b592f7075102ce04580b28f63199414d47879c7a38343408e328e6b3a7c2fd8eec8dbb18dcb0b464d851a09fc19486a32646550c3df46498c92065c7f546499a5a065468d463d807e00f474545f39e363d241808dc88353357c71081a91c9517b69cf82f903ce0b022f5c0710c3d174e72a916507b23afa2e1cca1087e34346a0815b22ea08ac681417fa30a0c540bf452981e2187a290ca53032a35e40ae86811c79143e131894a8a13331c67c868119dd0fa61f48da689ab29146cd43e99bc2) (ReplayFast.packedGroup 6 0x4bc401386c10ae615b42b8835b0a7613dc38286dd102a1592083c0270ada041c18f812a820f041c0068573004e1b042b88245040a33d46ed8efd1f8e3f1406f815b046a38dc10481a11e3a12bc21e8fa4848b009c360800d020e21e425982099c6e46c41224107804e1b0400685c116d5022e1048027804e15cc2b681291526041c9dc86a6804f56f412e808b001a009c04c856d1005009e0138711011615b413f800d04ba0ddc13d932b229d09ee2b6808b06ee009c2b9827f001a0974b2692a50e22247413cc95312b2256c2c78278804f09fc04580270a7a5084387808b04fe09ea013c27f0116009c2a29421004e1c3c006808b04fe081453385b10f51009e006825d04fe154c370870f0ae615b4045857106ee1a9c13d8465084612342b2950f06c6009c145427fab7a14ec006825d01160dc413f93ed071509fe38885b3254a15b413f438b8d4e4b4c3b843718116150412e800d0e1e170452f88fc862f48840c542f9898e0e942658059168d0976045848f261e4be42b6857105f211941f68d5d122e36642f4853b0cc21c4412e41918e224b4c0c8836d06e2412438642f98d8a0be404585710ada09dc1bb800d2a5215b404583170e2200341c58053249e0f1455a8a84862f123c1d483a71b32483c18b42f9811632f42b692f906ee00348bc870f0cc217041028b571e1e0d8c17c408bab7a4ee42b8808b25fe120c23980f30cfe079604e8a96811715b42b8800d03ca022c1f586390baa1a8cb7b8329003e01fc4638fd487d7022c00692d303ca0814244818b031247741b6809f0a7a23fc1f54489a91a062a045c56d15c2079417d800d0ada1554292838301161c44244820500c625544ac896309da19445898bfd1c2a0f7470444898b66078413f408b801a15cc2b684d10dc20e743878037040a022c71f8019092a20b410090708117022c75a828a840b15ccb26403789a215542a185c1209212cc6e283cb146a00da0f2c1e50ada003457092d324be15b457081e511fe08141d38a8b244214fc29d853d07d7244458342058ada2b840f2800d0dc2081423291e103150816370856d15c207942b8800d09ce4bc4036818b29e648841cf8ab7040a0a4c24a41e5801a07941d583a704a615b45708665071651340f0438b8ada1c4485f85b304ff162c2a18703146a09e20f2c56d001a1b840f28e3f03c22b848f087ff0745079638786e1001a15cc2b684d115c2079413f808b0516593451a428b92b2256c4b2859114e9022e2b98555075a022c01bc95912b625942c8803684ff119425890490c960dbc99483a283cb13442e08b3d14ea2cf42b98555075a00dc045d64d1d6900de4ad8c2f12c90036006827f01160794006817103c212a425a801922f20d4c12083ab074e00dc129872a84ff1b04006408b8ada022c00681e58d820e2a045c00d02e2115404580f308e64bfc52b81e52a6209fcb0641e58b6a2dc40e4853f0a8a05140f2424599ea3bf46ff8d728117003422a82090d82022c579824500aa06d429f8b531f1631dc2444245839e0db41108a8b063a22642b2863a81171b045b8820918ee09140e496490622022a122c6c10b6a14ec32142098d8245e2006c00d2b7900dea298c770a1d003601b800d0c6d00de00685b70e2100362b68209006e0a2c0068b83283a03ac0e4400d8e1e0a2c104800d0ae215cc2f6900706ee24941048a3f06ee15c42b980370a8a14f40e586a7200e514c122802708ca0faa51fc3a128a524964928af5048b03ac04b902516ae0adc12249258ae615c423b80f68bdb003401b828b03262b346a482f885170034145837712710a2e00680370bda24940e2828a924b28fc2a18d7b0a82064c2928d4915620f746a88f251e423a6479645ed8a7600341bb86a70a8608246bd80370ae615c42a081930a4a11dc07b8b711a92009c51f82fb156217b434083dd1e6d03de04b80eb200e514c812931f0489009e1b583a3051a02dc2b28027006202249cf8244801b15b4104847d08aa11cc97f89250b6a1b8401b80f700aa14fc2a2814503ca2dc404b800d006a3494a2641e580aa06fc0f284cf0c7e1a9a07bc20901e62e0c22a92ff0b6a00dc07b81c8970705bc93583a1153503de22a92ff096a014c23980f728a508262b6820915c22cda589c6db0d565782570d6f7023d2b3e2db8704841315b41044acd8b6a131c2a281c8955b441c1844209841256f251dc1531e3920b6a9e939709ee154a32bc48f062e366213dcb3d1f623be43408fc2841309ec1048637ab2a1c422f6cdd117fa38ba18bc3e72a790826104827b01a2064c0f08cbd0e1e0be659e82f91ad200ec1ee8ace84f708242da81c503c20a2a104c03703262dc45be82090392195c29f8545028a1c3c56686a706d61b840f28b3d04f62e0c1d184d105e2548213dc36b098218dc2f6420996fa1b8401b8b71032616dc2da858b0ae615c42a185410a760e0c1048377091e124c82483e706d654f42b28317074628ec4408889118a228c448889d2d66565a104c4d109ce4bc4036820915c22e0c260827b259e093c14c427b898209841b584d1075a0e0c8cc85f108de09ec5898667155a20b25cac6b9130120b641686870c462e745cf935521be2174b428b94973f26644e093f913052e7665a85311a8520b6410882d1f9a1c74b4283df172b26b41a489969707)) (q (ReplayFast.packedGroup 6 0xf5479e4233885219dc2674113801211549d38107059a16d4af34107801211549d38465020e1c442d982330225041e0048455274e0a9484f84d1059215541f482ab0ada4ff41d683830b1247bc083837a87d3002422a93a70b6a0b347f9800908aa4e9c994822086f7019c1b9850d14e630bc53143738ca241f43eb42cd801211549d3853f0a861514353932d059a24d2169d3e91ff90b3623285430a8a58c2119d3fd0e0207a20c6c6510db6212c42687db0e361a1c2e5866b14c9019e335866914d9003606f80d919090026006818d00110046b9386c4801300340048bb50c761204002803f0baa175c2928011000231fc5d48b8f00ce110c02681550e2e4ec43a681d5107d00460048bb5001a1204002803f16e6149453f9445181a31fc5c78c5d01ca019c465815b002108b61f18437083107d6889891e82af2d7c5f681a11a1503de2c787ec815f20fc20a875280230144390806b0f661f1c0fa4009802200240c98204801315c400680f70902140431d847b192a00442a285430ae600246d38cc71dda3b8c61c815b01be014444981e100321264111835c801318ec23d85450ae6002467c8de11f523e840ad8051086e02bc11182cd003214c46bb40af81ca39da004c47f08f617bc31d8c950012055c05741f587c64bbc20c4157821214fc0fa8862815f08d4072815725ce1cc41ee82d107ae02bc66a886f19c9055e08485450a7e055c0fad64924420c4460d415787ba3ca2004cc950a8a00240ad88631b0a32646e68dcf2c920c241f194770e6236543da9562801308d42a288cb01ca15cc2b885250012014497387170e620f741688015015e32cc66a96492906295a004c8cb1c9e33ac7c9830904ba1cc4027800927421ed475680192ac608e474740f7802214042b980f7032643bc25440f78a0200442a18545001a18ec2b985710a4a41ac1f4815b00762a540ab848708f2192407b8ef3154a3c0c77680e70b8e105caad40f7952a039407b8fb91f52171c24d91c681ef41ac11a86811f4601441ae83e30e2e1c8430a87bd0f6603dc80384192ac6090411e8b6282af41ac1f4815b0a1232f40ab81f51de62a942e383ee82af3ee47d485c702ad07d611a86811f46014473b401180221404006822d03ea064c32184f708fe078425a944d06e628e20fac22d001a1404008847f08f617bc2b884810c7615cc292823305a605540268da7198e3c0c771883f01be110c3a981f510ce3c7417d8e6d0456414c74f42d38ae218ec2b9852501ca12041bd8cf91bc220fc3a7910b05a50dee11a80e502aa0134240847b06f632646e684431ced0dee11a80e502aa20fc78e874f0886442c67382d385a202ba119cc9f1c1a0b441eb85311c56348c1b681b90a4108b600885010f0e08b40c981a10c862a52116c00d0a0218ec1f4803b0f0e05540268525107e1d4c3a6822d04663bcc78180e7088e1c5c433822b046e39b474f8ebf063a0a349c54233845a14043c38525001a18ec1f4883f0e9a1d840aa8011197a132c0ed8ef30b8e135c54a81bb209508b628087870a4a003431d83e9107e1d3c88587530076055407282d30f0e01341bd8fb9090e122c2f78fa1252a08cc1168f3f1d2e0c74146937a86f708d48658443090e1922169c6370a11004600685010c7615cc2b882d30022064c1bd8195033a34d40f084e1096a3a4423f8be886f737cc0cb883509c2348a008c571001a15cc31d82d3090214941bd80d501be039447f96e7193e329424c84af08f603fc65d801119710dee006863b0ae215cc169848106f50b4e1f482d301ca33ea169c7870a4a12a441f87530e7a05540268a53001a1864a1e850905a6401c24382230c923c7494a84431f710b4e1698ef31a9e135c94542d382aa0b4c78e80e909b235b231dc39927550dee2b985710a4a0dec31d878b1c8e15cc2b8872a8c7737cc47586dc86f7327c6638ca902aa03fc1bd87530e7a0b4c64c8cf91e3a03a421e8c8b0c7633aa3c5c0ff155a0dea3b8d10b06111cae0aa82d305a239846c28f1d0a6210f469a863b1c9d1b76184872d22261cc401c8e3d1c1a08d49738e2d123e348c31dc4af03c1132e280800d0a4a142430c948f07d2190c54a84cb12b6171c31d8c048c8714ec18b463b81f6056c09c874f22163bcc31bc2d12835186629284a914a61e1c0aa80ff155a04e22f6c0ff06f517a689384c68a434b4cb37450d94b629ca280c00d031b1b8c0c6408b8912022a27bca1f2cd5138625981e0899706843c344a994a614840cd8543152912262448a070b5627ca244c5930b3e27f2241c0d91181038e07185008233039c08c412b82b604aa1f5c1830f7d0a4e2868292874b0eec42340a5814a063a1c5c1631709041608288d486f7055446e42258ca258ba0f8c22503e10dde23395dc86e309045d3428b86ea2c5a001c159000509fe22a861884f719c43c5425d81be1382122c5930f890826356925c8257037cab741079ae6065c72d40b3819e062c18b836d0a7635c40d381a11c49022e4ac89650b22256a013cd470346067c687400d804e1b04006808b0ada0dea006c0270d8231dc04580270d8215c408392ff08fa00342928b37040a02cc6ed8efd1f8e38dc7ce8fc511d600ec11a844318da1d34072804d0e2d02ce23984b120924b7c287836f0165041e01386c118ee009c360810727fa) (q (ReplayFast.packedGroup 6 0xd6e4fc899305f309dc4d4417f801205fca778a0304fb26f4119c3b313f225ec4d4866f1fb620220fdd1c50ff505fe0048a03016715b400489df001226f41d989f913261bf44d440118012004403bd3cf140500461c180090ada0b4c0088aff15fa2bec55190632d1900461c180090ada0b4c03b858900222abc1db83c31f1500461c180090ada0b4c03b85890022589c13e948d1f8901de03b823313bd01de2c4817f002616d403b8afd1f8901de2da86ab1f8a02cc1d9807703f50b4e0048a18859b0ecc91b8fdb0cdd0a261878a1083f707ec5554011a466210c85d8fcd20de0a2400882a3ad1a2aaa144c6ab09da158cacb86b9154109f65978b2715fe2c6454c8abb04ef0edc37e4233846627e4276827704f22b2c1d9820484f32b240ea8a3684ef2ca40ea8a708467490453741fb83f608145db8aae840b164411941fb959202cc119401380262c0456d8afd15822bec22e93412d6615f2009c20504ee004c0c883b309da07ec55f4277840a1aac13b8ac715d2004491986730daa214213bc19104ee08cc5644205840a2c6a13bc4ed032208141198aed2d6643c2119cfd7044321543374205832213b457c81fba6d648ca0c8c1910b22169c57641919652163c57c40119636004458840b3959202cc56a417f965e2bfc5698b192c4e13b4b59857d0c6618a49ad8aba820f44b491940ed87e617d2059c591158d00de2c88a5880272b1c1de8aaa8023166c57440098022004c00485710ae600dc00283f30c8a18e4246938120821b8c2f54037802615b4008800507e6191431c965a8023002422a93a7002259dc00480f508aa004c35093a7002216cc4918b41000a0fccb7786a30c7215b42b98589003e0a1c54d8329075500460048455274e004c07a84d1000a0fccb77863f0c8a191c35185d50c72175c16487a90cd6004405881072042289c3628caf0dc61a1c2b6801f1042593c5c1938928a63f341948029058e0e8c1d68b2120ee428439786b902fe28aa008c00507e61c444a385d50bae004413f805917e624f2009c56d002602ccb3b80ed002602cc01b80090cc206446ae8541050e514c47e40ed81661b8c0048013006e15c413e80ed0a8223f2076c00901661b940098037014b11949f4957c802715b407680370012004c14482870502124c24783e708a61592009c0b3001200dc05280ed0ae245e4824801320e21b841024013847e004a076c009014a02cc371853b01d902962b680b32caa02940c8c571016600dc004866103f60a1c140931b032107ee05986610ae200dc004820520e208fca758d2f002609dc036822103f62c8c5c94221806e002405985710cc2081483894eb25f254741d1825927163b7ca96853f1e1e0eb41e1815712b225544b2894d12b61bf44a7420583224e24b58802d2a7a54fa052c0b30dc6458c00485730ae202cc371827d006e1b1440382431d3a02941028221073a062c0ab83e8844302cc37180090ae6464c36240a58dc61b143728221073a0c441ad89092c9213e424880a5039108862b9835683230b4c249418d9a8a4adc48f40ed8d8a090c1ad40b38ada02cc00480ed032214ec26184bb03d206320c8c0b3001200dc33f8465098a07a429e818c81db02cc07694ad0e22002401b8525032214ec2a18541031a24fc2c48287127208ca0c8c0b3001200dc263853d031a0a1c2c483ec81db02cc01b800901da0aac388870305f2131c29e819081db002415580b3001203b424c80370a4a088429d8543031a47bc2c4828712720d2c5b342218932149413c84c70b1215146b98e3728a2396a076c0b3006e00242da82210bd2420c076422180120aac11040ed81da014c166422180120a8c05985b5006e22145668059089e2a2c11082f906f615bc520437b816600dc4428545159a16d4292858914460dea17cc7110e020be21bdc193093d0a8e14383c3075109e61b690330e0a0f2a059c56d0165064673c83a6831b0eac8ee83a8816700241bd8589031a1c442b88573032214ec2a18703062e09e40598053054629040514191831a1c442c4800906f619f40c8870d05560fbc13c418d80120dec0c685430b8247dc2c482ab23de033c13c418d8b1200241bd8037031a1c142e192f8831b1c440c68fc52dc22b9a0c8c571006e0024b27827703210fbe381820502ad0fa62e094571f6e35d467b8a7b1bbd0dee01b800906f60aac065959301721624247964b0e22202a1bdcb7d032600dc00485250b120dec1f4912712720fbc2a1823287df56e403343e9ac9e2dc21bdc009006e16240c983c307520a1c16c82db19ea35cc64388e085a7119caaf42cd8ae2187a150c5b50bd108ce6b98fa51f6a12745b3418da8ae3f12033c58916d500de0048455274e1194033866127d2002422a93a708ca0b340338661022652b40c682330a7612c4824831703d2192c1b78037074508ce0048455274e119416680670cc2041c1198943047e41c413f86e30ada20b424a96b1095a0b4a119c0591ff906362da81ce82270a84156864a820f4a3c7e54067859a002422a93a709a20e0c08394ad0e22044c033858b09c224fc0c640678226002422a93a7020e52b438882cd0706019c029827e80cf11549d394ad0e2224fc232823301ea1344033418d859215540c68a7314c628bc617406780ce1c44164855506f60dcc468850d1682) (ReplayFast.packedGroup 6 0xfd4375470ba2961b5c32c89768e03134434445b9a2c227fa2b1c5b921061c2a261c4c3000e280a261c9e7098627642758a070d6e1c042c58555140619ac37a88570fbe14dc2b1897514060b440aa8a070cd6279c35b858b0dea21643ed86530d0e422422381930b7612643b443658d6e19ac37a88550f3a215c3ef8249076656845b7836518c206022b1c7010ade158a34ec6b3097515be05888028987158c4f38a070e02162c2aa85870ade25d434e84c309951a765018a070cd61adc37a88590fb625d432982d10d0e422422388550f3a26dc12483b32b422dbc1b2807515be1a722b7ca0713ce158c501866b0b0e1adc380858b0dea21543ce88570f2615d42bb88a325c213044db898d07662f2c1238a410b765834107913b1345158e2b787010ac6279c2c588071405202eb5589f2900f25d45028a0710be59922b1c701140a279c503858b1406599442a87190ac60a24972898c8ac7162c50389e7140a280cb3288550e3226dc409898d1fc2158a401d3290b75200635f82e510651ffe23286611b651fee1cf92688fdf083c89d469d8d6e1bd442b88550fbe1e748648537158a1a749a447ed8cd61f160b9883a8f7f0ecc62186fa8f6b417c41447a3a1be213c3eb4701ab2a1c02395c5a115d91c0638089e7065a27cc3958555140e1adc501866b2286215c3ef90c902623fca095c12b19b91e1e4838f4a8e031cac3c38aeb0aaa281c4f389d914060cb44f9866b0d6e572437a8a0510ae21543ef90c90262072c0e483ad0e02456c0b8801915291c064ec89e709d6280c0c986c103461b8c63087a30e02034447847019ad21c041ee81811c891e8e51f9453131a4b8435984bb136d1e6e04c806117f51e1e3c391350e5615543608a0713ce0cb450189f30cd629d435b84ef22860eb442b87df219204c40e480d115e227223c3c711140e279c1968a0514065994780885507b61c6439bd1610e5f452c4ff472b940e279c0b98a030cd620ec4f947058a2a3d9a334c6a50cd1158e58e8563140d068e0d18f0d07ba3b32380ccc307ba3342372c19725711b763eb923314951b56350970b000906c600283f3036119a659a838083eb0a7c0fa87408c931a8c3508bc2860b17241824643810a531a31dd0210d9118de1c394268c3f358c45c8ce28c37574475b83dd1da900b6452802d2945068e1ed83d91d7506660d181990f45068e72681a31a6117ae2f58e911bde069c6f3412b834a04aa30cd6cd1da20f4476e45eb8332065471345e98bd23d0c1ea8f088bd30f441ec8f148b8702347f2456f940a281c4f389f32b9227622b2d1152515158e50289e7136e268c50189f313fe13bc35b82e52cca173c354919c8a7b355c95c8cd681e703cc29e453b8a7635ba29ed1d325bd14ee2e48d6a8a4333cc2e28cf089ef13dc7c3450d8d6e142635c899e8a031944329897c89f3289c51944f78b8a3dfa270cf7f0b923dda265ca03131a131ea8089a2898b25bc4ce89872a02277a261cbe5037a3b1225dc2e3070a56d2258c6d1175512a635596b4893f08cc4db449d8cb21e6a249c3b3218e21543ce87191b7d0dee1aa837a891b3d7c2e48f5687fb0ff42e285c71f55122e1188bea88331724676441584a200d21fecfb10b923eea1adcfbf0b8a3f120fbc1f72d450b4e2e48f30854311743f79606851355240de91d884fb1fd45ba42798d62578a119c389140908161c489b6833f371c78c83031d0d06762e38f86832300141fe890d179d041e6f2819d1a4d02ce059819f033a358a059ce2503463472033c005088610dc62d401180ce02cc0088c4b0d8215c42b68cb700124ee4b77810680cf0024033848d1405019e00885710ada32dc05986e3016217542ed800900ce2c7c3628371128d019e008863f159e1ea4059856d001206441ce80668323004431f8acf0f5202cc058800904f9041e002803f0baa31d46c48c1d08865bac0b080011282186a059c4930ada0044004858909165cc2052c6c1277100de2cf80368023124c0048011279d004e38790988023004c008839d0ada0024ac98a1900cf0d6c4ef4011891a564c00980110ae615b400485550e22019c140839b0b12464c4008f391d260c0c4c940678026004403383c30c16034411d84fb0541019e38880130ada0eaca468066802700249e7959305a6004c05283a10165029605282d3001208ca052c0091379004e2b680090e22004c20c838300121c4400984150d560b4c13c967f1459004e2b6800900262c0457f8ac115f60e0c1f3401380120e0c0098b1b16322b1c355967f1555004e2b680090706004c2da8383001215b400984ed002215540c882050d560b4c2c88563020e1ad426880a518060a22102cb2f15a6589c1d98f8e832300241d68a17040a0b4a009c01303222cbc5698af72d66573a008c01109270024501448d80124f3a1f7d0930e320fba008c0110012122eac993ce885310a42c9859d15d110a652c858f148d10660ea8a4a882b075453743ef8db62f8c36c43ed8d722d721f4c1cf06da0722062c0c5245d0f9e9a083b30b2219bcb5988550afa1c6439b437b86a602220bfd0950db2210c85d8fcd0f5d00462b6800900221c440bf839d06f628620bfc0091406004438886e30d82002416980b313f217842c890491df20f7479a401185a600442b6800902fe0e741bdc9df1406)))) (q (q (ReplayFast.packedGroup 6 0x21148a5413b8baa04ec2eb90d1141228044f58a130b961adc35487fc8277215442d87190e36172cae24077821e1a8c36286e300ee2f1c194800507e6191431c83ab050e124203bc05b021e1b1400886e30706175403b817304ca001c5018a0b142e27b48a5884321762d544fc407780ee07ac000805b021e1b1400886e3000a0fcca0b85d50bae099400388b3140628445058a1713da1954354963d1762183c56884fd027629144fc8853139d04ee38184d480ef016c08786c500221b8c35086a3065204ec1328007116a0e9c5a980768277043c35183290c7218fc02d86c500221b8c32383ab0532099400383810e1a280c09d83a684cb043c59686c482770f1c9e7410f8bae176402d801124161b0418e800507e61754b938bf3128e282202dc05b0d9102c61a982a717cd016e02d816d021e02c449a412d981a0f6c619410f8162016c3248a890c721bb432386a315120dfca0380050baa2f5461685e318e902c6058805b280e1754240810f211a40841328268821f12040b6831f0d861b8c8c9813a8163016c05881b1275a043c9fa88a2816300141f986450c72124400283f3042e016c31f86470d46175c2ed836306fe0dc4058812c86e30004944805b280e00142ea83712832501424f85e38bc6159e50683891371127e5e985c917a10dc62ea85d7140a27fc4508a0123b6210c7fc837109fa127c002803f1856287c618860f22010dc64db805b280e05b42eb85db025e507417d8c67271e268c24f880912650d8e02d86c328de0c7c5d186e30052233405c93f5101608cc501836312b5016e02d891884cb0f6c132431d800a0fcc35085d504820c7470c405b80b612042ea8371127a02c43718a2b2042159c1344265800a17545a18bc904ca30c22b3c3db13990dc631c893d0dd21b8c361413b8c8e18e482e856680b7016c00283f3042d016e02d813b0daa4f1c56886a30b1202c40d88bfb145601fc03e90228277016c1b889370d46228c0d8890b0276533c19580f9016256dc49f49378daa00141f989d911465bec0d883db027603e449f43718daa00142ea85db13b227fc0d88371126e29a4637405b80b62504519800507e619142ea86390bb628fc93f8490947f506432386a306fe4a2400285d50bae0cac68a80b11d4a516c00093f3280a513c30789371e4d28e6a139443177128ce36a894115a24f1a515c00507e618e42ed824129c5016e51586d5000a0fcc32386a30c72176c568837f139a28cc120805b29c528ce32386a30c720cac14b8d14928300142ea85d727622502517c1c326bd28ae9e386d5000a0fcc63889d8923331a463a89191711288e1ec8c1c943f058c6154933979224cc5f049cd985630c448c8b7e92834424637493f800a30ac8908b7e86a701440258b6885830edc4ce428982c64922087c10327c6446c9308289021d04b6a29812d06a64e3cb2282c0919b05b4351831f119a1c0c59643818c8e1a8c3818381139924f636a858886e30a341b849358c924b0a492c15502c22e5a491c1c302cd24767be85c91f09245e0de91ee8c7b00fc01e863d0b923a32096d35d0259041e0838197032a3442488c009000d24265868380851f0a3c0c2803491ff08ac09048b9830622e45ee48eb80221b1a452c0e72529202e40588a4825b04bc096807d2985224e9cc9657112523861ee8ec0901713c444946039eaa17144054003809a000a25cc8eb11c23eb42218f94890b121423a84b90c064152389c0fb0e2523ae22288ea91e300ec14a48eb887e111c7cd48e1888211247cb48dd8ae615c404448d5876e1ae488c935885ff39c46c582ff1b55234627683ec91974664a3b48c7a78649ac36448c18b92293a45cc56d09e233f40c28b3a8f93163c3e448a5a7324eac2a74893825e04b4935928490f34e1c9864863889a139a066c0f1019a4c8a428c07f177d211e0b88578907718cc41b472f873e1cba418c4d718ad202e2e48f588e6f0eac768436f8bae19dcab8903b06de2cd435342518cca4c8c14d41f984a207e490d472fa51e4e1c54846718d761afc55c40458d7e0112253c67108261f3c40884a72bda4192161c6790585181e44c93508b730ecc5d645a1a5461a1c05484592c6d130e33b84210c09087610e860689270dec363442f8262072a062c679018908ce11995a713ce08cc261842f099627244f985a1140a280c32883c7125a27644d184930e5e1aa42dc472f8d7e1684328892d13b2117427786cf22c227fc2e786d71092210c41990bb05be16140b9924e885f08cc261842f09971c3c361442f93e6280c4db89c913ce10bc5024493ab6e4764581436586920822119c365046620b41198a03140e19ac1b289e7131a0cb44f984930d6e1bd442a84ef0d9a268c170883113fe240c2c3881313b1124e265897486cb26dc11989e7140e064c50183b3065a27cc277849306ca25d2249c9f30d6e41dc42a9093016258fc99489c8846708cc4058a05140e279c35b8a030cd60cb44f99665238621544ec871909262c0c39b44938f8a5522119ca0513ce281c4db823312ea0cb42494233936e202c50289e7140e0cb44f982330766431cae4885513b21c647f0872e901728144c686ad140e202c4f3483599ee33cc3718cda905b0e74a9c481390ae215490a893a900f08ec27d480389d61a7213dc41304f518be368862e87eb) (q (ReplayFast.packedGroup 6 0x2cc4511c3ad126d288635c921c92471964491436d819e0db4a9d4a1f872223644ca4a0980221b224eed01703be52fa31bc6371741273607f8337026d04b604680390259251e3518188927f1a643634369872e0da249ec70f264a256a31ac5b70465161613f8e2089f3564c11940a5814a13e21c6d1b70a821b0a1afc5b5127e162c1c689f3140627fc1d9968510aa1e7484989470da60d7c34786910d5e24f42be435f8c9e173cafe89cd13920eccb4288590da2117431a83b32d0a215484989d909da16144a0835e939b1b4c2e783b32d0a21543ce88592bfa13f42b6863f05be24f4b0a89750b0e23ec26089498bb244924a3c3b32d0a215438c8947140a0e24b5a49478d5228124a1c6a92d6924b627485d4871b0e344f944a9871212a234ec651266d0e361c6869d140627241d9968510aa424c49695cf13b124b6278856d0c7e161c28e83191d911a76afe8a03140a272424e8651125a25d47f089d8871b280c4c6838d13ba5a1442a89430d3a27624a1c56d0b0e101c8d5469d89da1a744a0c6b913450e361d9968510aa0e34502493f8b6e281a49ec63308ba0d8456c965915dd24e63358653070e092410b82d123c6244c1ef8687045e111c0b0825c926f05cc68f49358e1e491a499c4f10ada23ec2ea855106324e62495c55701ed141e2c684ef215e155c9338506924b1c3caf545a38ca2214a20ac6b72286168c27790e284ab095420a45eb94f227020d3c9c1075e26b20d2c5eb034e0692491c39512552466591868a92130aac14d449f82e649ca242c49f2ce6267a000c0010909033600080cc8a1f000428748f780024cc2128c00104a10c6e000831a83ef00040fb40f3800203ca089c001022523d60008b3683cb00040f2431780020c5a477c001244107a600081e891db00046c048e580024cba148c0010521238e0009556919b000470748b38002361a422c0011dd120f60008be890170004af847fd800223b23d4c00123c11e6600088ee8de7000449c46d580025ac235dc0012c911a9e000909c8d470004a4d46a180024ca234cc001258d1a2e00091dc813b000404e467180024fa2325c0012309192600092d2862700041894647800251d2322c001272518fe00093708c730004995462780024c7a312c00125ed17fe000932c8bc7000499945db80024b7a145c00105151766000904e8baf000432545d580021a9a2e1c3bd1355159e4bf8fd1132d1426177890889f3204c80544178712105a26ac6f521a21adc4f544cf876e26aa24fc3c126f90a3e9c3828e89231a64425448b832e129220bc6f3175d0f9e405915687b7040cb0143bb800205b48d386a6842308442ff4399876626621c0d0772d8614221b8c94d0726258a0d2c5eb03363a446f34199834a069c0cc41a58332066c0d28d2886c70ecc4a8435d8d56571a1a9d07521421ae44d343298cd619cc4e7431dac4626c213fc14f2a19031616d80c484d3035c2e1426589e647ca10ec38907cd085e1c38b6e83631adc33841918cf2087209dc03f06b904b602594b0823f1b3c6db407982c601e2064c0a52b9902c601e848a814b189c312407788762882033c3bb0d15017e221841680b71aec472402992ea0e1c4db400b81ea11545a0400592c60e244a84001800a00fc35185d50bb6016c03b80a5019200a403980550092015c02c806d00de0004492821700ce017c192927f2dda098400596e7216a12641ae8b488017029406486a300ee017c19296ed04c217542ed927f00b600a402b821700b2019c002803f0092015400089250e421d0c00580b1291e288c61640b1800a00fc00089250e42442c51c942d0321017e03b80a5019200a402b821700b2019c002803f0092015400089250e421d0c005806f00bd002e02c805700aa1a8c2ea85d7178e0ca4a0488e311ea23dc0058ad7183e30c45cd8b8c8053029406486a300ee00a419285d50bb649fc09d800507e6047a014c05b025a05bc05280291286088c052942300b603249359399124a02c2014c0a50276016c096816f000a0fcc3228127036200a407887988277016c09680c9014a01dc09d4217842e08dc1158bde842f307c1148bf083232d0c1848bb2827705bc35185d50bb64eac192927f047e250c0d8412d825a02940648bc700ee5024351832902761c3c99e413b819202945e3807728121a8c19482c90baa175c4c78991132a4ebcb7c8992825b1b14064c05b0d8231dc32380770d46016c064948f06fe501c31c86c10dd200141f985d51866251c2b340c9814a17542ed80770d460324195927f0bae4e3c31c805b0d82090c0b8800507e619149c0849104fe107c2eb8bf311590326052805b02e2464a058c001000a175c2ec84fd0ada24349058c5b27b20642052c07700b602943609424814b04b403bc05b000a00fc1f9863f0c8a191c2ea86390bae1764008920b00ee029416496ef016204ec0b78217023e4e042688455050e32bc0338a9b2e36514c064913909fa090c1cc96e70932133c163858b075a1c0c49187a90002249427c8a1106ba064441e413b814a01dc02d8011000a0fcc32286391292047c9c08287021f2bac16e40a580ee016c0528c7700ef01dc02d88190a2a2b4436240778706016c087807709a2004436286e30e2204ec0038a0313da16344fc413b8aaa175409d87a9000e280c5058a170b96) (ReplayFast.packedGroup 6 0x3bdc3ef8b870a6a10dc771410d832603a40828e0d01fe055488987390eb6442c06c804b02760c8418f8e6d1da200f431b8cc71e061d7c1188716820b03a4889876102ca05f40e18f0103de3afc082810d1dee058c0ee410d821a17520f7c1ef0bca3bda0f7d1130ec205840eec5c5090505f60b28173017607341368101020a57dc2a385d482cb03a46d3815b0e761d14ab582fb0006209c362411981d21ce43ad873b0e8a024405d800303263a7c15e83c902ca369c0ad80fd2ad6236c0bd817d05f60e1476881191c1a070c4138f011d7e16342e2859106923bdc0088aa88233064c6d3815b0e761d14ab587390eb603f40bd838525821acc0be84ed0ea2303c605943f067204643c6416581760af474f80e90e721d6c39d876f012203640c981651d7e04ec18a831f05f60c847688e6d03de077470680ff070e05ea0eec193271a070c29286450d763c047768ef70b8a05b621d807882cb3a7c05d82bd01d21cec3a8819302c20f6446d8ed102da38340e1816511ea0d6a0b6c335011905960e1944516da3c0209dc16d00060d5a08cc7390eb61cec3a28193181e302c6d3815b01fa4b04ab5827302f605f427683852cba0ebc3d6408d82aa4a3203fd48f1df9000e1bc80031b4e07740468ef702ca01fc7238193036a06f40dc8e0d1e02353c29585c501b244346364003811a3bdc03f8e470446020c0c98379036a06f40dc8e0d1e023bf46a7852b0b8a4b0c28c80d909fa3b8c2208002811b07741a38219042601fc72381b91a9e03640de8f01023238340ee8efd291e369c0c9823315d613f42e38ef30902331c046874925b20d242ca8bfc823301fc723813b02124b2203fc07f147e11e46a780d903ba058403f813b1de6046477982230b8e17247808efd1dee121c2a08ee315d610fc27e85151e4e369a08cc2330a4a03640488119287a3c042a58e0c88f301fca2986e508f23bf2372c1dd068e189415d826c87f312042438ef3114a3b8a03fc1dd068e064c663808f00fe058418481810e621cb43a8875904da06fc0e28e0d1e0203fc9ed858d02f901fe6a793a1198e04ec0ee822300fe064c0b086e50302097424c84d310c63bca096c43902590de60ee8219868e09b20f8c051007e10dca3e413b9dfa04ec6638eed00a207741a382230106058406f81f11de611ec7718437121a097427e8e472586591c57582138022174a0f8c0df00723bb402881930872097498a8e47222607c4a9a94a70b8e1d546a741f19dda197c24d875482773bb402881dd068e088c24084871de63b8c21f803f02c2039c0f8813b0e2e39b432f849b0ee608e47808e9f099207140e08497043107c677683e300a2077411188d30f66558c781413b80a210fc01f82230e2e1ef44868083010e4544a9a813b2d010776041807f010e3afc52b82411d3e39b478181dd04261d7c0f88eed1dfa121c771837907c60fe439387b883e33afc12082131dfa3c0c0f884872d3107c675f82130ebe0904736803d00fe021c0418a571d3e013c3e68ef301ce088c40787210eda064c82882fb28fa171c2e48f011dee150442381f1072244d41308736901f05540b1815b1c1a3bdca4b8da68f9b28fc109475f9e06111c2218ef308fa3b8a109cebf00fe021c0418a571d3e013c7818cc70426203c3af8f01037a391c3e684470892110c21e8ef31dee3b8c776854110dd1f36111825c8ebf3c0c3af844708863bcc771847b1df91d7e0c982231d7e3c0c03f80870106295c74f804f048239b401e8cc701be1f3477b8213101e0eb486587210e8e1d7c8858efd14d2391c0da948f1c1a28ec6d34a69998e3afc047942904c620646d380fd081a44cc0bd480f82aa058c0ad8a691c191f360b184490b8a51f23bdc52b1c8e1d560dd8f00842b05540988edd198e037c781807f010e020c52b8e9f0482088c10a87cd09fa18640088846842b39b401e804f101e3b8c22190cb0e421d4c3b689cd29be391ca35826284273b7466380df048239b401e807f010e020c52b8e9f03ba013c7818223032608547068155066e084c3b9877b0e2e1d542248443287e3bdc771880f1b4d0856663821502c6056c534cef71b4e1796a228efc842b064c111807f010e020c52b82411cda3a7c0ee803d1dba29a46a781b31c8e037c78182150e620c2210ac04f0eee1c94973821508923bb42fb85e51ded29a606f8e9f009e3c0c04680bd0e761ddc1098215066e17dc2648e0d0bca3bdc533c1632299299625988e68c8f14fc323456581b215942414a63adba507252fc09f03b5294e11b8120948b1924ab0486f895646ca14fc7610ec61d343a1883f29020a7a40bc231079f2774736415d8a4a2ff4706886f0a7e3b741e785d481ab039c06c8ef30032353a069c0110c31027e06a8d9d102e296c06a815d1b3a38340d08f012c06040c6d38817122e3b440c98a45198e294ca6d8ef30806027c069804d149e432c3a3800f072242d252dcf03056f08ac15b8e9e948b03545228d9c94a700e431c8cc68807111421c843f1dee3bb477184bf0a8246ca06ac0d50d8e17fc20140d5832623a452940d381aa039c06984b31de5294e0b581931e02066c8778e46949f05540ad8e0d0c62369a523c6391a9d29160c98638947f120477e4a399e660c046eb4a338b923cca256c5c70b8a3caa1bbc6a516ca12b41bb4a2b969e))) (q (ReplayFast.packedGroup 6 0x3f43d38efd01aa3c042e38ef30902049466340d59b4e03f4960874122261d343ac87470076000c06a8ef301d604640478091027b291c6634119812e3bdc0018a4f013e05ec0748d4f0b7a12fc776856b020a02344748e0c820b0ebc52d8edc81d7025c77b809f0a4a150c78b8e0c81d3025c77b809f0006447405f8eed09324efa06ac0971dee115453280e91a9d034e885875b01be18da04bc5550d8501fe0168d4e80f3027c4ad8003820a353c03c8ef303e601fc77b80d31c1a04146a780031c8e06ec780852b0b8a025c66380df032605b47764003812e331c3b8800280f3025c001910b191e01fc77b84450b92025c66380df01a638340828d4f032606ec780852b00f1025e03f8ef7147e3bcc2e4816500fe3bdc0698e0d0326025c72388c1147e3bca04bc0970eae1fac3a9807f1dee034c7068155009a04146a781bb1dfa3c041fc85c500d215a204bc1051a9e01fc77b80d31c1a064c04b80d50fca20fc2f6849701f2369c7239031205221fc80e945280071d3c04b8edd01a6383406a83371d3e000c3b1807f1dee05540828d4f03260acc15c85db1de6039c2e481da81ab01fc77b80d31c1a05540828d4f032602343bd813c812f01fc77b80d31c1a04146a781b9038a391c1c58f0080071d8c66380df000601fc77b80d31c1a05540828d4f0326076c13685c5038a3c02001ccc701be1d3c3b1807f1dee034c7068155020a353c001819303b6171478081bb038a391c76e8619011a023c1d796db023101fe0698e0d02aa04146a7819300fe035477985c71dfa3c040dd81c51c8e3b7407f80970e9e04dc24b80eb198e023c30c83af103204660d581190eb903ae0828d4f00fe035477985c71e0207140698e0d0376391c07f819302aa025c3a78137092e05c476e89cd1d3e100c073804d000603ac803841f08a63c0c771803f102e1c8204bc1051a9e01fc06a8ef30b8e3c040e280030f6605740b7817d01d6401c20f84531dda3b8c78183e3012e18620bed10b020a353c03f80d51de6171c78081bb191d05763a1910b020a353c03f80d51de6171c78081bb1c8e369c20682fb02ba2414663415d820a353c03f80d51de6171c78081c51dba0f5475f8171000625148034097812e03ac81295631cd9035603f81051a9e000c00c816f02e209b40698e0d020a353c0dc8e471dfa1204663830902321cc203fc0d31c1a04146a78003032601fc779801902de05c46d38ebf01aa173476e81f3107e071477685331e01035675f874d0ec2057406f80d482bb034c70681051a9e0f549de8edd0372391a03fc0d31c1a05540c980e700fe369c0ae910d107d05760698e0d00fe369c07381051a9e05f40dc8edd07aa3afc0b8815d1e0205540c985331dda297c227829e82fb057478080d31c1a01fc6d380fb01ce064c72393910f4e4aac46f943d09fa3bb4292844f108e0d2475f415d81a6383403f8da701f6039c0aa804d020a353c0018193037607142018e471dba4ef43d383d5255650f43b384fd1d7e0cdc292900302e23a7c781841f10ce0f3a03fc0e701a638340828d4f00fe3c040dd8e4702ca50f203fc15d00fe391a0aec16f01a638340aa819302ba034c70681051a9e000c0759007083e114c7768ee30a661c8c26685ec81a7034c6d385e51dee04146a781c11e0217140698da714c608ca0b4c0e701be3bcc06aca3f198d034e0828d4f03823c0408a80d301ce037c7798cc708fa035477b96470b8a22c44ec40d5800605ac06a40d381a604146a7815b03823c040df80030326076c13685c50b8e05a477b80191de5034e0ad8115020a353c0e08f010366391c0c987630e864b040698ef72c8e171477e848702bb060466340d3820a353c0e08f01037e000c0b580191de6171c0698232820b041472381dd02ba38340da861882bb07bc78081dd020a391c0be8efd291e369c0ad80d90006064c2e98171035e0a7c0ed8f030b8e3bcc23d8ee3088628ec118822b1cda3a7c0ef94bb05f60c4ca9c815d0a16181a0d7c435089e06bc77641ef83ba04140f78e4683bb05f4008817d020a391c0ee8e7b1c1907760828e4702fa3bf40c981dd1e02084c95c8cc725ae08642c490030f3508660be8efd0a161752109c1051c8e06f410941dd826208cc0828e4702fa3bf4a478da70176064c2c585c707d23bcc2408cc703ba126425085950b363bb44f891cd1d410776a5382690e7609843a283a305f6003a0bec1051c8e05f478081bd0c3204147238efd03ba3bcc2408cc702fa3c040de81b71c1a064c136946b1b4e07d423d9646842702ec00184990c9a16ea0f7c1bd0c31077677b80d903261724222816500f105f677b81630b8a120c3b287e703ba11140be41dd9dee058c2e28efd03263bcc2408b7b198d05f62b481658a4a08ca09dc04b07f104666d3815b03261d143a892c12ad617b404684fd0aae0bec1a485251dee3afc0b8810d928a15e2082c1730176064c6078c0b01d21cec39c87450ea21d6c08c820f020a38340e381550bda02341d686bf021a369c960956b17ae2cfa086c10d1d7e03a439c910b02320f6476881650bfa39b40828e0d03261cec3a8808d065e17b435f81730176071c1d681c90b1603fc0aa875b0122036402588db167e05ec1a484ef02750596191938b04c20a34a148cc6827714943b7803d10721c941b085590f3e) (q (ReplayFast.packedGroup 6 0x53431f41058f42216434b40eb82ea164c80882450fea213457240d58cd6194c16882490dee0e1c10b88210b41034e31888cd0a9d02962c380a48163075401440a7813a029a052d35d0162198c2b691f5014a0e8c18c863e816315b48fa935d01621704052863f0bb20c6447c83a3126612f421184b704aa175a058c0b10e0644d2058c70f01d50296052863f0162034c1b580d501d747e437340d58e1e0292069cfef0e061baa058c0a52a8a1b8c89a40a58c7e0bd417b80a50b8223e454887a90dbe5b72052c63f26ba029412f85c108da24cc25e85d70dc244d2052c2f505ee170449088f9006900a6069807913ce08cc05289b7076200a44c689a324961e443ce8b1524a500a605280b129de00a44ba80d300f226dc1d8823313ce268c09a82e50d7e20243cf90df0f261f7c42e833f068e161406a8a072a36280a06ac7090d8e162c2aa89110a6e178449640a5814a004c50340a581a6279c4f980790b4a02c4330913526e627644c689a30d6613b435c82e10149034e0588a03228a002436140b181621c3c50380d301aa280435a80eb13920414abd817313e659ec42a909329d9041607589c914061c3c50380d514021ad44db83b320ee2154849810513b2573c4f9410581a64d72075ca03016208cc3878a0701a6228c45089a301d226dcb5b885910aa21743c187db0f3a1c7404686a112e903a606885b507860cc49c3828f084635fa06ac70f0162228c119830f13e6281c4e480d326ba276427683ed1345034e069870f140d034e069839d131a268c1cf89752a02280a069c9b701a625d412480b103260e0c501893d140e19ac9ad89a281a726dc05886e307061304387823306be263417189f3140e0ecc44988fb13b213b435989410d2502c606989f312b61c3c5018a0701aa0e0c371909b136e2f9405840d592b6122450383b92d0a215484989f30cc24d7406a89d9162a3f4c4e4846521a9034e4f9895b02e61c3c5018a0709120ee4b4288552126034c06ad35d244e2762069c18b073a02c61cf898d098e25d2057c39d24e902ae1ce95030cc64764aa4913d0515027e72587031c91025e2b68006811b19ac1d98939211101fe316937e80f308cc4ad40658202191c0a5405f8b62515c4fe85a913a5013e027918c800703a477e813d1c1a025c77b805f1c8e523c6d3817100fe3bcc0468cc701be000c527809f00ca171c0ed829f0ae229840038a4c80cb3bf4780806500fe3bcc04b8ef71e06111c09e8e0d00be391ca478da700f2023466380df0072000c527809f0b7e17042928541093220fc77680af0ea6353c09082b70c31019677e813d1c1a025c77b805f1c8e523c6d380791da202346638003149e027c03280070a4a0412032cefd00ca025c77b8f011e0604f4706805f1c8e523c6d380791da2027c0018c0f1816292c52c84ed244e1fc405585250a822ff4776959d060e0bf453585f9106502ae78180e9027a383402680971dee05c40468cc701be000c527809f0af22bac2de8453089e130c7718a6b01620f3c2644065812e3bdc02f8e47291e369c03f8ef3011a331c06f8003149e027c27e85131dc610fc05580650b8e1f5478080eb0b7a16fc24c800709bd01e6074807f1de6023402f8e47012e3bdc04f800300f2171c77e8f0101a651a40c58e0d042a04ec06a8588827705c4826835681d33bf409e80e9092e174c069c07f1de6017c723809f0006245c06940e99d7e04f470680971dee017c723948f1b4e01fc779808d198e037c0018a4f013e50fc933874d06021d8476881db0b8e09b448b8f0081a73c04048c5c712b501fe04880971dee017c7238efd291e369c22a808d198e037c0018a4f013e034c76885d302e20a7c0ed80e91e02041429285330b2a3bb495c807e820b03ec09c8bfd0e9e0e44b8b40e9812e3bdc04f8455011a331c532818d1a9d034e04b8ef700be391c77e84550006034c008857901ab142c18b40d39dfa000c04f847f012e3bdc22a808d198e05c4136818d1a9e239c25a883c812304f4706408d80be391c001864924c1017e06a84fd011a04f470680ff009a025c77b817101a605a40018a4f013e3c0c3af805f108e1494a1e81390ea61cf44338e6d0482401c6a780912c3a51445fb80f701d23c0202fc0d3012e3bdc781809f08aa114c2278ef31dc63bb4001863912c2353c32f814100be1cea046c0971dee000c0468e0d0ba600448fe408d82d23afc02680d31dfa025c77b8003149e027c3cc8da70076256c31c84811a9e3bcc082808d24ce0b143a9834f09a6432a082c0d31dfa000c5278349069a55ac09d874681a7035427e80971dee000c663810502de18c4706813f1d7e0574069857882bb025c77b843508aa3bcc56f8f02827f000c04b8ef7020a18c47068cc702ca021c21a8455089e3bcc781813f046208ac73689dd1d3d0416663808f02e6025c77b8003149e027c6d380fd027a38340ae8165086a11542278ef31dda323c09f87310e5a1d448898759026e51840bd81051a9d059604b8ef701aa13f4069884682bb3afc04f8da7198e05a409e8e0d295e046639881190ea2023209ec0971dee000c2f141198e621d141a4840c81a703fc04b8ef70006293c04f8525002204e40698ed081ab000c06a80df01b204f206acefd012e3bdc06a809f000614544aa40d381a61d3a06ac09f1b4e) (ReplayFast.packedGroup 6 0x25440af896512b257d44a7428b873a4d744ad895512b20a2c1d691888517057c4b2849f1a3d09ce0af8965051609cc1c1838712a24d744ad895512b25a4c49b80ae8517194c4b0427392c21a34347815f12ca0b4433080d50b0e25544ac808b0d5e471440e895d0efa2154849857d0be218ccaba40d582be25948f280d512a10016369882923b6252c4ae82731fc2460c4aa8005246509ce369894d06e2481a0afc13f04e6258c1ca8371000a0acc4a5413f827e25820aec2e506c104fe139828b02be1c0c1d6815d1296258c85f8951129e0b9409f415f92b609cc4b1815d129619640af94310b6625642c589570db6212c4248843109a1e0c3dd90bb0e3620dc31982b512aa162435590611fe20fcc268848f12c202a4168826e856b09cc4b1815d129619644ad815f12b21b6c4258783286216cc4ab8843217620dc319969508c618a44328869056a45844ae896105a2075c96893672a46136430b8c7a856b1aa48b0895c82bf254c4ad815d129609cc4b1896105a219b426b837282bb05740af82b385de0e6cacf415f84e6258c4a6896125ca21243c9878910961f6c328895b0d5a0574130886510d2253c170834925320c2c85f858b05661a844a9966302be58bc0b7823108920b54983871524921afc1a042b382ba09cc4a6896312c242fc2c583c506921ab497288490f120b84185865112b60acc27f855712ae52b44ac934d12a50ace4ad827312c6598c350895282bb254413989630cfa05744a683a70d5a2584b5a8849109e1e2438e894f075e0d2494c83df03d60b24971862482bb0acc4ac824f0cfa09cc4b185d509d205744a9895b0fb22582159c67d05e60bc414fc0710c490a2e14586a104e6258c4a5882910863fe484c89511012253a14ec4f122b20eec47d428b85160a74b6e8956853b2cac8b1428f92a6256c2c789588517256c4b0828b000e255c4aa82730aae16247df428ba2c6162c9fe895304e6258c4b0865112aa1aac8af895884e72584330870f0dd2244426541658e1e44d2010c02102c909b60108a2a81d30084074425580420952131c0211231097e010828e80170084005424d8042142210cc0210925085e01088dc842b00843974213804219a2103c021208d07ee010837a83df008452041df804254820eec021144906d601083ea835f008478941ab804222ca0d4c021113d0676010830e830f00845a8418180422d3a0bec021169504b60108b448253008459c412780422cca083c021166102260108b2280eb008455a407380422a42038c021151d00d6010803480df0084044406d895a28cc797405980b23e042e48f7880b317147ba4057833a3dda02ac63f0b11014e1cf837e804f19ac514402583f6172a011c6f710421cfa010c027117a0154010923f116a21f402a8181004e22f4037806d00e201cc03a870f118a228c335802310ea009416493f903aa0e1443583c3110100964518025004e22f4010866300aa015c02992310e52120433f88cf1bf101261278297053a0ab4066402380aa009401388bd00de008c101935d02510096010887d004e22f4037805900ae01c41ab871f118a22d4451920f0c12546c45488ad10b2193c30687db2c5e1a84444402180aa009c45e806d00420094038887320320124806820705ba098a024c87d02fa231435c806d00424064439805503020eb402c80570092014c03888b505ba546c16886530cd6540442c885510ba292443b87830fb61e7438e808d0d0e053408386c10c12228c45681d70b92184c7728d4b025a32fa083c027117a01bc011802500e2080c1928129040e3b2432d85190bdd01d601388bd0cc21bb202ac107030e22040c9838303020eb401388bd00de01b402b802300a60154038807310fa0b940d58873074221d40938357069235ec0d788c503521ae4127885710aa1e4c3ce92430d360d84929862b0c6609340b981c90b1622d403a82c92c1a22240da902d0ba222b20dac897255223e449d8890835f0f240c041ab90fa041c0c388810302202486f885d079206a643e88c52a3622d20c3c181004e22f4037806d00e201cc1e3839f073a231443e887310ea540445a41078302008c010901b10d6061c036807300de01c443a805300aa21f41ab8349020d061e4358181004e22f41ce83cb004e22f402a80530e1e0d2a0c0c181004600840c7805300aa28d4afd886a830306044358027117a5494afd8173113a061c00988c4830f162c0c388890ce653b43fa885b0dea1ae443e418780ae182a0c0c05300aa060451a402780da008c010805300aa01c40be88c5116a06a443581ab07725a1442a871925ca21dc0d78a35030e476443982dd05a2009a0d7c17d03520f2c0d4913d116a06ac0be88c5035221ac1dc968510aa1c64972887700da014c02a80712a9221cc16e82d1056906ae0d4886b02fa23142d5889c835306a4440889d116a19440be88c500ae182c84b8888835321f445a817d118a546c42a871925ca21dc335849d125212a443988a91fc222420c0c193227905f60c0805700a619f46cf80230042014c02a817d030e21ac51a870302ad060699281a882fb01bc036805300aa01c40398bf52b5105be336961a82db163c87841698da604d20aec46502b905965a285d482bb19942eb413f84920e3c3d18360827b48f409dc0070d9104d61e485628243))))) (q (q (q (ReplayFast.packedGroup 6 0x419c011866b065e0ee4002833f06b7267caf989a0867f266c0ce8999134e182c35a9564865f194c168868510423f34a8d88230e322924b4290a10d1a1adc8e5807f027f167c1978005133606744d3407f80522812022c045141d019e17289f314aa169427780670c5e01fa09dc9ed06b60cfc4d989ef071204fc09d899e86b70cfc4f8870f13ce458c73183230b790d2e3258522867f0d2c4f6433b8cf61a9a09fc651175d04ee1d782e513de27c43c78ff923fe435c04982470cfa04ec34e884f06761c744f583df0d7a0b2419e833f041e065415f83c9027d04ee1a3813a8677001caa0884f0e3a27bc32883df05aa0cec1079554867727bc19e833b0d2a50f40ca8155027e4aa409a934d13890d365dd825e869726cc1a089ef176e267a1a0c9e7017702ec42c832faa36267a05dc32f133e0d041a5881113d6210410787db0f9e0c7c33586a1138a135c2cd962f0d12135431186210c9e0b2442a84a513d21e7405d82bd075a0f0c4d990d717960e0c9a189888683267c4f586b5063e18344f4951b10aa21748b0879d0e3a27541a089710d4227147fb89e4865f0cbc1a5c9710dde0cb418f899f2162215442e879d0e3a0d063ed8783112a0234a8089b3105a2622197c6ef0d4235944cf850d138a2b744f290b11fee215c4ea879326ba0e844c487ef124d03de11a9248808b27f402280f7065e1984192899713c6177454689d309da1b3c01489ad142a4d8cacb432f808a198407b832513a603dc12c80450cc219e42eb89e30052286433684592b2e135c2c787f30f9e05e6251840b236d03de07b89c0808b03dc4e0899713c613b42ee8a8d008a286c32a8179065e05cc4e989ad05c20d0402f936c868326b433295190352246c33c86bd14290cbe4e9845d0726160a0bcca1b008a265c4f1832f02e60d040bc8a80868305cc32a83970b060ce622e89d2865f01144e9899713c6286c4bf85dd151a19541c9893103da195436b88490f120cbc94c8a30865f546416f892f061b0d1cb794179aaa21fd44268566808b286c36785dd13c62a34276899702f23f44424884b225e0c341978b25156648f40228b0a865f1b3c2ee89e3151a13b44cb81791fa22124425912f061a210c85d87890f060e5c0f6832f244a2ae491e891310762aa2197d29915790c365de925b157905e6350897e81ef265c4f1830d1432193c17188bf118613b4503832f12fe26b41c283af0d42274c59e845d2b2e19b426b87750fe603dc0bc87cf0fb615742af84a50d06036405e861724050cbe0f6825b13590c360ea8a06840313d417b85d4822f022c08b957b0402004c50c42018402004c1ce8997061a2854a9582c1141d0c361ce819122a61b8419c4201873e004c4bf4117811655ec89a811706620f0c10986e304021bbc7b88a09188d0b06203919884031b048c5851c824f07ac98d4117873a049c345408b93be0cbc49a808b065e094c331839f13ae2764376811713c6261c4ed82c124362dd40f587f50fa208044ea966906810806335899d26b2215c3c482e10692235429286a11386080484a8f170619045e4f1888f1116267433582c10d724d645ba88590e361f6c08b83418d42270a045c32f13ae022c8ec954913b20eb40b989e3172213a4345432f802602be4f184c513ae0cbc4f1839d13b20bbc057817306820eb4a884341972213a45c9432f93b6004c4f189d7065e276219cc259066219e4ac4833780e2175a197c64f065e21643ed83370cc225bc168816f03aa0c9451e4337866a0e742624335aa721312197c59105825a12192c4650f5100de192803716210c962c885ab12b504864c189b3024226c2191d5a7063f075400243178b6e062c052430f936a26bc7e989b0861701cc9474301ab2e0b16a1d816e857328e47b042b79bf2172430d42b5ad9e2c6c2c68b0e85671c3c91f428b92de223c04689b084e7135c01340238cd6008a100c5910cd6117426b848b29d9041610085f081ab0b8c1d983852d8e2452055c6910d1a0e1c9a7408ba3b253bc1e380aa800b0a2c045896302be259400288431f9a5a344a7408b82be022c082894b04e6254406a894d02be25941d9923721be2174b428960820b0a2c08289608517057c045410582be2594335828b049e09cc06a894d020a0d8c37d88570f26253c1e5913f227504164ad815f12ca19ac139895101aa25341648363070a041437d87db10aa1e745e586a10c4605bc4a9428b84e6199c33c895f0cfe254c4b0815f12ca256c35a859b0dea21543ce88570f2621643ed87cf09ae03544a6895105c6253c1de8385179644ec95086332c5e17ec251427392b6057c4b282731296198c1cf96930516240c4b082b30c8219fc4a9859b09ae0ad4918848727350ad6331811316ca17047bc42b384e6252c1cf828b1206198c12c81a906fe175408881f9053d0a2e4ae896104e6252c4a780d5129a0b841a4815f12ca5a4ca8d88570f26300410788590fb6193c4ad86a112a6544c26b962d12bd09ce0af896501aa25344a7950112c103560af896501aa252c4b0895b10ca21a44a786b92a36216442d87db0e36256435089531fee045c4aa8fe112b9045e32796092c5e05bc7fb96690892058c30b82d524910356130894b01aa057c4b285e1029a19ac08b894e81ab252c33082730b0e03544b04273929609cc145895512b6) (ReplayFast.packedGroup 6 0x280c0148179140e001c581882905a20ed4427871d03a755041ef41d182be25d450181d1280607f44f9802903a627640af897500fe280c32889c92dca11745038b03124624c42c1828f02e60f1c12641fd93e601fc0af8975131a3f44427871d1092268c170802914ee074c4ec86ab14061b2c276920d140205e450386752b66001416883b52aed074e0af897500fe13c4345898d03a62f741f985f5080e27fa0e9c07f02be13c4345898d005229dc31f82df1346280c328811506c9074600e8a0682f3057c4ba801d1405057e501807f02be281c0e891d902f107460af8a07140601fc0bc815f140e280c33589a30d720eb483a88550e3201fc8c195c282bf0f144d191d9131a0d2403f91d9131a1ab412989a314060e4c9728849109e19f485f87890e3a18d494c815f03d60ed41ef82c9245e0afc31c8cd90c4d0606339859b094901be0f7824f0cca1ec414b80b703fa01ba0bcc08d131904fe00e896e820f1b4c03f81d51cc60012065c60d04f5031e336897f004621643e787db094658642058605081102ee4b980b1803a27f2057d593000902a62c689c6811b4b9442187191f9a0232011c66b2a3602bc4cc83b320ea14341a980a91336067401140a9aa3602bc4cc83b3015102bea8d808d212602bc197899a815f546c00e8969011a1c6433580af06a60eb4b4991d90662260410a92e5099d02bea8d835b0cd6067405d408daa360d6c00e8969011a1f2c33580af0d6a269c05880bb800a545c4d040b18cd606744d0899b08ba169c0bc40af8cd61bd44d085a70d42266a054d48513410236046951b0cd60e6437d89a10b22268a046c08d0cd6008e002951700450236a8d866b0046450c4cf84d12a36008c406808d2cf6266c0ce80d10c16269cb3e8884811b546c35a89a7033a266c26b89a28047546c4d0401d803a2154011401d8fd2011c00e80050466011c04680bb13dd0236058801d008e01e4b33885910aa1e0c3ed879d015e02a445d808d137d02a6023801d00f2194c16886b70b2e009cb3388590f061f6c42a879d09ae031c42b87df09a2001413080cb015244d406888fd20020a2a054c66108ca194c1c186e3050a02a4137824701d319fc2eb40cb808e007403c865305a21adc2cb80272cce21643c187db10aa1e7426b80c708ca215c3ef84d104c21bbc9ae828b1ffe102c62940af8196007400282610cd60f0c12c80af0ffe1f14ac340af803a00141e180cb008e01e4b3388552126215c3ef865305a21adc2cb802709ae098437789d10b76198405791e5130a54044cd40af89de161c2bf80af02e610bc85740cb808e007403c966710aa1e7442c87db0f06194c16886b70b2e009c26b80b1000a032c4fd87ff138d032e4da889b0119031e443808d135d008e02380228163011c3d58fcd0047546c1ad401d808e19ac1dc801d0f563f341c0401d808e02c400e89ef10be121200ec3b90d6e0074a8080c701d20754065401d8162008c4d583b90cd65b0c42a871910b220443c1865305a21adc2d78027088e0e54972914b07be09ac0e881d3046e0d443cb87c3003a432a074c39506b9032e1dc866b2d8621643c180230ca60b4435b85af004e111c1ca95c707be09ac347869103a2074c11b80cb10f6415a065d6c310ae1e4c35b8b59068a4402063c19300f70c7c03f4047818e001402380b121a5011e06380050772011c850885d0e3a0b4437786d3072a0c341ef4047818e0014023923d03aa280202fc2ef04d9011e03d804700be26ba03dc047018e0014335849d00f5017e02380c7000a1bbc4cd86b92a022614177863f1386017c4e391c300f702c403d40c7808e0984063885910aa21743c187db0f3a1c74074923d110e023406589ae81d303a4063885d0e3a21643ed88550f3a1e0c455808d13760f0c12f40e981d2031c42e871d10b21f6c42a879d0f062044300808d0d6a008c30680470b1616d44e389af1336272c8b09501138626148e19539073a2742074c0c710ba1c7442c87db10aa1e743c188110c020234335907309a21c64849804701d2540408389af130a0bbca9c95790c7e0e744e3838302e6270c5e689d0820f0344abe40e9818e217438e88590fb621543ce87831022180404680230c1a17dc335907309a2011c4cd80d113322694a6b8b5b0c15031e023802304c2546c08383b3133603442da819d1332269c305906f01d2183411d8c6505ba13ec1f489a5172615240634107a14219ac37d951b008e149409f89a280f7274491e8a12808f011c00291cf10b21e0c3ed88550f3a217438e818105a2194c0b7909304c2268c0148273068e01ec1c18395143e0bbc31f810713c2551c4fd42738dde5bca0c0c18110f602344cc40478ca6011c0c08999070e0924951845d1341060632982d10cd64d6442c88550fb61e740b78809136d011e1e182610196097c35a865305a21bbc0c096f30786011c13082d10ca6032c12f86b503020eac12c9587143e0cc41a3918b00f622e44d089ab066a169c491418189321bbc0148b3d04e5011e32982ef2a2218fc0c0838314120d1c03d89a1133a011c4d5425f934e54044c8951107060d0c50440cb87860cc412c91b72a26109c10f825f006a0614065824d05863f2c8c98a088047194c1688685104620848498fcd2a36008c197c7af1341008e32982d10d0a20847e6951b104a)) (q (ReplayFast.packedGroup 6 0x35146af80ef1ece11ec238847f1e9e00a48bb81b90ce21862014c499095e13747a9400f80323884b5681a129b63da2005c00f29b6115400c96ad000a06f47a5800b09fa211c483400b9e960064710802d1b821d241998f1100161862007cf6708f63d3c014848119ba3da400c8e21005a370407d8153007200f40d08f530b1a165400784fd02361d0488994a71abe12bc4e3400f88f63d3c2408cdd01be115427188471ed63c440168dc1003238840268443046e003a01ec0df003238840d08455005a370407d815300760134a398f1717fa1d3427e88471e220d3c38b84431ed500e606f80191c42068422a802d1b8203ec0a9803b0a6651cc78b875309fa211c7888a531ed500b601e802d0e0a3d8a016c03d005a3d3c28c8f66805b01ac1f9803f1da200b401c8f111ed608c41158e831d4e0c846f44039807203c411782291d063a9c14182a9108a411201fc0e500ca00b62aa8039007a13f4016803f22d6013e2408f66807f00647108155009a18443b3803f00ee076c7a98193100a5ab201cc03d19ba3d9c28a85191ec63d3c22080391c96013c001805d00cb08d47b5405d803238840aa804d04b9013e027803d1ece1454033916b1ec614647a7844119ba037c27e802d003238840aa804d01ea01742978f530956113421582071ed60f8478882371d4501760278cdd0072392c04780191c42065407f85ed0e9e1d6c0bd83590275013e01c8e4b0032388401e8f670a2a3d8c28c8f4f088213f40aa8525249a17b201cc03d1ece1454033916b0a323d8c66e84fd005a006471083db2d5a00140de8f4b07ae3b4407a8039205e3d4a01ec6f3127d00c67b391450b1100b67b480670b8a3d9c3cc8f62803300b400c8028805b00b47b485c51ec600640b588e4803300b47b480191ec6171403340198ada15147a9853f0a4a00b47b4803d009e00642e38f5d1ece178c0358031086e035a018cf6b03261154028816b0062017478880650016370400182351716404c8898619017e06fc6af406b81be085466e405d846e0144018806b07ba1f1c768841b01ea32bc2fd8ea6803301e47ae805d00f23d740b58031005a3da404f85451ea602040c98e4b0aca357c00c822303e2035c7b3409f810201e47ae8031005a3da40d98d5f1ece523c240812b1b8102060168f6912b6066c9768e4a80f3178c2a28f53032601e201ec03b007a3704741831b1fb901e621c80310ed1013e0b5816102b63c440328dc0806300c403c823300f200c40168f690b8e17147ae8f6308aa05ac2bc84fd009d01e6018802d1ed201e42ce800480f300b47b4895b033642cc7254031893200b47b486c30a8a00c47a98d5f093607847ae404f809e37040168f690b8e17147ae8f671ec612040188cdd1abe06cc0928e4a80bb039406f80d91da2081466e404f80ce04040168f690b8a3d9c93e8f62806300b47b4849909425b447a9402d845a093401680311ec645ac7b380e100f25b245178e4b1e96020402e81632742357c1eb8ed10486027c07a85e71e9e3dac226803f035a1cec0278a671d4e08c44ee8e8280f3074400281d5005900c612688f702d609342ff81490f0d00b6126822d02823d4c01696c91c96020403c80311abe038c0ad815881c7076c3b0911302f101e6126802d2d92392c0408f6302c6017446d8d5e80bb0704002402d82823d4c126822d1e22058403c8f6301ee065c25f81c10ed600b495281671e9e57047ae8cdd029e0174071419782823d4c03c8f6301ee093411693a1271a053a03ccf1102c205047a9824d045a51a4725807903b61d8488980311abe05e694584992da100c622781c1220a00c49bb4079a8d2392c227824d0326065c9bb80791abd05060bc8141032623a20a0c1411e2207f46e0815b045a076c3b28cad1ed505060bc94691c9607f46e080fd02b600ec126822d0102076c3d387610ece13f488994671eba3dac0a0856b11fe08d46af825f9d4e0a9c76841fd849a4e320bcc24d271a3d8c21d8051049a08b46e0814f2d92392c040939105f605e20a7c1fd1ec6370401d816328fa064c0a7832702f109362a186c2845b039c06f80d91eba33743a58d5e83a3070c3c34159a71a370207bc44503a24af47ae40e18882035e23d8f4e80733d3c1fd804d1ed63d3c2978159087a4e8c0708ed1087a00e411685fb0c1e3a9c92482a701ae357a070c43d0072038407b421581ce039406c8f5d1da208166af94530cca11cc338413780e2560a007cf1102c200ec39087430e2e1d340b58e2101f6003c7108f1102c2174c48383491e9604dc15596ac83fb3c4411b8f6a83a310ec2208f5307ca3d3a0afc23501ca1c5204fc24308a203d42f3407f81ae00e40ad94c5233d01e6018910480cf280c03f865100ce5ae40fe81d102be26dc03f957313e5019e0af820500fd00a60af89b700fe279c03c809f0706268c35f802913fe1aa4033402982be027c01483a9241e05e204fc079046607f40af89b700fe08540c5824d040a0ec404f424d80f2279c4f985a502be08cc0c5821502f2268c13f960e842b057c58a41fd9346280c503866b02be26dc03f86b916c105e60af8029150626344db8a0300fe05e40e88e7510863fe41d88a5524a505e603f898d0d5a057c0148a83136e05e450341d192b6564c03c4179acfe268a0afc9a303a201e40af897500fe) (q (ReplayFast.packedGroup 6 0x27f438789fb005a1aa4385884b0fb60194033408193f200744b9402d87060e549ae89fa802f161c00b89fb12e6196401689fd00ce20a442587db13f201964b982d102de07544e3805dab4e001200bc0ad005a26b4056802d01020d64032814d00ba25fc31f89f10d7e13bc45f88c30d9e019c414884321762d5441b916108c6118450786a912360b9c17481d5002d02b6032808106b2053402e868b09d2567c92790bf070605cc2c5857f0fea213406b406580ba0204033858700b623641d580ad00ca25a44bd82e10692075432880970412001408a83c7069a567c1ff877880cb017402d80ad11b2020403282e11fa221243c486ad00ce0d2494c81d506d207ac0028fdf26d2564c50589cb0b4627a2032c0ad00ba016c7e8884b0fb6196403389a905a205bc4cd81d500c902b62c383ab00ba2364388800a80bb02040568587005a286c86983ab12fa017402d806726d20f1c1a689d1270e539c50b820b141a0b4426b879503da37ec73e40ad8b0e25f40168a1b01020d64033814d00aa285c4f782d10a0202b49b489d1058a58fa056c58721a5020603380ad027616342778587010226fc4be8249015e00147f489aa815f00b42c38081143602b409d89bf12fa0924ad389d12c7e1fcc50b845d0d9e19b4aec9161141902b62c38081005a286c05689d12b4e434a056c587010200b450d8067137e25f44d5845d2b26001486c90e90749020605f808100ce161c06c80df015a25b44bd8651015e1a3c294934c815f4d8405740ad815a02ba06fc0bf01021b3c0168067268e25fc4e986590492117450c866d24e212449a640d9817e02040338587027613bc06c884b10861e0c3ed90bb02da20dc4b686330c4218a4231838f1106221c4b681d72d2a273c1688913211241cca91823109b231ea06cc52901af49c43eb897a817f0204016806712d627044d780bf02761ed4b1f40bf89fa149409086ad2b2639a2056c249071e164c0ba9011048a0d9c3fa8691109a1f4a040c02d22c22a1c040897f12d6569c20b8004810302044cc858700ce00b48b080ad0d5202041c787d3108642ec7fc8245000a05a44d640ad941e26e45cc95a7049200142c98175202256ba040d161005a019c0408a0f1372569c1338004810300b403385870a52452c4218ff910120c8c4e0402d80ce00b404080ad017e03644b5865922c2035c4dc40d9817e02b4033808101b2458454380d712ed03668b08067010202b405f865901ae164435c80d913d20e5405340d989e21a2c02d86ad0086282a06bc5910d721aa48ed96ab1442010c42183c11f9a001486886f514220ca40ce89ec817f02b435c8081005a1bbc4da8973017e162c196916109e215b44fa868b07ce03b402d40bf817e0e5481540bf8cd627e2056c969003a26a2040c58712fa007450b402d80ce161c01689fb12fa0204056866f10aa1e74a7b89aa815b161c01685c28103161c70f402d86b2161c0168529077a0b9435c890e805b020403383590b0e26842c883bf000a266c4b4802d24e2029c421813b1f9a067486889a6814f1adc27791c510861b6c30e8621234502062c38bb713420d64016817e80b702044cb898b014e2614033805b130e2e547fb405b814e26144c58081132e264c02d96e51329016e4c98067014e4d742c3898509ae02444c18081132e262c2d3845d0ce60ecc5ba87d10946102c4998989236e016c4c840918122265405f8587015902fe0538985131602044cb89872b9e264c3fa885b004502b64c98081132e00749708966814f264c04089970122265400e8a5d12cd02464c9806701221aac35480a7130d02464c58081132e1644048409f804641a499b4091972a010a040c98b00f30204387809101021c3c4ca80671326027c4c38079131226142d186a9014f45844c7409f8102019c03c89890e1e264c4ca86f1130a024609a8a1c811f1e040054081a64a287203cd593143901de2df81a480d71b4440040698d46029a032d5a7129d01761308a1e809f08e44ee403f8d7a084201ec4ed102500e622588ec805b26644d5838f12d100a6085939e80330bfc5ed400f825a008431f81f70111002e005806722d6003c6af80191c4200b46e080fb00525ab4a7d8f670e821204889891f19b900a6005802d2b8211ec7b3400f80163d8c033800f0b8a3da2007c0670016003c7a9916b00163d8c00c8e210a5e536c725800b005a370400c8e21032a3d9c78b847b2b81003e033800b005a370400c8e21001e45aca6d8f671c9611ec0ca95c11e2d003e0058f63003238840168dc101f6054c29285570ed63d3c08d87470f6e45aca5183e11119002e0148f69001e002c7ae802d1b8200647108039032603ec07385c70f4d00e60148f6900163d7400c8e2103420242014c00f005a370400c8e21005201a401c8f6b02be08ac12f4039801e00640168dc11abe5ab401c8e4b007a06f4002403d801e00b46e080191c4218647b582311d06242c0fa8cdc80730474960403183aa019a014c00b1eba039c00780191c4200b46e080fb009a58e42238f6a801f13f4018400b8016392c7b3848119ba00b46e0800f09fa0492007c455001601ac72580191c4206547b3848119ba023c0168dc10f1614944238f11023202b2005c00b0a4a003c014804f19b900a600c8e21005a370407d815302721d4c3e0874f2216) (ReplayFast.packedGroup 6 0x38040f081d91cba0a541a4844701bd00a603a800d021601fc01981430386150c0e08029057a464c364407f80ea003408580330d4a198c03f854d0aa63fec008816b028a07bc0f3407f80fe595c331803325060044376840b14ba018c03a800d00b602240ff85ef042e121c16d923080ff102c006810b00c6297403a805b00660514a44807f263602260358b3d00ce011419486fb10b221543e790930f3a0c3c5e581570c66128c26b811913bd01fe00688930b0e23ea03ac93525c2161c085803301a606d417a82f7073e094c0068663035601d414d929d08020ddc09b4075801a094c1cf803305ee0bd4970810b01a6061403a80b5011606d41ba8173011201fc03386a50902121c05b83f1081603fc0ff921b042e242c46582b681ff011408c802310aa424c91389a113ee27d41db96e281a70e7cabd810a816b061c07f84872539029605a89090ff1022601982f505ee0c2a03fc03305ea0bdc1858b3c80df034c05288c6806700cc031c2b30022132a019c63f001a042c02d803313ae1acc4fc800d00b6175427489fd0d9a008c4d0885710aa0edc1a486b905c21e4c25d801b067a26d44fa820f001e2e940374033801a016c01989e3008a1acc27685d500c627041cf800f120607e4037c1850111018e1c28067135a1a844e9816d0fe21e2409392988067003402d80670b2200cc0358b7500a61fd418e89df136219ac4ce935b0baa18cc274857c80a713b4033859116ea1bf433787f510aa15f43ce863317962662019c39f23be022c511800f84a6014a006c10b074200cc031800d08d2119c0074063aa920614131400d801a019a019c0330056003a006d28f001900562b8806e801b0e8400686c90ae215cc037400d82b248b46b283a10982161c0af94ef0e1e198c36083550d324e3c037843500fe1204228844d246215843388113062602243fc806b1a7e064c17d852504c22cf400a8bfd001a37f40db8eaa802b34040c68c92801b14945fe806302b6003400a40639f1a151c7144015992a08ac38b8c731a0600540318ce880ff0e841aa806f086a3594260858702be4e3c34c94ef0d821c3c3318161246201ac33881131ef6370c7548d6100fe33820b0c487016a115c20e800e82bf0bc40fb415982b253bc38784c10b0e2cf44fc8a19137a273c4ef83b304fa3f4a0acc4d7135e135ca77870f0982161c9078157938e274c4e1899b186a272a087d003021d05564e98a15082627c20a9c249070e1b4433684d705a241cc32988230f3a1dfc40d91e306c2548c22d845f05da0bacac68308829f27b4095c12b13e105367c285c51f1d02fe50c89bd0b72277a05ed5390215024e01883a1073e016c05f89b910aa0ecc3ce92531796188c319809304961a8405f88570f2621643ed87cf00ce19ac4e5859b09ae05bcb17818109460b5405e873b134a1ddc98e913a82931c3c17d8261178242641d14141877a53dc7ed881e827f0e0c91f8d14827b0edc4cd413985a63cb209ac0f51d9234bc838412b803a25c2091c39100b5048604089fc823b04fc4ef411b87661e94929411993f226a446889ce822b544c8db821f1699042e018800482030e841014065ab2e019207fc03501121f8a050c529014103ee32a8a0a81ef19f483640f19d660f441eb8eb081db055c07640ef88e219c2076c1c9000903a618885d481cf0264a29818907d2063a072c3cd0c05038e00b8588801300244b740e18206077206fc03b0e25036e6a98d07060634e2054c5950151036627e811681af52e470140cf8246145c0d740c7982208ca05fc023141502c61d9896a815f0edc4d440a18752002a047c3a7011d01ae0d383b707310196328845d0cda163c11284d702de58fc25284a30b9608d406d843d0511018e649850319bd00fe01f8ae90b1a2b8a01fc5950b1e2c12016c199039a0012004c97b001225fc016803f00ce018c4b6916112ee01941f9806b02ca25f2035c9770d522e043e49697081101964b68067005a005c057897d0d52598c2d18555235625c2031c00912fe005c232867b00c6197420380650141018e004897f2b4e0014033802d002e25dc057897d23b601ac42184092176567491e8421084a25c409e8b5526be05cc067910500c502be004816512fd01ae4bb897f2b4e001403391db1702210c1f990bb012e146c8d5897116aa05cc0ba924f12d500fe004897f005a019c2c9858f000a569c4b64009805a00242c88066801345844bb800912fa1aa44bd8c45008500264bd866b0dde005c330935d070645844bb80090d1a1a4435886f500b6216442a91e50fb61e744b5806707660d841238633007e25b423280e8807f289cb1784d7081219e40634009802e00b44bd866126ba458400489770b9e25ec9ae8661005a005c033802310ae00fc8f280ad12d60d04277806a807f005c02d803f12e2252447d403f92ee00b427780b0801325dc1c1866b0aaa002403389712cce13bc20a8857007e02bc02d80b1823e25a2057c9770b9e47944b5806b80d625a201fc9712cce21543ce88570fbe2164408840b0d6e13bc51389770cd621b443886910d62016c8f2896b07661efc1b08c61012605dc12591b712d225e42048ff5007e103c20884db219902b631f831911f501960798494805b27e44b980b100ca44d44b9802d04ea002a032c97313f2194c8b089f50102)))) (q (q (ReplayFast.packedGroup 6 0xc2c360823300664764428894509ce01641e88602803300340838001003200d42df85bb037a4a3c235834d003500d60068019006a21e401d81090616042c0008233293a39ec321805901ca01b201dc10b001a006401a88790cc61bb40838001039e579c56e803b00b6018c15780ef14864d7414f8bbb009d00ee08580352d520064006882d113203840f1403582160064013c00d0786009c1568a451e09009e00683c30cc6238a00cc00d020e0004331826107420e7c196818b0326016c00c82870502006c01381b9055a202c0818034804f0e7c00c801b05020a1c1d0800d0316016c0c9810700020cb41308027055e073c9cc8035987a14c406d4027801a041c331880b020601ac0cf401b801a041c00086630b7619fc4714019801a0e7c0c5824f020e000433180190b761ff40de9610803300341cf83a100b6041c000832d14ea003c1d6813b113205cc33188e30baa199c33c867f09d210cc0d888f302aa046c4da82a1135d003e1cf83a107ee003608380010ade006c17d800f248e0fd4000813b0032019c608813f001a041c19682611f82377c72f81d90aae4b043a38733284e120441a400f804e0eb403381070002006c19680190076003c16f80350d9a143437c803d022e042a01ec855007a27944d0855709d631acb2e40358076003c17b839f26424b841298027001a019c083800100360bec19680190cc627c408580d9022e01140528557243600d415c8401119500ee01383ad001a019c083800100360cb400c813b00760e1402585571ec21b8c7dd404b80360064006802700ce07640858001020e0cb4130804b13c6014c1fe8e570a4611f46ec85211fda4b02029c1070b0e278a025c3ad00760e1403381d90326000409d8107065a098435b86f910aa1e748c38bcb0c5618cc02586e3234636f430180fd09024a9c66d404b875a00ec0838001065a04ec35b86f910aa1e745e58633070a0b8c34f96b30096275c277857c8097198c376800102761adc28e852309d212c402584071415012e203807e8077000409d8107136a2704277809300a626e44d884070b0e148a013c00d00ce041c00d80190ff600cc01680270053019c083802900d60162014c0010276019c083832d03e600a427b8f811b8e3dcc371852d0a4e3d1c1c2830705fa26d406489c08053041c035402780d60532006c00d0cc61bb400d82fb0b0e231a006c03300ce0064085800d07fa1b8c608400d80360bec9cc81cb01da0064068803b0c860034097401b80b6000401380290202507426083a1020e006a014c4c100020e8408388f7003700a4076804b0396006a025c2bb0556093c128403b857648b2013c5870981006e083800100ee001200cc0190d82009c00d805b09821454080401b80960e7c1c180270036458403a401b807607ac000804b073e04ec083808900361a3c27789fd136a03541a489a08037012c1cf80270aaa006c8b0807e8037000409d8089020e0cb4033801b0127019c08389b51382047c4cc403b8002012c1cf80190dc60e0c01385750aee1b04083832d00ce198c2f8824f03de0a6403a86a1006602dcb73803a8113041c35b8c5880ff041c0498a0e80370b8c36885cf0d62006c41788570fc2599c29a840b0d4246dc0aa4075800204ec0838a1913f226f450586b700d613bc13c404b820e000419680190d82009c2bb85750cc61bb4289804a80c703c41ec83d511c1012e17d81070002198c12781ef03460a5c2df85bb1bd25832013c0190d820004083832d0cc6400c379810100b6012c12780270d4216ecb738a43009e003c1be82ad0351013e08380010276013c05f83851379013e033810709ae01ac4e9899b13861bf44e3402780020b2436086f30202016c083832d0cc60e0c1cf86e3050e0a0409d85f1017e011435b80930c9e009c26886568097006436086f30202016c0009003020e0cb4033803303460e0c1cf86e3027602fc01d86a12dcd00ee6b483dd201d00ce08380010add00660838001003200a635085ba803353bc02d924707ea4eac91f8001020e0cb40338e5f1bbe056c0ec803b003205c47e4802909fa144c9608f9f0e86110c8cf94a91d5d00a6a7781710002043200cd15b05022a7a006c58708de190c1a5400180fe2974031801916ee1b2403f806300ea013c08581c50002297400c8b77005200cc0068bff18760fdc03381930a4a09844288945205e10b40c88d6506ae0544044853b00960634a8981151f7a0a9407c8d491dea08d405a828d08ee18f425c872522f60b5c39d86810af637aa05accf10b920302044c6e30719013e0008a5d00fe018c00c8b7700ea00340358067009e214481784e10dc62472027ca5d00fe018c00c8b770d91000652e807f00c600645bb86c9009e198c01986ed003200a403a800d17fe0fdc52e810b128a071c216824f2a26000415388cb052d013e33180330dda297403f806300322ddc03a800d17fe012436489451196121c2169513054a48c200cc02900c601d4006810b00d600cc1fb807f14ba016c0c986a50a4a198c2a89155119a00442b8856d247e1bb43608019038a46dc0f78049246235ec464901703ce089c240848701f235246fc921711e209c4044872522f61cec06b80dd070a343c69089bc803300442b88019009e02d411f8c4116e102d62f98067044e14945b88d7b01e2) (q (ReplayFast.packedGroup 6 0x84033866100b600ac50c865305a20c0419289d28023003c00980010e1e053c010806709fa004437986c10406016c014802b808e0be2014c00f00260004387814f021600a427e86f300221b04101812300b619843768a19008a26b416894e723320d241a6847502263ac2014c01309fa1bcc00780010e1e053c00886c10406016c35981230aaa019c01084ed004e286402289c1233241c412483f303d614143c28912804f011c16689bc8027004c33086e9001e009409d40138cc21ba4009802580221b0a009c00f0002004c0a740218002048200fc3b7154d00663ed87012acd003e00f800f075a149400c8021005200ac001802520de16ec01d4025804a0b44013402b8a4a003c00f80190042398c014c3ad007624942df402182161c3c007802100d5009e50c83b31379009600080b112fd008600c800f075a096419880210cf2095c330833680430064837870f003e003c03385250002009405d8a7d004e117426b802112fe0554839882b094500862d68020804f04f44e940218002284400e8978803f019c292832d0152166402e4019801e007c292801900d6000401386e100420c946fd4021803e00640008fcb001e14940358027073a192c8c986e30dc2239401083ad00ce00b4014802b05ea4e2401786c8805b14942bc83d5027100a61008001064a077c2dd945301ce00b2013c06b00023f2c1d680672a224e1c013805b2326192c9ca830507aa0f442f48f0b002e00f2013c0010c764d7401e401f8e1e006600783ad00321c1c0078525003e1984192806a804b02bc50c40218002538200fc00100ce16ec6fd8c11226a00f200cc001001e0eb4292867d0cf219fca7082af0b7637ec2188615005a271c4e987ed139d003e000800f02421c3c00c400f804a1c3c27780670b1a003c0008661003e1adc5ba87f50fc200a401085550ab615642ab811d004e4d740198ed709c213dcb34883709f637ec07a84b308b2088c33f81e50c3d00ce000801f00ce00842ab84ef16ea1adc2c686f9004e00cc004801d0ab2156c2aa88550f3a1f84014800f0a4a0b3c16587172226042c0ea803509ee59a40e080c31ac5008600f86b700ce16342778b750fc2003c2928001219204c40108009003a04c437c88550f3a00d608586610002311c0b9925105420c944e7402180ce003c2928d1f02e6311c085401f8cc20094033858d001e14940008a1912fe0b4401a801f004200f47c085bb0b7e075424c867f064a03444e08f7f019a0e1c371853c807b000408740219dae3b5437186c100c5007e50c86610002005c9ae801f1db23b542dd82c11db6283c3068a150cee51c41b78605120241141d184ab084a4c3c78f8293013a008200fd35d0002005c3308067003e015c2dd867f0daa357200fc00126ba005c50c866109f637ec09a80f5010e0644232867f064a283c0f2801f142a19c403483a307fe436c306821b025a40140678f82806b00044bf8a1905a2019c00785550aae278c00b8ed70c761382012c067000200640128557226a04744f14025801e0064000852500ce16347c785bb0b7e03446b38193006a00944bf82d1000619fc24c80010cc24ae403496ae804b00d4007801900021494033858d1f1e16ec2df80d11ace064c33f84990cd6007420a8269004900d6007801900021494033858d1f1e16ec2df80d11ace064c33f849909de286435b8b750fc214d495c80258816339407988fc803347dc007c0670032003c5ba87f50fc21adc2cb86ef0a4a0004012897b0012155c4188fff106e30bc4b6840b08b213446294025801e00640338b750fea1adc2cb86f9004a042c42a879d0cc21bb41c18837078618cc00e89bd21ae26a2019c00110da0074457402980a2013429c402582160f0c0078001004a25ac00e89bc804b003c033801916ea1fd435b85970df221543ce810b032658fc277857d00521f840128535004e102c268862908b21f7437785250002200c0198c5312d900ce35b88090156141a014c0670aae009e00080170239006600780010101003e007801913f9006e1e4831e801f000400d801912fe019c2928a1905a2003c2dd85bf0386071424c867f03260f0c4e089ad2c760924404825b03b21e847fc87830f56548c1ef94af25721cc433084650eee175c08982b11a1e2a7469e400f803228640078001003600644bf82d1118622fc0b980670b1a14944e085eb2c7605d40a9824913a626b494986bf10121e843cf8b790f061f7c098938d2a4642bc95c81251a0d006e27780670b1a00042bf87f721be003c00c897f23c6270200cc3c90215003e03383c3063d0036ad3810a8003003400d80290786291400d80290032009c1d08851128a0f0c019824f0002198c094800f0532044c8c9803507ea11c4063400f8052009c007800d006600640008815006a031c01e81110ba900f600d80290032009c1d08851128a00341e1930d0616139a01ac027001a006c01483c3261a000411980330dc619241fe830b0c85009e00d80270053006c006866323de19240c4894701320ab4918401b821600cc00c800d020e000400d83a1073e51ac196805b006a00ec32486c103c600a446b82bc80773e3c1eb8002806b006c0068033006a5aa4030403585b20e844138018803700cc00c800d0002192400d88f703c5006e000800d10f2006433186e90c92) (ReplayFast.packedGroup 6 0x1b6c42190bb008e05cc109868b13f200d403c89ed0e6a273a013c01b078e569c01591d922c2009a015c03522c22a1a00fc00b13bd006e50c823313f20ad401a801b001a029a00dc23313f20ad401a801f0055002e01a806700160d6400d400b806a0034005810b006a019c35586d9108642ecad389f909da05b44e7400b806e05cc01a86ab00ae1b640058843217600cc033804f00a60ad202cc19d1421014e02b8024809f3f3485d804f1432546417a833107864344508867900a641bc0ce807303d23f2c0a58c4680a7019c029968d09da05b4550403380ce00c401a86ab146e2b1c56a84ed02da4dbc0198abf033a2b0a027c031009e29c201bc03713f1014e1518b1a806f00c401a806709fa014c51b86dd108642ec5aa922714a20184a01803680a700d427680670d56014c36c88432176489c0b695270b16164422c90bf15f241bc861860b0d42201a029c03500ce1aac36c884321762d549138ac30b22564c56a404f9f9a5a345164027806a009c04889ed00ce273c35689f910a600d2023c581114e11745714043801a00d201bc037163601b45384039801a002a019c00d0b220fbc10e88552da900ae00683ef04410056029868b0041003e010800a801b001c1c98383017a0242003c00f00ae001c09d9593008601ea003c043001a01ec01a8525000e1b2402680592b4e00ec033803500660ebc0a9804f0d7e135c2ca834700a213bc22e892b008a458401580cb007a19d41e495a70cca1afc1d782e5006a019c01d84d70b2a1494368802b0b9e032c01e95550c0a0314127820f0072218ca748f7b0bbe3db2007c043001e4c9403d400f801a018c021804d0086019c016800d002a003c023803480931a8401d404785ca0ecc35b85970df2215c3c9885910221a8401d86c5241e0d1c0158c012d06083ca89803c802b010c09d8047002a0132023c08500fa15cc10c40158276003c02386c711d60052023c04300ce00b400683b300f6064c35c82e5027600d433582fb001e0d1c46a8bfd008e1994350803b009201147fb8050809313c414e80e906260122023cdcb062a18fc34c40438036019a013c65101f5006e0138043001a0e24328801b013e1f5c45f88c313fa212c421884d0f9e1f6c85d871b0d4201944e940438216006c00683890fae212c42190bb0f9e569c12783c90cfa564c312813b08b202a441b89c70cda135c25384a3237a27da013c9a9001a009c00683af05ca010c00283892b4e273c4fc9593027658fc43087f70c465a72021c00d071203ac4fc4027943208744fc401b8036009cac9810a804f00341c480530036019c09d81d5000a569c013800700023d7c2ab800905a23b2c6fd848c804f006c00680670712075400295a712f6273c32c886113f1006e029800d0712019c00d806b004d006e007801b00ad009e0008f44801b019c0138043001a2702013c047135e020403f868f0d5a1aa4355805b137226c44da8027269902060238651137901fe4d7807f000a011c72089b480ff26bc02189c1008e26f404089b10de201fa040c043138226f40238651135e26d4040868f0d5a1aa49a6805b1372009e7f0802681031944429807fab2604ea021c07f136a26f402191611371010e02385910d520254021407f808e26c404a814680ef4f3c4ad4075a24658fa037c0210082002a036c59316510186214895b162216a4576403f807e2c443958b0880ab015402b81bd0dfe00048ec866511c5015602b800100c201542ea82f105e601c202ac6a500aa47ea030c6ff00c201bc074406180c21bfc036806f805e13d4279866504aa175a036c6c10baa0c4c18a82f3005e147c1ff82552705018637f86c10a1e0a4403085d5062a4dd401740618d4a01841954069803a013a000c00101c50106000804080c70004047405580020152030c0010a21017e000958e80bb0004ac34059800222da02bc0010e21014e00083a880a300044fd404f800225f2026c0011355012e00089ee808f00044df40458002278201ec001142500ee00089d0806b000450b4033800222ea017c0010b1100b60008a1a805700045064029800202e4143809b0145009e0008528804300041d5401386da02ca008c1bb2e55003e0508001820e0044007800112e20044000897300ce004400080090216004c0088001004202c433788550f3a25ac2c884ed16ea1fd42be86331796016cacb896d0b6a18a422c866112d257d49ad86af070625dc2028105218613ec27281fb03450086008800112d209dc02d839d00bd004e008800112fd00460098011001e0004033802113aa275c04589b113c61c3cb3b914513860e8c475858f01d22674274880921d243c2010c0270042052402d40278042004c008800f000227c4013802d1381009e010800106b20e8c9ae40218026003c000802113e2005c056935c8043003c010959902750086278868b062e5952009c029002600ac02d80670dde009c01040138056004c0148011000200b600b935d09e223ec477811700dd00ae377800f0002053a014c013001e00a409d839d26b900a600e85e10c7e004e03380110002275c0458591136254540a0899c802300a4008806700261c3c010800f0002053c01580470b2226f41c38141135100ae50c89c105a209241c3806b135a05747fc87ab03a500a6085882d001e004c000870f029e))) (q (ReplayFast.packedGroup 4 0x476442b805b0f26454c362804d010609048c983b72276490c744800302660b549834015a312001a009c011004a004c00880388027004c028802d00ce1644008802310aa424cb6e8045005e565c0858fc50b6a00ea008c011000d004e00080068023000402b400585a200348a5884b0d5200643159366800342fc01580010052007a000d0bf0056002c1e2800112220e0c84c867d004e001400a80211f960444364801127c218ecb0180550026042c27c853b031a10646784005878a0012015c2590cfa0f14927805d0cca06a2008d59b02150016332833b00024764129800b0706042c27c805b0cfa42fc31283312b2606a4038805f02e606ec008801f041e087c164820d000a39d41b9884309ae42ec4e38b5513890016025803b00a201d401e40018062551433e9387006600ac000800480674e1c8ef82f7035500ae005802b012e09941a6810a80575444acf81a90cba30a417b82590e1a580c02093e7003e0b1c6ad8dbb04763f2cb22818d00b639fc8c98cc88003060c0d5800080531924b01400f91b2003a013d64f0051007e1e280f6803700344a1400ba43e006c08595930036042c4fc800b006a007c4ec8b010b22010c0bf83ef15b621548688058803f006c02b96dc803701dc01a8233000e006c1e389f92b4e00fc006801f004e) (q (ReplayFast.packedGroup 3 0xc00980070002003412c800f00ba05cc05d832d001225fc1e989e3002e00148b08a0e801f004c0038001001a476402d8e75108602344f886ad0d96000c00889fd09de26b463e93648007003c00a83830006042c0098007000254640b9801923b2016c73a808d108627c44fe90bb065a1a8419c937e8033004c003810b001e54640c2833100060004008812b00de02ec277832d02fa0024507801b0c1a212450a89ad0fbe19e435f91c08013004c003800102561adc00e91c30011003e003800100220bbc8a986c5047a000c00781ff00b60234507860d2a262852001c013000e0004008804b005a01a435b801d0046) (ReplayFast.packedGroup 0 0x5800702160f0c00180510026001c000802d00d2012cb3480488007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37686 : (runProg 6 (evenMask 217) (s37686,get4 s37686 0) p37686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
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
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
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
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h46 h64 h78 h87 h91 h96 h102 h109 h112 h116 h120 h122 h123 h124 h125
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37686 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z905,(R (R (R Z4884 u14 14) u78 78) u112 112),Z905,Z905⟩,⟨(R u102 Z1744 102),Z6470,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2639,Z7227,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z3996 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1113,Z5147,Z1113,Z1113⟩,⟨(R u102 Z1965 102),Z6718,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2878,(R Z7529 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4338 u91 91) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1300,(R Z5785 u120 120),Z1300,Z1300⟩,⟨Z2145,Z6892,Z2145,Z2145⟩,⟨Z3246,(R Z7686 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z623 u14 14),(R (R (R Z4784 u14 14) u78 78) u91 91),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R Z1499 u125 125),Z6138,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2319 u46 46),Z7050,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3530,Z7788,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u91 91),Z4919,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1797,(R Z6530 u64 64),Z1797,Z1797⟩,⟨(R u53 Z2724 53),(R Z7256 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4023 u14 14) u78 78) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1157 87),(R (R Z5460 u91 91) u120 120),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1995,Z6765,Z1995,Z1995⟩,⟨(R u121 Z2942 121),Z7578,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z470,(R Z4538 u120 120),Z470,Z470⟩,⟨Z1328,(R Z5842 u112 112),Z1328,Z1328⟩,⟨(R Z2187 u122 122),(R Z6915 u116 116),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3351,(R Z7708 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u16 Z712 16),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1544,Z6214,Z1544,Z1544⟩,⟨Z2412,(R Z7114 u46 46),Z2412,Z2412⟩,⟨Z3594,(R (R Z7817 u64 64) u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3868,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5004 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),(R Z6594 u116 116),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2744 117),Z7333,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z304 u23 23),(R (R Z4046 u14 14) u78 78),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u87 Z1178 87),(R Z5547 u120 120),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2022,(R Z6825 u46 46),Z2022,Z2022⟩,⟨(R u124 Z3097 124),Z7643,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z523,(R Z4679 u120 120),Z523,Z523⟩,⟨Z1365,Z5986,Z1365,Z1365⟩,⟨Z2220,(R Z6970 u64 64),Z2220,Z2220⟩,⟨Z3412,Z7735,Z3412,Z3412⟩⟩,⟨⟨Z749,(R (R Z4825 u14 14) u78 78),Z749,Z749⟩,⟨Z1572,(R Z6286 u116 116),Z1572,Z1572⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z7136 u64 64),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3645,(R Z7847 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3954,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1076,(R (R Z5038 u112 112) u120 120),Z1076,Z1076⟩,⟨(R u53 Z1888 53),(R Z6658 u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R (R Z7397 u64 64) u116 116),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4182,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1239 57),Z5719,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2056 u38 38),Z6850,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z3199,(R Z7665 u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R (R Z4747 u14 14) u78 78) u120 120),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1469,Z6054,Z1469,Z1469⟩,⟨(R Z2263 u60 60),Z7003,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3469,Z7760,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4866 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z6410,Z1659,Z1659⟩,⟨Z2575,(R (R Z7172 u64 64) u116 116),Z2575,Z2575⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3778,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z914,(R (R Z4889 u14 14) u78 78),Z914,Z914⟩,⟨Z1762,(R Z6486 u116 116),Z1762,Z1762⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7234 u46 46),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4008 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1117,Z5182,Z1117,Z1117⟩,⟨(R u102 Z1969 102),Z6728,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2884 u64 64),(R Z7538 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4362 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1310,(R (R Z5798 u112 112) u120 120),Z1310,Z1310⟩,⟨(R Z2161 u46 46),(R Z6899 u116 116),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3260 u123 123) u125 125),Z7692,(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4790 u14 14) u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1504 32),(R Z6154 u46 46),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),Z7085,(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3566,(R (R Z7792 u46 46) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R Z4960 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1808,Z6546,Z1808,Z1808⟩,⟨(R u53 Z2728 53),(R Z7263 u116 116),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z228,(R (R Z4028 u14 14) u78 78),Z228,Z228⟩,⟨(R u87 Z1162 87),(R Z5480 u91 91),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2007,(R Z6778 u64 64),Z2007,Z2007⟩,⟨(R u57 Z2951 57),Z7599,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4590 u109 109),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1338 u122 122),(R (R Z5849 u112 112) u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2194,Z6923,Z2194,Z2194⟩,⟨Z3357,(R Z7717 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z716,(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),Z716,Z716⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6230 u64 64),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2416,Z7118,Z2416,Z2416⟩,⟨Z3613,(R (R Z7832 u64 64) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,⟨(R u53 Z1032 53),Z5010,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),Z6610,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),Z7353,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u87 Z317 87),Z4088,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1182,(R (R Z5568 u112 112) u120 120),Z1182,Z1182⟩,⟨Z2026,Z6829,Z2026,Z2026⟩,⟨(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z7647,(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124)⟩⟩,⟨⟨Z541,(R Z4714 u120 120),Z541,Z541⟩,⟨(R u32 Z1395 32),Z6002,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2230,Z6976,Z2230,Z2230⟩,⟨Z3418,(R Z7739 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R Z753 u80 80),(R (R (R Z4852 u14 14) u78 78) u112 112),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u87 Z1599 87),Z6362,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R u16 Z2472 16),(R Z7143 u116 116),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3680,(R (R Z7852 u64 64) u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z3975 u14 14) u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1093,Z5046,Z1093,Z1093⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z6674 u46 46),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2807 53),(R Z7508 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4272,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1251 57),(R (R Z5728 u109 109) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2083,Z6864,Z2083,Z2083⟩,⟨(R (R Z3206 u122 122) u125 125),Z7670,(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1473,Z6074,Z1473,Z1473⟩,⟨(R Z2267 u60 60),(R Z7021 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3475,(R Z7767 u64 64),Z3475,Z3475⟩⟩,⟨⟨Z859,(R (R Z4870 u14 14) u78 78),Z859,Z859⟩,⟨(R u65 Z1694 65),Z6426,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2582,Z7180,Z2582,Z2582⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,(R (R (R Z4894 u14 14) u78 78) u120 120),Z926,Z926⟩,⟨Z1779,Z6494,Z1779,Z1779⟩,⟨Z2672,Z7240,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4012 u14 14) u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1121,Z5368,Z1121,Z1121⟩,⟨(R u102 Z1973 102),Z6737,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u57 Z2918 57),(R (R Z7562 u46 46) u116 116),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4390 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1315,(R (R (R Z5819 u109 109) u112 112) u120 120),Z1315,Z1315⟩,⟨Z2169,Z6906,Z2169,Z2169⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7696 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4794 u14 14) u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 Z1511 32),Z6170,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2404,(R Z7091 u46 46),Z2404,Z2404⟩,⟨Z3574,(R Z7801 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R Z4965 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1816,(R Z6562 u116 116),Z1816,Z1816⟩,⟨(R u53 Z2734 53),Z7280,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z257,(R (R (R Z4034 u14 14) u78 78) u120 120),Z257,Z257⟩,⟨(R u87 Z1166 87),(R (R Z5492 u91 91) u112 112),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2011,(R Z6805 u64 64),Z2011,Z2011⟩,⟨(R u57 Z2955 57),Z7633,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z493,(R (R Z4622 u109 109) u112 112),Z493,Z493⟩,⟨Z1346,(R Z5947 u116 116),Z1346,Z1346⟩,⟨Z2200,Z6929,Z2200,Z2200⟩,⟨Z3375,(R Z7723 u46 46),Z3375,Z3375⟩⟩,⟨⟨Z724,(R (R Z4816 u14 14) u78 78),Z724,Z724⟩,⟨(R u32 Z1556 32),Z6250,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2421,(R Z7124 u46 46),Z2421,Z2421⟩,⟨Z3620,(R Z7837 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3880,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5025 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1857 68),(R Z6626 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2755 53),(R Z7384 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u87 Z327 87),Z4116,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨(R u32 Z1197 32),Z5576,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2030,Z6836,Z2030,Z2030⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7651 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z546,(R (R Z4737 u14 14) u78 78),Z546,Z546⟩,⟨(R Z1418 u60 60),Z6018,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2239 u123 123),(R Z6988 u46 46),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3425,Z7748,Z3425,Z3425⟩⟩,⟨⟨(R u32 (R u16 Z764 16) 32),(R (R Z4857 u14 14) u78 78),(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,⟨(R u32 (R u16 Z1609 16) 32),Z6378,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7159 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z3979 u14 14) u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1101,(R Z5053 u120 120),Z1101,Z1101⟩,⟨(R u102 Z1952 102),(R Z6686 u64 64),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u53 Z2818 53),Z7513,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4286 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),(R Z5737 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2112 121),(R Z6874 u46 46),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3230,Z7675,Z3230,Z3230⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4759 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1479,(R Z6094 u116 116),Z1479,Z1479⟩,⟨(R u124 Z2276 124),(R Z7031 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3493,Z7776,Z3493,Z3493⟩⟩,⟨⟨Z887,(R (R Z4875 u14 14) u78 78),Z887,Z887⟩,⟨Z1706,(R Z6442 u116 116),Z1706,Z1706⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7186 u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z942 u23 23),(R (R (R Z4900 u14 14) u78 78) u120 120),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1789,Z6510,Z1789,Z1789⟩,⟨(R Z2690 u60 60),(R Z7246 u116 116),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1125,(R Z5413 u120 120),Z1125,Z1125⟩,⟨Z1977,(R Z6747 u64 64),Z1977,Z1977⟩,⟨(R u57 Z2926 57),Z7567,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4414,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1320,(R (R Z5833 u109 109) u120 120),Z1320,Z1320⟩,⟨Z2180,Z6910,Z2180,Z2180⟩,⟨Z3331,Z7702,Z3331,Z3331⟩⟩,⟨⟨(R u16 Z708 16),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R Z1525 u14 14),Z6194,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2408,Z7108,Z2408,Z2408⟩,⟨Z3586,(R Z7807 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3841,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),Z4977,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z6578,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),(R Z7290 u116 116),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4042 u14 14) u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u87 Z1174 87),(R Z5502 u91 91),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2016,Z6821,Z2016,Z2016⟩,⟨(R u57 Z3012 57),(R Z7639 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z515,(R (R Z4658 u112 112) u120 120),Z515,Z515⟩,⟨Z1361,Z5966,Z1361,Z1361⟩,⟨Z2215,Z6956,Z2215,Z2215⟩,⟨Z3384,(R (R Z7729 u46 46) u64 64),Z3384,Z3384⟩⟩,⟨⟨Z745,(R (R Z4820 u14 14) u78 78),Z745,Z745⟩,⟨(R u32 Z1563 32),Z6270,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2447,Z7131,Z2447,Z2447⟩,⟨Z3639,(R (R Z7842 u64 64) u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3884,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5032 u109 109) u120 120),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1871,Z6642,Z1871,Z1871⟩,⟨(R u53 Z2762 53),(R (R Z7393 u46 46) u116 116),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z4150,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u87 Z1209 87),(R Z5710 u112 112),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2047,Z6842,Z2047,Z2047⟩,⟨(R (R Z3181 u46 46) u64 64),Z7657,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4743 u14 14) u78 78) u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1447,Z6034,Z1447,Z1447⟩,⟨Z2247,Z6995,Z2247,Z2247⟩,⟨Z3441,Z7756,Z3441,Z3441⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R (R Z4861 u14 14) u78 78) u112 112),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z6394 u116 116),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7167 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1105,Z5087,Z1105,Z1105⟩,⟨(R u102 Z1959 102),(R Z6702 u116 116),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7520 u116 116),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z387,(R Z4314 u91 91),Z387,Z387⟩,⟨(R Z1282 u91 91),(R Z5749 u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2125 121),(R (R Z6883 u64 64) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3234 u64 64),(R Z7682 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z619,(R (R Z4763 u14 14) u78 78),Z619,Z619⟩,⟨(R Z1495 u125 125),Z6118,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2290 u112 112),Z7037,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3503,Z7784,Z3503,Z3503⟩⟩,⟨⟨Z897,(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),Z897,Z897⟩,⟨(R Z1735 u38 38),Z6454,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2621,(R Z7211 u46 46),Z2621,Z2621⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z908,(R (R (R (R Z4885 u14 14) u78 78) u112 112) u120 120),Z908,Z908⟩,⟨(R u102 Z1749 102),Z6474,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2658,Z7228,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4005 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1114,(R Z5176 u112 112),Z1114,Z1114⟩,⟨(R u102 Z1966 102),Z6719,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2880 u64 64),(R Z7530 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4346 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1302,(R (R Z5789 u109 109) u112 112),Z1302,Z1302⟩,⟨Z2151,Z6893,Z2151,Z2151⟩,⟨Z3247,(R (R Z7687 u64 64) u116 116),Z3247,Z3247⟩⟩,⟨⟨Z637,(R (R Z4785 u14 14) u78 78),Z637,Z637⟩,⟨Z1500,Z6142,Z1500,Z1500⟩,⟨(R Z2320 u46 46),(R Z7052 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3531,(R Z7789 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,Z4941,Z970,Z970⟩,⟨Z1802,Z6534,Z1802,Z1802⟩,⟨(R u53 Z2725 53),Z7259,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4024 u14 14) u78 78) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1158 87),(R (R Z5469 u91 91) u120 120),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1998,Z6766,Z1998,Z1998⟩,⟨(R u121 Z2943 121),(R Z7586 u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z476,(R Z4540 u120 120),Z476,Z476⟩,⟨Z1331,(R Z5845 u112 112),Z1331,Z1331⟩,⟨(R Z2188 u122 122),(R Z6916 u64 64),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3352,(R Z7710 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z713 16),(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z6218 u46 46),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2413,Z7115,Z2413,Z2413⟩,⟨Z3595,(R Z7822 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3873,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),Z5006,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),(R Z6598 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2745 117),(R Z7339 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z306 u23 23),(R (R Z4047 u14 14) u78 78),(R Z306 u23 23),(R Z306 u23 23)⟩,⟨(R u87 Z1179 87),(R Z5555 u120 120),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2023,Z6826,Z2023,Z2023⟩,⟨(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),Z7644,(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124)⟩⟩,⟨⟨Z526,Z4686,Z526,Z526⟩,⟨Z1366,Z5990,Z1366,Z1366⟩,⟨Z2222,Z6971,Z2222,Z2222⟩,⟨Z3413,Z7736,Z3413,Z3413⟩⟩,⟨⟨Z750,(R (R Z4849 u14 14) u78 78),Z750,Z750⟩,⟨(R u87 Z1593 87),Z6350,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R Z2452 u112 112),Z7139,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3647,(R (R Z7849 u46 46) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3958 u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1087,(R Z5040 u112 112),Z1087,Z1087⟩,⟨(R u53 Z1891 53),Z6662,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2788 117),(R Z7500 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4256 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),(R Z5721 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u102 Z2057 102),(R Z6852 u46 46),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z3200,(R Z7666 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z4749 u14 14) u78 78),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1470,Z6058,Z1470,Z1470⟩,⟨Z2264,(R Z7005 u46 46),Z2264,Z2264⟩,⟨Z3470,(R Z7762 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4867 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z6414,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z7176,Z2576,Z2576⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3780,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z915,(R (R (R Z4890 u14 14) u78 78) u120 120),Z915,Z915⟩,⟨Z1765,(R Z6489 u64 64),Z1765,Z1765⟩,⟨(R Z2665 u123 123),Z7235,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z175,(R (R Z4009 u14 14) u78 78),Z175,Z175⟩,⟨Z1118,Z5186,Z1118,Z1118⟩,⟨(R u102 Z1970 102),(R Z6730 u64 64),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2885 u64 64),Z7540,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4378,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1311,(R Z5801 u112 112),Z1311,Z1311⟩,⟨Z2163,Z6901,Z2163,Z2163⟩,⟨(R Z3261 u125 125),(R Z7693 u46 46),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z4791 u14 14) u78 78) u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1505,Z6158,Z1505,Z1505⟩,⟨Z2401,Z7086,Z2401,Z2401⟩,⟨Z3568,(R (R Z7793 u46 46) u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3831,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),(R Z4961 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1813,Z6550,Z1813,Z1813⟩,⟨(R u53 Z2729 53),(R Z7264 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4031 u14 14) u78 78),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1163 87),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2008,Z6795,Z2008,Z2008⟩,⟨(R u57 Z2952 57),Z7602,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z490,(R Z4594 u112 112),Z490,Z490⟩,⟨(R Z1339 u122 122),Z5856,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2196,Z6924,Z2196,Z2196⟩,⟨Z3359,Z7718,Z3359,Z3359⟩⟩,⟨⟨Z717,(R (R (R Z4811 u14 14) u78 78) u91 91),Z717,Z717⟩,⟨(R (R Z1552 u78 78) u96 96),Z6238,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2417,Z7119,Z2417,Z2417⟩,⟨Z3614,(R Z7833 u46 46),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3877,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5017 u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1848 68),(R Z6614 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7361 u64 64),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u87 Z321 87),(R Z4092 u109 109),(R u87 Z321 87),(R u87 Z321 87)⟩,⟨(R u32 Z1193 32),(R Z5570 u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2027,Z6830,Z2027,Z2027⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7648 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4733 u14 14) u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1396,Z6006,Z1396,Z1396⟩,⟨Z2233,Z6977,Z2233,Z2233⟩,⟨Z3420,(R Z7740 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4853 u14 14) u78 78),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6366,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7144 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3682⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z3976 u14 14) u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1097,(R Z5047 u120 120),Z1097,Z1097⟩,⟨(R u117 Z1909 117),Z6677,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2808 53),(R Z7510 u116 116),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4274,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1253 57),(R Z5731 u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2086 57),(R Z6868 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3207 u122 122) u125 125),(R Z7671 u116 116),(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4754 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1474,Z6078,Z1474,Z1474⟩,⟨(R Z2268 u60 60),(R Z7023 u46 46),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3488,(R (R Z7768 u64 64) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z864,(R (R Z4871 u14 14) u78 78),Z864,Z864⟩,⟨(R u65 Z1698 65),Z6430,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2583,Z7182,Z2583,Z2583⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3794,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z938 u23 23),(R (R Z4896 u14 14) u78 78),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1782,Z6498,Z1782,Z1782⟩,⟨Z2673,Z7242,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4014 u14 14) u78 78),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1122,Z5371,Z1122,Z1122⟩,⟨(R u102 Z1974 102),Z6739,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u57 Z2920 57),(R (R Z7563 u46 46) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z436,(R Z4394 u112 112),Z436,Z436⟩,⟨Z1316,(R (R Z5821 u109 109) u112 112),Z1316,Z1316⟩,⟨Z2173,Z6907,Z2173,Z2173⟩,⟨Z3317,Z7699,Z3317,Z3317⟩⟩,⟨⟨Z705,(R (R (R Z4795 u14 14) u78 78) u120 120),Z705,Z705⟩,⟨(R u32 Z1513 32),Z6178,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2405,(R Z7093 u116 116),Z2405,Z2405⟩,⟨Z3575,(R Z7802 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),Z4968,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1817,(R Z6566 u64 64),Z1817,Z1817⟩,⟨(R u53 Z2735 53),(R Z7282 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u102 Z258 102),(R (R (R Z4035 u14 14) u78 78) u120 120),(R u102 Z258 102),(R u102 Z258 102)⟩,⟨(R u87 Z1167 87),(R (R Z5493 u91 91) u112 112),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2012,(R Z6817 u64 64),Z2012,Z2012⟩,⟨(R u57 Z2956 57),Z7634,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z503,(R Z4626 u109 109),Z503,Z503⟩,⟨Z1347,Z5954,Z1347,Z1347⟩,⟨Z2207,(R Z6930 u116 116),Z2207,Z2207⟩,⟨Z3376,Z7724,Z3376,Z3376⟩⟩,⟨⟨Z742,(R (R Z4817 u14 14) u78 78),Z742,Z742⟩,⟨(R u32 Z1557 32),Z6254,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2444,(R Z7126 u116 116),Z2444,Z2444⟩,⟨Z3633,(R (R Z7838 u46 46) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3881,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),Z5028,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1859 68),Z6630,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2757 53),Z7385,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z329,Z4126,Z329,Z329⟩,⟨(R u32 Z1200 32),(R Z5582 u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2035,(R Z6837 u116 116),Z2035,Z2035⟩,⟨Z3158,Z7654,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4740 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 Z1435 124),(R Z6022 u116 116),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2241 u123 123),Z6989,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3427,(R Z7753 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R (R Z4858 u14 14) u78 78),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨(R u32 Z1611 32),Z6382,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7160,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z3980 u14 14) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1102,Z5056,Z1102,Z1102⟩,⟨(R u102 Z1954 102),(R Z6690 u46 46),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u53 Z2820 53),Z7514,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4290,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),(R Z5743 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),(R Z6878 u46 46),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3231,(R Z7677 u64 64),Z3231,Z3231⟩⟩,⟨⟨Z599,(R (R (R Z4760 u14 14) u78 78) u109 109),Z599,Z599⟩,⟨Z1481,(R Z6098 u64 64),Z1481,Z1481⟩,⟨(R u124 Z2278 124),(R (R Z7033 u46 46) u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3498,Z7779,Z3498,Z3498⟩⟩,⟨⟨Z888,(R (R (R (R Z4876 u14 14) u78 78) u109 109) u112 112),Z888,Z888⟩,⟨Z1712,(R Z6446 u64 64),Z1712,Z1712⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7187 u64 64),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z944 87),(R (R Z4903 u14 14) u78 78),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1790,Z6514,Z1790,Z1790⟩,⟨(R Z2692 u60 60),Z7251,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4019 u14 14) u78 78) u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1126,(R Z5414 u120 120),Z1126,Z1126⟩,⟨Z1982,Z6748,Z1982,Z1982⟩,⟨(R u57 Z2927 57),Z7568,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4518,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1322,(R (R Z5834 u109 109) u120 120),Z1322,Z1322⟩,⟨(R Z2183 u122 122),Z6911,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3337,(R Z7703 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u16 Z709 16),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨Z1531,Z6202,Z1531,Z1531⟩,⟨Z2409,Z7109,Z2409,Z2409⟩,⟨Z3589,(R Z7810 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3854,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),Z4978,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z6582,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2740 117),(R Z7291 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z281,(R (R Z4043 u14 14) u78 78),Z281,Z281⟩,⟨(R u87 Z1175 87),(R (R Z5504 u91 91) u120 120),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2018,Z6822,Z2018,Z2018⟩,⟨(R u57 Z3013 57),Z7640,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z517,Z4674,Z517,Z517⟩,⟨Z1362,Z5974,Z1362,Z1362⟩,⟨Z2216,(R Z6957 u116 116),Z2216,Z2216⟩,⟨Z3385,(R Z7730 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z746,(R (R Z4821 u14 14) u78 78),Z746,Z746⟩,⟨Z1565,Z6274,Z1565,Z1565⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z7133 u46 46),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3641,(R Z7843 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3885,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5034 u109 109),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u53 Z1883 53),(R Z6646 u116 116),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2784 117),(R (R Z7394 u46 46) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4158 u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u87 Z1211 87),(R Z5713 u120 120),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2050,Z6845,Z2050,Z2050⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7658 u116 116),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R (R Z4744 u14 14) u78 78) u112 112),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1450,Z6038,Z1450,Z1450⟩,⟨Z2249,(R Z6997 u46 46),Z2249,Z2249⟩,⟨Z3443,(R Z7757 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u16 (R Z780 u14 14) 16),(R (R Z4862 u14 14) u78 78),(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,⟨(R u32 (R u16 Z1620 16) 32),(R Z6398 u64 64),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7169 u46 46) u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1107,(R (R Z5095 u91 91) u112 112),Z1107,Z1107⟩,⟨(R u102 Z1961 102),(R Z6706 u64 64),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u117 Z2846 117),Z7522,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4326 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,(R (R Z5764 u109 109) u120 120),Z1288,Z1288⟩,⟨(R Z2131 u109 109),Z6884,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z3235 u64 64),(R (R Z7683 u46 46) u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4764 u14 14) u78 78) u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1496 u125 125),Z6122,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2308,Z7042,Z2308,Z2308⟩,⟨Z3505,(R Z7785 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z899,(R (R (R Z4881 u14 14) u78 78) u109 109),Z899,Z899⟩,⟨Z1736,Z6455,Z1736,Z1736⟩,⟨Z2623,(R Z7213 u116 116),Z2623,Z2623⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3775,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z911,(R (R (R Z4887 u14 14) u78 78) u112 112),Z911,Z911⟩,⟨(R u102 Z1750 102),(R Z6478 u46 46),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2660 u116 116) u123 123),Z7229,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4006 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1115,(R Z5177 u112 112),Z1115,Z1115⟩,⟨(R u102 Z1967 102),Z6722,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2881 u64 64),(R Z7535 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4350 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1305,(R (R Z5792 u109 109) u120 120),Z1305,Z1305⟩,⟨(R Z2157 u46 46),(R Z6897 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3258 u123 123) u125 125),Z7688,(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨Z639,(R (R Z4788 u14 14) u78 78),Z639,Z639⟩,⟨(R u32 Z1501 32),Z6146,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2321,(R Z7067 u64 64),Z2321,Z2321⟩,⟨Z3533,(R Z7790 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z973 4),(R Z4955 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1803,Z6538,Z1803,Z1803⟩,⟨(R u53 Z2726 53),(R Z7261 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4026 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1160 87),(R Z5476 u91 91),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2001,Z6767,Z2001,Z2001⟩,⟨(R u121 Z2944 121),Z7591,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z482,(R Z4574 u120 120),Z482,Z482⟩,⟨(R Z1336 u122 122),(R Z5846 u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2189,Z6920,Z2189,Z2189⟩,⟨Z3353,(R Z7714 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u16 Z714 16),(R (R (R Z4807 u14 14) u78 78) u91 91),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨(R Z1548 u96 96),Z6222,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2414,(R Z7116 u116 116),Z2414,Z2414⟩,⟨Z3596,(R (R Z7829 u46 46) u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3874,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1018 u116 116),Z5007,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u4 Z1836 4),Z6602,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2747 117),Z7340,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u87 Z315 87),(R (R Z4048 u14 14) u78 78),(R u87 Z315 87),(R u87 Z315 87)⟩,⟨(R u87 Z1180 87),(R (R Z5559 u109 109) u112 112),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2024,(R Z6827 u116 116),Z2024,Z2024⟩,⟨(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),Z7645,(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124)⟩⟩,⟨⟨Z532,Z4690,Z532,Z532⟩,⟨Z1367,Z5994,Z1367,Z1367⟩,⟨Z2224,Z6972,Z2224,Z2224⟩,⟨Z3415,(R Z7737 u46 46),Z3415,Z3415⟩⟩,⟨⟨Z751,(R (R Z4850 u14 14) u78 78),Z751,Z751⟩,⟨(R u87 Z1594 87),Z6354,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u16 Z2461 16),(R Z7141 u46 46),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3649,(R (R Z7850 u46 46) u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z3973 u14 14) u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1088,(R Z5041 u112 112),Z1088,Z1088⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z6666 u116 116),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z7501,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z4258,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u57 Z1248 57),Z5724,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u102 Z2060 102),(R Z6855 u64 64),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3204,Z7668,Z3204,Z3204⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4750 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1471,Z6062,Z1471,Z1471⟩,⟨(R Z2265 u60 60),Z7006,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3471,(R Z7763 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4868 u14 14) u78 78) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z6418,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2580,Z7177,Z2580,Z2580⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3786,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z916,(R (R Z4892 u14 14) u78 78),Z916,Z916⟩,⟨Z1770,(R Z6490 u64 64),Z1770,Z1770⟩,⟨Z2667,(R Z7237 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4010 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1119,(R Z5333 u112 112),Z1119,Z1119⟩,⟨(R u102 Z1971 102),Z6735,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u57 Z2914 57),Z7541,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4382,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1312,Z5802,Z1312,Z1312⟩,⟨Z2164,Z6904,Z2164,Z2164⟩,⟨(R (R Z3263 u123 123) u125 125),Z7694,(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R (R Z4792 u14 14) u78 78) u112 112),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1507,(R Z6162 u116 116),Z1507,Z1507⟩,⟨Z2402,Z7087,Z2402,Z2402⟩,⟨Z3570,(R Z7794 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R (R Z4962 u91 91) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1814,(R Z6554 u46 46),Z1814,Z1814⟩,⟨(R u53 Z2731 53),(R Z7277 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R Z4032 u14 14) u78 78),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u87 Z1164 87),(R (R Z5488 u91 91) u112 112),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2009,Z6803,Z2009,Z2009⟩,⟨(R u57 Z2953 57),(R Z7617 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4596 u112 112),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1340 u122 122),(R Z5859 u120 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2197,Z6926,Z2197,Z2197⟩,⟨Z3372,(R Z7719 u46 46),Z3372,Z3372⟩⟩,⟨⟨Z719,(R (R (R Z4812 u14 14) u78 78) u91 91),Z719,Z719⟩,⟨Z1553,Z6242,Z1553,Z1553⟩,⟨Z2418,Z7120,Z2418,Z2418⟩,⟨Z3615,(R Z7835 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3878,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1043 53),(R Z5021 u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1851 68),Z6618,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,Z7367,Z2753,Z2753⟩⟩,⟨⟨Z322,Z4100,Z322,Z322⟩,⟨Z1195,Z5572,Z1195,Z1195⟩,⟨Z2028,Z6831,Z2028,Z2028⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7649,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4735 u14 14) u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1399 32),Z6010,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2236 u123 123),(R Z6978 u46 46),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3422,Z7742,Z3422,Z3422⟩⟩,⟨⟨(R Z755 u80 80),(R (R Z4854 u14 14) u78 78),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u32 Z1607 32),Z6370,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2507,(R Z7151 u64 64),Z2507,Z2507⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z3977 u14 14) u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1098,Z5050,Z1098,Z1098⟩,⟨(R u117 Z1913 117),Z6678,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2809 53),(R Z7511 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4278,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1254 57),(R (R Z5734 u112 112) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2089 57),(R Z6870 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3209 u122 122) u125 125),(R Z7672 u64 64),(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4757 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1476,Z6082,Z1476,Z1476⟩,⟨(R u124 Z2271 124),(R Z7026 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3489,Z7770,Z3489,Z3489⟩⟩,⟨⟨Z882,(R (R (R Z4872 u14 14) u78 78) u120 120),Z882,Z882⟩,⟨(R u65 Z1700 65),(R Z6434 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,(R Z7184 u46 46),Z2585,Z2585⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3797,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z940 u23 23),(R (R Z4897 u14 14) u78 78),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1787,Z6502,Z1787,Z1787⟩,⟨Z2678,(R Z7244 u46 46),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4015 u14 14) u78 78),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1123,(R Z5401 u112 112),Z1123,Z1123⟩,⟨(R u102 Z1975 102),Z6740,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u57 Z2921 57),(R Z7565 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z440,Z4398,Z440,Z440⟩,⟨Z1317,(R (R Z5822 u109 109) u112 112),Z1317,Z1317⟩,⟨Z2175,Z6908,Z2175,Z2175⟩,⟨Z3319,Z7700,Z3319,Z3319⟩⟩,⟨⟨(R u16 Z706 16),(R (R Z4797 u14 14) u78 78),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u32 Z1515 32),Z6182,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2406,(R Z7094 u64 64),Z2406,Z2406⟩,⟨Z3581,Z7803,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3839,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R Z4972 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,Z6570,Z1818,Z1818⟩,⟨(R u53 Z2736 53),(R Z7287 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u102 Z264 102),(R (R (R Z4036 u14 14) u78 78) u120 120),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R u87 Z1169 87),(R Z5494 u91 91),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2013,Z6818,Z2013,Z2013⟩,⟨(R u57 Z3010 57),Z7637,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z512,(R (R Z4634 u109 109) u120 120),Z512,Z512⟩,⟨Z1349,Z5958,Z1349,Z1349⟩,⟨Z2210,(R Z6931 u64 64),Z2210,Z2210⟩,⟨Z3380,(R Z7727 u46 46),Z3380,Z3380⟩⟩,⟨⟨Z743,(R (R (R Z4818 u14 14) u78 78) u109 109),Z743,Z743⟩,⟨(R u32 Z1559 32),Z6262,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2445,(R Z7127 u64 64),Z2445,Z2445⟩,⟨Z3635,(R (R Z7839 u46 46) u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3882,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5029 u109 109) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1862 68),Z6634,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),(R Z7387 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z334,(R Z4130 u91 91),Z334,Z334⟩,⟨(R u32 Z1202 32),(R Z5583 u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2036,(R Z6838 u64 64),Z2036,Z2036⟩,⟨(R (R Z3179 u46 46) u64 64),Z7655,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4741 u14 14) u78 78),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u124 Z1436 124),(R Z6026 u64 64),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2242,(R Z6990 u116 116),Z2242,Z2242⟩,⟨Z3428,Z7754,Z3428,Z3428⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R (R Z4859 u14 14) u78 78),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z6386 u46 46),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7162 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z3986 u14 14) u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1103,Z5074,Z1103,Z1103⟩,⟨(R u102 Z1955 102),(R (R Z6694 u46 46) u116 116),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u117 Z2843 117),Z7516,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4292,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),Z5746,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),(R (R Z6880 u46 46) u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3232 u64 64),(R Z7678 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z615,(R (R (R Z4761 u14 14) u78 78) u112 112),Z615,Z615⟩,⟨Z1485,Z6106,Z1485,Z1485⟩,⟨(R u124 Z2282 124),(R Z7035 u64 64),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3500,Z7782,Z3500,Z3500⟩⟩,⟨⟨Z891,(R (R (R Z4877 u14 14) u78 78) u109 109),Z891,Z891⟩,⟨Z1726,Z6450,Z1726,Z1726⟩,⟨(R Z2611 u122 122),Z7204,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z950 87),Z4907,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1793,(R Z6518 u46 46),Z1793,Z1793⟩,⟨(R u53 Z2721 53),(R Z7253 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4020 u14 14) u78 78) u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1127,Z5417,Z1127,Z1127⟩,⟨Z1984,Z6752,Z1984,Z1984⟩,⟨(R u57 Z2928 57),(R Z7576 u116 116),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z464,Z4520,Z464,Z464⟩,⟨Z1325,(R Z5837 u109 109),Z1325,Z1325⟩,⟨(R Z2185 u122 122),(R Z6913 u46 46),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3339,(R Z7704 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u16 Z710 16),(R (R (R Z4803 u14 14) u78 78) u91 91),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1533,Z6206,Z1533,Z1533⟩,⟨Z2410,Z7110,Z2410,Z2410⟩,⟨Z3591,(R (R Z7814 u46 46) u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3861,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),Z5002,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),(R Z6586 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2741 117),(R (R Z7292 u64 64) u116 116),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z302 u23 23),(R (R Z4044 u14 14) u78 78),(R Z302 u23 23),(R Z302 u23 23)⟩,⟨(R u87 Z1176 87),(R (R Z5505 u91 91) u120 120),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2020,Z6823,Z2020,Z2020⟩,⟨(R u57 Z3014 57),(R Z7641 u116 116),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z518,Z4676,Z518,Z518⟩,⟨Z1363,Z5978,Z1363,Z1363⟩,⟨Z2217,Z6959,Z2217,Z2217⟩,⟨Z3386,(R Z7731 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z747,(R (R (R Z4822 u14 14) u78 78) u120 120),Z747,Z747⟩,⟨Z1566,(R Z6278 u46 46),Z1566,Z1566⟩,⟨(R (R Z2449 u109 109) u112 112),Z7134,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3642,(R (R Z7844 u46 46) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3886,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1067 117),(R Z5035 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1885 53),(R Z6650 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z7395 u116 116),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4166,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5717 u109 109),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2052 u38 38),(R Z6847 u64 64),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z3183 u46 46),(R Z7659 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4745 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1459,Z6046,Z1459,Z1459⟩,⟨Z2253,Z6998,Z2253,Z2253⟩,⟨Z3445,(R Z7758 u64 64),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4863 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z6402,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2560,(R Z7170 u116 116),Z2560,Z2560⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1108,Z5113,Z1108,Z1108⟩,⟨(R u102 Z1963 102),(R (R Z6709 u64 64) u116 116),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7525,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4330 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1294,(R (R Z5770 u112 112) u120 120),Z1294,Z1294⟩,⟨Z2136,Z6885,Z2136,Z2136⟩,⟨Z3237,(R (R Z7684 u46 46) u64 64),Z3237,Z3237⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4766 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1497 u125 125),Z6126,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2316 u46 46),Z7044,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3527,(R Z7786 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z901,(R (R (R Z4882 u14 14) u78 78) u109 109),Z901,Z901⟩,⟨(R Z1738 u38 38),Z6462,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2634,Z7218,Z2634,Z2634⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3776,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z913,(R (R (R Z4888 u14 14) u78 78) u112 112),Z913,Z913⟩,⟨(R u102 Z1755 102),Z6482,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2661 u116 116) u123 123),Z7230,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4007 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1116,(R Z5179 u120 120),Z1116,Z1116⟩,⟨(R u102 Z1968 102),Z6725,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2883 u64 64),Z7536,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4354 u91 91) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1307,(R Z5795 u109 109),Z1307,Z1307⟩,⟨(R Z2159 u46 46),Z6898,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3259 u123 123) u125 125),Z7691,(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4789 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1502 32),Z6150,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u102 Z2391 102),Z7084,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3550,(R Z7791 u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z976 4),(R (R Z4959 u91 91) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1805,Z6542,Z1805,Z1805⟩,⟨(R u53 Z2727 53),Z7262,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z225,(R (R Z4027 u14 14) u78 78),Z225,Z225⟩,⟨(R u87 Z1161 87),(R (R Z5477 u91 91) u120 120),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2003,Z6768,Z2003,Z2003⟩,⟨(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z7596 u64 64),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R Z487 u78 78),Z4582,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1337 u122 122),(R (R Z5848 u112 112) u120 120),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2191,Z6921,Z2191,Z2191⟩,⟨Z3355,Z7715,Z3355,Z3355⟩⟩,⟨⟨(R u16 Z715 16),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6226 u116 116),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2415,(R Z7117 u64 64),Z2415,Z2415⟩,⟨Z3603,(R Z7831 u64 64),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3875,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R Z5008 u120 120),Z1023,Z1023⟩,⟨(R u4 Z1837 4),Z6606,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2748 117),(R Z7342 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z316,Z4080,Z316,Z316⟩,⟨(R u87 Z1181 87),(R (R Z5562 u109 109) u120 120),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2025,(R Z6828 u64 64),Z2025,Z2025⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),Z7646,(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨(R Z540 u91 91),Z4692,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1394,Z5998,Z1394,Z1394⟩,⟨Z2228,Z6973,Z2228,Z2228⟩,⟨Z3417,Z7738,Z3417,Z3417⟩⟩,⟨⟨(R Z752 u80 80),(R (R (R Z4851 u14 14) u78 78) u109 109),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1595,Z6358,Z1595,Z1595⟩,⟨(R u16 Z2463 16),Z7142,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3651,(R (R (R Z7851 u46 46) u64 64) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z3974 u14 14) u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1090,Z5042,Z1090,Z1090⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6670 u64 64),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2806,Z7502,Z2806,Z2806⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z4270,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u57 Z1250 57),(R (R Z5725 u109 109) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6862 u64 64),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R (R Z3205 u122 122) u125 125),(R Z7669 u46 46),(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4752 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1472,Z6070,Z1472,Z1472⟩,⟨(R Z2266 u60 60),(R Z7008 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3472,(R (R Z7765 u46 46) u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4869 u14 14) u78 78) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),Z6422,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,Z7179,Z2581,Z2581⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3787,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R (R Z4893 u14 14) u78 78),Z917,Z917⟩,⟨Z1773,(R Z6491 u64 64),Z1773,Z1773⟩,⟨Z2670,Z7238,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4011 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1120,Z5339,Z1120,Z1120⟩,⟨(R u102 Z1972 102),Z6736,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u57 Z2917 57),(R Z7551 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4386,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1313,(R Z5813 u120 120),Z1313,Z1313⟩,⟨Z2166,Z6905,Z2166,Z2166⟩,⟨(R u124 Z3291 124),(R Z7695 u116 116),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4793 u14 14) u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1509,(R Z6166 u64 64),Z1509,Z1509⟩,⟨Z2403,Z7089,Z2403,Z2403⟩,⟨Z3572,(R Z7795 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R Z4964 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,Z6558,Z1815,Z1815⟩,⟨(R u53 Z2732 53),(R Z7279 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R (R (R Z4033 u14 14) u78 78) u120 120),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u87 Z1165 87),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2010,(R Z6804 u116 116),Z2010,Z2010⟩,⟨(R u57 Z2954 57),(R Z7631 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4606 u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1344,(R Z5871 u120 120),Z1344,Z1344⟩,⟨Z2198,(R Z6928 u46 46),Z2198,Z2198⟩,⟨Z3373,Z7720,Z3373,Z3373⟩⟩,⟨⟨Z723,(R (R Z4815 u14 14) u78 78),Z723,Z723⟩,⟨(R u32 Z1554 32),Z6246,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2420,Z7122,Z2420,Z2420⟩,⟨Z3619,(R Z7836 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3879,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z5022 u112 112),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u68 Z1853 68),(R Z6622 u116 116),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),(R Z7382 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u87 Z323 87),Z4104,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u32 Z1196 32),Z5575,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2029,(R Z6835 u46 46),Z2029,Z2029⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7650 u116 116),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4736 u14 14) u78 78) u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1405 32),(R Z6014 u46 46),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2238 u123 123),(R Z6981 u64 64),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3424,(R Z7747 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R Z756 u80 80),(R (R (R Z4855 u14 14) u78 78) u120 120),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u32 Z1608 32),Z6374,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7157 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z3978 u14 14) u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1100,(R Z5052 u120 120),Z1100,Z1100⟩,⟨(R u102 Z1951 102),(R Z6682 u116 116),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u53 Z2817 53),Z7512,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4282 u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),(R Z5736 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),(R Z6873 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3211,(R Z7674 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4758 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1478,(R Z6086 u46 46),Z1478,Z1478⟩,⟨Z2272,(R Z7027 u46 46),Z2272,Z2272⟩,⟨Z3491,(R Z7772 u46 46),Z3491,Z3491⟩⟩,⟨⟨Z885,(R (R Z4874 u14 14) u78 78),Z885,Z885⟩,⟨(R u65 Z1703 65),Z6438,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7185,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R (R (R Z4899 u14 14) u78 78) u120 120),Z941,Z941⟩,⟨Z1788,Z6506,Z1788,Z1788⟩,⟨Z2679,Z7245,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4016 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1124,Z5407,Z1124,Z1124⟩,⟨(R u102 Z1976 102),Z6745,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u57 Z2922 57),(R (R Z7566 u64 64) u116 116),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z456,(R Z4406 u120 120),Z456,Z456⟩,⟨Z1319,(R Z5823 u109 109),Z1319,Z1319⟩,⟨Z2177,Z6909,Z2177,Z2177⟩,⟨Z3323,(R Z7701 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R u16 Z707 16),(R (R Z4798 u14 14) u78 78),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1518,Z6190,Z1518,Z1518⟩,⟨Z2407,Z7107,Z2407,Z2407⟩,⟨Z3585,(R Z7806 u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z35,Z3840,Z35,Z35⟩,⟨(R u4 Z990 4),(R Z4975 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),Z6574,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),(R (R Z7289 u46 46) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u102 Z270 102),(R (R Z4041 u14 14) u78 78),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R u87 Z1172 87),(R Z5498 u91 91),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2014,Z6819,Z2014,Z2014⟩,⟨(R u57 Z3011 57),Z7638,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z514,(R Z4642 u109 109),Z514,Z514⟩,⟨Z1358,Z5962,Z1358,Z1358⟩,⟨Z2212,Z6948,Z2212,Z2212⟩,⟨Z3382,(R (R Z7728 u46 46) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z744,(R (R (R Z4819 u14 14) u78 78) u112 112),Z744,Z744⟩,⟨(R u32 Z1560 32),Z6266,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2446,Z7128,Z2446,Z2446⟩,⟨Z3637,(R Z7841 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3883,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5030 u109 109),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z1865 u116 116),(R Z6638 u46 46),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2760 53),(R Z7392 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4134,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1205 u23 23),Z5586,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2038,Z6839,Z2038,Z2038⟩,⟨(R Z3180 u64 64),(R Z7656 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4742 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6030,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2243,Z6992,Z2243,Z2243⟩,⟨Z3430,(R Z7755 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R (R (R Z4860 u14 14) u78 78) u109 109),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z6390,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7164,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3988 u14 14) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1104,(R Z5081 u112 112),Z1104,Z1104⟩,⟨(R u102 Z1957 102),(R (R Z6698 u46 46) u64 64),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2844 117),(R Z7518 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z384 u80 80),Z4296,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u121 Z1280 121),(R Z5748 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),(R Z6882 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3233 u64 64),(R Z7681 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z618,(R (R Z4762 u14 14) u78 78),Z618,Z618⟩,⟨Z1490,Z6114,Z1490,Z1490⟩,⟨(R u124 Z2284 124),(R (R Z7036 u64 64) u116 116),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3501,(R Z7783 u46 46),Z3501,Z3501⟩⟩,⟨⟨Z895,(R (R (R Z4878 u14 14) u78 78) u109 109),Z895,Z895⟩,⟨(R Z1734 u38 38),Z6453,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2613,Z7205,Z2613,Z2613⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z956 87),(R Z4914 u112 112),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1796,(R Z6526 u116 116),Z1796,Z1796⟩,⟨(R u53 Z2722 53),Z7254,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4022 u14 14) u78 78) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1128,(R (R Z5424 u91 91) u112 112),Z1128,Z1128⟩,⟨Z1986,(R Z6763 u64 64),Z1986,Z1986⟩,⟨(R u57 Z2929 57),(R Z7577 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4522 u109 109),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1326,(R (R Z5839 u112 112) u120 120),Z1326,Z1326⟩,⟨(R Z2186 u122 122),Z6914,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3341,Z7706,Z3341,Z3341⟩⟩,⟨⟨(R u16 Z711 16),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1535,Z6210,Z1535,Z1535⟩,⟨Z2411,Z7112,Z2411,Z2411⟩,⟨Z3593,(R Z7816 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3866,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),Z5003,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),Z6590,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2742 117),(R Z7331 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z303,(R (R Z4045 u14 14) u78 78),Z303,Z303⟩,⟨(R u87 Z1177 87),(R Z5538 u120 120),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2021,Z6824,Z2021,Z2021⟩,⟨(R u57 Z3015 57),(R Z7642 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z520,(R Z4678 u120 120),Z520,Z520⟩,⟨Z1364,Z5982,Z1364,Z1364⟩,⟨Z2219,Z6964,Z2219,Z2219⟩,⟨Z3390,(R (R Z7732 u64 64) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z748,(R (R Z4824 u14 14) u78 78),Z748,Z748⟩,⟨Z1569,Z6282,Z1569,Z1569⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z7135 u116 116),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3644,(R (R Z7845 u46 46) u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3930,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),(R Z5036 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1887 53),Z6654,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2786 117),(R Z7396 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4174 u120 120),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1235,(R Z5718 u112 112),Z1235,Z1235⟩,⟨(R Z2053 u38 38),Z6848,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3198,Z7660,Z3198,Z3198⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4746 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1464,Z6050,Z1464,Z1464⟩,⟨Z2255,(R Z7000 u64 64),Z2255,Z2255⟩,⟨Z3446,(R Z7759 u46 46),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4864 u14 14) u78 78) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6406,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2574,(R Z7171 u64 64),Z2574,Z2574⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z3994 u14 14) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1110,Z5114,Z1110,Z1110⟩,⟨(R u102 Z1964 102),(R (R Z6710 u64 64) u116 116),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7527 u46 46),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4334 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1299,(R Z5784 u120 120),Z1299,Z1299⟩,⟨Z2140,Z6890,Z2140,Z2140⟩,⟨Z3245,(R Z7685 u116 116),Z3245,Z3245⟩⟩,⟨⟨(R Z622 u14 14),(R (R Z4767 u14 14) u78 78),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R Z1498 u125 125),Z6130,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2318 u46 46),(R Z7049 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3528,(R Z7787 u46 46),Z3528,Z3528⟩⟩,⟨⟨Z903,(R (R (R Z4883 u14 14) u78 78) u112 112),Z903,Z903⟩,⟨(R u102 Z1743 102),Z6466,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2635,Z7220,Z2635,Z2635⟩,Z3761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37686 ok37686)
