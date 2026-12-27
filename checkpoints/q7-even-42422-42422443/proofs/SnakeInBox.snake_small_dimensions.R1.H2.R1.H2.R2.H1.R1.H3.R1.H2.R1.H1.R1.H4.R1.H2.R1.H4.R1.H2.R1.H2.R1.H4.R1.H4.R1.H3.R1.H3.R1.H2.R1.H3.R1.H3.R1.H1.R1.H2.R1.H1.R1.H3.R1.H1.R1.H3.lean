import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s27362 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144031962157006934) (lf 90117) (lf 90117)) (node (lf 26941055082509) (lf 1135033558256894036) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426865737) (lf 828744798835245078) (lf 66526426865737) (lf 66526426865737)) (lf 136905775325369)) (node (node (lf 1006739467) (lf 9298140892434703007788) (lf 1006739467) (lf 1006739467)) (node (lf 9002839869819446395028) (lf 16845684774) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140202833862875) (lf 972878680487821344) (lf 140202833862875) (lf 140202833862875)) (lf 3178785)) (node (node (lf 83573018345606) (lf 102260219002934) (lf 83573018345606) (lf 83573018345606)) (node (lf 4765294659) (lf 6789077437138304417806) (lf 4765294659) (lf 4765294659)) (node (lf 13282160193960348811304) (lf 7674728336952530599984) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375457)) (node (node (lf 6509830161) (lf 9298140900131284402234) (lf 6509830161) (lf 6509830161)) (node (lf 7583965201) (lf 82473304375316) (lf 7583965201) (lf 7583965201)) (node (lf 13577312605488510992464) (lf 127557308317776) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 12080685108))) (node (node (node (lf 1335435) (lf 1135043453861691399) (lf 1335435) (lf 1335435)) (node (lf 1062946280693858444) (lf 9371954913417183887446) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9150593986187843141784) (lf 107762206408726) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 2089211)) (node (node (lf 11611021453) (lf 1008905279020384308) (lf 11611021453) (lf 11611021453)) (node (lf 11511308765289616048152) (lf 14496325720) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332555800609) (lf 13153894432) (lf 53332555800609) (lf 53332555800609)) (lf 3424565)) (node (node (lf 10268893333) (lf 123151745450038) (lf 10268893333) (lf 10268893333)) (node (lf 127008023060679) (lf 8191048001141289992206) (lf 127008023060679) (lf 127008023060679)) (node (lf 909421) (lf 8117540271112959230008) (lf 909421) (lf 909421)) (lf 3375473)) (node (node (lf 11611185315) (lf 15435874388) (lf 11611185315) (lf 11611185315)) (node (lf 14430134467) (lf 8117396136133673811988) (lf 14430134467) (lf 14430134467)) (lf 974947) (lf 119855693643830))) (node (node (node (lf 188423) (lf 1035922479140749356) (lf 188423) (lf 188423)) (node (lf 132503030833321) (lf 9298239996915272777818) (lf 132503030833321) (lf 132503030833321)) (node (lf 9224371956933029675162) (lf 936833390257373210) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 14093884496544902398014)) (node (node (lf 3288604689) (lf 131953475846196) (lf 3288604689) (lf 3288604689)) (node (lf 1126004372998078634) (lf 675616912067182604) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 843875) (lf 101166076067876) (lf 843875) (lf 843875)) (lf 3195197)) (node (node (lf 120409073868939) (lf 1080987063388209206) (lf 120409073868939) (lf 120409073868939)) (node (lf 7047159881) (lf 91268994875406) (lf 7047159881) (lf 7047159881)) (node (lf 2056431) (lf 13959299132) (lf 2056431) (lf 2056431)) (lf 3506553)) (node (node (lf 2751782949) (lf 138553095848026) (lf 2751782949) (lf 2751782949)) (node (lf 1761367) (lf 8191345242015231868948) (lf 1761367) (lf 1761367)) (lf 1126035163149123762) (lf 14362386518))) (node (node (node (lf 1187975) (lf 139649520484396) (lf 1187975) (lf 1187975)) (node (lf 837768498751226002) (lf 9372081028500401651824) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 15101305051) (lf 104463939911706) (lf 15101305051) (lf 15101305051)) (lf 3178761)) (node (node (lf 10403111059) (lf 9371909858729212428340) (lf 10403111059) (lf 10403111059)) (node (lf 516155) (lf 9395732492) (lf 516155) (lf 516155)) (node (lf 57731273252903) (lf 11140562982) (lf 57731273252903) (lf 57731273252903)) (lf 3424597)) (node (node (lf 4228128791) (lf 138550948364346) (lf 4228128791) (lf 4228128791)) (node (lf 119860392116362) (lf 108861181181966) (lf 119860392116362) (lf 119860392116362)) (node (lf 2072813) (lf 8560226106682844512324) (lf 2072813) (lf 2072813)) (lf 3539327)) (node (node (lf 12416589993) (lf 139654889193596) (lf 12416589993) (lf 12416589993)) (node (lf 118211661586583) (lf 828744798566613014) (lf 118211661586583) (lf 118211661586583)) (lf 7986798647) (lf 17046757502)))) (node (node (node (node (lf 286731) (lf 1117012563415990362) (lf 286731) (lf 286731)) (node (lf 90673421238059478307651620) (lf 1144046255204073556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 103972048106303450790821912) (lf 972859988790181910) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 136904835801273)) (node (node (lf 10403029131) (lf 9298167914032467279916) (lf 10403029131) (lf 10403029131)) (node (lf 31339772698647) (lf 12348842040) (lf 31339772698647) (lf 31339772698647)) (node (lf 1144037465621479638) (lf 107756703416352) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3195173)) (node (node (lf 117657878806662) (lf 1135009369000722486) (lf 117657878806662) (lf 117657878806662)) (node (lf 13624729795) (lf 7305586271203111387150) (lf 13624729795) (lf 13624729795)) (node (lf 16712016103) (lf 118759067680816) (lf 16712016103) (lf 16712016103)) (lf 3359079)) (node (node (lf 11208532131) (lf 9298167921729048674362) (lf 11208532131) (lf 11208532131)) (node (lf 131956429430984) (lf 882786895388737556) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192074449) (lf 127557845188696) (lf 132507192074449) (lf 132507192074449)) (lf 1008905281637974068))) (node (node (node (lf 1597603) (lf 6862999537914772619308) (lf 1597603) (lf 1597603)) (node (lf 4228259855) (lf 9298239994716249522262) (lf 4228259855) (lf 4228259855)) (node (lf 104576584825608357357961290) (lf 8117540252421261557782) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1711436586065690716)) (node (node (lf 79174434898054) (lf 1144013269854765108) (lf 79174434898054) (lf 79174434898054)) (node (lf 16711622825) (lf 14898978910) (lf 16711622825) (lf 16711622825)) (node (lf 12986944728738600452128) (lf 999913472794427424) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3473719)) (node (node (lf 14563877013) (lf 139646433132598) (lf 14563877013) (lf 14563877013)) (node (lf 8486466154191170060422) (lf 78069352366094) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909411) (lf 122058139484216) (lf 909411) (lf 909411)) (lf 3482023)) (node (node (lf 12148121765) (lf 17046683732) (lf 12148121765) (lf 12148121765)) (node (lf 981902380672499858) (lf 990873288056471572) (lf 981902380672499858) (lf 981902380672499858)) (lf 811059) (lf 138547391594550))) (node (node (node (lf 1237127) (lf 837764094328520748) (lf 1237127) (lf 1237127)) (node (lf 16174686377) (lf 9372081016405773746266) (lf 16174686377) (lf 16174686377)) (node (lf 1810525) (lf 1044919782924877850) (lf 1810525) (lf 1810525)) (lf 140204310257855)) (node (node (lf 14026940559) (lf 963869282075836468) (lf 14026940559) (lf 14026940559)) (node (lf 9224227823600260169882) (lf 84671790792716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906709701) (lf 8117450188125295378468) (lf 15906709701) (lf 15906709701)) (lf 3547567)) (node (node (lf 14832328845) (lf 1135033558256894006) (lf 14832328845) (lf 14832328845)) (node (lf 15638012103) (lf 8191183109130111352846) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 14764703804) (lf 1663147) (lf 1663147)) (lf 3391869)) (node (node (lf 3825541157) (lf 136354475212896) (lf 3825541157) (lf 3825541157)) (node (lf 103367511432038939215151126) (lf 693636808134836246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2072821) (lf 15033475168))) (node (node (node (lf 1187973) (lf 1080958476085788716) (lf 1187973) (lf 1187973)) (node (lf 31339638464533) (lf 9530269710) (lf 31339638464533) (lf 31339638464533)) (node (lf 1826911) (lf 8191345245313766752282) (lf 1826911) (lf 1826911)) (lf 3293449)) (node (node (lf 14161240211) (lf 9298140896832749518900) (lf 14161240211) (lf 14161240211)) (node (lf 8523341879) (lf 118756651761676) (lf 8523341879) (lf 8523341879)) (node (lf 131407277777063) (lf 8191291208715307974694) (lf 131407277777063) (lf 131407277777063)) (lf 3539287)) (node (node (lf 6375858209) (lf 1008908577555513402) (lf 6375858209) (lf 6375858209)) (node (lf 6241787973) (lf 8191327224318187470862) (lf 6241787973) (lf 6241787973)) (node (lf 7584211047) (lf 120959433146436) (lf 7584211047) (lf 7584211047)) (lf 11543814188)) (node (node (lf 368683) (lf 1135024762163740756) (lf 368683) (lf 368683)) (node (lf 9076798002144061571270) (lf 936831191234117654) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16712130775) (lf 126452897726548)))) (node (node (node (node (lf 1204357) (lf 1117019160351539302) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 8265123247394833252438) (lf 97318390292621) (lf 97318390292621)) (node (lf 136903762043081) (lf 7305766419586253045782) (lf 136903762043081) (lf 136903762043081)) (lf 9187586568371679461560)) (node (node (lf 11476787339) (lf 9371981911925203976236) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 972881979761164350) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843297) (lf 491552) (lf 1843297) (lf 1843297)) (lf 3309863)) (node (node (lf 3825410071) (lf 14630469686) (lf 3825410071) (lf 3825410071)) (node (lf 1613893) (lf 8191029986742780477454) (lf 1613893) (lf 1613893)) (node (lf 16712081641) (lf 972878680487854136) (lf 16712081641) (lf 16712081641)) (lf 3539303)) (node (node (lf 12013854883) (lf 9298239979323086733370) (lf 12013854883) (lf 12013854883)) (node (lf 1080987069898621072) (lf 999880487445200916) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 132507057856689) (lf 1135006071070359604))) (node (node (node (lf 303109) (lf 8264952087519248678956) (lf 303109) (lf 303109)) (node (lf 11142328850567661928462) (lf 9372081014206750490710) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 104576584825607806998102042) (lf 120956346138646) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1711436585126035516)) (node (node (lf 1187857) (lf 8264979113515059462196) (lf 1187857) (lf 1187857)) (node (lf 33539064422427) (lf 639588115048153100) (lf 33539064422427) (lf 33539064422427)) (node (lf 123710025179345) (lf 14496235552) (lf 123710025179345) (lf 123710025179345)) (lf 3277113)) (node (node (lf 6107127819) (lf 1135024762163740726) (lf 6107127819) (lf 6107127819)) (node (lf 5436416071) (lf 972855590743441422) (lf 5436416071) (lf 5436416071)) (node (lf 811083) (lf 999903577189630012) (lf 811083) (lf 811083)) (lf 3473779)) (node (node (lf 6912663591) (lf 131955757547606) (lf 6912663591) (lf 6912663591)) (node (lf 51133264076869) (lf 108861583835156) (lf 51133264076869) (lf 51133264076869)) (lf 2056437) (lf 139646432886791))) (node (node (node (lf 598023) (lf 9371783753541599313964) (lf 598023) (lf 598023)) (node (lf 3691421747) (lf 9298240000213807661152) (lf 3691421747) (lf 3691421747)) (node (lf 6241869909) (lf 8191147086930162090010) (lf 6241869909) (lf 6241869909)) (lf 1148555360443547838)) (node (node (lf 936845489248256140) (lf 1080962874132299828) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 68723570810925) (lf 999876089398689804) (lf 68723570810925) (lf 68723570810925)) (node (lf 15637979301) (lf 6789194543922755797030) (lf 15637979301) (lf 15637979301)) (lf 3227975)) (node (node (lf 14765211796) (lf 1144052852273938486) (lf 14765211796) (lf 14765211796)) (node (lf 14564335817) (lf 999877188910546958) (lf 14564335817) (lf 14564335817)) (node (lf 925805) (lf 108864402407486) (lf 925805) (lf 925805)) (lf 3506557)) (node (node (lf 7046897705) (lf 136354877866086) (lf 7046897705) (lf 7046897705)) (node (lf 119311441748167) (lf 7231817313704694988822) (lf 119311441748167) (lf 119311441748167)) (lf 8523817079) (lf 16107217008))) (node (node (node (lf 1253521) (lf 8043744281021662281772) (lf 1253521) (lf 1253521)) (node (lf 101716973740197) (lf 990874388038123542) (lf 101716973740197) (lf 101716973740197)) (node (lf 69825498701911) (lf 127553684439066) (lf 69825498701911) (lf 69825498701911)) (lf 3293453)) (node (node (lf 10182981059645284720644) (lf 9298167918430513791028) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 17047216314) (lf 5534689832924518449166) (lf 17047216314) (lf 17047216314)) (node (lf 1108016365787996326) (lf 8191345251910836518950) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3293529)) (node (node (lf 4228079631) (lf 1144016568389894202) (lf 4228079631) (lf 4228079631)) (node (lf 12249124504285802479684) (lf 8560289127390813863950) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 909415) (lf 122059079008326) (lf 909415) (lf 909415)) (lf 1035922481221517356)) (node (node (lf 12550774955) (lf 1080983764853276756) (lf 12550774955) (lf 12550774955)) (node (lf 9076798002144061472918) (lf 1044917583901622294) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2039929) (lf 138546787287045)))) (node (node (node (node (lf 1204359) (lf 1144046255673950320) (lf 1204359) (lf 1204359)) (node (lf 792728653582860428) (lf 9371927891819419615318) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1117015867454570696) (lf 8191210135125922136086) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1040507)) (node (node (lf 7453250302387237781643) (lf 9372080991117006307372) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279136297) (lf 16845946950) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332690018385) (lf 12751192096) (lf 53332690018385) (lf 53332690018385)) (lf 3440943)) (node (node (lf 5972893717) (lf 16912449590) (lf 5972893717) (lf 5972893717)) (node (lf 1630279) (lf 7010456380421731205134) (lf 1630279) (lf 1630279)) (node (lf 16712016041) (lf 108863999754296) (lf 16712016041) (lf 16712016041)) (lf 3391851)) (node (node (lf 10773096719422698307588) (lf 9372080998813587701818) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5704933443) (lf 91269397528596) (lf 5704933443) (lf 5704933443)) (lf 1085498367919587504) (lf 102263641554998))) (node (node (node (lf 1351813) (lf 11543167020) (lf 1351813) (lf 1351813)) (node (lf 7583703081) (lf 9371954915616207143002) (lf 7583703081) (lf 7583703081)) (node (lf 121510733439131) (lf 792718200034033690) (lf 121510733439131) (lf 121510733439131)) (lf 139105000063196)) (node (node (lf 5435957263) (lf 12080283700) (lf 5435957263) (lf 5435957263)) (node (lf 94905178115550791936065562) (lf 78074720927756) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709958095064) (lf 14898937888) (lf 123709958095064) (lf 123709958095064)) (lf 3440955)) (node (node (lf 12550627467) (lf 1117012562409111606) (lf 12550627467) (lf 12550627467)) (node (lf 5973286981) (lf 9529720846) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 990899676335603772) (lf 1958125) (lf 1958125)) (lf 3375481)) (node (node (lf 1035920284480454790) (lf 123159932829786) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12544200349672429731908) (lf 114359142055956) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 2023635) (lf 1035930177937129530))) (node (node (node (lf 598041) (lf 123156845821996) (lf 598041) (lf 598041)) (node (lf 12148170915) (lf 9372026979807314968678) (lf 12148170915) (lf 12148170915)) (node (lf 68725987057749) (lf 999883785980313626) (lf 68725987057749) (lf 68725987057749)) (lf 3416479)) (node (node (lf 10134659219) (lf 8265105214304626065460) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 91268860657676) (lf 1564735) (lf 1564735)) (node (lf 129757942939812) (lf 8560118003799113007142) (lf 129757942939812) (lf 129757942939812)) (lf 3457357)) (node (node (lf 2214813711) (lf 123157785346106) (lf 2214813711) (lf 2214813711)) (node (lf 745547) (lf 8191210130727875624974) (lf 745547) (lf 745547)) (node (lf 892973) (lf 120959030493246) (lf 892973) (lf 892973)) (lf 3408255)) (node (node (lf 15637749927) (lf 138554572243056) (lf 15637749927) (lf 15637749927)) (node (lf 135804250415303) (lf 8191048005539336503318) (lf 135804250415303) (lf 135804250415303)) (lf 8523800679) (lf 16644104312))) (node (node (node (lf 1646745) (lf 9371909854331165917228) (lf 1646745) (lf 1646745)) (node (lf 134702591025301) (lf 96763667415072) (lf 134702591025301) (lf 134702591025301)) (node (lf 6376087639) (lf 999895880608120864) (lf 6376087639) (lf 6376087639)) (lf 3277077)) (node (node (lf 1237015) (lf 9298239976024551850036) (lf 1237015) (lf 1237015)) (node (lf 1556664) (lf 8191020979543525720078) (lf 1556664) (lf 1556664)) (node (lf 66528037642343) (lf 8560118009296671146032) (lf 66528037642343) (lf 66528037642343)) (lf 3473755)) (node (node (lf 6375530511) (lf 9298122885732774887482) (lf 6375530511) (lf 6375530511)) (node (lf 1712209) (lf 675621310113693716) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 118761215164496) (lf 17114718439) (lf 17114718439)) (lf 1135001673158066220)) (node (node (lf 837764100167843978) (lf 1080987063388209236) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 66526426882133) (lf 91269531746326) (lf 66526426882133) (lf 66526426882133)) (lf 1693419988264353848) (lf 1035945568885194759))))) (node (node (node (node (node (lf 548869) (lf 1008926172358901850) (lf 548869) (lf 548869)) (node (lf 33538393350157) (lf 1144040757645852756) (lf 33538393350157) (lf 33538393350157)) (node (lf 66526426865689) (lf 8191183113528157863958) (lf 66526426865689) (lf 66526426865689)) (lf 136905641238745)) (node (node (lf 1812045835) (lf 9371927868729675431980) (lf 1812045835) (lf 1812045835)) (node (lf 1098977826827436180) (lf 96763667513392) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 140202833862871) (lf 999900278654697504) (lf 140202833862871) (lf 140202833862871)) (lf 3211553)) (node (node (lf 963853893275631750) (lf 963872580610506806) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13356277955) (lf 675618013457858574) (lf 13356277955) (lf 13356277955)) (node (lf 108807751488355205487591464) (lf 107763951239216) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3408225)) (node (node (lf 1297089471455625232) (lf 9371927876426256826426) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12396716473473078722576) (lf 693635708623208468) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13577312605488510992432) (lf 8191345279398627213400) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 12080701492))) (node (node (node (lf 1597579) (lf 1144050653250650119) (lf 1597579) (lf 1597579)) (node (lf 3288686631) (lf 8855473100950141190230) (lf 3288686631) (lf 3288686631)) (node (lf 1117015867454455960) (lf 108861718052886) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 2056411)) (node (node (lf 774698310208405636) (lf 1035926877187260468) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12416622761) (lf 16846094424) (lf 12416622761) (lf 12416622761)) (node (lf 53332555735073) (lf 13288128544) (lf 53332555735073) (lf 53332555735073)) (lf 3359031)) (node (node (lf 12416393367) (lf 131948912214070) (lf 12416393367) (lf 12416393367)) (node (lf 127008023044291) (lf 84671925010446) (lf 127008023044291) (lf 127008023044291)) (node (lf 893027) (lf 8191327247407931654200) (lf 893027) (lf 893027)) (lf 3408241)) (node (node (lf 12148056227) (lf 16107044948) (lf 12148056227) (lf 12148056227)) (node (lf 14430134419) (lf 101165002326036) (lf 14430134419) (lf 14430134419)) (lf 974931) (lf 123154228576310))) (node (node (node (lf 319495) (lf 1116987273641377836) (lf 319495) (lf 319495)) (node (lf 11879686289) (lf 9372026973210245202010) (lf 11879686289) (lf 11879686289)) (node (lf 9224371956933029609626) (lf 972862187813208090) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 14093884496544365527102)) (node (node (lf 5436088337) (lf 136351522422836) (lf 5436088337) (lf 5436088337)) (node (lf 1126004372998078618) (lf 7010438364923710062604) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 811075) (lf 11006345252) (lf 811075) (lf 811075)) (lf 3244349)) (node (node (lf 981886983751221386) (lf 1135030259721961526) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13490512069) (lf 96766553096206) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 990910671452045372) (lf 1958091) (lf 1958091)) (lf 3187075)) (node (node (lf 3288670247) (lf 139652607492186) (lf 3288670247) (lf 3288670247)) (node (lf 48934106488855) (lf 120956211920916) (lf 48934106488855) (lf 48934106488855)) (lf 16980582645) (lf 14362402902))) (node (node (node (lf 1253511) (lf 963864884029325356) (lf 1253511) (lf 1253511)) (node (lf 1482805) (lf 9372081032898448162936) (lf 1482805) (lf 1482805)) (node (lf 16980353243) (lf 8191291202118238208026) (lf 16980353243) (lf 16980353243)) (lf 3211529)) (node (node (lf 12013723795) (lf 8265123228703135580212) (lf 12013723795) (lf 12013723795)) (node (lf 8523341883) (lf 104463000387596) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 7969849215037097885734) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408215)) (node (node (lf 6375612439) (lf 139650460008506) (lf 6375612439) (lf 6375612439)) (node (lf 6241787979) (lf 7969930266636251168782) (lf 6241787979) (lf 6241787979)) (node (lf 1941677) (lf 114362363281476) (lf 1941677) (lf 1941677)) (lf 810742499852582956)) (node (node (lf 15637815465) (lf 981902372551442516) (lf 15637815465) (lf 15637815465)) (node (lf 122609976533143) (lf 82467398877206) (lf 122609976533143) (lf 122609976533143)) (lf 7986667575) (lf 119855693643860)))) (node (node (node (node (lf 548883) (lf 1080987064797626464) (lf 548883) (lf 548883)) (node (lf 90673421184014633310388236) (lf 1135043453861691476) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 123709622509769) (lf 990874387568099350) (lf 123709622509769) (lf 123709622509769)) (lf 1121531563521933528)) (node (node (lf 11476770955) (lf 9371954890327439704108) (lf 11476770955) (lf 11476770955)) (node (lf 65424767508519) (lf 16845832248) (lf 65424767508519) (lf 65424767508519)) (node (lf 139653010940122) (lf 114354578489376) (lf 139653010940122) (lf 139653010940122)) (lf 3227941)) (node (node (lf 1253401) (lf 1144016568389681206) (lf 1253401) (lf 1253401)) (node (lf 14161600707) (lf 7674521152677973508110) (lf 14161600707) (lf 14161600707)) (node (lf 15638257833) (lf 8191345257408394657840) (lf 15638257833) (lf 15638257833)) (lf 3408231)) (node (node (lf 11476967587) (lf 9371954898024021098554) (lf 11476967587) (lf 11476967587)) (node (lf 123159329702032) (lf 936830091722489876) (lf 123159329702032) (lf 123159329702032)) (node (lf 132507192074417) (lf 122060555403356) (lf 132507192074417) (lf 132507192074417)) (lf 1035926879402246196))) (node (node (node (lf 7158066364012550996100) (lf 98967589650476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228177935) (lf 9372026971011221946454) (lf 4228177935) (lf 4228177935)) (node (lf 104576584825608357357961242) (lf 8191327228716233981974) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1711436586065690684)) (node (node (lf 79174434898054) (lf 102266661453876) (lf 79174434898054) (lf 79174434898054)) (node (lf 16711622809) (lf 16846143582) (lf 16711622809) (lf 16711622809)) (node (lf 12986944727638820388896) (lf 13959299104) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3522871)) (node (node (lf 14564139161) (lf 981902372551442486) (lf 14564139161) (lf 14564139161)) (node (lf 1035945575462789254) (lf 855761998686978062) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1007727) (lf 127555697705016) (lf 1007727) (lf 1007727)) (lf 3359091)) (node (node (lf 6641602578041397330052) (lf 119861129461846) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 51133264076883) (lf 9932603412) (lf 51133264076883) (lf 51133264076883)) (lf 679987) (lf 138546787041287))) (node (node (node (lf 1368199) (lf 7896044227642150830124) (lf 1368199) (lf 1368199)) (node (lf 16174686353) (lf 8855473106447699329120) (lf 16174686353) (lf 16174686353)) (node (lf 53332555817045) (lf 10335027226) (lf 53332555817045) (lf 53332555817045)) (lf 140203773386943)) (node (node (lf 11879456909) (lf 981883680853753908) (lf 11879456909) (lf 11879456909)) (node (lf 33539064504365) (lf 76969840738316) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906709669) (lf 8117540260117842952228) (lf 15906709669) (lf 15906709669)) (lf 3195205)) (node (node (lf 14832279693) (lf 1144046255204073526) (lf 14832279693) (lf 14832279693)) (node (lf 14027399365) (lf 101164599672846) (lf 14027399365) (lf 14027399365)) (node (lf 1126030764565676202) (lf 14898937916) (lf 1126030764565676202) (lf 1126030764565676202)) (lf 3416479)) (node (node (lf 7046766629) (lf 138553498501216) (lf 7046766629) (lf 7046766629)) (node (lf 103367511405016791359471638) (lf 6493947550754970746902) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16980549813) (lf 15033491552))) (node (node (node (lf 1253509) (lf 1116987273641623596) (lf 1253509) (lf 1253509)) (node (lf 33538661720085) (lf 16845488142) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332690034775) (lf 120956614574106) (lf 53332690034775) (lf 53332690034775)) (lf 3195149)) (node (node (lf 1220629) (lf 9371927873127721943092) (lf 1220629) (lf 1220629)) (node (lf 8523341879) (lf 8191345237617185357836) (lf 8523341879) (lf 8523341879)) (node (lf 128108608413863) (lf 114360350015526) (lf 128108608413863) (lf 128108608413863)) (lf 3211609)) (node (node (lf 1812127759) (lf 1080966172667183162) (lf 1812127759) (lf 1812127759)) (node (lf 5436383245) (lf 118756785979406) (lf 5436383245) (lf 5436383245)) (node (lf 8523751535) (lf 127556503011396) (lf 8523751535) (lf 8523751535)) (lf 11543830572)) (node (node (lf 3959791659) (lf 1144031961552699476) (lf 3959791659) (lf 3959791659)) (node (lf 8191327264458147414166) (lf 972859988789952534) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114783975) (lf 131950321729620)))) (node (node (node (node (lf 1335429) (lf 1117019160485757030) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 8486484176279750525014) (lf 97318390243469) (lf 97318390243469)) (node (lf 136903762043033) (lf 7674701301061115166742) (lf 136903762043033) (lf 136903762043033)) (lf 1121531562716496056)) (node (node (lf 13624270987) (lf 9372026947921477763116) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730988573316399126) (lf 990896378270679102) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332690051161) (lf 972881979022753824) (lf 53332690051161) (lf 53332690051161)) (lf 3457325)) (node (node (lf 5972893719) (lf 15033172022) (lf 5972893719) (lf 5972893719)) (node (lf 11953868501719538221060) (lf 8559964868217642598414) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175145161) (lf 12348522552) (lf 16175145161) (lf 16175145161)) (lf 3228009)) (node (node (lf 801734203301724323) (lf 9372026955618059157562) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1080987069898621072) (lf 9932374036) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 132507057660081) (lf 1135006070465789959))) (node (node (node (lf 565253) (lf 9150395803058917769260) (lf 565253) (lf 565253)) (node (lf 11142328850567259275278) (lf 8486511200076538052698) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 122610379350227) (lf 8560289131788860375062) (lf 122610379350227) (lf 122610379350227)) (lf 1139548161054703836)) (node (node (lf 1140973581) (lf 8855274923874838855732) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124558541550665770) (lf 7010402336126691033100) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890961617) (lf 999920069864292384) (lf 123709890961617) (lf 123709890961617)) (lf 3309881)) (node (node (lf 6107389979) (lf 1144031961552699446) (lf 6107389979) (lf 6107389979)) (node (lf 5973286983) (lf 990869989521358862) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 12751192124) (lf 811051) (lf 811051)) (lf 3506547)) (node (node (lf 88859811120682653817520134) (lf 136353804124246) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51133264076821) (lf 7969930269934786052116) (lf 51133264076821) (lf 51133264076821)) (lf 2007251) (lf 12483338298))) (node (node (node (lf 335889) (lf 11543412780) (lf 335889) (lf 335889)) (node (lf 3959857203) (lf 9372063005305799114848) (lf 3959857203) (lf 3959857203)) (node (lf 68725718605909) (lf 96767358402586) (lf 68725718605909) (lf 68725718605909)) (lf 1148555359906676926)) (node (node (lf 1543675923) (lf 1135006070466052148) (lf 1543675923) (lf 1543675923)) (node (lf 1423171021246464044) (lf 9395503116) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 16443285669) (lf 8560081975002093977638) (lf 16443285669) (lf 16443285669)) (lf 3260743)) (node (node (lf 14765211788) (lf 12482936890) (lf 14765211788) (lf 14765211788)) (node (lf 15638077641) (lf 9529950222) (lf 15638077641) (lf 15638077641)) (node (lf 7584194605) (lf 114361960628286) (lf 7584194605) (lf 7584194605)) (lf 3539325)) (node (node (lf 11342766245) (lf 138553901154406) (lf 11342766245) (lf 11342766245)) (node (lf 122610110881991) (lf 7674539171474529533974) (lf 122610110881991) (lf 122610110881991)) (lf 8121147495) (lf 16107233392))) (node (node (node (lf 1384593) (lf 8265105209906579554348) (lf 1384593) (lf 1384593)) (node (lf 101716973740181) (lf 10067140630) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510338135) (lf 11006148640) (lf 6510338135) (lf 6510338135)) (lf 3178773)) (node (node (lf 12147925139) (lf 9371954894725486215220) (lf 12147925139) (lf 12147925139)) (node (lf 12819308721) (lf 5682263785514463297550) (lf 12819308721) (lf 12819308721)) (node (lf 1108013067185733798) (lf 120957419880486) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3359067)) (node (node (lf 6375563279) (lf 8265105217603160948794) (lf 6375563279) (lf 6375563279)) (node (lf 12249052440094292082700) (lf 122055320911886) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1040495) (lf 8117540284307098763344) (lf 1040495) (lf 1040495)) (lf 1035922481355735084)) (node (node (lf 11611234443) (lf 1117012562409111636) (lf 11611234443) (lf 11611234443)) (node (lf 9076798001593970114710) (lf 10066591766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 66527500640313) (lf 138547391594580)))) (node (node (node (node (lf 1335431) (lf 1144046255808168048) (lf 1335431) (lf 1335431)) (node (lf 1062946280693907620) (lf 8486511197877514797142) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1008925627905540248) (lf 8560145016600784257046) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1007707)) (node (node (lf 1155085) (lf 12080037940) (lf 1155085) (lf 1155085)) (node (lf 66524279136281) (lf 972891875365814352) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332690018337) (lf 972885277557686304) (lf 53332690018337) (lf 53332690018337)) (lf 3457327)) (node (node (lf 3825475609) (lf 17046683702) (lf 3825475609) (lf 3825475609)) (node (lf 12027664485213765386246) (lf 7231817309306648477710) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136905372803273) (lf 7969930289725995352120) (lf 136905372803273) (lf 136905372803273)) (lf 3457387)) (node (node (lf 10773132748219717271556) (lf 14362001492) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6107619411) (lf 96766955749396) (lf 6107619411) (lf 6107619411)) (lf 1085498367919390896) (lf 1089590))) (node (node (node (lf 1613957) (lf 94563637575724) (lf 1613957) (lf 1613957)) (node (lf 7583703057) (lf 8855473103149164445786) (lf 7583703057) (lf 7583703057)) (node (lf 122610245066907) (lf 84666422132762) (lf 122610245066907) (lf 122610245066907)) (lf 2089087)) (node (node (lf 2214731789) (lf 117659824472116) (lf 2214731789) (lf 2214731789)) (node (lf 94905178124557991190806554) (lf 7231790286609372577804) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709958095056) (lf 15570108448) (lf 123709958095056) (lf 123709958095056)) (lf 3473723)) (node (node (lf 14698111115) (lf 1135026961187029046) (lf 14698111115) (lf 14698111115)) (node (lf 7047028805) (lf 90169483231246) (lf 7047028805) (lf 7047028805)) (node (lf 2056429) (lf 13153894460) (lf 2056429) (lf 2056429)) (lf 3408249)) (node (node (lf 126455112851590) (lf 126458467762266) (lf 126455112851590) (lf 126455112851590)) (node (lf 12544200349672429731860) (lf 8117540251321749930004) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 2023603) (lf 1080966174076698682))) (node (node (node (lf 598057) (lf 131952938975276) (lf 598057) (lf 598057)) (node (lf 12148170899) (lf 9298276032309361573990) (lf 12148170899) (lf 12148170899)) (node (lf 8389402717) (lf 10335256602) (lf 8389402717) (lf 8389402717)) (lf 3514795)) (node (node (lf 10403094675) (lf 8486466143189543338036) (lf 10403094675) (lf 10403094675)) (node (lf 4228341815) (lf 7674638245168773726220) (lf 4228341815) (lf 4228341815)) (node (lf 134155989450916) (lf 101166210285606) (lf 134155989450916) (lf 134155989450916)) (lf 3244369)) (node (node (lf 4228128795) (lf 126456320278586) (lf 4228128795) (lf 4228128795)) (node (lf 6107521091) (lf 104463134605326) (lf 6107521091) (lf 6107521091)) (node (lf 1974509) (lf 122058542137406) (lf 1974509) (lf 1974509)) (lf 3441023)) (node (node (lf 11879653541) (lf 139654083887216) (lf 11879653541) (lf 11879653541)) (node (lf 119311441649815) (lf 8559982887014198624278) (lf 119311441649815) (lf 119311441649815)) (lf 8523800663) (lf 16912523388))) (node (node (node (lf 1646761) (lf 8265123224305089069100) (lf 1646761) (lf 1646761)) (node (lf 828761849185206420) (lf 6644269088) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8523604059) (lf 11811553312) (lf 8523604059) (lf 8523604059)) (lf 3293461)) (node (node (lf 3691175955) (lf 9372026952319524274228) (lf 3691175955) (lf 3691175955)) (node (lf 1556656) (lf 81373390077966) (lf 1556656) (lf 1556656)) (node (lf 66527500755017) (lf 990888681219260464) (lf 66527500755017) (lf 66527500755017)) (lf 3490139)) (node (node (lf 6375858199) (lf 9371909862027747311674) (lf 6375858199) (lf 6375858199)) (node (lf 7583965257) (lf 6789077440436839301140) (lf 7583965257) (lf 7583965257)) (node (lf 139654084813030) (lf 8191345275000580702288) (lf 139654084813030) (lf 139654084813030)) (lf 1144008872278605868)) (node (node (lf 1417261) (lf 1135030259721961556) (lf 1417261) (lf 1417261)) (node (lf 66526963769431) (lf 7674638250666331865110) (lf 66526963769431) (lf 66526963769431)) (lf 13872496543862660726840) (lf 1144031961552699397))))) (node (node (node (node (node (lf 548871) (lf 1035947769988956250) (lf 548871) (lf 548871)) (node (lf 33538124849165) (lf 1117024657037197396) (lf 33538124849165) (lf 33538124849165)) (node (lf 66526963769417) (lf 101165136543766) (lf 66526963769417) (lf 66526963769417)) (lf 136905641238713)) (node (node (lf 1812062219) (lf 8486511174787770613804) (lf 1812062219) (lf 1812062219)) (node (lf 1098979476296204436) (lf 936845486160740400) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 140202699612375) (lf 12348489760) (lf 140202699612375) (lf 140202699612375)) (lf 3244321)) (node (node (lf 963853893275631750) (lf 981886979388424246) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13624713411) (lf 7010438366023221690382) (lf 13624713411) (lf 13624713411)) (node (lf 13282196226605859799080) (lf 8191291214212866113584) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 3490145)) (node (node (lf 1335331) (lf 8486511182484352008250) (lf 1335331) (lf 1335331)) (node (lf 132506252353737) (lf 84672327663636) (lf 132506252353737) (lf 132506252353737)) (node (lf 111225344864161882050265136) (lf 120960775323736) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 98964972666932))) (node (node (node (lf 1335443) (lf 1144052852743716988) (lf 1335443) (lf 1335443)) (node (lf 4228259879) (lf 9298194958719975735382) (lf 4228259879) (lf 4228259879)) (node (lf 1794139) (lf 8191291199919214952470) (lf 1794139) (lf 1794139)) (lf 2056379)) (node (node (lf 1171471) (lf 1080962874132054068) (lf 1171471) (lf 1171471)) (node (lf 12416622745) (lf 14764761180) (lf 12416622745) (lf 12416622745)) (node (lf 53332287299617) (lf 972891874627551264) (lf 53332287299617) (lf 53332287299617)) (lf 3408183)) (node (node (lf 14563877015) (lf 136347495596086) (lf 14563877015) (lf 14563877015)) (node (lf 963880284776317062) (lf 747675606019473422) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 893003) (lf 118759604551736) (lf 893003) (lf 893003)) (lf 3441009)) (node (node (lf 11611218085) (lf 16643981396) (lf 11611218085) (lf 11611218085)) (node (lf 14698569923) (lf 882786895388966932) (lf 14698569923) (lf 14698569923)) (lf 974899) (lf 131950321729590))) (node (node (node (lf 581639) (lf 1144008871808253996) (lf 581639) (lf 581639)) (node (lf 16174686381) (lf 9298276025712291807322) (lf 16174686381) (lf 16174686381)) (node (lf 9224362949183415074970) (lf 990876586591125530) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 115457101795695841518534718)) (node (node (lf 9731956877) (lf 138550545711156) (lf 9731956877) (lf 9731956877)) (node (lf 1126004372998013082) (lf 8191029985643268849676) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 811043) (lf 104464611000356) (lf 811043) (lf 811043)) (lf 3277117)) (node (node (lf 10403094669) (lf 1144037459110920246) (lf 10403094669) (lf 10403094669)) (node (lf 14027399367) (lf 828740400788733966) (lf 14027399367) (lf 14027399367)) (node (lf 1958059) (lf 14496235580) (lf 1958059) (lf 1958059)) (lf 3219847)) (node (node (lf 3825541159) (lf 126458870415456) (lf 3825541159) (lf 3825541159)) (node (lf 52232641372183) (lf 122055723565076) (lf 52232641372183) (lf 52232641372183)) (lf 2040053) (lf 14630821978))) (node (node (node (lf 1384583) (lf 981879282807242796) (lf 1384583) (lf 1384583)) (node (lf 33538930286629) (lf 16845471756) (lf 33538930286629) (lf 33538930286629)) (node (lf 16980386013) (lf 114359544709146) (lf 16980386013) (lf 16980386013)) (lf 3227913)) (node (node (lf 14161207443) (lf 8486484157588052852788) (lf 14161207443) (lf 14161207443)) (node (lf 8523341883) (lf 107761535320076) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563297027211302) (lf 104464745218086) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424599)) (node (node (lf 4228128783) (lf 963872580610719802) (lf 4228128783) (lf 4228128783)) (node (lf 5436432397) (lf 8191291195521168441358) (lf 5436432397) (lf 5436432397)) (node (lf 16980484269) (lf 8560262135479863541828) (lf 16980484269) (lf 16980484269)) (lf 94566925910060)) (node (node (lf 15637881001) (lf 1008923970718318676) (lf 15637881001) (lf 15637881001)) (node (lf 135804653068439) (lf 855766396733489174) (lf 135804653068439) (lf 135804653068439)) (lf 17114800375) (lf 119855827861588)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080987064931844192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651596) (lf 1144050653250650196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 136904298930391) (lf 999881586957058070) (lf 136904298930391) (lf 136904298930391)) (lf 1121531563521933496)) (node (node (lf 13624254603) (lf 8855473077860397006892) (lf 13624254603) (lf 13624254603)) (node (lf 34638307581975) (lf 104460248924220) (lf 34638307581975) (lf 34638307581975)) (node (lf 139653010940118) (lf 120952453562400) (lf 139653010940118) (lf 139653010940118)) (lf 3260709)) (node (node (lf 1677910037) (lf 688182) (lf 1677910037) (lf 1677910037)) (node (lf 14161633475) (lf 7969669057857863204878) (lf 14161633475) (lf 14161633475)) (node (lf 136905372803303) (lf 120958090969136) (lf 136905372803303) (lf 136905372803303)) (lf 3424615)) (node (node (lf 12013838499) (lf 8855473085556978401338) (lf 12013838499) (lf 12013838499)) (node (lf 131955422724240) (lf 972858889278324756) (lf 131955422724240) (lf 131955422724240)) (node (lf 132507191877809) (lf 127558113624156) (lf 132507191877809) (lf 132507191877809)) (lf 1116991672560844852))) (node (node (node (lf 106501) (lf 810742496564248620) (lf 106501) (lf 106501)) (node (lf 11142328850567661961254) (lf 9298276023513268551766) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 104576584825608357357895706) (lf 118757322850326) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 14020088513050138345532)) (node (node (lf 9664848006) (lf 837768492375031860) (lf 9664848006) (lf 9664848006)) (node (lf 1116994424494424216) (lf 15570108515) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123710025212121) (lf 990910671452045344) (lf 123710025212121) (lf 123710025212121)) (lf 3211577)) (node (node (lf 972878684850667668) (lf 1008923970718318646) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1646665) (lf 882783596853854222) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 972881979022753852) (lf 909387) (lf 909387)) (lf 3391859)) (node (node (lf 1368103) (lf 123159664394326) (lf 1368103) (lf 1368103)) (node (lf 48933972369429) (lf 104463537258516) (lf 48933972369429) (lf 48933972369429)) (lf 13651140118577370775602) (lf 139646432886789))) (node (node (node (lf 1630343) (lf 8264979109117012951084) (lf 1630343) (lf 1630343)) (node (lf 1080961228892078224) (lf 9298194964217533874272) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6510321755) (lf 90170288537626) (lf 6510321755) (lf 6510321755)) (lf 1148555360443678942)) (node (node (lf 14026940557) (lf 1008905279020630068) (lf 14026940557) (lf 14026940557)) (node (lf 68723570860085) (lf 855760899175350284) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443580613) (lf 118758262374436) (lf 16443580613) (lf 16443580613)) (lf 3260741)) (node (node (lf 10335977612) (lf 1135043453861691446) (lf 10335977612) (lf 10335977612)) (node (lf 14564270277) (lf 855761998687207438) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 15570108476) (lf 1941613) (lf 1941613)) (lf 3441021)) (node (node (lf 3825606697) (lf 139653010145376) (lf 3825606697) (lf 3825606697)) (node (lf 103367511432038389123694614) (lf 693636810013884438) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2007221) (lf 15436128358))) (node (node (node (lf 1384581) (lf 1135001672419541036) (lf 1384581) (lf 1384581)) (node (lf 11363464596172608782356) (lf 16845537300) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 69825498701915) (lf 8560289133987883630618) (lf 69825498701915) (lf 69825498701915)) (lf 3244301)) (node (node (lf 10182836929063844724740) (lf 8486511179185817124916) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1040447) (lf 120955675049996) (lf 1040447) (lf 1040447)) (node (lf 135805189808295) (lf 8117540261217354580006) (lf 135805189808295) (lf 135805189808295)) (lf 3227993)) (node (node (lf 4228079639) (lf 1116994970223018042) (lf 4228079639) (lf 4228079639)) (node (lf 6241787917) (lf 8191345238716696985614) (lf 6241787917) (lf 6241787917)) (node (lf 925807) (lf 118760544075846) (lf 925807) (lf 925807)) (lf 94566926155820)) (node (node (lf 483371) (lf 1008926169741606996) (lf 483371) (lf 483371)) (node (lf 9076798002144061571222) (lf 990874387567869974) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17114783959) (lf 136348368306260)))) (node (node (node (node (lf 1597573) (lf 1135033558995271782) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 8855419057754612645974) (lf 130304007577765) (lf 130304007577765)) (node (lf 136904298930377) (lf 7969849206241004863510) (lf 136904298930377) (lf 136904298930377)) (lf 1121530463204868280)) (node (node (lf 11476885643) (lf 9298276000423524368428) (lf 11476885643) (lf 11476885643)) (node (lf 1515577) (lf 12751495230) (lf 1515577) (lf 1515577)) (node (lf 53332690051153) (lf 990896377800671264) (lf 53332690051153) (lf 53332690051153)) (lf 3522861)) (node (node (lf 2214797333) (lf 16107044918) (lf 2214797333) (lf 2214797333)) (node (lf 13490495683) (lf 82472901722126) (lf 13490495683) (lf 13490495683)) (node (lf 16175145129) (lf 7969876246530466807864) (lf 16175145129) (lf 16175145129)) (lf 3309929)) (node (node (lf 1351717) (lf 9298276008120105762874) (lf 1351717) (lf 1351717)) (node (lf 5839167571) (lf 90169885884436) (lf 5839167571) (lf 5839167571)) (lf 132506789224625) (lf 1144013270325116980))) (node (node (node (lf 1155205) (lf 9297969755648862617644) (lf 1155205) (lf 1155205)) (node (lf 1450033) (lf 8855446081551400173658) (lf 1450033) (lf 1450033)) (node (lf 122610379350219) (lf 122055857782806) (lf 122610379350219) (lf 122610379350219)) (lf 139105000128748)) (node (node (lf 2214731791) (lf 9297996781644673400884) (lf 2214731791) (lf 2214731791)) (node (lf 94905178124558541550665754) (lf 7674485122781442850828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1013431976714764496) (lf 14764703776) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3359035)) (node (node (lf 12550627475) (lf 1008926169741606966) (lf 12550627475) (lf 12550627475)) (node (lf 7047028807) (lf 999877188910317582) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 936856480001851452) (lf 614443) (lf 614443)) (lf 3539315)) (node (node (lf 92370185240710) (lf 138552827412566) (lf 92370185240710) (lf 92370185240710)) (node (lf 48933972254741) (lf 8191291198819703324692) (lf 48933972254741) (lf 48933972254741)) (lf 2007219) (lf 12483354682))) (node (node (node (lf 598033) (lf 117659287601196) (lf 598033) (lf 598033)) (node (lf 3959873587) (lf 9372081019704308629600) (lf 3959873587) (lf 3959873587)) (node (lf 8389369947) (lf 101165404979226) (lf 8389369947) (lf 8389369947)) (lf 9408965512754617893054)) (node (node (lf 1812111379) (lf 1144013269855010868) (lf 1812111379) (lf 1812111379)) (node (lf 1423205656064114740) (lf 7674584201973245181964) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 134156258181316) (lf 96768163708966) (lf 134156258181316) (lf 134156258181316)) (lf 3375437)) (node (node (lf 14765162636) (lf 117660227125306) (lf 14765162636) (lf 14765162636)) (node (lf 15638143177) (lf 7969849201842958352398) (lf 15638143177) (lf 15638143177)) (node (lf 1024109) (lf 8117540274411494113342) (lf 1024109) (lf 1024109)) (lf 3359103)) (node (node (lf 11879653543) (lf 139653412798566) (lf 11879653543) (lf 11879653543)) (node (lf 135804653084887) (lf 7969687076654419230742) (lf 135804653084887) (lf 135804653084887)) (lf 8121147479) (lf 16644087928))) (node (node (node (lf 1646737) (lf 8855401020266358947884) (lf 1646737) (lf 1646737)) (node (lf 99517816152213) (lf 16845553686) (lf 99517816152213) (lf 99517816152213)) (node (lf 8523620447) (lf 936839987327189024) (lf 8523620447) (lf 8523620447)) (lf 3195157)) (node (node (lf 12147957909) (lf 9298194940028278063156) (lf 12147957909) (lf 12147957909)) (node (lf 12752191664) (lf 666610812324053006) (lf 12752191664) (lf 12752191664)) (node (lf 1108016365720617126) (lf 122056931524646) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391835)) (node (node (lf 6375858203) (lf 8855401027962940342330) (lf 6375858203) (lf 6375858203)) (node (lf 12249124504285802479628) (lf 127552879132686) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16175194343) (lf 8191327260602071187536) (lf 16175194343) (lf 16175194343)) (lf 1116987274514333740)) (node (node (lf 12550758563) (lf 1135026961187029076) (lf 12550758563) (lf 12550758563)) (node (lf 1777753) (lf 90170020102166) (lf 1777753) (lf 1777753)) (lf 1693419988264484952) (lf 138546787287047)))) (node (node (node (node (lf 1597575) (lf 1135043453861691397) (lf 1597575) (lf 1597575)) (node (lf 1062946280693907596) (lf 8855446079352376918102) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1117015867454570648) (lf 104463671476246) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 1007675)) (node (node (lf 9887652990688889487364) (lf 98961684086836) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11511025036863824265240) (lf 13959454800) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332689952801) (lf 990899676335603744) (lf 53332689952801) (lf 53332689952801)) (lf 3522863)) (node (node (lf 5972959257) (lf 117653516222518) (lf 5972959257) (lf 5972959257)) (node (lf 98531217821732469624815622) (lf 7969687072256372719630) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803241) (lf 8191291218610912624696) (lf 136905372803241) (lf 136905372803241)) (lf 3506539)) (node (node (lf 10773132750418941878276) (lf 14630469716) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 6107586627) (lf 7231952420594004721684) (lf 6107586627) (lf 6107586627)) (lf 1085498367650955440) (lf 1105974))) (node (node (node (lf 1105927) (lf 981879282806997036) (lf 1105927) (lf 1105927)) (node (lf 11216124826914660876304) (lf 9298194960918998990938) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610245001371) (lf 855768595756744730) (lf 122610245001371) (lf 122610245001371)) (lf 14093884496544902529118)) (node (node (lf 3288473613) (lf 119858847760436) (lf 3288473613) (lf 3288473613)) (node (lf 105015911276699) (lf 7674512144379207122956) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709958062288) (lf 91270471270436) (lf 123709958062288) (lf 123709958062288)) (lf 3506491)) (node (node (lf 14698373275) (lf 1144034160575987766) (lf 14698373275) (lf 14698373275)) (node (lf 5973352521) (lf 7674593210272011567118) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 13288128572) (lf 1941707) (lf 1941707)) (lf 3424633)) (node (node (lf 126455045701766) (lf 131956025983066) (lf 126455045701766) (lf 126455045701766)) (node (lf 12544200348022960848916) (lf 8191327227616722354196) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2056403) (lf 1135009369605242938))) (node (node (node (lf 79791760605869320014184452) (lf 136350985551916) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550824099) (lf 9372081023002843512934) (lf 12550824099) (lf 12550824099)) (node (lf 8389369941) (lf 7969849208440028119066) (lf 8389369941) (lf 8389369941)) (lf 3547567)) (node (node (lf 12013707411) (lf 8855401024664405458996) (lf 12013707411) (lf 12013707411)) (node (lf 4228341815) (lf 96766418878476) (lf 4228341815) (lf 4228341815)) (node (lf 134156257886372) (lf 882796790993616934) (lf 134156257886372) (lf 134156257886372)) (lf 3260753)) (node (node (lf 6375612443) (lf 131953878499386) (lf 6375612443) (lf 6375612443)) (node (lf 14698504387) (lf 8191237152325639897102) (lf 14698504387) (lf 14698504387)) (node (lf 16980517101) (lf 127556100358206) (lf 16980517101) (lf 16980517101)) (lf 3473791)) (node (node (lf 12416524453) (lf 138555109113976) (lf 12416524453) (lf 12416524453)) (node (lf 135804250415255) (lf 84672461881366) (lf 135804250415255) (lf 135804250415255)) (lf 8523800631) (lf 16912539772))) (node (node (node (lf 7379454317793767374980) (lf 8486484153190006341676) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1098979476296319140) (lf 811040) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8523604055) (lf 101159096746016) (lf 8523604055) (lf 8523604055)) (lf 3162391)) (node (node (lf 5838921751) (lf 9372080995515052818484) (lf 5838921751) (lf 5838921751)) (node (lf 12752191664) (lf 675618011578810382) (lf 12752191664) (lf 12752191664)) (node (lf 66528037642313) (lf 11811651632) (lf 66528037642313) (lf 66528037642313)) (lf 3539291)) (node (node (lf 6375858191) (lf 8265123232001670463546) (lf 6375858191) (lf 6375858191)) (node (lf 7584096337) (lf 8117243013746342936596) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 120960238452816) (lf 1974385) (lf 1974385)) (lf 98964972421172)) (node (node (lf 33538124898341) (lf 1144037459110920276) (lf 33538124898341) (lf 33538124898341)) (node (lf 53332287332425) (lf 8191147084731138834454) (lf 53332287332425) (lf 53332287332425)) (lf 1693419987324829752) (lf 1144031962022789206))))) (node (node (node (node (node (lf 155659) (lf 1035947770123173978) (lf 155659) (lf 155659)) (node (lf 59927477723173) (lf 1135039055815114836) (lf 59927477723173) (lf 59927477723173)) (node (lf 103971162662587912732344344) (lf 855766396733718550) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 136905641107641)) (node (node (lf 9597722763) (lf 8855446056262632734764) (lf 9597722763) (lf 9597722763)) (node (lf 34638441930791) (lf 16845766704) (lf 34638441930791) (lf 34638441930791)) (node (lf 123160269373654) (lf 104457765879840) (lf 123160269373654) (lf 123160269373654)) (lf 3277089)) (node (node (lf 117657945956486) (lf 1008908577555300406) (lf 117657945956486) (lf 117657945956486)) (node (lf 14161584323) (lf 7231799294908138962958) (lf 14161584323) (lf 14161584323)) (node (lf 16175145191) (lf 114361021104176) (lf 16175145191) (lf 16175145191)) (lf 3514795)) (node (node (lf 2617548835) (lf 8855446063959214129210) (lf 2617548835) (lf 2617548835)) (node (lf 132506252353681) (lf 828743699054985236) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510795824) (lf 122060286967896) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1008905281503756340))) (node (node (node (lf 1597587) (lf 810742494550982700) (lf 1597587) (lf 1597587)) (node (lf 3288653839) (lf 9150666042126304673878) (lf 3288653839) (lf 3288653839)) (node (lf 52232909905947) (lf 114359276273686) (lf 52232909905947) (lf 52232909905947)) (lf 2072701)) (node (node (lf 139279) (lf 1135006070465806388) (lf 139279) (lf 139279)) (node (lf 16711622837) (lf 16846127196) (lf 16711622837) (lf 16711622837)) (node (lf 12986944728738600517712) (lf 990906273405468704) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424567)) (node (node (lf 12416393365) (lf 138546787287094) (lf 12416393365) (lf 12416393365)) (node (lf 1035937878814244998) (lf 828740400520101902) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 892971) (lf 120958627840056) (lf 892971) (lf 892971)) (lf 3457393)) (node (node (lf 12148088997) (lf 16912449620) (lf 12148088997) (lf 12148088997)) (node (lf 14698569875) (lf 972858889278554132) (lf 14698569875) (lf 14698569875)) (lf 811091) (lf 136348368306230))) (node (node (node (lf 1171591) (lf 102266124582956) (lf 1171591) (lf 1171591)) (node (lf 132503030833297) (lf 9372063002007264231514) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224371956382669815962) (lf 999883785980084250) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 140204310388927)) (node (node (lf 11879456911) (lf 139650057355316) (lf 11879456911) (lf 11879456911)) (node (lf 1126002723126591642) (lf 82472767504396) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16443613417) (lf 7674728330355460833316) (lf 16443613417) (lf 16443613417)) (lf 3309885)) (node (node (lf 14832328853) (lf 1117019159478976566) (lf 14832328853) (lf 14832328853)) (node (lf 14564270279) (lf 7674674275065304383502) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 999920069864292412) (lf 2056363) (lf 2056363)) (lf 3375485)) (node (node (lf 7046766631) (lf 131956428636256) (lf 7046766631) (lf 7046766631)) (node (lf 103367511432038939215151174) (lf 127553281785876) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16712114357) (lf 14630838362))) (node (node (node (lf 1646727) (lf 1008900880974118956) (lf 1646727) (lf 1646727)) (node (lf 33538930286613) (lf 936826794463068174) (lf 33538930286613) (lf 33538930286613)) (node (lf 138553499295962) (lf 118757591285786) (lf 138553499295962) (lf 138553499295962)) (lf 3260681)) (node (node (lf 12013756563) (lf 8855419039062914973748) (lf 12013756563) (lf 12013756563)) (node (lf 516151) (lf 114358605185036) (lf 516151) (lf 516151)) (node (lf 131407277777095) (lf 7969930279830390702118) (lf 131407277777095) (lf 131407277777095)) (lf 3490135)) (node (node (lf 6375612431) (lf 981886979388637242) (lf 6375612431) (lf 6375612431)) (node (lf 5033730061) (lf 114358739402766) (lf 5033730061) (lf 5033730061)) (node (lf 1957999) (lf 8191345268403510935620) (lf 1957999) (lf 1957999)) (lf 837764097616855084)) (node (node (lf 1400875) (lf 1080981565829988436) (lf 1400875) (lf 1400875)) (node (lf 135804116066455) (lf 882787994900365334) (lf 135804116066455) (lf 135804116066455)) (lf 16712130791) (lf 123154228576340)))) (node (node (node (node (lf 1138821) (lf 1135030260460388448) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 1144052852273938516) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709622509721) (lf 10066821142) (lf 123709622509721) (lf 123709622509721)) (lf 1121531563521802424)) (node (node (lf 10403045515) (lf 9150620983040286703660) (lf 10403045515) (lf 10403045515)) (node (lf 93696104730989123407855654) (lf 811068) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139652943790294) (lf 122052099407904) (lf 139652943790294) (lf 139652943790294)) (lf 3309861)) (node (node (lf 2214797335) (lf 14362001462) (lf 2214797335) (lf 2214797335)) (node (lf 945866985711370435) (lf 8117243010447808053262) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 132506789404873) (lf 122057602613296) (lf 132506789404873) (lf 132506789404873)) (lf 3457383)) (node (node (lf 11476983971) (lf 9150666026733141884986) (lf 11476983971) (lf 11476983971)) (node (lf 131956429430928) (lf 990873288056242196) (lf 131956429430928) (lf 131956429430928)) (node (lf 132507057856721) (lf 127558247841886) (lf 132507057856721) (lf 132507057856721)) (lf 1116991671687872519))) (node (node (node (lf 172037) (lf 8043591158634331406380) (lf 172037) (lf 172037)) (node (lf 11142328850567661961230) (lf 9372062999808240975958) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 104576584816600607743361050) (lf 8191345243114743496726) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 14020088513050138345532)) (node (node (lf 9597698182) (lf 8043618184630142189620) (lf 9597698182) (lf 9597698182)) (node (lf 1531963) (lf 5534662810227242549260) (lf 1531963) (lf 1531963)) (node (lf 123710025212113) (lf 999917870841004064) (lf 123710025212113) (lf 123710025212113)) (lf 3227961)) (node (node (lf 1269787) (lf 1035945568885194806) (lf 1269787) (lf 1269787)) (node (lf 4899528773) (lf 936826793187606542) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 990896377800671292) (lf 909355) (lf 909355)) (lf 3424627)) (node (node (lf 3691323431) (lf 126458199326806) (lf 3691323431) (lf 3691323431)) (node (lf 46734814781461) (lf 7674728321559367811092) (lf 46734814781461) (lf 46734814781461)) (lf 2023669) (lf 139646903238710))) (node (node (node (lf 204807) (lf 9150422824656682041388) (lf 204807) (lf 204807)) (node (lf 1466419) (lf 9371981940512506298464) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 91269800181786) (lf 68725987057755) (lf 68725987057755)) (lf 1148555360443678910)) (node (node (lf 14027202705) (lf 1035926877187506228) (lf 14027202705) (lf 14027202705)) (node (lf 68723570860077) (lf 936825693675978764) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443580581) (lf 122056797306916) (lf 16443580581) (lf 16443580581)) (lf 3162439)) (node (node (lf 120956615032972) (lf 1144050653250650166) (lf 120956615032972) (lf 120956615032972)) (node (lf 15638012101) (lf 990869989521588238) (lf 15638012101) (lf 15638012101)) (node (lf 8389533805) (lf 107764890763326) (lf 8389533805) (lf 8389533805)) (lf 3473789)) (node (node (lf 7046832169) (lf 131956831289446) (lf 7046832169) (lf 7046832169)) (node (lf 122610110882003) (lf 7010456384819777716246) (lf 122610110882003) (lf 122610110882003)) (lf 2023543) (lf 15436144742))) (node (node (node (lf 1646725) (lf 1144008871808499756) (lf 1646725) (lf 1646725)) (node (lf 11363446580124630417428) (lf 82470016352278) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6510338139) (lf 122056126218266) (lf 6510338139) (lf 6510338139)) (lf 3260685)) (node (node (lf 10182981044251920580612) (lf 8855446060660679245876) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 17114325179) (lf 127552744914956) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365787996358) (lf 118758396592166) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3277145)) (node (node (lf 6375563287) (lf 1135009369000935482) (lf 6375563287) (lf 6375563287)) (node (lf 6241689613) (lf 120955809267726) (lf 6241689613) (lf 6241689613)) (node (lf 8523735143) (lf 8191345269503022563398) (lf 8523735143) (lf 8523735143)) (lf 963864884028997639)) (node (node (lf 11611234467) (lf 1035947767908483156) (lf 11611234467) (lf 11611234467)) (node (lf 9076770979996205891734) (lf 999881586956828694) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16577781975) (lf 136347495596039)))) (node (node (node (node (lf 1138823) (lf 1144040758115811430) (lf 1138823) (lf 1138823)) (node (lf 130304007577741) (lf 9298140915524447191126) (lf 130304007577741) (lf 130304007577741)) (node (lf 136904298930329) (lf 8117423158830949711894) (lf 136904298930329) (lf 136904298930329)) (lf 1024123)) (node (node (lf 13624369291) (lf 9372062976718496792620) (lf 13624369291) (lf 13624369291)) (node (lf 66524279136309) (lf 16845881406) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332690051105) (lf 999903577189629984) (lf 53332690051105) (lf 53332690051105)) (lf 3408175)) (node (node (lf 3825410069) (lf 16643981366) (lf 3825410069) (lf 3825410069)) (node (lf 109964384813188) (lf 693632410088325134) (lf 109964384813188) (lf 109964384813188)) (node (lf 16712016073) (lf 8117450199120411656248) (lf 16712016073) (lf 16712016073)) (lf 3359083)) (node (node (lf 88253503491431971867082756) (lf 9372062984415078187066) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107603027) (lf 747678906030800916) (lf 6107603027) (lf 6107603027)) (lf 1085498367919587536) (lf 102263507337270))) (node (node (node (lf 1220741) (lf 9371756731943835041836) (lf 1220741) (lf 1220741)) (node (lf 7583703085) (lf 9298167939321234718810) (lf 7583703085) (lf 7583703085)) (node (lf 122610379350171) (lf 127553416003606) (lf 122610379350171) (lf 122610379350171)) (lf 139105000128732)) (node (node (lf 3288473615) (lf 9371783757939645825076) (lf 3288473615) (lf 3288473615)) (node (lf 94905178124558541550600218) (lf 8190993956846249820172) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1013431976714764496) (lf 1044957166320730144) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391803)) (node (node (lf 14698111123) (lf 1035947767908483126) (lf 14698111123) (lf 14698111123)) (node (lf 5436416069) (lf 1044913185855111182) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 972885277557686332) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3252619)) (node (node (lf 1035920284480454790) (lf 139652339056726) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 51132995510293) (lf 8560226080294565445652) (lf 51132995510293) (lf 51132995510293)) (lf 2056439) (lf 102263507550266))) (node (node (node (lf 335897) (lf 119858310889516) (lf 335897) (lf 335897)) (node (lf 12550840499) (lf 9150666050922397696102) (lf 12550840499) (lf 12550840499)) (node (lf 6510321749) (lf 855768595756974106) (lf 6510321749) (lf 6510321749)) (lf 3162371)) (node (node (lf 5570207763) (lf 8043744285419708792884) (lf 5570207763) (lf 5570207763)) (node (lf 1423205656064114732) (lf 90169349013516) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 134156258181284) (lf 828753594928267302) (lf 134156258181284) (lf 134156258181284)) (lf 3440973)) (node (node (lf 2214813719) (lf 119859250413626) (lf 2214813719) (lf 2214813719)) (node (lf 1663051) (lf 8117423154432903200782) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 118760007204926) (lf 8389500973) (lf 8389500973)) (lf 3383707)) (node (node (lf 12416524455) (lf 136355548954736) (lf 12416524455) (lf 12416524455)) (node (lf 122610110881943) (lf 8117261029244364079126) (lf 122610110881943) (lf 122610110881943)) (lf 8121147447) (lf 16643981319))) (node (node (node (lf 1384601) (lf 9150548925446248644652) (lf 1384601) (lf 1384601)) (node (lf 101716973625493) (lf 16845586458) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364451415) (lf 11140382752) (lf 69825364451415) (lf 69825364451415)) (lf 3227925)) (node (node (lf 810731505810817156) (lf 9371981916323250487348) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12752191664) (lf 8117234003248553295886) (lf 12752191664) (lf 12752191664)) (node (lf 1908841) (lf 127554489745446) (lf 1908841) (lf 1908841)) (lf 3440987)) (node (node (lf 4228046863) (lf 9150548933142830039098) (lf 4228046863) (lf 4228046863)) (node (lf 12249124504285802430476) (lf 5682272796012252938260) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 17114734831) (lf 8560262142076933308496) (lf 17114734831) (lf 17114734831)) (lf 1135001673023848492)) (node (node (lf 12550758539) (lf 1144034160575987796) (lf 12550758539) (lf 12550758539)) (node (lf 53332287348821) (lf 7010510428015306260502) (lf 53332287348821) (lf 53332287348821)) (lf 1693419988264484920) (lf 138547525812308)))) (node (node (node (node (lf 1204363) (lf 1135043454465704056) (lf 1204363) (lf 1204363)) (node (lf 1062944631225090188) (lf 9298167937122211463254) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1117012018962432152) (lf 8191237156723686408214) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 2072827)) (node (node (lf 11610988683) (lf 981883680853508148) (lf 11610988683) (lf 11610988683)) (node (lf 11511308765289750265880) (lf 16846028880) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332555800657) (lf 999906875724562464) (lf 53332555800657) (lf 53332555800657)) (lf 3211569)) (node (node (lf 5973155865) (lf 119852807913526) (lf 5973155865) (lf 5973155865)) (node (lf 118210990497987) (lf 8117261024846317568014) (lf 118210990497987) (lf 118210990497987)) (node (lf 9150666052579047833768) (lf 114361557975096) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3285391)) (node (node (lf 99517413499043) (lf 15033172052) (lf 99517413499043) (lf 99517413499043)) (node (lf 14698602707) (lf 7969822183543728963604) (lf 14698602707) (lf 14698602707)) (lf 1085497268139327664) (lf 8926167094))) (node (node (node (lf 122887) (lf 1008900880973873196) (lf 122887) (lf 122887)) (node (lf 11879686313) (lf 9371981937213971415130) (lf 11879686313) (lf 11879686313)) (node (lf 9224371956933029675210) (lf 882790193923620890) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 14093884496544902529086)) (node (node (lf 5435957261) (lf 123157382692916) (lf 5435957261) (lf 5435957261)) (node (lf 105015911211163) (lf 81373255860236) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709823844560) (lf 96768029491236) (lf 123709823844560) (lf 123709823844560)) (lf 3522875)) (node (node (lf 120409073868947) (lf 1035951066443415606) (lf 120409073868947) (lf 120409073868947)) (node (lf 7047094345) (lf 7969741115451901263886) (lf 7047094345) (lf 7047094345)) (node (lf 1941675) (lf 999913472794427452) (lf 1941675) (lf 1941675)) (lf 3449251)) (node (node (lf 1384489) (lf 136354072559706) (lf 1384489) (lf 1384489)) (node (lf 12544200349672429617172) (lf 118757188632596) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 1728691) (lf 1106004))) (node (node (node (lf 1106053) (lf 138550008840236) (lf 1106053) (lf 1106053)) (node (lf 12550824083) (lf 9372063014101892137072) (lf 12550824083) (lf 12550824083)) (node (lf 139103322218715) (lf 8191210137324945391642) (lf 139103322218715) (lf 139103322218715)) (lf 3383707)) (node (node (lf 14161191059) (lf 9298122882434240004148) (lf 14161191059) (lf 14161191059)) (node (lf 69823216705591) (lf 101164465455116) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 972868784883204134) (lf 1892455) (lf 1892455)) (lf 3375445)) (node (node (lf 2214780943) (lf 136351925076026) (lf 2214780943) (lf 2214780943)) (node (lf 14698504331) (lf 107761669537806) (lf 14698504331) (lf 14698504331)) (node (lf 16175177901) (lf 7969930296323065118788) (lf 16175177901) (lf 16175177901)) (lf 3506559)) (node (node (lf 15637749925) (lf 139654620758136) (lf 15637749925) (lf 15637749925)) (node (lf 122609976631447) (lf 792716001010778134) (lf 122609976631447) (lf 122609976631447)) (lf 7986798679) (lf 17046741118))) (node (node (node (lf 1138699) (lf 8855419034664868462636) (lf 1138699) (lf 1138699)) (node (lf 1098979476296319124) (lf 2056224) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123710025195735) (lf 936849882931986464) (lf 123710025195735) (lf 123710025195735)) (lf 3227927)) (node (node (lf 84023517546404981246148614) (lf 12482723894) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1507504) (lf 6124994650483552600078) (lf 1507504) (lf 1507504)) (node (lf 66528037642281) (lf 104465416306736) (lf 66528037642281) (lf 66528037642281)) (lf 3318163)) (node (node (lf 6509830169) (lf 8855419042361449857082) (lf 6509830169) (lf 6509830169)) (node (lf 6510223377) (lf 8191029990041315360788) (lf 6510223377) (lf 6510223377)) (node (lf 62129454063665) (lf 122059750096976) (lf 62129454063665) (lf 62129454063665)) (lf 837768495663366196)) (node (node (lf 33538393350181) (lf 1117019159478976596) (lf 33538393350181) (lf 33538393350181)) (node (lf 66526963769429) (lf 96767089967126) (lf 66526963769429) (lf 66526963769429)) (lf 136905775456441) (lf 1144031961552699399))))))
set_option maxRecDepth 524288 in
private def p27362 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14342ba85988c7f18ac702863e9d7b11dc31e46b5806e00d4008800f02aa053421b81428cbf197c35a4ebb87a2170275cc2610b811d5630e81ed0ea93ade12282209d6b00dc01c8eb09d6700dc01c8dc29d630a9c13d4eaf89c63a241594ead8a8a166a755c69b0d7537366e685ac9d5315dc3274ea78aea13c2752c5e9081a182a751c5c50a221352332c7370cca017273cc3831cf2017273dc05d1cf6065a53ac12300f919f63a1867c8e97105c03e472d8e961cb42d647b994ea0a24540478b8f720b343c546678cce0172375c6eb0ceb1d1433a484d859a2132750c837059a214274fc05d013a19ac33146ed8dda1cdc74ec68503053a6e1e287c29d3311744f64e979d2e11ac23689b69d2f273423b89ac9d2b11c44d54e939d26113422889fa9d2728dc22b89f49d23105c747c38700f93a361298255114d1a9e39f86a68e5f1cfc39785ac9d173a144f04e898e1e1aea335c7450cd53a164e08477136916de16782cd0ec516c674485b70a8216c474285110b32165c26a860d09ae0784067803b00fa006c0f082a7048a06aa744c5b70a8216c428d859706a2182a743c24505fd3a1628885b70b62182c741c12b0c193a0653b815714e939fe18883b89cfb1b7c1dd4e7b8d12198a333c66701de1c7c33c44e980ba13a43774e798cca1cdc36d468b8e6e1a2a73bc0c900f939d6095807c9ce7092c124807c856f07ac16782b69c8b39146ce4e718c3609540998dbb08561afe35f86c90df939be31085eb0af2193a736c61d05be1c1272cc5e31cb10b06160864e8dcb1cfc3724e6b82560784734c0cf00f9399e36486be8e1f1ca43874e0d8c3a0b7c7064e658c3a09543aac2dd056518fe3aa86b50c3218fc2d282b29cc737243a34e61873611ac2144e5f8c3a04cc237842c9cbb04f46d24e5b8bb215bc31e4e5981fa0a4a72bc0c7015518d62ae86349b2f0d3c03e4d9386f213dc2cb42c78c4a364c1638d9704ba097c7184e5589d201726c9c6250a9207d40fb8d929ca71a14357c7370d5d1ace37f86b29ca30e6c1e442c18b760b02727c56b0c791c6e38d85369c9b15dc326463788be18dc2d9843e9c5f17b43264e2d8c4a16fc12e825f1c5e111a6cac62508c204f422184410a9216fc16447498c4a110c22085491b29196632c87489c47186c2aa8e228cbf197c3a3862a8de7186c37a86f31c5938fe71f86e48de71bcc32f87470c51392e3ab86f29c5b186c216842b0a5a38b2724c5731ba5190e30c86429c8f15dc32947058bba190237ac6170eaa1d6432f86590e8e1bd4723465b8cb61c126ffc05d1bfe0a82723c42d1c8b14943144e4381c20422162c625058910761fb83c888330a5411a82f487e3106403c841c87d70fc42dc83ea9c8315cc30c85dd05d218fa71fc73f0eb538f630c86290d3a38ee30c85d90ade18fa272c4c109c918c62aa86309c7307640e984d68e2f197c38b85368c5f18bc29b87470eae1c5a71bc1d90b311bee32d86fa9c6b18941634e338e961bd2718c35f1c5f0d74015438f8c7a0e3c37a4e2d8b4618f236cc7290db138ae2c18e298e921d2c3914e279b321c82712c39708a210a2711c7550cbe1d1c22a86289c4315ac70fc6190c7d38762b18dec8d3b38143aa465d8cba1a7270dc6990e1b1cfc3864e1983da08b270bc1e9046e08b270ac5450a72086a709c5450a820b02708c6451c0608b2707c5370df21ca438d4e0d84aa0aca705c1ed04aa0aea704c125020118f630c863c8dab10a41ba86f30eae1b52703c6f31c0b1d5c3a3469b8e521a6a701c69b0e521d72081c0af015a007c03881029c03036407b41b5809606d214fc29f00ba37fe35884e98e3e199a142c303064d06de02584e9036d09ee13d85b5050937f602581d50369037e1cf844081bb037c06e85c09bf7095c1604df9868a0e326fbc5bb0b7e0fa26fac3cf07aa17026f9c037024e01f26f4c4eb069237a26f7c04d1bdd1ade16786b69be312c41c54def86120c926f6c62503e2152a6f4c04b1bd1000600480010392065a6f5c43d0a9537a60dc80290651379e026834900f9379665d857f1955378e1798c7a9bc318842f585c08d131d143444ddf83a6012c0c481b89bbb012c0ea81ba8d9f1d0c3674ddb8c2e10b4379865f0e8e18ba6ecc6170d6a1af432f865b0e8e1bec21685250c5d375e30f85610b9218d26eac2a9055601f26e9c6190bba0bac3224dd186a601f26e7cdcf0c5e1d1c32f86b50e560acc29985ac9b9f148c29385ad05663736397873f0d71372e038841a9b931d5c35a4dc78c3209542ee82bb1b6a18fa6e2cdb9094d0e3e32c875887130e2403a838e9b2336442234da58c4a36926e1c25705053706153827e9b7f187c23186369b7b0d343054dbb82660aea6dccd990e0136de30f86369b63155c168862a9b5718646db46b78c3236c432f87471b561adc32c87591b6f190c290862a9b6b1d646d9c74b0d6d36c630c86b50eaa0ad42d286409b5f094c1594dad8c3e18d26d5c2b70a4e18aa6d4c6250581369e30c86f30dea197c32c87470eb218a4290863c9b4b07c41624da3826607b421585ab0575368630c86410eb2196437a83590ab2367c2d384289b3f18642b981e90c7e1c6629b87590e961c626cec61b072e114c2144d9b8c3604cc15b4d998eae1d526cbc4451b2b16fc1634d93888a36461d283a70055) (q (ReplayFast.packedGroup 6 0x3e8609281069f3f0e6c7cec1ed0ead3e6e0eb81ba9f3314e429f82c09f2f16bc2da8e130c9d3e560fa8da89f27196c3a04f9180e20e4a7c7c25704fd30ae615815f16d13e3633a86629f1706a47c4c56309b93e1e03884229df73bec3894f858a4a18a27c1c5f90e2a1ae27c0c1f11b513dfe12b85c09efb1bec3af86409b4f17446d34f7b8eb23de632c86289eef02440574f7583e237ea7b9c2ed0c813d961cb8f649ee3118425c4f5f8bce3d7a7b7c5090c153db618383169ed717ac2bc864c9b4f369c21485250a5a18a434e863c9ecb114c33e8da708521d647b24f69854e183271fce3f07913d9e6cc84291ecb14b431e4f6389ee182a7b0c4f7063213ba7afc5091c713d7637d842a9eb707c47a9c13d1c6938e627784f30a7238e47a94f598d3a18aa7abc18d03550b1e09e82c69eab179c284860b0c1a0fd415483c7063213bc27985391ea706d40c484d69ea3094c1668f4a9e9f0c0c1924f4d9de61d427a5c62b1cc60ad2373c6e70e553d262bc85eb068e0d542774f4782ae30727a2c14901a13d0e08083ee9e8307640da4f3f9c6610a279ec5610c713cee3ac86591e73117477f47078e0e1ce279bccb119460f0c5f94f358cb21b8a6dec5171b793cce39687589e631bec3954f2f8cb21cea796c0e11e57048c0804f2983e238d2793c1e50a3d3c9638a86f69e47113c1ff867d0e7617e278bcf170dc536767198d9c9e431b9437b4f1f838e199278ec08f015d3c6e65d8cb10be63212774c4511dd21c4a78cc7591e2f38cc3894f159c0e18b23a2c5570c5919f671986590e89198607f867d0cc13c4e2f484131e2317143074f0f88923bfa786c08f1c8d3c2e04780aa9e1317943264731889a0d643984f07889a3bba6dfc5c91b7d3c1612982ba9e071d6432c8f0188b63bfe2aa86289dfb155422a8ef11df7381c3144ef9819202b277bc3ff0896129a77ac3d308413bce32d84a69de30e6c22a8eef86b210a2776cb3902c22c52775c243047e01f2774c3b91da71b8437b4ec5804e0402761c0e102013ade1ff85f49d230d642164e718aaa116c71e43a387d60fa41d181009cc311fc1cf843e9c8b07b415d4e2583c6147a70bc0c70159384622987449c1733bc2708d6c9be30c0c1944dcf87f217d2389c3590e251dc676287709b8f01147744dbb8c32384236ac61b0da9368e1708da29b5f185c6e74d9b83d6366a049c047012536461c28e908eaf0b7473847458c2e39123a1c6231b2118de311863685831884160473f8c3a36ea39ec2df1b8d1cde30c8ed28e6b18746d747338abe3ada15bc61d056d1cc630d8e608e5315b470b41038092040a38fc2db1c151c1630c87048e27186c712470986a237c2076c02f01d906660188198833700c40cd41978062065a189c03306250276016809c81ff010407f41b3808606ca078c02f01e10676018819c81df00bc077431d808a0c7218dc0450635190630c864089c7130427146698eae19a2383c7570e111a8e3ab86a28d9b1c7c366468d8e3e1a32337c71f0cdd1b7638f86dc8da71c7c36946d18e6e1c4a33fc7370cfd19de39b86768d931cdc36846ab8d921aaa34ac6c90d291b9e38386e68e371ca438d47278e521c9a38ac73f0e791a8639f86a08dc31cfc37046ff8dfe1c52363c6ff0d8d1a4637f86908d1f1bfc34746cb8e8a1b2a360c7450d8100363a1800c8b5b1cd42d6472b8e6616b238ec7310b5919a639585ac8a6f1c7429b405d8cd20172331c66300b91986330805c8567187415942bb8c3a0aea15ac61d05690ae630e82b88c53185c314462d8c2e18b2322c6190c8910b630d842c8863186c21844298c3610a2215c61b085510be30d842e9c1301247044ea98c423b0a72bc6211d51391e0238e568c6b1884723461f8c3e18d2726c6211c9938be3108e2e836f07540db41d383a606d2700c0371c010a1602682849c87012472140df8c46037a6fdc6251bf537a60ec8de88373012c0dc41bd809606f2194c04d06510c9e0268326864b0134192432b809a0caa328c6210ca1193e310864e8ca71884329464d8c42193232ac6210ca906ee02581ba8887188c22144418c461102164c6250591111e3118446887f188c21f44458c461112057c047015d041602481048213012408441078092041a056c047015902ae02380aa814700d405140f7806e03da080c049020106ae01c81aa862f00ec18b42c38c4a0b0a6d8c6171b6118e630f86388c67187c3194edb8c2e3b6a76ac6171da93a8e2ad8ea29b370b3c0998dd91b35195e10181ff15ad003632b800c9dd30cc473c40a982b22d0a049c0a90122024c2a54ee7989e31dc0ac8b409dcb2dd40ac8c709dc707dc0fa85c11dc30e841d1802a9dbf32446a084a51a893b760aa81510112028a76dc61b0c3a260276cc5c50a22182a76bc2bf0a953b5630d861914913b4e2b885d90c893b465ad822719c936f62e28dbd09a93b3e4e5861588da2702309c6130b5e1852766c74b097d3b2e1a3834d061d1d2e20a874a9d930494091860e987f2cb45f3816b187d3b1e6228bed02d62cca32fc6170cbd3b163b282db0ecd3abe26085710bc23b123b8c7710eca1d9c26085710bc206c40f68eae9d8b06c4271463f8c2e18fa3dbc45d0f6d18ae30b862a9d87179475446938e521a4a6d7c1ed1b5d3b0628685e71d4d3afe11a822c9c0b) (ReplayFast.packedGroup 6 0xd7c71643e9873e0fa275ec5db1d793a763328e9ca127158c10e50919cce1d8470f508f88fe037a1d6c25b01ba0a0a136c6a10e2a1cbc13683ad0bf142362fb908b8e2a1c92844c5070aea165a843c5771c5d1c7638d871ca10b3c3c70f50839eda0c5c18183e8a1031204326507f84a219a2308c5090c2141f61888370a0f704cc21550798ad615441be8580a0ef07ac159507589ee08d42c150738b7609f2838c1a90ac6086a811d0230eb541be6cc8e1ea0db096c079827ea0d703d477550699b3218f2833c2cd0c554196713863c9fab158c7ea4ee38c4a3b8a831c4590c51418675781b10e221aac1494881a0c22204432844f10d92206225845911014186433887b08a6222282fc10520bb039407185c0a0b709740fa8e34a0b303b414e90578d6619ea82ac56309ad414e09181d70559162605d802d0082034c33340578b1e16242a5405380b6015c02986ed080d41462e684dca09f15e432a504d894a361a825c51f00ee10821c9c0cf0725412603884209b13382c6c45047819a0e4243bc349065521ae43583ff07f6218a435c86b07ee21da822c57f1b1d38ae2a78e2aa0870cd433250418a7a152410d503f85460bd281ec3170836107c00e85190e9540ee387871ca053031481440e781ce170281cc0d301dd40de259841aa06b03b4003809ca0670f6c08250318c120ab2817c66d013940b606a80ee810f021c06280aaa057387c6da82b29c5738ac31446f5889e11b437a4d978076365a73cc33d094a030c73c5029810e028a813c45908a628ca812c39f07d9408e38a85f6a04311dc6d3501f8a42387a80ec6690e71406e12a8daea033169415950178aae18aa80acf2f0c61404e2dd85bf07d940460f6822e9be30d0c6f84f0f8e2a1d6a6dcc187032d25ae3218db909510f364b583cd122a118c72487590cb23c3c4ec43cd879a276a52fc5b51c6929665fb8a5892d7297c1e6896b08ca122a4b5c96b1481403e0b58b2aa01b1a8413643cd9f2e0f3421b900985de4022805c3950791402616182c50b76151432744099caa1022513c5d10c8110263778408940b28144f383ff144d28161fd83f71409401e0708104a00b094414850038ebe1d44800c6430a4218a27ffc2951feb03f41484f6387ea3d8a608c5d11fa1297e52f8ff518213fce37e86fb1cce1d7c7f94ffd9c9224527fac4651fe936ee2b98dba9ff709443974ff98a6a0aea7fbcdb30e7d3fd6212848a9fe70b9432186410a5e169415d4fe385da3cc27ccc2cd0e693cc62b98642982310947f14a5f922a109452f8f97182211247984c118c361bf47338c11084a297c4ae8f9785de3e5c7cc8dac9fe3174c3974fef8b9636b27f6c2e103da1cfa7f5c5270c593fa609982b89e633cc4099895c9fcf0e5c2154fe583520a0a771c2571dc637ea798cf3108553f5e12a82dd1fad3f8e4b589d89fc306c472c45ad8d5616b24b5c96b13793f762aa8fd18c521a743204fb3854e3eb617882f89ebf3bec48a4f559dc638d24b5c91512d63bee17585dd1c4619024b5c96b141215542248efa9ddf17147af4a578a6210a24c6c5571fa125ae52f8a571eaa112448a8f6b0c2e25ac09981ed0e3e1d5c6ec8397059a23424b5c98d12d617841cb8eee9eab297c799c2ef1c27194432985bb1c25304e2f2865094af297c6098a569ca3155c3144a579ca23dac224891514ae3bbc798c39713453bbe30b8fe094af17842eb8a569ca30bbc7ee86529827185c52f8449122a17944c78f6b0ca20fd41778467081a288c7d38eef0dee1bf43728e671f56304a52fc3cd14be123a5fbc5c51ea9297e4de89d908ce0f3476a84ad089224545fb8e2314bd2fde48a85e90b8e276c4608f331345297e52f89db05d6190252fc5dd0bae297a4e7c2511f9d0f3623384af095a120c4ec83cd1379263e2f285c6879b12442248fa706b210a437c86f70dfa1a4c73386e50d4e3e9c30b8449122a273c1e68fe5131d0f2607e83f907910f3630b85e50b8e2fdc60980fd0bc60f3418c8c1b1cde15e427a82d91f65306e12a8fac982725d4608c1330e3d2fde30b8fe2939f1b9448a82ef1f2e3ee417c82fb1cde078411a8ddd1446273c46082a704ae37ec16181e703e2051c126828300ea02c40ca8f2706560b9c42d8557041600b44d880fd079230445f28c1317ee306c08e81c71b8d273e30b82511f9e273a4c7cf31131e25ac4ba80fd07f239427f2c5e30bae289a7f1ca231fc33cc44ae4fdf8aaa3c522e3c5c7054e183a7eec5451bf5288e2f085e314453f6e09081009fb3095c71a4fd78dfa1bec733875f0e7e14bc6e94f33872e17741288fd31e6610a27eac1a909ad3cce29685311e66374a7e9c5dd0dee1bec397875f0a52374a119c23302d60a4a7e8c2d10c593f3e26085e10e5d3f3631285e90b8e0a9c12b8ee304fe051c71a4fcb84ae0b0a37ac6f50c813f260fb82c49f8f13dc2784fc585ba095409982bb0a6a397a60ac0fd18293f0e0f582cf1cc93f0638a85f89e6304cc12a8f309f7f055c0ad8c149f7b148c3144fbb8d8619dc0764fb98212390c07182c29f6f19a43a34fb580f601dc2114fb3835a39627d8c1b119c93ebe37383c8883b03f42f1839508393eb612888b29f5703f47284f318eae10ac2998f309b83171c6e04fa98a9208727d3c39b072e279a7d2c0fd0bc639427d1c2550569))) (q (q (ReplayFast.packedGroup 6 0x459684c8107024209fa7d1c25502660e6c6e68fa2a2c714bc70f4e318ba21774492425b8b7e096c7188446a2c31184276d15f09da110422183a706be00aa8afc3a506ba10fa8aec02b009a38ea185c029061638ea8adc19f0325456612b8f28a08309ec8208219028a11128abc62b1cc639928aac55f03e2086a811d02309d1454e2f2864ea2873d643a3852f2285454623082c6a11b0d6422a8dda8c6f18e46db85390b5e193a22fc45f090218e429e86369e1f42342c1475385d2452c78784e88d2b1a543a94f599eb2387a747c3851d1d453e23d89f0a29b419c7318f98a0ef094c1659076a2970a5c2eb85f6a26b078c89a4279898209e281ec34d20793d563128f548e33186438c4f7b8a9e3dea8a4c54f229106ce0e381b284e7049c1394003808a000a82cc11720b139e608e8e788793178c1e44fd38c323f4a36ac3590da9368e30e8da2a12317748484589821e1622825c355209541862f09060a017178c8054ee9872e3ba271dc5791c7542ae2b590aaa263078c898512b822e44aa862c1c121891fbe2af87ee879b11a41e650db88ea39227ebc47b1fad19f6229867ca113048486d503183ca40c26dcc1c11b71413e2ad90888e3f187438f4005807e00127c5c5eb209d16c62e68f8a868714ec2d841d38312074a142c3430509424616f90911c1938ee2f58f408e33130438c8e3a9693057c0b18b489ef73dec855511d84b644728a4cf59215503be08c80eea28f399c3a98630a28b179472651439b920aca8a0d0e509dd0b0617782c0a0571484293902aa27f0d542114e7583c239d289ec1db035544ee39686a5051d44e61a8841ea26f0d1419551359ce6147a0ccc041022619920c3c187033144ce2e284d6a263164410a824ca25f0324785512d823e1992895c26901e144a62be838ca24f17a41f95125819a028a6e8c1e31ba1448e04b80950a9544860b38b02a23f033c0f185950499447612c802aa23703340aa511981920e2a88bc13f005544562aa835908aa0dc2889c5ed1cad3dfe3128f7ea223031c049460f8b6616e4307510f868a0c9a886c9b708f2270a824c0752091442e2b6822ea213110c222839f0919441e12b8dc0a20b143430951038342064a880c39f090a10fa87fc5af0b7609fa39ec1ed0e7943f62ba84eea073043481c50fb81863a7287cc55b09ad039e07480e6a1ef00cc19b8e54a1eb0d1c03e50f38c02181c06e50f181c20532877c57d071143b601390ec84430d3c18b4219843214fc11050ed87b60c92818c12b206143ae19481aaa1d304ac3048355083d439e1a48324a1cb0c0c1a18316a1c70d3420d431b86620c6a870c1e500f9437e288855b0b3143763418182a1b703640825043808a410a130c011003201f20c6c18d04c14366007801700f940d63359034a0af415c07842798e5a1c2c272427381ee09cc13c85c09b8f0724018811b0186371a045c08b011a152a86bc3d721a9199e0178666a1ab04948034e93a1aa3a4a74cc45114913a4e749845b1d31435622a8e92a1a7033404680a2a1a301c403c838aa19f01dc03c84eb0a3d1ace09283d702091a4602e86b3053906ce021833509c2017434881b28dd7035408c83b301df03bc3758406a19b03847044dcb80ea372a369c1c1030e066a001c6d31caa000c18d4f4f86863d3a6e8c0cf1ba1432e1a9838ca19300cc19c8e54a18f099c08b80eca18b09ac6dc50c39caa17cc35882a0a18302ec85fc083013939ee0c38e7aa06740cc33150538cca198c33690358cea40d2819c67501e13f560958347084537c629a842e9bd31bfc02e47ef848207942cc47d7819a0e2a3c7c63b1d2e26e2377c3530b2a0e4a276c13b026e00aa274c56b0ba2387a269c5cd1fa90016020800516291336274840687cf064413043298ac613520dcc1252065013e1a3841e800b06e40228b6106520f6c5b5804f15f600145af85c50b9a13341f38b74800b013c57d804516c20ca41ed8b6b07c62dcc1e083b5000a126c59c404f837217347004005800a013c028840706261b343774329865201e4083432986522dac0228b6100862d046f48b7509a60414090812315f62d2c30985f30fde0ed47a78b5e89a706e406c8afb0b8a17341f3c1b900862d048298b4b0be61fbc3c783b504d22d7c2698b3a865301145b081b9024a0d1c2e2841e8373010c5a0804516c229ac0dc812507b60d1c082802720ba13b419443e1a0ba04020dcc043168201145b08a6b1be20f841f385c120ba06443eb81b9217701dc08047d7808a2d8453583e720ba2dac0218b4109d642ec5ba87d70be63cac5a54df180862d040228b611be213b453590bda0ba04226f8c043168201145b08df11bbe37a426d50bb89d613b43054e01824238027cac25d1f293d0627a8f4109dd3f2626e81df09a905060a08fc8a173179484e50b7819e0bea85ac5930b1a152a716c5bf1c5942ce2a481f503ee1d0a7e0cfc10eb542c61778634a15f04041f550ad848a1662855c5dd1c3d41a68348738a15315d428685969fdf15747f750a78e7217e27efcef108aa3f7a852d0a50c26105420b859f9ce616762cf85390b3942961c384b1070a375430950a38b86187a850c1771651427e703842ea13b0bbc3274f2f8c523cbc2fa509b890a1952845d08b0b0142660918106a12f1d3c3938580a12b0bbc6094e2d888e) (ReplayFast.packedGroup 6 0x1d343a38ff11c9641ec5255277898229347c5846924cd4876546921c9527119c549527583d60b3c9228e63056549ce12a8958a0f70e5c7c5846920f549c61ca83f915221cba937cdb5057549b686683f2a4d711ec933526983624722933c2dd04aa18741cb8133231610c46e6c5350a62373439f52658c2e1cb439787590e9a407a931cdb120fe1d1a373c25507f20e542eb82dd07922a44373518b85ba0954099918aa437174472751f18c3618f43ad921b0eb140761ca901c8e6b0b8439a51dd872a47c21dfc7150dc20efc8ee85f4a3df19a436f873923dd49861768e1ea4bf0b9483b4e7d872a0fe43348e7ca4bb15cc23d838ea4b71cbc37b84289da70eec7698428a4b3157431c518f82660b848c751b1826618747f6918b0d7246c421847458a0e166215bc2cf056e1d1292bc24505f549562a2821ca4a7156c26a501fa03e18a2928c9731ec22362927c3f91aad493609d835f088d450e2af821c9f0b38cc32c8f8522ed3d8617282cd04a640ac8a19066878f17541fc83950dca1c541e38f611b9d492e91e88d8a49323bc923c2e1228d49161679016a28f0b348a352439c0e478a920cdc91fd148fe0a881550112050a91ec2e1229948ae043814c8f131e2447888f31c5a155422e922aa4771d6c3825239a202150c8fc52379a8a35342f98d12a46b150c9145233890a421a918c55d0c650ade73182b6a45f2224445855518212d2601d8037169108867aa8220a45b11744a1522b88d23f42914c39f090a111a913c039006e0a0a912c5f107e234b41fc89aca447474c35c509b8bda426a910cf190c81487e3a88efea43b474c3a651418aea4502792cf250e250e3e1c78712a283141c8a084d49fe704cc23d8ff3085513960d884e4a4371cbc90cce3314ad485e2b98e1ea42b3664274521388fa26b2837d06f0e8d48464e6847b1371451e8a38734a41f2d4c0b38c909a77351469d83b5175548367678a54a41717447b2c47b1ec948261a483eaa40f16cc1f9520587da0fac1d08326a40704f47e552018bda121432851ff996247f65b5815f185947ee2348f6a84db09b43a651f9890a38ba60ac3f9182932565ab8c1702be3252770c5cd0bda3b828d6c133173946168bc8f40a0ff175c83f507d8af213ba80ec5d5203a373a7bfc39723593d5601d803909b908868c282209dc33dfc12b83a11eaa088409c81a31dc139fe27b907c991705bc14845fd8dc21c542fe85f909ee168c73f84d4991308640a5827a95972b2c645836b191147de09380f6a3eb1b641b851f3827a054a7f8c4c11fe147c61fc91ef9b9e47b68ee83b8a36b06a482891b51fc947ae28384d2a3d3096c2e04daf84aa36ba12dc25904b5479e28b83169b5f0e546d751e580f20e328f1c4531fcd45de2299176a3c3171479f51df867e19927fac5e31fe9477627b831109a9476e2f384ee8463010c01f8230a3b312dc0a883f523750eae1d585f89b5f178c6d74d5587f235528ebc04b009a13d280dc5d7203547568e9874d0c61474e2eb825104d9474609e9158a39f06c439451cd825e45628e5cb9d02ba1c4a8e4c56909f2174c27151c78bda0fa28e2c56309b1470e2bc85eb23514706230813d211d0e061c080bb0b0e14b41ba474988c204f43a451bf81aa03b21dec02f00660ef28d5c4c123553ae601380291d7146f61af835d223a00ac0cf827ca37703ac1dd51b9876a32b28dbc39f0b8146d618880eb0779373e2ea8dcea3671ae421791b18a621cba8d7c397026646b68c58b9ca357177c3974e1b845a386c27151a98b6246240f790e51e81469e35d91a58d361c9c11685831f8f06b47e351a389ee134a8adc25922b5463e1cb856d03da18742a88b9d231e16842d4918aa34315e42f584f0a33f036c07b518b8c3a1bdc37e872f1cce14cc15d4ba1869a0c5a5cec45123152d265ce8b491741463e2288359231d2cde65b8b3702f22fc28adc1ef22b546262b185b1231246628b9d1730285467601c80350431466e0a180db02a90d961b285868443414411084d6a33316c411084d2a32f009c0a1519581ce050a7f2c5cd1fc93fee2eb8ffaa327439426c51918196028a8c7ce0f231544860a2821e97bf31e461c816f17bd2f9e0a2827704312cb6596817917cd34565f5817916612ca65948be302f2323a601c30506c12e765d083b3076e34525a8cb3317da05e46594b27964e44846064b2782c6057c5a84b0196022c9a5a4cb9d07622e7a593cc8317c205e45934b019692300c0b38b00a31b2de45c8817915e92b065688ab102f22b02383c1b10e0d42ce8598e2d1c6944ee26085e1036244ea8c5c39706b210ba8c4c3050a95461e2b68582991b05540658edc969f2d3c646815f181546160d1802aa0fb41f426a5183860a0c5a8c0c5c50a123bbc87284daa2ff17541fc85f8a2fb05548bdc12901ed45e602683230055348603d841e9a2f04940824ba19a422e841da8d16a2ef0e5c21743a9a1ca13541a48fc8861b0c341d451759bee38241f94fc99f92147c26a47078ba615a427c84e30e0e17da8b9c023075145c630d83970e590b268598e2d05913cfe26e8fc903553af675e839b08ee3cfc3ac516f848a45b62af859a8d5307b412a81b1051e08b434d86a8998b33141028ae2a0e716bc839516b85ba24a28b4c4f70b05024678e80af012238d28b3c15916a5)) (q (ReplayFast.packedGroup 6 0x175c7b0870b1e6a48b2476c97308ba155423e8fd0901f48cc3c3c2f104d91c1e383826c8e17175c69792508e0f0b6438343c784da17c41e382450e160fc417885770e560fe407e8c2d21320bfa395c55f0b3213dc79c874f0e1e3abc3738a1a8e1748cc17843c78e16185c2eb826d05b217c41e3857723f20fc479c874d0e8e1c546e4872b04aa3f0c439839507f22a84334472b8be20fc44b983f901fa45fc61682950b9a41b408443c793160f1c445470b84da18ec178470792b221641e3c25524e909b61368912850f23b493488ee84db0f1c3858f7504da3e5c14388f1052e3e042dd8e5714a21cac7c587068e570f1c3858da502723dd41368f97050e23c414b8f810b76395c528872b04be3e543c387078e0e2932143c26d078e0a1c709428d8a9e18a2143c3c70e163dd41368f810b76395c3958f971f2a097c6d281390f0e203c0de85bf0b6a17c424384670ac60ea45a48c031c3a0a346ac8cf302020a1c0918d2696933f2426a807906aa3d0a546c34b0721284603180f6901f114c81388e3241a28d23c3c5791c76121c2f8918507a601b40358787055a0a5c2338b488e570f1c72e870a851b15e40de828c8e3b13042b88e0e8e170f1c1368f97101e1cac2eb870b058a0b0c29f85b50b761c744448a5111e208dc2a9856d052e3c3c38384f71c72293238ec3c70e160b142a2826d058616ec32a8469049e3e5c5088e930bae185c2aa8629173a0e5c52b470b878e09b47cb89cb025e203c395826d0c2e2e741cb84531f0a1c2c38e854f0c521d343a38e4b23c645dc23485311f163fec93488ec8e3b23bc443871d05a20b9c5464b9d8c2e284439588e310f60a5c6d882d105ce4872508c72b078e09b47cb813d058a151484d89cb05ce216491282d1117d203e1e3826d2162444c8048803827a121a395c3c704da3e5c12b8dfb24063f2c29f812f0b9a489c74988030e5615545ce862890070f1c1368f9724063a4c23385f110063b841f88a108e570f1c12b922704da3e5c407872b0bda3b8a60ac1e11be51cae1e3826d1f2e0b9c3954a1194220b9c6aa428d9ab230c41468cf284db09b44e64a3380e209323a9d0e524da420a136c26d05d2175c60a426d9ca209b42eb92211e7a118c4718a35052e42ec3a987070eb613dc51987150b92158471c917f0bde2842910c26d1db626e2728c3c70bae480c17589b9182b11ec910426d84da305452a8453072e186c21283c71ca223cc2338f390e9a2a947fd51938bde464a728c453072e10947ba8fcb111604bc72887471c9648442154f3f9e722e767038b9c982b09b42eb8f65139504fe12f813f05851cae2f883f11c86305450f426d8bae09b451b8a390bfb3cec85d426d878e3e54901813d1b4a0b14161853f0a8a15242da85bb1e7e43947a0824f078e36942eb85fd14aa23cc4458a4f0c2e0a5c6d882d1098209b22fec5bf088e11a42228449078e097c2dd85b51b4a175c39585fd1ee5464e28385750ab63d0475381d323254036806874c8f131964916472b8b6a3d5412783c71b4a17c41f885d70c321e2414b82e921761cac917478985d21e22917d22f0eb6474c93882d1143d42ee17492168bfb3cfc872839f0eb61d6438a8659245a0a5c8a585fd09ee0fd426b83ef217606aa916cf3911e145561229154a3df0fe48f7520d852e1c1a71cc4d521ca38e28dac09b06e941ee2e8926a9fe30b7c90b4feb85be095421f844508d204bc9378640878f375c1e34edb88c649623f7c1dd1c2a1fba744c75b0c8934be23e900a878f0f1c170895894af1d343a3872f1c96295a442c4c111092a4e1758906943b36cc32c8feb0565221627c901c8e8b1c7c7448eae878f0f1c4ac471d8c2e498a1e3c3c70e391b9e2ad8744878f272c1e38a930dce22144e6845d125a271a4a0c45d125b15ac7bd4885a4ae49d442c46e7878e251437389411e7613a2373ca9324ea34ba1e3ca9313961b9c2f8920107e239bc6ab9275078e0fe42bb8873048a45bc17b8cff1df23e6c76846e78be2480449643c78c4649d422e88851db63e2c2bc85eb08d21214373854f0c521d341e39225059a46a446c46e78be20fc430e86e714393b6e22e85d70c3a3b6c3958ff114363bfc1ca8fb69fe33dfc2a784f90c521d3c3878eae9eff287477f839523561d3276dc39f213612142a18447025e384677f87471b921c7a442c8870a9e18a43a7870f24d222147c58469090a17c41f8861d0dce21ca549c5ab049e0954129894311422a4c90089451a660b3c41f8e11128213a43ad85630dc248b48da4e1184aa250c69982cf1a5f495c41f4a9384aa17c4496c3f1249e24b238ec71d12b12a4629486448e5717c41f884c115220fe450d471da0f6175c7f88a950e5628dc8b887590e3a29549068e6c8e3b1cac5498a3720f63fc476d91130e392a4e2f88a1f07e2493a395ca9520f6175c7f88edb0e560e5c7bf472b8e5634bc83d472b9fe22a5483d85d71db626e41cb84530e561cbc37d874d1c2211a431a8a92a0f741ec49a4ff1a4e63fc483dc94308a6119c6ac4df19be20aea7f8c97d04aa24d27bfc72f0e9a3ce2697c5d7147228dc74985550c521d1c6cc92168e3b175c7498a9314a249dc1cb85d70e5e1bdc23383591efe15443898d2f056211a438e8f8b0ad22932549c3971fe2153c314874d15261cba7f8c3971e72) (ReplayFast.packedGroup 6 0xd5c22384690e7a129a1a7c5d71fe21c6418382b11bae175c3ad87150f0e322c26985b10b9a13dc1a7803b0bea17dc1ff82950fee41b40f687891eda46f47f54c8b860e27be6eb88c48f0f1d6c38a83070562375c2eb82970bf21cf61ff89a68e331c641838dd713823f1415847198562124430acdd71d25142e30a8e6c89df1cec39c86591b32407a255c15709550eae1529148860f0ac416f85d7060d0d76236844f1fa10c1e2aa845b08ea3f42158c2b102661cf2182c04300820a4a158cdd7055e0eac16f835d09de24b422487870e7a04bc0a9815101420b7c38582b1125a11242a784e90eba1c9c2b585d71916134c2d8919901ea13dc00e8305060e365c2c08feb0a160d8c38c89ee99170b7c2a784e90eb2196483388b89497134c83a90708f0f13bc8a58dd7055e0eac42944ef9bae0abc1d589a6884f3fe4218435d9bae0b7c2eb825506ba13bc3c38427140d1e1e277835d1496375c16f85d704aa1e1c213c555084d1e1e16f863b04aa0abc4368787048a1d6c37386a7140206c414782951f09292e1ae82df04aa07ac3c38ff70eb113be83d835d9bae0abc1d5899f1bae175c5258a0713e213bc8a58461059a21a446884d30b6246641a78f6d06ba07b47f54a4b8c760abc8c28f7519161d6c35382df0c76175c12a82af10ca292c7d68fff10c51e1e23d8e6c884f11547e88eff0f0e109c3a38d991b923e5a645c63b055e3c1c16f85d71c3e39b42978469191617e41fa84b9231311844ce5185a296458e6eb89a6a2970b3c277506b86b2113472f4fc588da39b43ac8e331b663f123c4c4d3035216c427b834f0bee0a5413d906b0f11172e2e58db69cff15441ac837d1cfe16028a4c07d055a028485dc1a904313c6678c8644a1271b9c6ef508390be41dc462507f81fa285a815c47b1fae10b27d5c2a51d1d3c1e14a8fac9be30d043324d559cce1d8435e86fb073611dc322852d086134ce46f8fab11d113be2eb84ee952b11b478345fd8252053a277c25505be40ac3158d551be10eae2fe8ee109de292c23082df04aa18642eb85f11a6641fc14a8f6105e611a454a8d591cda1d6c38a83ab0e5d41fe31d8fac9f9301ac07a8c8c9a6717c423082ff1ec211a479d8e6c949711fc16f82550c76175c230908f09723eb409783f5052a17e439d87391b6636647cb44ef8bfa3b842778d3314963f2431d85f1049209142308fad20df0ab403581271919292e16f8a4b09d21d6c38a906f052e45fc4da506f8632237a7b0d03b025612e2699c5fd1dc23f243bc82450492092c31d82f11ec11de623f84611a661de2820c53d0a8616623bbc07300e20ab2277c77709de26d2525c2df04aa18642eb8a2908fa0e5469786e30dca292a81dc4b9227212ea3bbc7770bf9409e10782150a953d8617c847f073e118492684b92322102c0aa87dd1be534ce06784ba8ef311fc23084b90976102c1c647779dc23d846998fc908fe11844ec84b9048a0924125840b081e1de43bb807c9a673f240fd847f073e0b7c31d8461249a3eb417891911a663314802c27702a93f2631d8fc385e20bea7cbd16305753e1617882f69eff37f417f46e981b645ea2fec9c10bae17f2355c4c120763aba277c2df04aa18ec2eb80fd1a5e3eb437482950d550c8628785ef0aea0c842774f7585e2495a645c2df04aa1cec39c8db31b321a8c15d8c8b1cd93d8616f84e90eb236cc230872b211d1cf62b9873c86330bac18c44198a9e18a43a687150bee10647154f4381ea04b279ad1d902a60de48da4f2783e2424a78bc12904fd3c3e2e8925c9dc309b44894e65852e401272cd23523f1394623c8f169c1f156c110c5cd0441383614b861d0ea6149c29192231cc937c68158f589aab1d1c2978dc91c190ea62f68485073e47e48438f6b0a860ea4914926d238d2e760f68a508d571aac148420b83d208dc10542878aea17bc28384ee84db375c143826d05de2e744e64c898bae0fe423c8faa9807055c63b4b9d8bae17f44e54a11803228425a4c2550c3604cc8c591b31be12a46071810894d3157c2cc47d786a61f5a528ca1b0565292e3ad8a910e5928861678fc31437398c31646e78aea1b9a143c28712b2095413685d705b246ba4c3c16714d10a1e14389b8930b11e49334789835232223c3d2650a4614a483786288e87159431c472b825e1c7a383c1ad051d0f1e2319238850f0a1c6df89ca863334bc23e86e524750a1e1e386230be21c1c3c3872b04aa1d0c3c4854f11de492c1fc839504aa189c2eb826d05b21d4c07e922d0e9e1d3438786a70dca1c541438e5907960c646e748ef89a606a48cc85b1069e00a41d283031c763c9c71288ed9912410218cc1ad063213dc2f584f28f13185c22e8f7f2492470c5254743873e17b4242924d0f12153c3a188bf0ea7185c14b82cd20ce455c3a6853323a51d0e1cf84d3233216c41a78015003a00a41ae87530e85203e733871e8f13188c22e8f3924921d1c6e4871f025e48a42a4854323111cae13687870e0e0f1c31185d705b2261c79c874f0e9a1c3c353871524d226142bc85eb235222c414b825122963f1c147470b8ad645221e3c3c70c2e189c2f887070abe091440783f10e1615dc2cc84f70e560e541fc8dcf15421cec39c907f0f111c2e13682d90e162884479898b08ba0b346d7470b8bae09b416c88ed0c4e)))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc14d867b01da03541bf45698bae0d5c2b0c61d04aa130e39784c28957175c30e825506ae003415883ff07f23b8479c874d0e5e12ac6cb8a1886af00342f8856107f20d5c1f88dd71542021415885d70c3a0fe412a855b0e5a47bc39d85cd1cd9158615883c99bae28c21e3c72d0dc611cc1e44085856200341e3839510021ff406f808504da0ffc2f883f10bae36fc5188f971dfe3614470874d0e2a35143c482cf10f113162e6841987fe1cb44f143c78be2003404283f104da175c12a861d08321cbc1e384c38e9a3bfa20cc3ff15410f1e30e82550bae0ac4006808504da0f1c1ff872d203a39f439d84f701d617e414a82970832298447e88850b9a09ec13f8a5d23de068c2dd85391efe13c220cc5c90ac247ba1e3c3ff0be20fc451583c71462153c5508fb720c50f1e6df87f70b92158450c86d70e4a3f442948e7e810b021400682b10bae0abc1e38eff0e9a130c1ca8a2b0a9e28843a9887911c2134c17884f70ada1062261c4610bae095430e8aa50e5d0f2e0228041079512ae2308aa4878f0034158835707530e544db4357810a118400682b106ae36fc55283f90562175c12a861d0e5e1cb43348e7d0d721cec36f80eb22fe0ee414b831111fa16c444c815103d604bc1bfc2dd05750d5e6df8a308467095416e815705750216158800d01be175c12a861d010a3bfc3a687150e5e148c79a8a1907f2373c7cb84f711d6134c510888281bf0e5c1ca8a18810b1c6415885d714920e5c6cb400d90fa037c242800d089244042a18e2e801b21f406f923301be21f42428f6b07520f1c13683ff1f2e037c43e85d70466153c831874d0e2a3adc2fc84ff09fa0a6c242839f249a0b742a790630e8e37243a686a70dc2095430e830503da15b438f812f245202bc1c483570e2e169c26184c507760ef406a80ed0ce619e40068e55010a0dfc5334233878e09b416e83a907fe3e5c4608255075249d443e80df0bae17c425581b10ae207b412a8f390e9e1d343a3869b0d4e372411944ab91de22321e3c0df10fa47e42a1846122010eae2b08f54875321f406f8485210e21f406f83c7090a0ea42eb91f91ed6150c880846104da0ffc4ec837d0aa215a42eb825511ea0a5c16d85f90e761ce43a08db30d46196c38f84ab05210ea606f887d23f214e42f885cd0751037e1d580df149523b61668e0c87570eac4f688ed04d927b67308cf310fa0abc23f846109720fd47ba89ec9e97058c61843ab99e621f41cf85f1075527b6158825513da3e5c41b82dd24e927b615885d711fa226414b82dd1f0641da476ce6107fe0ac44f68f97118d0eae47683ab1e963e1e2ab8a209e970ac443043aba33200741d548ed9cc227b21d5c55b0b9a3d5412291990b62134c0d483150a2a0eac4764edb8a0e1362730ccf31db621f271bc0751f0d33ce16e80df04da33cc71b82af07120df41788d529c6f0ffc15885d704aa298422c8f9705ba23ec93a88931dfe1d3438a91a31d6d33ce679887d08c6037c136838908ae38461be8d7c99e70ac44ed40df90fa1184730853d08fe037c09783bf19e5364e038838c99e70ac44f0845d1c2115a62b484f91f891c0e38184a69917398c3aa49878a9e3d2a43ecc8b130e21f42bb850b04da0ffc7f8862708b2421c2338d8507a60a1c4dd81b119e6156c0dd8ddd1c6d23961ff874d0ea21c5432d8eb71b26129a43ec87d08ba21f4645898711ca292e22b826c91cb120c7178539077e270243ecc8b130e17b42eb8255149609b41ff8ff11f2e3fdc2a786290e9e1d343a3869b0d4e1c546e48eb709ee13e443e857909e206b416d81ed0ada08ce119871e90fb095447282db09a649d443e4ff79916261c4de4ff19916261c7f5cdd71381292e64589870bda09542418f6b1c5e194429c85450ace0b641df89c124ea26f42a786290e9e1c3c39392690a9e21f43a98a4b11c920162eb82550c3a3eb493a901b059a3fac2a786290e9a1c543978fcf154a21f440288070f1223927f5c2550c3a28ec43f88e723461aaa7d6c5d704aa18745208fad14793e1631085ed0b820fcc6fb83e1824a0f823fbc5610b920ffc37087150fed2aa62298d96930f3e14224844b1dc2120c25d8ef91fd629f44c38aa89fd70e5c2eb82550c3a1cbc35c8fec9fa30ffc1cb917113c53f168458eb69f5b13e43554f978bae0a5c16690150bf13e161cb8f358bae365a783c37106f212f2736c5f9052e23f2645cc8b0562270a645cdd71915365e16e8b488eab09543aa4c8b8562322c22989e099170e5c2eb82550c3a27b477f874d0e8e1cbc7258531026645da4f6c2b113c1278e334873b0dbe1fde8f68eb68e33119479e45cb88ca172a285c483210d13960f682b2884f04bc79a43bf88ca18e21ccc9ed07f6278a1a7cdb31c66109a183c3fb13d10ac66eb82b1060e0d3c285834f1bae0c1c3fb825505be1d646d981eb0e7e27021a7c5d71fe20b7c3ac8db30fee41dc0f583071bae1d741588c8b060e375c2b982df069e1d646d9871f025e1d6c38a86e10eba1c3c15885d70c3a420c4d3855b0b9a0ffc75b8457077e47742fc84f701aa26d414d84d5073e03b418890e50ce60ee414386cf0e320e644e9831b09c9322e2b9872713b208dc42fc37d0aa2161a3fbc34f060e1e1e6eb885e8e7b15ac2c047198b4e1d7c32d875d0e321c6c2ac885e8e33) (ReplayFast.packedGroup 6 0x15ac23e85db0c791b5e12291428d6b113471190030c821bec2d18a948d47156c28890df1db236f42cb8e6b0c1919ee8919194811f023c0a1467399220564334c08716a5199e1a990e08c9b2dcc0af8c348c73118c31c46378bb6393a319c2510e59170e23685698c8619f43ac418f83aa063c0da4565838239ea2b0c107020217a482e45338b8618ca262c3f5076a3c1a261c0f7029912ae37d921e88bf0ce419e91148833034c333440386b21c6a1e5c359089a0dd21dfc4810a7214f484085b9087d0ee622e8dae87530bfc2cd82a31f55069e1cb8aa8810b17ac83e400d810a292c30e82550bae00340d383a907720a5c1df83ca87730fe41ca85f107710f2e1d481a7010a003415885f1079611741ca844904aa187422888e909023dac25c903b11ea01dc09291ab05b607b40d881bb0d720aec6018bf88797117447e43bf810a112479e43a9810a292c158800d010a069c1e588ed0562003404281a707960a5c22485f108060efc1d484811ed63d8481d8a2500ee06c40dd8cda877f003404281a705620f2c14b8403089218741df86370aca0b6442a82cb20ee2a3c91144038562003404284491e7a28c21e5c8e108a2115c22e88d71dc2117c46f43c7848a1fba1dcd17f0e761cb45448aa102560d5e69082ac84db0b2c44c41a7810a292c042845d034e0214224800d0be209b4240835684db17c400680850892172c2eb82550c3a0ea41ca83f906ae11a4933907f04d90ea62288a168703093417f41a7810a292c042845d034d09b680586e30e5a2a847d08a72834f0ac42e589e0810b069c1ca83a9001a22ec1c081a7072a021400685d70be20ee41e38577079609b41f883ff1a8a0b3c77f874d0e2a17e4201846911ca157c42a4403852a3dac72685af0b764594616828920e6377c67743cb89021184840903b1ec212e42d785bb1e2d0f1e1dc8381034e0e54042800d0be20f1c13683f107fe351416783891af223bc1be8874878f120423084bb20760ef603c8d928773069c1ca8397001a26aa1d4c381034e169c30e8297059a47521c0c1a7072a00341bfcdd713690d5e7b084b9097640ec17f835100e23f24122838c860b15dc8b7429983b60bfa0d3c00d0bae17c40d3830506fe148c314874d0dc21b9438a83bd077217e42fa833b05360a641c083cb15422a941f884b309220d5a1c0c5d70a4618a43a687150bf20a6414d85f506761304042800d0be22a8455283f1095a12cc2488f6b14fa2a743fc90fa86ff069c2eb856086af29f487d8a9c860b175c12a81a7010a00341ff83f91dc20c1426085230c521d3438a8357154a11841bf855b07020a5c2f988db0a0e2ab21c0c5770bee2a2427b85990b2e0bcc257863486ff13042eb8a8f059e0b745a48a1323d621c21abc1a704aa175c00683f907fe3b8418285230c521d3437083bd0982100c2008aa508c20d5c1bf82971b2e235a1bfc6290e9a1c5435380850bae09542fb84f706fe15e42f58e6f09e20b64383437f801a1d4c46d435794fa148c31487471b921d3438a874f0e4e1a6c36c85290a662a3c16783570bee0a5417f82f9046a0b6415d815920210d5e27b84d310ea1dbc27f8e9d01820e02182c61d0985069e00685d70be2095430e83571bae069c182826d07e22a841e383a8860b375c04285d704aa1874182837f08321cb21bfc1a71bae0d5c2eb873b0bf20a5c46241a7834e0d5c00685d70be2095430e837f04da0fc4550855b09890dfe6eb81a7010a0d5c2eb82550c3a0c141bf841989822a9425684611ed6365c51e437f8e5a19a439d86df0bf20eec14a80eb05fe09ec122824b00723b7425690ff1c990c160d383570bae095430e8aa119621cbc39686690d721cec36f85f907760a5407582ff048a1c7c0978159029a40a45b541a7801a17c41ab830504da0fc46eb81a707522a841bf43a98bae095430e88df052e17e439d8aa10e59069e1ab85f1001a0c141f88dd704da02142eb82550c3a2a841d481a714510ea6182826d06ff175c12a861d078d069e2e6872d0cd2106439d86df0a7217e42fa83bb052a13dc27c80eb04f628940d381a30bd606d4278430586ae021400685d704aa187415783a906fe12ac39683050dc61cec2fc829711f2221447a85790bd63dac84084691a6512ae2eb8aa5154211842568f6b1b2e3eb2182c37f055e187412a85d7010a0d5c1d484910e5e1cb4334901d1cfa1ae4352873b0dbe00bc07585f907720a5414d829906760bfc17c827b05b20c1425584610ad212b47b58d97100915a60ed8cb11d3a02c405d824d04262ba2255c72b02a10dfe157861d04aa175c0428357075200341bf88df052e17e439d872d09822a942b48aa086ff0034157861d04aa175c0428357075228a41bf84ab09822a942b4ca25095a3daa255c72d0cd21cec36f85f90bea0eec14a84f709f203ac512827b0af217ac0e984f087530efc23285390aca2a946db872d0cd216bc39d86df0c9a17e41dd86b5052a03ac64682fe86af021400685d704aa0fd41ff83f91dc20dfc1ab861d077e119422f85650c6e2a9416c872f0d7221540f59077057604cc46b437f8bae172c1abc37f08c20d5a1bfc4b909020d5e16e8b49142d0216158800d075202142be85d704aa0d5c2558f970ad214cc26085230c521d343a386e10e2a37241dd83b90bf217d419d82990a02)) (q (ReplayFast.packedGroup 6 0x344c14b879f144235123bdc03500721ccc02f877b0756017c41282d100d6004c03681b50f5e0ab414b8cd703623b6c40b47858f2e1e12116c1ed04591fbe2b691a68fbf017c3ef47e79ed61f8e24183248f4732fc3d18adc80bf0eac02f47a3840a33f23d0c03900763d5426d854d22d11e5e01b803904ca099c5ca4785806e00e4660826b1745017e02f87da8e9313dc715405f85da1fbc3d0879700be11745de87e680bf1e843cb87850fde017c146892d0e8e1e8c6cc888d08d21d223d0c05f08aa24b43cd479780be15ac3d087e308ba3dea3c2c05f0f0a1edc53387968f0b017c2a782e3229a1e1440d879f1d6a0ac43f6481b80be15ac79c845d0e8e3dec6cc84e91d6a1e9a3c2c05f0efa25043c247ef9e0623d23f5c45b1c21017e02f87ef0fd5017e2aa87ef0076206c02f8ea30f0a1fb43b682d10ba215cc7ac82e90f3d017e02f8011001e0054707481b806a00e439947fd8aea206a31fc2cf0c7d1fbe3fe908d0fde425e01d8ea29db7156c76d47ef8fde1e9a846c7fd0f493e661718f989d6300dc01c8eb10b6d3b6e01c803b1db53ace2e68eb28edf1dbc389508b88a6155478a8712977b00dc01a846102a92ed62e284da97232e445da84a51779421e3ae87270e79420e2b58582a0fb15742994b9f807200ec5cf44198082106283dc55b09b119860208660a0eb00d401d8aef1ad60dac6c050738b46393a812c37d212d40862a7862c9807397c29a8c02a03f04cc2ab82cf08de423280ec5552119403e0b9816b17dd327659a816f15f92ede61e900f17c92e3e64e91b9171d2e7e2e28f8894a3046c5cf4a1b8bda40923abc44b0ead1ef66b08d77076a2eda3d4c7a9001a1ef22e4c55714a10ad6129845d0aaa0ad215bc45d056d0ad61668a1b05690eae2e483aaa03711f43e1501988f61f1a277c5d109de17da15dc5dd04aa0aea80ac3311ca9404619a8e54a01b03c433a90dca0170ccc74e4419821a1062801c33322593a5645588c5059e20aa3c7ce950f1d020e04180bd013917d639d85f49d43020404e400980120272714c5831c52373a528c1eb14a109b6750899904da23f2395c72b141d1aa62f0857105b61aa27ffc95111520b344854aad912e2144556886e9d433a8416882cf116d3fe67e88a549fef10dc2454ff18be60a7a7f4c44d14913f6e01881c91d393f4622a845b14713f261be888a9f8f11e47ef4fc584a20a3a71bce3707230d441c849fd93fa27227dbc53f0a8a1662771c5cd244e3b8a7d7c4830ca127f677089fc9f5b0d4474784229cef0d4473b4fab9dc227227cbccb51afa12746c54f83996a36142528d7c9efb128c2508d789ecf1744236844b144228a48534f41944217e279dd00d0c593cd6237842c9cff17948404e7d8736408228ec51b0a3a01f21f9c5af0b660fca6dac5ed073e0fca381c44f0e0619646d74d958af217ac8eb4d399dca32ea40dc50d23b506e61a390ed037120660eb81b490172574405881b238220621f9c049009a0fca3e9c7d30fa200aa40cc81908ea271a40dc80b12ba206423e89b0903311a440d88191cfd20362dd917490172574177895d101604f469c480b901611cc4d8480b9b2a11a4405880d1cf936562348d9488630b947b98db51c890d6e1ad84309e2f03647ed4f07809a43d275bc77705e93aae2378475148d39fe09e90b29cfb04f41644d39a452150c84d4ba99a722ea41da8d429cf704cc1cd8431101f203c37e422d8ae208b2736c1e1049936be22a8efe9aab0b7c6d7452f890245821a7c15916b10aee23b839b1aaa0d3c15d87590a5e1912735c25314a139862ed847d0c89394e2e68623073e12142f691e890fb155c43e4221874a0e9c29e82209c1b0e5c39743778cbe0ae21b9c3770a4a0dca703c0a1043137a672981829497292c3a34dcf8a9e18aa6dfc4f509e20c24873422d85b61d540d88eab045936de5a68c8702be301a600cc0f02be2d4a5a2cb4502be3002160c5770581368e7be842c94a7188c8db4a2f9442294c1fb8a2e9b273a5c4e1422186be088269bce6309c934ce2b6854f0c521d3c34d82370e523f1c7154ba7974e0edc69b446b88d62702690cb4b180a057c6424cf3926200344bc456580861592601c1331fd216ac2154b49873604cc2184ae9827a4022556c00d059e2112554c5751e81062e13d818b03f12a96006893c9543003448d4a9d8abe42b254ac69b1c31252e4a5800d13252a26067838a8e571cac4cc47ef8ba21fbc79c4a7d93020ac449d4a6785d224b2525cd991c812486490896893db27b44b04a299c963d9a512cf01133d28861ff8ee09427046c0c18e53053927b6158891892430ac449049e38562249a4c2c56b134523d623a8fe291df190c320852f20310ea62af8245075123b61778e5691cb178c4c248df8bba191246dc4610975235e1fb8a2c8d6f0b9435b48bb8c7a17744a6488d8ad6190a442c237221521d61ca83f710e921f60f582cf22ad21d630e825501fa178c7d74871819e0e32402c4791de1200692190628ffb3cec72047f98bba3d923fbce4b1b92368a3f7c7471b3215cc93047898a9e418a3b7ce071e711d4e2c8854a8cab0bbc6fd85450ca91d062bb90808e73174c2a784f91e5d1cae00689508e4b1a3436246a38b8a1a8a38cc5110b391a8e2bb85e50d45140e6f485028e2f486c1be8dc48e0f) (ReplayFast.packedGroup 6 0x8403981b49c5f120c7174e53839a3a7271fcf93094d38b614b85d70bf1075e0da81d703b2183238bc4570e2d384603c8f908503309c1b58ac683bf077c0f282809c1f0b6c0084e0da3ae204a6f3c1ef2205375603682590369374606990c69b8700b405e8e5486cb154439383650e351aae16686aa8a5314b4294925a859304f41644dbf8b8a17026dac52108da3d726c9c5632265364609490e285ef0bdc69ac1db00d919162ee85210df611b430c844b072e10a429685310c8a18ce31987588a4311b43af85210c81248e2f385090b87171430645218bba11b43af888d0b86148448a45c38ebe1d44236844f20011486290875f08da1c1448c4521a4b2148469a85c308da1d7c44690a3124617744c286449a6b170c236875f144e2692290c44908da1d7c3a88d350c86148431489189a6b11b43af87048b8711b43af8a270ea2170c382888d1a69170e2e1852120c534d648c89152146245a680c3591b5e115484f43bb877617e4075829504fd33f604580a299bb45640f882571fca158c0d4912099af08dc8c344038c36100a663c2ef1d51331628885968417154c1054373805a00cc1b94cbf8bd2103476c438d819a0e32646c387097d1d062f28740977b119483e4b9788fa03f471f8b96975f032c1264b9f8bc2069a5cec0dd22f52e5e23e8dd295b7182417f4ad5854e0bfa1b9c37d06e51ebe3d78f0a841700b4018820a957b4314135868d0cf21d92542c26720b1003e0078e7694eb003c7d6451d801e147252bc00f1ca514be007852e9497003c78342c9801e0b22351c00f0d45167e007859e8753003c1d44a1b801e42ca4a0c00f22c1248600791bc91eb003c8bc4875801e3232276c00f09d9096e007825a904b003c8ae481f801e454240dc00f1d1d205e007911c9023003c73a480d801e44d2163c00f058d1fce0078dd08fdb003c85247e7801e38b23efc00f20791f6e0078fcc8fab003c76e47d1801e3baa3e6c00f1d991d2e007874a8f93003c6c847c5801e39ca3e0c00f1bcd00ae007802a80fb003c03e420195c208046614097812e0d822dec5b90b7a16cc85e47bb801e0d4473447b79dda05dc0b28bf28f6712447b347af818e3ada3d4c47310e91d8e02287628f4f186c70647a585ce3f82008c25300211e8602290028f3f095c771479b859a39aa3cbc5bf1019159601885648f2b12446c947919dc2248235ac46d0d69136604a84d88f1b150c6df478588f23e923b2c10d0ec9035606a90c68f03121450d439d8bda3eba1adc39d06b51dfe2e68f8e8efb173483642838b9a0a0a13fc5cd04fd1dee2428db48eeb0b848d847718c36295a3b6c5cd22c90e6651083988ed3156c8a047678ba2408a1d6c5cd07591d9606980ec8ec7030c80a47558eaa326465c817d16711d563aa8d5b02ca2dca3aac16902ce2d6a355c6591b66094c83385270565199e5258efe8cbf30c45b7815f1969193e0ac8b0e8c5f055c61845b78b6e1f822efc5af0b660fba2dbc7cb0b6e3c0c23a8e490f3916de79e87dc8b63047408d85f88b0b0134024839f224d15360b281611621136e24f8ca889b3003c0fa91168503173414043ab87ae3e821d0c1230202041c1f2905c86cf003c6ea4313801e199a180c301065e0c4a13ec129069a108c20d860121e609cc1d0831680df01d4039851e80db173413e406b94423eac1fb897680d30df44ac405f801e01f473a81e30c1900ee00780cf1ba239d430640398ab614448994037801e012453a403588a63c548bb4013859e3f7a007c035006e00ec00785b10ece00e4828855b0f7608dc2b685cd09b613dc00987b71c5500de007803b0b62003c01c803b20a200dc3b2805f0eea00343b6405f801e1d9412a80390076173426d84f7006a004c30b8eb10a121dc201bc03700260b3c02f872300d201ac32f875480d7156c3d24069801e17342b682370f41017e00986590c5500de00780390076153482840359d66003a009c00f0b9a00dc01c8dc3075600dc007803904f60a9c40f87a90fe500461668b9c801f003c3e8803506fa1f24034806f071a1f7c036805f0f9a00443ea851f09f241d2008c78107561f6c00787df00be01ac3b482d10f9a130430b8013007617948f080110a721f04327909d2102177c16c87b30f8a3e8c3cd406b807200ec036806f173e158c28f84d8806b00d43b4806b00d201bc007838d0f0200dc01c803b0b6e0eac3ed8781001e01a4037838d06ce1c8c32c858486cf003c3e8856d07561f6c2aa8586806b003c3e8856d07561f6c2aa87810c2e01a4037838d006a00ec03681fb03d20b4411b824d15b63404542836f06ce18ba2dbccc7175e09ac69a45858aaa18ac314836f006e00d401c8abd04d62b521d7c4f70b0901ae11a919c802b153c91e401180de005402f832700d60044241840d215d017e009801500de1f9c71d400fa12e00d401c87330756004c036800f0f1a1dd440f82d1036a1e9c12883ab103e185c01b80390076156c76d84d90fda204427b85e103621aac66e83af172d003e01a80390e6601ac036800f055a1df43b183ab0f22017c3ca803500721dec2db877f05de0b9c662477b80da004c0da806b0022344c67082890202303a007c06d00d61dec156800f00da01ac15687850f2d003e01b80350022003c5de82f9029a0bbc0a1479780da01ac156806f0846))) (q (q (ReplayFast.packedGroup 6 0x3d241aa834d006602a2638c213238900ce576900316360bcc6ee80331dce34e4690905d038e42ca3efc5e518e212c42568415082e05440a980870fbe02a47b480650b8a017a3efc5e50c12180c17f805f0196005c3ef8f889ed3021c2be80a9019609343a5821314223da45a3c2a700d92c2e5858b4705122cf2638cdcb18e21e547d080ad0afa09346eb862115da192c8338355083604a40a682112185419e6e5857d0f2a09342f28e831f4531c62be8dcb0722179431082ff21d2181c1539099173a05340438c712006419c2bf8c3702d62dd2861c151029a119c10b84350a953a0e1a6841b0b8a3a0a859c11b0185400e5b38c6502d6309a7a3c39b0ee9017e065805e9dcb3794638815720463adc2bf8c3695df3b946258bf302da3262573c0af1d8d2b7656e8aef0afe2b9a772cee518c205845ee4ee582b63d1a5e3cbc7173502a66f29003015215fc772509f86a212c46c6ce1108412f1e5e3857f17712d6e0ac8b5a987f35f4686857f1b192c6e61f8b1b02b2055c58350039bca31c40ac8b66815302a46384ec7a0ba3b1c591815f17b93b1e0ac8157162918be65a862f18d52c7e8238d7c8c9f427c58f864f1d8d37966f28c7a98d331a40ab8c2e960705840b28b0296672fb40bb8b329627400c58950af8112028a856c43708cd378627a8e3b032237825f8cbf1196e05bc624492f8baa175c2e9892ea14f0df44584b0980822c22851c34d230501ee03d90a280eb01d4038841ea14b0d5428f90a380ee107a84fcb1f17ad2f465ed8bd1179531468af8b7097972f2c0b1815718a1427609582ac9f53078c57a4dff823637fa76dc211042e152a5bdc53d1f512de629c92548beb1cb42fa434796f62de2195c347065509861308eda9a0b04cc80e4be1859a0b444234b878256427255dc02f006600b455d4b09808a2c225bccbe116f204445c34c6d86fa22fa619c48502852dc6011919696272dc40b18b1297b72f6c0ab815d18652f6e5ed816318d92fa60b78be897a315fc5e84bfb9a0a058c5fd509d83ba0ab284bc14515d93bd61a38ef4a0fb01ec1564f89a32233647c44c3b82be059c6124bd382da30ea5e8cbd302ae05746124aff80822bfa58dcb1b02be2f42061c0c3067e3a725e9cc6302c62f4a5fec033018641f25e5cbcb02ba2ff282bc15702c2058c62f4b7b822a2dea597cbe920ae2cba848d0eb00520c92846d123005541f619b8e9c96ef099c5bb4aff808600fc57f50758096075403e4eb79d6e314a836cdc10b76171a833cb4318a605ac5ff4eb798f6055c5ff4eb18f6e2d6c64c815f18392bce7588eb6959f2b3c5795033805e40ca7d7c1d11f5d294608c8a5097ab2f540b08c5ca0c732ac5b381651aa52c46010802502852bb657687b716214146061905097c3045c08a810d17c13b6e86c814295eb011c76d4acf959e05640ab8af0959f2de455ac16b15e92ac686c80a2817f2ad456780bf01722ac2567cacf01662cba55ac0bb018602d455a505d98962ce40b58bf2a0af05e4654505396ce057c6134b7b8236043c5bd5051816a2d9a800d00117253f861a58fe0a09b128c6834e298a9e38a281ecb4318f6057c5ff4fe1819a3f82811cc65204632aa412c6210af2448c4124b8386fa44525bbc11720ae0a82579caf31706057c5bb502382ae309a80acf2d02992c2601f8b08a023007c05140b7818202da807c2031e29403661b815f16e9400e0b3815f18652dfe0b3815f16fd2b160af8ac4816f02dc59c50019702057c57d4fe1a1b244927edc04520213f3608a900c9f5f0d048614fad87c604227d2c77d02013e8e2b184d58b8a135217bc2a305ed3e4e23789c299f3173413a85c099b3084c8c84cd3808600fc5924cd199a633440e781c319b133466698cd1038e33e2669c1c503a207346694f91831237f27c7c26705a53bae2a5843d0cf536d608d8fda9ad304945254c9d83a2477a5dbc21322792e5e2ed8b968f670e5c3d9479784be1e5a14dc3971b69044e14d8291022617e2588cbcf187a057c58c4aed95da05c40ad816d15f92bb65db815902ae2c12572c7a31dd6055c0ae8b108f471e8c7758c9c8f472c5c5e48179188d195e32b87a315da0da457247a386d60db46b446579ac62b9c1b78d7c84031e8c32b82009ef714a48f84f698b7616d47b44f67819639b2734c5e3073611546cb47c99cd20e141c387c906ce092417e42bb82660aea7aec39b08f210aa7aac5630a9518fe0f5863e9e7b07ac1679090801f011c00741198232047408f8b869e2b00bc8294f07819a0d2c1c54eed819e16548654eeb82b2403a519c077146521ce41f80fd10e52c7e07c8ec702ae057c58f4ee384a60954454485986fa216276ec23704593b6e063807c9a3f321469284a51a3d076602581d900f922964528ecd8bba49726e2cdc51119218e1cd839710c53ade8268d7e9bd337a41504eb580ea01ec1264eb380d22572638cc5318ca15fc6384a938bd22a4a758c49d093635e2549d2090c150b8e171898b05b62512171c2e315253a5e17382e105da242a147c5dd051d26de23989b69d1f11d4909478f9d2e1e3a0fcc023005207e23cac07b00ee106a3c7c78f0f2a28e2457c8af04a2241273bc8ad04a2240273ac90b04a222da739c2d905f539ae23a888c9cd30e1c1c283670c26165417e41b5854e0be2039c0af015a) (ReplayFast.packedGroup 6 0x12946c14ca5996a361424d8d8a89b7355c2508c98893f3df4658849f1955125e76884db195d125671b8e748927124c24b849519493b4625084a31ae93ae60668cfc9ceb32e42508d869c6f124c24b8cb082ef2cd40bb8bee9297252c5044e2788da112c1cb8f7a9b1f15dc8b64d71984630dc2708bf8982f35c46c784e119e92d5e5888b7101c242321bbc1eb06ed2c3e587816102be2d5a587cc1702ca2c3a53eca4514fa2922710c35506a216726d6c5d121b60a5c7e04d8d9f5627ea123c3971da50906120824700f935ae70b8eb09ac7356c64c849d1aa5340e23789bc99af0954129889e996f0b840084c7985c2264a520c44b148131c622789f0988b3e5c6228cab092e35fa622c495094632e25f4c54f0de52d465a88c45185e057c5b64bdd82e62caa114c37d13990896768822504522d025edc13305352f5e11b885097a33c2c59bc53917b5193659b8de48a7314e43264b3782c6013a594c57d1c6d1f7e6c58f4b196908465e882110fbe2f5c5ee857f17d12c9e5938b2895cb3e6c59b4a51822a294214dc44b05350b7e0978ae485770b7c15d49b788ea26da52bcee31ce91dee2a98cd6830f07040c345198ef6295a0d2c519034931ae2b691a4898b0ecc262403b86a200ea601c46f180524862e6892098d3362c65a815d18d531465b78cb502b231aa624cc7717f2057c5a04c4582c6059c5874c41a42211d47c94c398b5e481a609c3b717fd1e464e4879113f92ffe6b58d631a052fc66bf90451a1d2fb611b888a97bf3884713908297bb32dc63c857f19512f5e61c8c490afe310259bc1d3037a09640364b09857a0bc2580c1db1e9e42420d2c1a51b25180e4be8455131114ce832858684eb09d4634815d02c62f5a13acc4517da05bc659418d831a312c5f9816f1971063613a815702ba30d2019c033031a14cc1f881292076051c84486030a66063409483f1227215f40198f6b214a40ec0a390891dc9200e0a283808a6700cc0c690890a66200c0a28602900700cc299818d2112200c70b8acb828e0e02401c5330066304c2f2818d0afa0bcc0a980db17fe2b2c25d45bf828a3b1a299c5e5031a188417f8ad50c0e2e72186c5bf18c906367d0818d0a660c340a480330c07385c1c0453380660c34299857d159612ec1f84533861a15f456585328a73059c0b18b148a6700cc78485390a66150c0c6808718260c34401808905de0bcc6288b010c062e847c44b01806612ec78485390a66150c2f2860d0b6610fc749865e900712ec32784431d250c360c6830d010e1e560a48ec6861b200c1a88033031a1e541869128900700cc0c687951ed615f425d904b010e431a3cac18d0afa1e541a8838c8f2b06340438bdc8657068426e430da092033425d418d9f4200cc0c68f6b0afa0cac186815507e2124423090a5029a15f45658e17017e2c243ca8eb116262f6c17782f31006060c5b88b010d0a2e8455d8c9c861b00cc7b5818d0afa0fc403a90a5015a2cdc18690c6966f40ec8f284ba96272c4c59b4bdb97e632e40bc8b3895970d4443847df97b62fc2186c351096636320c6c18d054e0c323cacc271afe05e45b3430d80663c2429c818d0b9a36b42f28c130f2a3dac16c857d04fe09ec306877f049e13dc1aa81a909a20bfc51988711f52106c46d8acb061a2f7c167891913a61f7c4da4bdf92b623fc3ef895495972c9c56547958c42049482f44398392071465e418d80663c2429c8c130bca18840a68bdf02aa0bbc638818d082a105c2308b111d7247820c6c033182605345ef81550afa3c2429c85451bae0bbc31085e50f2a372c233824d026e10e410f818d1b7d3ae6121823f04c131c61a68f6d1742171475c4bdf8afa05545e5814d1e3a43545eec2ff0c12431a5e5c4b30711200e08a810f17011e8e08a811b174516fe5b381731afd0e063d18ae504eb2f740b18c6e84232f2c5ef4033806608440a28033042204a413a857d213e107c1a681470cad09d60198211028a00cc10880db025203dc1538211006618842f28c71100612c4240864b01b604a407b85cd028e183413a806d0b7e0e042648656861b214c423883910aa239442b42758b9a036c13a85c1061a430c2658ed6a0bb158c33d480381b62ffc40190c304e531c6108803301b604a40da80f69803300464843818b820af433d4211a0ba021c2be8c71070242942f5857907e2120403a803320ba022431090af20ce08447aa83610f1a00a46fe506798e243a417f4c71a16612c4019905d0112435c6389191218d31c682e803321ae42cc25890c70c42419c32582111eaa428c63850b387020fc2806d00d19754176859905c870300cc1c08481095a431486586210bca105420b80890286436400c82ff0fa221d286cc60701cd432e86280870066435c1778eb0a18f3794806903d0afe414a862c381216712b40aa4e83816a02ec55c43818afa3a0c30487951b960e0474180330c42417430490b30c96121c17f843d1db5430e21d9172a167182417c4e839b96417401985e51d063e8c85750678066435c758505d8066121c21b8154a0a7414c6554f69990a2fcc1448c769e9342245764d638afe358a5ffc3f1025245ec20d85cd06aa18323efc0fd20c102a6087811b1809013e61b8bff0afe309a019c57d0fbe427c1f88491095a05440a981292112021c027841f1612)) (q (ReplayFast.packedGroup 6 0x5d40b4817d162d05c6549834f188e05c459a4a9395262c645ee8c3c963305740b38b1895270d3c64b4a9185ca25520adc2d902b528362488a0c8e2f0ffc38b497395221db2295c15d12e502ce04d80b287db10441f6441d88e61072255c4551c46393c1ac85a3095610a2089c5d7022514a629585288c7f155c31f43ed87da2a4a66bc9c91dc2267a66ac01f2321204606783511021035608b80d48b930b3c2e44cd3806e33161798eb09967019c030838a994b0f8c0834c9387e2088263ec34103312cfe1ac8da2967b354c2528d56807f010c01f8cd3167a129459f47538b161d4a603c11102362fca5e9c57717d52bce12585450a7e1f1428a85970696494a502c9e312dd26ce57989b291b3188c6f5415b91b205940ad8b2282c328140b08bd317c52d165a28c7c979b01e483e416182c2056c5e64a05990e301c0ab8c5693f3275c50289f8991f15dc2454c71801a234262fc5d1210a17e2552caa51305223e0e38fda90873a0c0598ad2845f15cc117422b9086213c116888e844b089467f8cd504562d0a528c53f1d59251e2e885dd128d0fb62d785b307d9251e2ec894693f33b844fc43d987b23aea275ca5118be35dc19d8d5e83b30764275806e837b23d40de4a51867a31c208cca510232323a550caa112c520ce414882d106600344134c8f9902045c08d8b8c98e30cdc19f8d6498bf0ce41a08d6098bb104c208807c98b3139c2bd4c4398da230261ac12b08352bce1fb8af2985f0e2424f4c0d932a22544eb894d1dba296a5f7c23710dd2f662ad8cc48adf17441c74477937a11dc4d843c5898215c4201427983620ba42b784c104a2176c5ec872d04f21a941e2829297d7156c2cd4bd98ae60ba41288fcf1d110ebe11a83ae97ab447c3094a3b924628ea552caa5148d08362a9823703d208325e4c9bf178300344884ba98bb611dc78c4ba7945a33cc4f44ba58fa22b52091c12320bd2d66309911f05f92d563a5860a93c7278c50549ed93da2772550c9df154226a2599c5d1242d17d612985f496630c2404b4b218d7615e463547a78eb61d6490c87a68c23179c2e28610963b04a477a41f586ce0bfa0ebc19103ad064e0fa825d03252c3e29e85430b2d2be62e6827f0b7618324fec5b30b721832439c9fd10e6325a562c973187a05ec5e449b393360ffc4d94a4190323dfa06ac02f1f1a0352059ce8301662ce20ecc349219e076246bcac508b22902183c30707fe235a074c0e921850c1e1838a0a95e726941fd899a95d707740d54ad192da0fec4b24ac598e2281a3c8c45b12dd05b63c88c43192605b45f549e5958a2bcc4f24ac595e632c228ac5150a2601f235bc6b719261adc621817116612ade2c9858d222127f64398bee869f27f40ad834e93fb317c0b28b2090e721cc82b8bd902d22f3a4fdc6050bfe17024f2ccb9093232aa4b9c16f02ea2f92490ccd90426008489e48d998962ce40b88c98919b1634768487382b6055c60c486781963b6c67e47919f7e2f5235bc6b718ba05645aa46b782b6059458e43a79ab6058461a42bb96fe2be2110cdd704420aec163878e8577123415d815102a6422476942bb891a329415d8d83196604741d3814515d602ec0c186830cd632cc57580bb211230bc6a386b710e639d41018f0d1a151ade57581fb013a020478e8b6c8c0707c436b43a782aa021c7218b5087332b445628ab686572d6460c815f192d0aee11082c71d2509d6268859c84433294457822084b7096c13f4221891a0884647832b18b20e9c0a84221865605442468275091a0cac1cc8ca5106208844408603059e295451b8a1f0576250a110c443044211021d3d08902ae30321cccca5091a0cac1cc81511d2609d684482748733054c0a8844308820e9c1cc8ba712410e667008ed286ef03d428d87c486570cac2468ca50d6e1e3c7498d8307320a9c3be8377247d0e664e489fd1f5636341cc8e7d13c91ade195878f091a32947498d471b0623343c88377247e2f0407083b5185e359c1e190e51add0dde06d808f1ce90cae1bb8ca5025e0cac24686b7054e457c09d84ed102e068c0364377994a219c195848d06ed21665d28ba886ef04bc4188389115e34fc75988bf13962164129855506ed1e4650f8973059a2362195cca5091a1e448af84ed0b8a068419591e71b2525a675988bf059a272a433c12f194a3dd45998fb30d6f2c3c4e489fd1dc227ec4b486b710cd2cce652848d1eea20c445782e305e234c2587c9c913fa3b8423e89e4915f3a3c4e6488999ae22ba443cb0f1666325242cc859110d0cae2b1832a909b176c6bd483190622224168884c906323c445882cf1061222644482cb13112e9e1538790974b2e9c1d883b3174923364fd8969059a23324f9c1d120850e661cc89f29da7021c1c04bef988e05b45f74ed18b26091475c4e75a1122d424a5c94b13ad3446843888c98f30bb463c4cdf88b20042604cd1119be0a246044e3788b6115c507411f823e3eba6c5c0cd215d361675a83929af7094c2184ca786960d1418748ad859e0b44456472b8e56298a652c48d092917de2e890690bed124e2498ca6945f03dc3ea4a0d945e27ac1fd83f71419127e24f8f82892b12546524d738cb24912656c5b30b72182a653cca71af6126c24e8d72994f32b46598499194d125e28e860a8927124c24b4d7b9af6) (ReplayFast.packedGroup 6 0x9d42ce8acf09ee11a479285fa93333b5443088c70aaa0d641cb82d1131a422c01a874d02ba29ec7fd43a993be0d642aa8999121614d409988a9006a0b3c1d48844933300344b148d191a212f21d4c2450752151483848ad88c2199c4e1484988f63bea333c7ed0892199c424920b1d9a245a424c2ed08c211242aa89bf0c521d1c6cc8b32905b22b442482cd1059199e333890c930724f44418f87130526464b8916b12e2366c43747ed82e611840fa899909790dde153906d15aa0ddc3f647c9a20a14342f3859d05e626420fac7c9070e0e1458b81f4933332fc247499185f60be4124824b055614745aa85b5192e36a24b3c4030e9d067e0cf806c8ebf171428485631c7105ce3af81730da91fd64b38cb7119505ce3af817308c226f20b9c75f02e6229423084490fea11844ce87f111f32f244ab47f58a9e185c4c7899d0fea24444ab8e0f11791fd617790b905f20bec7378545052a359c1278911135626ec1ca82e722751d7e0b9875f08ca276445288f908c2119422487f4918b11e44da47f58fea1fc45d384790e261bf473386f70dca1be42a88a2d191215b42d489088feb0e5c4628919136a1fd44b048c5931e0bbc8048e6f1c2604bc23488c491f311944d3475f82e61d7c452c4830bda3dac25e83bd07470e8c1a2910f1d8a48123afc1730fe222943af48d188d21dba452c80f23f61dba407c76f08f226ba3afc1730fe21d7a3fac4791f391fc6177900905f63ee47868eb08fb711e44cd475f92a62434734899a8b5b22e44c6885282e7119423081730b5a270236ac46508c227022d6c17308c226f42d6817308c2112453389108b5b05cc23089c2875f0b9423d8ff302660d642d18da2843b175c732417388ca11240b983af043912ae23d84ab0e250ebe1d783590b5a1b544c889151fae46b236ac3590b5a15ac176847b1e32177448c45ad92de249c099902a875f11ec1d745358266094c166862d006a1d1c29a9240843b05cc232821d141e26640998951101e46b210ec4490aaa0d644d483970ede11a4680821d1dfd1316153906d15aa184c07a87f289571bec3af888c875f12ac7af421d825e05743a7818d19621b6478b84c5172505ce2308465089208740b985ad09220ebc36a891513ae11ec1cb87131b4e33cc47c46d588f61b521d7c3af140e453c48a8be913ad0ebe23d83590ad63af41d78e31095618f449387f10fea282c3ad829704a20bac353871518be0a3c3b382910226368c1a081c709ee03e40ab812f099a3c6c577823b1bc515a623d85688b5b16b423d87130daa1bec48a875f1c911b5638984ab0df61d7c45d45ad9c6211ec4c2863d0b5a388c50345ad86b212ac1768da11b464734436417388ca26a42d68469097a26a44f08f3f02ba05cc77c8b388b5b1dbc4f0421d88ca1f6c10e85ad08f60e5c38986d5122a33cc45242e985d23c6236ac4ab0ad61c4c37d875f1ba624622d6c21d08f611944d184ab134d0ebe23d88d10956234a10ec46508c21f6c10e89a9075e3b5446385e90b5a11a425e83bd07460d14438838d1e4d16b638986f7072e246c4e785c51ede27521d7c44908ca11843ed821d135217a476a8d83118e0ebc25e889105560e8c1a2887113c2276c1ac856d10c208dc0f4898d05a21d3c541871a875f112423487130df61d44430898d13c10dc62f185ac843b11942308ed50fb6280c518844914c212f41bc8bd5221a0e5c38986f70dca087448a8a2b139e178c52c421d8e261be439386d906b20e5c0f885510daa0dc404d83110ada158c7d183af04392f5647084791bb52986230848e9407283c46a892913d62014128839b08f2178c37b8fcf0dca2fdc5014a3188ca1f6c6c684611daa112488688939b0614dc53088931b2623ea448cbd505fd14de1cb83590e261bdc37d8a31112214dc6f0c2e7115128c638986fb0ea21bdc1cb8ddb146225446c9884494631b946f5898d1bc228c26f5c6e510f237862f18bf69bb71dbc47e48918e261be434d86fb0dee0d641cb8ddb0a6f22444e7853703d22112448ca5d1b2622426edc8a911ee473c41b4d9385a2422a6c6ca0f11aa27ac43782d11f8d1f6e23087db20da0a9c56a80f50c261fcc24784bc9b0715442ac889299e709447e94537898215c429b456f88f615ba2d4c1ed1fda16a42014b179dda33ca516cb1708f228b2390d2150e4135ee7218b369aef03847618f2b1e2535be8978b3697a32f440c64d6785e636a26b2c1331bb522ee2b5921b117535862a7873c9abf1c8c2c34d4785460a9440d46b783da3c122d6c4c10b5a1e920b6c6b7020605b25cfc9ab137e24444dd83f905ce06c467149af935e243c4cd8b9f12a9231669f86f70d4e26d448c88c5187a274a69fcfe7134d1a7634e888c9a2b06c46244cff85ce473a3d3c7a71ba533ce1798612992f14fc2a28596988f17ac2bc8de095cf008c5734275848a09d48aa4c3d84a21e92615c2eb21552c5e58b8a4497d315541758c10967f11ec59f447d88fa26aa5eece431d612b3e56783b516352f3e23d84aa966b11ec5f44b1988d226d44b08f9f12312c5e4ca8a2d1f3e25323d7ce430f5e3ac215dc2bb23192c3658b8d1502ce058c5864b17985632ba562ce17200517d626084f90be92a4e70b8ec68a5721cc2958ac520ae2f3a1a7c919118a0a5c4ee417582d22b120b8ca9302e2))))) (q (q (q (ReplayFast.packedGroup 6 0x37bc775848307c63acc8014303850217ac2bc8f6b1c2e0bbc3108e3b09ea00940f781d30a96087c185807902021e542df83028617074c0f7821f0c42152c012802100520bbc8c1830b086a0d82185c3031e2e051458d900306d2193a181d23f087a0542140c35310e1062e2f585791c2e18842e6859f09ea062c13d83ad00da3c5c12c82810ac60c0a140c18b00da096413d8f170c4217ac1d6859f234215e427a81e30b9a385c5d7911f060613246908c4905120a04610430389ba0c0c3cc418b8b3e46840f18e170352068c2658baf0bd615e47b58621031617342f5862119f2037478b830b0f332094763418b8b9a0534891818b1dd5167e0ea859e8f1738444f28cd68eeb390c0a84773821233540a6476da14e22ca3b4c2ef0d53375c4b046979d8e2c4452085072341138e70b8d148527055c627423385de0124023804b1b2a08cc4ad8d150f3108ce17982ef05b21da43ce8d95046a138c1198813001a1fa2119c1ed04aa17840d885710daa1a6434b86a71b660a4c722804b008e08ca271c2551b2a012c0238dd709c620542f081b10ae207b436a86990d2e1a9c6d982931c8a08ce119816b1649138e16782cd0bca17c412a804703da1db42f086a9036215c436a86990d2e1a9c3868db30526138c722811109ee0744150860d0d5a173433a8a11237e055c55a476d9b2a00743c591990ee51da6024804718011a56764905e896f0c1425b42098aae405c34a82088dab0be417f82d91d7d199e019898e8a5314a43d345fb9e2e3b1a2fac44f180517660a98151010e3c5c32745d38ba617d22e3c0fd185a390c0818cb118ce05645b5419f84b2067a2cfc1d31ba914262e685e9054e171c30684130a3909d6205840f0f8902461948275081e102c25987c50b3e29447e182ff2062079412b8fd900fa02447a244c5859e2ab223bc15916e50ca613a84ad006a01d47d08bd0848f3c3417f40df88ee276a01ac4c502e6103423085d90026105c20a84b3095a17ec1238fa10066185c3138449065200d450189f6806b3e842a7803307ea185c31380df143223841ac85090cce1f44449887902de0b4401a466785fe18246f2853782c62fc2284c56d0a9e00cc28487d110f20b444c681e914de259a284c2ff0c12013a06fc66701fa037c475825106e2142451f4329854e095c56a910700da051c0ed8af50701091e2fd84610bb2153c2628173081a00cc0098417082a0fd430b8627089224a4499893d08f20d647748247062203ac2e291070a6e1f4456d83288bf713140b9840d1f4211842ec84ad0bf514262e2850923023bbc580804e8bb311842628173095a004c84a840d07ea24542ec89f113ce28244c28fa7172d17662ec8a2b1486199e72887848bb3176450a847705d117661ca85d88a5b0e543c28b970dc614b46ce45d98ae62e5a2d6c865174a232a009c461098a05cc20684ad00263dac0198915137a268c51181a712b9004e23084c502e6105c20a840d095a0fd422485ad0bb2199c4c180130ed21db416e86d48edb264423c89ea8ed325ec23c8ef11e421e1236ac25511ca172443c4013921624cc42284790025199e7d085fb889206340978b35051a1d1c6cc8a670e0e24aa2ecc4c502e6105420b84610b5a103422489150bb2264c5048a2b11ca260a2ecc4c518f224540b9840d1f421184256847705e206d460c80fd1a6225d416688dc8b5b1f447e1452b9ab632640b18c1c8a2b3db46df417590e605d429544c5860a105c20a84b30f8a2b6c2cf447d88f611f2216c93b148a00344c0430586ee17340b981f5060a10b42f58768885b05cc0fa84bd06ee263c285842d1cae25cc262442d8a1616ec324876d075335ac17d427586ee05cc0fa82750bd617343b4427586ee05cc0fa8275060b12bc72685bb070a351c17f85fb04fd09d61bb85cd02e607d413a82ef1bf60be417d82a515e509d60b981f5097a09d42169189060a0ddc234850b08920ea416c8953134a366c497883b10c6365a1d4c5770751144e2af8dec885b12f4234876f03ea05cc1bb8275097a118421688ed11f113162bb855b17a6165c17985131e862032216c5770c920ea617c82fb054a092c2ad85150b2d0dde0b981f506ee0ea4285846108ca10b42578e4d2162173c5d389c1118a0e6c4b08e8d0ee910b6285846108ca12f44e0844916320bbc3d7900887530ddc0b981f508c2119422491450a16331c58c89c086ef05cc0fa82750aee142c1bb9189085a42c47b584bd0fb6254c77c83a90266091454e82ff09ee426459382cd113a1d14467442d8a16112423484af060a0ea4804812f06b210b437d87510b590ea64168fdf203a04cc4b243778a160ddc46884af21623dac407437788c20ddc25790b111f10dde2858bd3209e37745cf82ef11f109d60b986a303eb119413a89e104ea11940fa89a685d317742b982e883eb1194230827503ea0ddc49d8f0f12990dde76689c083eb05cc1bb817304ea118423283a9127611ec38986fd1cce131448481f50f9225242ec925c898b3a347f643a982e60ea40fa84bd0ae611a42ee82e8875309d436a4377898a0ddc25e42758cce26a4333891b115a05cc22487ed0cce0ea44ef827511a226661c28d470efe0bfc2fdc0f50f8909d62eb846108ca11244cc82450c06455417f81490296021c05081dd052a2f3401b8381095e) (q (ReplayFast.packedGroup 6 0x456c29789f913ce0fc42e3428185de0a04264c8f91339131e648916708750c2e0f98fa116a10a06140830b19ae091404281330116095430e82d90a16385c21d82cd059e391435c882b10aa25cc2f180fd073629cc397443b98b6390c600430b810a022c16c830a875b11e47a3430b8266095411a8e450d761a6c393830b13ae00344d1430b8a9e15b470c8583035a06c427b91a1134200344e84281810a0b64045821f84aa07e6237844f02661fdc72287470d7a18a437d85251cbd022e04282f3046a0b640c7821f03f2022c14082450616113c23787f70e8e3c02185c83d03da0b3c2ab923d202e082444f8747032a3724036824f09c90a0611a8915045624e42b68015113e167c1408e2b08b2247a140c4f709f2468449b422b889e11bc3fb87470519022e10f818f010a08cc04582451226142c1858469122208ac682408b83f2335c0c7891503f20214119862105b2385c0458033081e17b4241840b1ed6203414085cd07c22cda140c54f122e2cdc8668d3909f24534451408b846607e410f818f010a0bcc17781f3060a192c3248483097e0a0448b80cf1c2e188485e83ad1d6a28cc88f9075246e46841678841226e022a1d6d0bd20ba2a4a140c233060a12fc1bc8915031e153c042823505b217342b685870e461aac44d41f9831e08cc17782810d46245448981f900260d8658b84be8527317401942818bca087c0c782f309220a041498915090e3932149c49100660a4a140c491031e021411982f305b2385c140891505260d8420984110fa208ac5a98c910747056462d4281848a092c124850918ba1554448828086c3385c1798491031e021411982930826104486687d1180208ae1678838843f063c11982f3043e08ac8a289151c2e076414980331cb20c966bb8b368457087c0c7823304560c2c919877919ad0c2e48981f3065200cc25d8915019e0e1412287c502521f52115c491043e3dac70b822b0616279419285ed246638441d1432592e62cda185c49107e2385c10f83248457385c10f818f010a0bcc17782d904560c2c192ce59219a2cda185c49107e108ae2488f6b046a12544f284490dde43bc48a82451136094c16685c9246e08aa10fc18f010a0bcc2408485043e2454019829319ae0c0c00a889a8607385c2428973090a00cc2408ec7086e30ba149c2350c2613dc3778913093e11242b68e2a8503244c14082cf1dbd087e11986a3043d0a064138cdf1075087e2408913010a063c70b8245090a245c487883907f60b3c6a28fa1180107660fc848103e5063e6eb8918810b0bbc04288fe83171d24309408584660bcc17780851bae062c0c781d90ed2087c009828103f22572140c891097d087e75a8e170726211c4ac821f05a23a5210fcedf1a82324424e8d4b075630020fcc40d006507660c7818b010a08cc17982ef05b208fc12185e503b2317478841d98bca07640198f1083b325d460d85c301fa13dc830892312b5063e04285e504660bcc2e6898f0c1a0d540c78ba5025206a413d418f810a0bcc2f285cd0c1a13dc177892312b63abc388865d036215c436a81e9108d062e04282330d4504b67218772810b08cc17982ef0ed20214122818b12b604b40ec85eb0aee13d47b58e1724660f8c34b412d8bd63dac70b86211efe063c2cf80290042009409681f9246630cc76383e321fa0d843a941f9804a3dac2f585771c2e09140848627090e257c0fc8a9311b210dc2c88593093e21d458e90fc83f322c44188297168904b67b58e17090204b434b41d98bd615dc31091a109ea1e34287832503f21d4a0c5c18b09be3774042857704660bcc17786210362064424081d88317021412282f305de087c0c5821f09be3774042824505e60bbc0d8857118ee336c14b828103d21b5434c870d1d5e17cc6778fa118922fe478682928503212c41480fd12e62fe210fc0850aee08cc17786212466076670b84df1bba06c47738c490ab62d5a0c5c9c9109e25dc0d8857103d21b5434c86e5083a25b2042c2f305de02146ee895b031607620f9c305097107660d8819198ee33d40ae8167189e091c5a0418b85de02144ad8ddd05e6192c0c88eb5146638940ec91f91c2e07cc761818a83e72a4c8068d2118922dc42708289064e308a0ecc2ef010a37740c88a3312b6041c271419185de08cc0428ddd0c96064470b81d883df06c462741d992b63454721818a8323256c31091f91c2e345470b895b0ac62d5c0c5c1b11dcd04b678b848306521dd2045cd21201a17cc6c4408585de0bcc7b58e17011602148d08f7f004a3eb4096834510e1022e17782f30ed2062c2bc8f6b1c2e022c75a8a33223e06440ec8f7f031e00940808ec711b22c420ecc5eb0af23dac31384f5194a3b1c0ec8ef5180234846248f6920a620c414484a5185906462f585791ed6131c265819109ea32941d68ec703b312045b887e2832317ac7b586211efe064401285c102023b1c21d8b108117158c045412d9d8e2c442408eb320a5022e12181e305de0bcc1198769031617ac2bc8f6b1c2e1884140830303b20d243e0830b025a3b6c0458def061247e41b0412d9ed6087c0f781f3025a3c5c8788fac825b3dac09683ad09020ca41928b7102a50eb66008d211892414c1448bf504ca1db2096cf6b09060f4c47a8eb3025a036c562430b869218841079027099e) (ReplayFast.packedGroup 6 0x2d2c0268b6100962d04031806100ca019c4478b7509c62cec13884d116be3f94180844516ce2ac41b58ab889cb13445af44e384c6012458a84e115f61d9433c868d00961b4c5a044e184c6012458a810f022a2d2c0268b6100962d0400e806704ee2cec2708269157208142b2832f062e2d7a270ce8304d3051408541bf82ae2c8a08ac04b0092004c3ce40b3837e02cc0e18b4b01b20d4c0678cd281670ccc59c8115016600b400281c50cc61a2427083b516be134459d82690da5138600280b31672045401686630d96395433c912b167613441808b5e898f07141448660888b0ed41db8b6b16de04ac30484b3227d10fe13587648823010c78f40d981b231ea1f3c4e710ed0dc608e8df081b3036481e8f1d1d6d036606c8d0f02ce05745a18c53048f0384795824681b303641a5cf2b05fd039681983ff1bfd038e257834b223103660708c5302b22d0c06c8b9b01ca038c00f83711a12012454380ab00e2032468384a5067a041c1e083e50dd634341828dbf19ad0dc61d581251a1e05747618c5286c3099c0e29032864b1294691430b893a126c68d42dfa0a612948fe428184be04d4794423383d208dc63541f9895a0c120ecc595097d06e622e8630825b115422e87e48077178401d410b80923b1a045c3b3080d021624181f2807715c40d88e1a80272d041448b14802306e46eb82330022004c01d874103b2276201dc0130372004470b8dd701160214179823505b200ec7b58f090a86159c085828105be1c7c4e986bb03622a52085c6130c1e13dc377844713ca04bc3a28a4c807706e42f280110c42121401d85c50d2900ee00884850026375c0458085152604bc38f86b9134e272c4da86e50839004e0dc85e50022385c310803b025a17344c783e106c206e4096898f002200ec08582ef0466004c70b82f31cb20c2c32581f8825b06e40088e17064a04b21b0c437166d0c9672c8485064904b60dc803b0022042c31083610c9610dc5498f17025a3b6c0a6436185de08cc0dc80131c2e022c04282f31ed645146ee83890616390c59382cd18862c2c61d8b2e86170e042de84468217150c21a8f0880770bbc11981b90022004c70b803b021610f42ec829388b6069e22e899e821706e40088e170076192c91c82ef0466004c04282f30c42042c0d382810c9e2d3c0fc84e1026e3b6c8be41f98bca18842e6860d06aa106c094827b204e1a8c51941a7a472263c309860f0dde111424f8e43169e062e16688be821706e40088e1705de08cc009808b010a0bcc263923902162a4c2de844482170b3491c8e430216263c30984e10dde0914271410b807648e40748e43059a1794310810b0b9a13841228508821734842f8860d01ce17041aa86ef0836414c085818b18923da40e29051094637a20c5c59f07cd00ee91c8f090a8635ec22140138bca004c73f84810a8607cc25d843f082e16cc01d40118372375c042808b04aa08cc17982ef05b2062c00881331fda1ae435e86fb0526069c0098e1703f20c2c4cd87db0bc63d1a185c45323c611a418541a78266267c0d391e30bc211a47b589c485271b944e589a705260fd4206878513690a4e18281f911ca26d20fcc40d06e1004616c82ef05e608cc042808b0372062c6eb825503f211244e080350b9221ec1228243047e28d42a7801111c60a4c4c741f985b20bbc1798233010a022c0dc818b03f20d840198411082e10543e289bc8823121c8a28a3486c30b641198085011606e417782f3031606e41b089b883f307e44dc8371890612e20fcc40d1371062e6eb85e50c42124435181f91fd6062c22c88d7002a232c2e6859f131e18341f080330822104c7b483931f52128c829418b8d4607e42f28621046a0dc44f8854f0ada00543fa818b0b9a00cc20884130c1a0f847d485ad059e30021b8c23509ca0dc42b6803303150dc612a861d142a0e541b88a3a89cb09542e489bd046a15b40c5841108261f4442b41f99bae11bc09982551fda1af437d84e503f234fa272c44f0896269a0dccdd7037110ee78b8a92837306e4042808b0876277226ec6bd0df641aa265c42d13e910ee00689a686073ad443842819f42433472c41b98502132c0dc923900660c0c24084b88607132c14081b9247210ec4b98e170afa2cdc1818cd683730bcc140843b1c2e132c2be81b912e62cdc21b8a92837317341cf84851f0a2cdc0dc84dc898f483c26384851a9510ee2658281010a022c179843b089213942878c8b2041143e224854f0afa08d4166828d0e9e1c9c621856d0b0d13962be82330ef20ca221dc57d0876139470b850909022cda284c2cd1c2e0e24271cc4320a510ee91c84e3152604bc123843a89c748e40848107003e01c405584c689970a0427184e505de021404582810996138c28782d908923c5c07c82550b9228743528509043a275c12292330259143e16682cf0a1320cc1228c7113ad139678b92390ee9138e265808505de385c2718c01059a2302271c2451802138631382cd1d29132e17982811c2e173431084cb0c9615dc3238b3707c213764b9877d02021de43c544cb85e608cc1408e170b3e022c04291f912e6132c1228b370902335c1f884c7059e21ac6168c4905123482265d1f90b3e275c00684cb1d6a28cc26e8481065240ea26ec9d7001a10844fc8869059e3022265d1f90b3e))) (q (q (ReplayFast.packedGroup 6 0x7e600b81f8896b005c25b41f3802e07ca042c0170109024600b809083eb005c0fa4497802e351a13ac01704e90dde00b8376860b005c1824173802e05ca238c01713310ca600b8328806b005c01a425b802e096a232c0171021118e00b8af28887005c6494423802e3172210c0171829104600b84968443005c11043f3802e2d5a120c0170481017e00b805e8593005c16443c5802e13621dfc0170f750c4e00b83128707005c53a4367802e1472198c0170a5d0c9600b86a28617005c50d42c7802e2502130c01709d908ce00b881e83df005c40d416b802e0b1a096c0170fe5044600b87e68217005c3e840b3802e1f3203ec0170e95019e00b87c480cb005c6f9402b802e00aa031c01700f9013600b83668093005c3cf404786160c9468e403d8aa608ca00ec2ef0ca1006e0b18b2a803315ac29940178846044400e803d003212bc2588063008e01241768555002e1e0c3df845d1822221c3ec8b1715a9005e031801d00ce176c7b987591b661d6c353811100ca18ec01e8019095e005c026801b1f321ed42b88aa90f3a30f43e7406780ca1f0a031c06300cb01240328047166d019601e8019008e0124257847f01661f74096865e80c7406c00ec03d003a1f82030c4610885007600e80170e82331c032806300ce0184130804702150076031801d00ca005c0b5824505fe4664156416b802e15dc28580b31b2a05ac0f78461077e2ba422185990f6a04bc27b87cf0e8a1e720f7c7c70fba36542aa81ef0f9e1f0c1e286f9100907be0f4876a82d7005c00c80b3008e01240088635095e12043ee812d110d04460238049166d02e6008911280970444263403d9966006601e80178096006400b801b003a1f4a025c04b008e012405c85b7166e3fdc76340b980961f8402480470f6e2cdc234888d0eb2196405987dd1e721efa059c06300c2006423285cb0e8628ba025c04b008e365405c87cf06621e7405981b102f233d205cc0b91b2a012c00c8017008e1f3c059833102d61e7407e87c3186607ba198c79d1b2a1f3c025804903622fe205ccd950f9e0bbc3ce80b900963ec2086c23701b100f601e80b985ce1e7201ec3f3084600f48898ea90c6a02e4031806709021f0c3ec87cb08420fec6ab40b98c6a11a488985650f8500f63f083f3003a019c6a9803d175a11c418b8d4e807b104413183f31aa601346a88331008e02cc05c804b19ca012460e84230afa00f40178179021a1d946ad86790dba223c72a816b070635740e18c6108b6155406c8d591822162c21b8bd908c510461f98d530846413c5088bad009a35440248c1d0662011c05980b902f2356c2be84110db605ac1c18c6108b61ad46ac84371ce2201a208c55500923074086802f0096339401e86770cca104481c81c51aba117427785111c7a204a238c36906d635640a58ae28847375c3ee43f988aa35921f9c3f908d20fcc8a287e108461f2c23684710aad108e23491450fc232fc80d43f3808e11a41f987dd0166012421187bf096a142c3f084bd02f2117461844bd88c2406225ac06300ce107c25e44238fb211a4031804d0092019c3df842314420fac6168e9b1ad90fce02384690166018c02480670f7e16243ec83f3084628840bc8c2c87e7018c0338465096a48c41f9841e8b1311a48a28bbd0fc211d43e545858022166a1fcc3f90fc200445e945659dfa1f1a231c8091c46396c32085cf1c190fe62c282d907f21f643df8a270eb238cc92c84630e261f1a1fcc5850c760b643ec8a270eba1c3c82787cf07f23abc3ce43f9a09e1f3c3ac86590fba3bfc3ac8565009a012c27b8c170fb2018c03387bf0b1211fc3e1841f07f2382a2c4c7c70fba19f43df4585803a019c18b8ea28ae316ec031806100ca019c2478f5b027a2ac40a94565889216da2abc7c30b0a1f1a2a5c1530dd205522a1d20f1a9514a6596816702c62c1a287c1e90e3901ae0358ad08a13322c31844e78b9a205c2e044438902110c22085430b724202271ca9b0e5d10c612a85dd0861138623686f90eba41cc2144445993e2d740af8c1e887f046c0608e5287c3321462a815d1a510f7659e8c98860332645ad8c6084e30e5c2ee82510a5107061f083dd1f4106fe69b862a822b1214019410f897e12ec6fa90e881672d4c59c804d16c2012c5a0801b00ca09c40878b3b035606fc55c8a1115f605540e08b5f022a071c0e18b7501b20dac5b380b30dde12cc5b54115809a2d845af832f00922c5408a8b4b00c6019c2c4836b076a2d9c5b5844509663e8c2114269828e2dba0dfc271021e2cec032801b0356012c5a08049162a084c06c81c3018209a40df8afa84d3012458a804d16c207045af832f08323b1c1db814916dd070600e8067062d043e0248b15021e01345b0804b1682018c0328031038209a45af830109c22bec55e843f03f619e47f0876316cd13860248b15037f05140df430180962d041388049162a2ae41028abd14222bea134c04b168207040188049162a043c0268b61000a0cbc1348ab91d0608143318abd06de19ac57d8b6f2182051c5914269860209a457d430180962d040248b1500c60184032806709c509c60258b4100922c54031806100ca019c2708afb04e23a0c06080d906022cec271cabd03f62ac2180c01719b109c61318049162a138457d87650cf21b34017810f022a) (ReplayFast.packedGroup 6 0x43e2ac8d9e8127043c0ec809309860a8c049810f0506294412b8e3503b2130c7f78cd7215a27920efcb7d02be2bda087c2831c42076412b809314a238d42ce85cd0c4a0a9413f812b227e043c0ef8f1d1e8a018a152c129227e04a40a3841f1bea12ea141c28301ea0a0c12b824b03b2024c2e684631c6a3c2c00b8147097e0a8e24f8cd68507095c2e6827f1ace0a94231403b83d200ea0eec0bd201d024e23881dd01260a0c1d14299854a0a8c03141dd88e2024c14185cd0c3e077423382208507024c12b82ef11da0b048588fcb05f20bdc85b85b90a920a9424b8063194e0f142434093812617b447640938126095c71a8299070e03241418ec30706122c59b438384ae024c7a9429984ae0a641418257012638d476181dd03de018c1a2811d07d5024e14185cd08c607c41c182bf012607dc89285fb8bf605321c1c2830b9a3f2c7618093207e07bc09e861f1d26119c4434283854a03d43bf41dd84ae189c6e082570c4e09fc095828303ba0e0a313c12903b20e0c12b82988603078469a415b82b60c02307c359089a0df48fa84e08a87150c309460da2a62f322fac13d0615173e2e788ea8bc323a449d82971489173e49e8297148d165e40580de8abb3c5c0aa42bba31a2dfc5788163057514ce093919e89973c3432f43d59ff23f447f4415d954a267209dc0a30996114404c40a388aa14ca04cca050e55005e0948249077e026405180b307e2019c1aa8b0f01720fc466b8c4502520f541e7848b1d96188c884813b002e467a04cc0a30252019c1aa8249077e092c52580b307e202642ae8f170b2e18e46478c390c3d026609480670166028c1f88355069a09241df824b149609140a58467073e188c0a38129192e2c3c04c815d088e0f5400b80f7004a44f483d40a384ea42240518147095a0e02051c2752112092409483bf01463ac4122824b215e12ec008848f23e60bc2051c12900ce09d48448249077e092c1aa8c97048a054c051801f01ee3f642e782f9097a0bc22e7c2f315d9171e00886348b6702cc17e455782e612fa2a3cfbb05a5150e2618387070a0132282c44901660bfc263ccbf05560aa426381ef21d2130a27acf0d02a513c630c85dd0c66374a263c2ab03de131a266cab31586057c56644c3860a12fa257c13308de18c46ec87471c9617d221fc4b302e5108e27a90e709e10fbe6c7848e874b384424f430f88ea374a0ecc0b315a905761d2830e816702cc0088ea8827f034c54240b383b205741258249016604fc6eb846707de0bc41d1c13d07450fbe05982f8874712341854377895e16ca13cc62307dd075e2da81d6848f188c2ab40938a8e024a100c61904f107d630d8e268027004c5a541d984960924059813f02ba07640fa854b040205442468e4317a104d609a82f08403092c122901122f507d6059824b0492076409f815d03ea364475141f58a222be20ecc0b30496092409f815d044104fe03e81f503b2184a059c24904960a9c09f820100fa0ddc059420184960aac179815d048a080412390af014640a400f810515d9080615582a7068603dc879801f01560802123c24b055605746eb81cd029a401c5e8413f85560a9c179815d068609241228dd703de0efc2c9858d0442444475c813f040207340a68ec3008a09b474782ed0655080611081471e9104fe233813f027a130a0e6c14d215a05520aec5e9049609242118ed8823b04f424540e3907e0b4445040c19c2e2bb2045cbf5040a2b1a02ec2ed05ce253a022c08b008a0172045c045181e316c0ab8c9080bb3c746004053803e03da022cc91008a352c907815d048e316a022c0451c8601148448c9118b605649158b52808b324410083c107ae0f8c1f28d451a7a047402283331e2e2eac017843f07462b8402e808b1a92030402984cc8183344c5d5802f008a35146488d3b1e22335c0b984af0afa350473c8dc70b8e330a02ecd4506660114648811d09223b7c02e8c911a8a12846a48edf1a262eac08e80d9018207346e180e3225e19e469d902d18b501766898bab005e351437780cf1a9a48dc0e8805d08121bfc69d8a8d0afa14121d1c43f1e2e0f5c6a283e31a7a32441f282010a8612840438d4916a605241d14543975635141998c91023a0f040458d491e2207e466b443f887e3cb462d443f8ce63c5c80a4201817602d43348ae081832d4c6488d1301b20564600854318b603041138ce0818303843598d4519220364040809b005a07340608ec31f5a34f43d0843f0cda124476f809d0402424c70845cb82e612e22e3cd1303a213446a6429985460a64036443f808a0ccc21f4419839e030420c408b8dda022a2e1c57d02e516de1a890368b672adc1c443ef873e0fbc1f445ad820e3b1a2cfcac71572057c569459b80fa05cc05945998b76182a29ac4530a6911e623c8b488b230544700862e8b130df4479427188f609c22b8c1f702720b122b2c46f12ad155e1cf924d002d039e91f80e702a114ce22e899c8a5f114c31443ef87420fba28ecf17029900de0f28036808f011c6408c7f0932320a277ca9d06a645ba035c49100d513b6006891481bb037407b44e78bce1d7a26cc2e50c7d131e2ce84bf0496092403e41eb859e07ac10444bd85fe004417c401d890617b400e40938a8a14fc06480928567095415944b781ba47da00bc01709cd)) (q (ReplayFast.packedGroup 6 0x177459f43018aa21d8c3b282af06fa0c043868e5d027a0c2c17784690d76011468887c51b8a0b5c1b886c286030df42a882af06020bbc6d2812f05821be436c83cb01363c9a180c46f06fa1d8c35d80450f8a371430782d702fe4324362405d838e0a343a38d990742392c02e801d05de27246d2812f137e0b061ac8f3480bb071c02e823506020a343a787471b320e843a8865b1c961c9c36c856d047208ec160828108120d2c20582ff0cbe1ddc78544098bb207e41a5818c8583153c4e482c11d560dcc1be8a4710461dbc2c084a9094e20141a08408874308cc72e89c905b20bbc73589de860333740e342cb8e4611544df41c790ba00f611b803c814b0bcc06c403d81b2385c2be81fb007a017406c81c7008a0bcc51980a51d8e3e9446182d10e4502962be81fb007a029402e80d9038e0bc45198ec3166e0ace09e81f90915029601e805d03f6029406c81c7838e0be2116c08709e9071e2be8e6d018e1ddc54b87551d6217341d040a5807a0bc4022805d03f6154c2be80d914660bcc116816b05661af43b287630d761c340f485dd1c8211ec5ef875d1b7600640e3869b035a22147b480a50a7202a4061849109150ace0fd857d146608b475a82d11186095c0368301092e018c57a859f019e414c1b6865e845b3c5c7618150841b321c5a68db702b23b0c62b40498c3215b411b85531b621d3c7ac85a1041900f63e4839d139200f416584d700920acc11684590a12245a116c237124a08b44ff42b383d208dc2a98579056624942bc845905c234ca159c2db0fde0aca26bc03d059e1c8a165c03d0f920e744e485ed0bd600cc26b82cb059e230c35e86cb15ca0b6c0d8830719c5135e2f5803d055e07ec2be879910fa245a024c03d055e07a411b855303f615f435e879905b62c84159403d8f92257c26b86550092230c39189171b621d3c34d803d19fe274232ac7c9073a1f2c32a88c28f9715b411b87230c2e36c4168874f151e083232ac4d70caa480c24347c98022043201ec579007a0b9c48b47c789ae23b23e2c47512d51f06008839c885b10b44ce439d873a1f040818f1d15dd1f061ce85e482e705cc318401d803a1fc226bc2ef09ad194e6b7818c8bcb2f740ad44d78b7636a42dd87c10f8a17ac2f285af0a7e151432982f905f607e43e380931d6a3d9c712900509ad1f1e0f0906e8f8b17b42dd82ef058604f42438f328f8704f423347c185de3e02313c0a10dad180e05990de881f2884716440b8292180c1948173081e102c0858f26881305fc20443c99a06271a0d3c627079105e63c681a70db9033606683510099016e02d826716ee10147e6401b82f2006a210c421048a1f522c2c5770b090efe09483be8a530d540958062896f181425b44458a5211123dfc62307410ede6eb83b68133375c04c45b99bae16e23ddcdd71d1504ee6eb813a8bc3375c2f047b59bae3a620e6cdd703991ebe6eb89ec885b375c21647ab9bae28121a7cdd7069d1e9e6eb88ba8f3f375c53e446b9bae11aa3cecdd7174d1e666eb8c0c8f27375c4f143079bae0c1a3c8cdd70f211cae6eb872a8f1b375c71b478b9bae20c21eacdd707a91e166eb90ac8f07375c74a426d9bae09b23bccdd71ffd1dd66eb907e8ee7375c440476d9bae3b3a3b5cdd71da91da66eb8e848ecb375c40e47639bae20823afcdd70f251d2e6eb87aa8e93375c4a447459bae24223a1cdd712751cce6eb89308e5f375c44a47239bae2772390cdd713291c7e6eb8a368e3b375c4bc47119bae22d2386cdd714891bfe6eb89808ddf375c50b46ed9bae28f2375cdd7141d1ba66eb89428dbf375c47846dd9bae295236dcdd712a11b566eb89888d9b375c50f46cb9bae296a35ecdd712991aee6eb8a628d73375c4e546b59bae274a359cdd714b91a8e6eb89d88d33375c4f046979bae226234acdd714911a366eb88a68cfb375c47e46739bae23a2334cdd71069198e6eb8a0a8cc3375c493465d9bae2802328cdd713d1193e6eb88d28c8f375c43646419bae25ba31fc49b19cd02f605e8e9e81bb188c06e44119bae25a2007c0c9001e104228ec171010e14740ba4639810e385c5bc463588ea246a1c1c8ab118622e4006889a81d3054c0aa80e9070518ce29981548c633be425f462ba25e12fa233cdd708cd04e609c8f288c4f375c07e8950845f380c117461b872a267a277c9b7115d11b66ab8d5b093632621b2c48508d904460b58f5b027a10d408842998aee13bc7438299014206a4399420d83d21a4c1b2820c8c1f1544307439b8c360e6a30fcd251a4e0ecc5d145e78ad61c842c0414fa00e42240a743b187622e3c64d83b3171116e64e0847b13c112760d08de70b6a4152213c359084e3cfa24cc4ad02e50eb62ea83ac892f084c5d743ad84a60eb21dbc94f112e298c43e899687632e3c1d883b7171911e623f8461211e11c4230908f08fe35bc46d43a788f20e9c65c447982f605a45f94471a19a07ca1d1c3a3094a12745b4446d8bda457c123439b84aa0b741cd8dcd08f20e6c8c544638252042a1f6c6ad05410fae10981db119a2eba1e2c5e709e5001e003902e87472d9424d8b6283eb112c2e8846d03ea0e5c3d9824f14520a5413f86df23750e0e06d827285830b0444642f787da0132160ceab13910a9601981f2854710340f941d986f22e4424e84991719) (ReplayFast.packedGroup 6 0x441028ad300761d7c0438b3905e20abc16a86c3014e199408b807e807700ec022801f18e608145698087014e2ce201dc01105e2007c6398045040a2b4c05481c9010e001401d816b008a31cc13281c9040a2b4c01d8cb508aa22f203fc757180d00ee0a4814b189603545c9401f80f202a4022801105b2046c078803104ca07240ea807f0116007c0978f0d06ee04f4157808d000a0814103803b1b6a19946ff86c30be20b5409a85cf08de113c4009033157e05245e1413581520114078826500f2075403f801f06ee0abc08d81c91e1a001401882d9002204bc09e808d0076199436182d51bfe36d42488207011611d460884592066122c5e2408d8cd220dc41382d3105e177436086f521b900ee078807f003e0ddc15780a9008a099409e801105b208d40fe803b05aa1a3433e86730d86177423d868b0da636ea01dc0f1008a081c102801f011602a4132807f03aa072408d807900220b6409e81350be2064c01d85d7011a37f42e78185032e060c34186890335065e202844f08de18a47978751067e3bca0c9c8a9113e284c2e8835c826b004409a8f0d0152046c02282f311860a8405986ad0d5e28cc33a86850202060c800859f1ba20524355403b832602a402280f104ca01fc00f813d002204d4786808b03aa01e416c82350be202342e7803b11ee065c0dd8011046a28cc47d81010ada38ac800844f08a63f320ddd1930a0e390c806419789ee13f447d8ea702af16bc87c403b89f600ea046c01f027a055c046401f802214ac00f41578bae18940788045040e081404580a904ca075408d807900220b6423d8f6506ba30443828fcd030611243ac8abf178a1a040a88e33010e1b3c097813506b640040dd8e431f5a2ee41e0831b1761023602280f10152099403f88bc811702a402280f104ca01fc0ea811b00f20bcc78b808b003e3c340a281470b3e132c102866907c2116c0c1408b9e2e02a40228265002237f429582f1030a3c340a282af0b3e08141698725032d01fe179806d04ae0dda00fc08b0bf6007c03c9190803f02a407881d500220bc4157807f02ae02340fb8e350b6a007c045862500f23b1c0808a330ea643e20abc045029a0f9478b820507bd022e00882f1055e0754054804501e2031c04380ab00fe0f941028ac9029a055c78b808a83ab385c421807920a202d4535801105e206ec6c58ec68377434c78b819d057e3b0c85a8a32833b0544466843f1d6a411a000c6890cd609941028001013903c603c801105e2075470b8b3b0872024c05980f1033a32f402180a9023601e40228f17172a099c46181bb219a333432a8a2100b60d820ddc1bb1675075651981d51676031c78680ab189a007c0ab810117e907560af8bf51d8606ee0ac8c4c833b01e46fe802506ee416c7868b3b033a28cc0808438833b37f41bb905b1e1a2cec01281d50376057c0b38bf5199e04247d6828681e302d42a48087167501e6054804500220bcc0fd824506ee0abc18085e50c3e046c05a819d074a37f429580250ec62e5413385471f1e034c36186c50d822fd433b866f0d06382408080f10756060c666807908ae052424884a5163d0e9602283a504ce2e543b1cf170873057c5fa43a5997a10e405a811b055e07ec02282d30d861b1436086af0cde1a0c14e83ab02b2060c1448c4d09222fd476190cd02920e920cec04504ca072416986c30d16067230fc0451676099416986c30d16065c6dc81851efe2d022f2c04518e6099416986c30d16065c6dc81851efe31da2a4cc7301762b5a1f2c26505a61b0c362868b0cde36e404e8ad887c3011413286830cd61a240cb80011b72061404e8f7f15b10f7e56381571591065e13281c9032d0eae59d8ea115ad0dde00882f081530bcc0548adf190a0f7c1f080871696056462a90d705e6349464280a915be011478680891696052405a8d27094205145d1861f1f9a09ac66c8cc081530bcc5458c85002202a424883df07c20eac68f8d250942349c1bb8b4b02b23fdc62a43e1990a34a41f081670a9102a617980a907bf30146428d2102ae3c3462a40a985e6011464280bb0152060c341866b0bca081466081db03f61a1c01680111e2e0bc43bf81d3227a3d5c66d8021004a391c5a583df02ce34a21efc10915163eb41ef83e51a32170444784cf1a5502a63d18f170151179685f809d18aa02042a4cf0d1695125e0ed8496875315242a2853f10cd0bf62f2876305fa0ea22f2c7631c2e179229cc53916711d8e3b183a88ecb26e44ac8535117d1d8e78b9201073a35dc233815085fb426417e47579e2e2e4a39fceb121ae056a365cc851962047c65d46ab970230c4602845916ed038e07186e88beb11a42fa878e8d3b0c1c66b46638f8e024232ac30510e9183e6bb8e588a5737f482d82f0874f0e9c29545b188aa116c47144d588ce152a18ac517062a13522d0c69d0f11109e2348555072e109a2c0cf391b5e26722a9c459089e267205cc4870172122a29ccb6b094a2d9a262c4c50e55030e2d880c28a13071450944dd89ee102a26bc40d1149102e8128f0087431aac3ac82cd11de398c6d543019c2e021c10c423b872e11bc3ab423989ba1cfa02ec05d089205ac11c80a30e1908e602e845508a2198a02ec1c7050208d401e805d0d7a15b411c823b05ce0c044e4801d0466102435d870d025e)))) (q (q (q (ReplayFast.packedGroup 6 0x416c5db814c8013001c78b800900220bc409e81f3188232e2001c045015200047c8800500160bcc08d80b502b2059c00180eb005e004c0e28ee7032200260038009000100be0758001000e319c6c38009805e00242ae402f80220bc409e8213092e195405c400980220acc1784003800e00240018f17177d0026054800700023e440e28f171731000e005816702b202d4054811b000e00440048b85178a03847218fad07822ec4199802f0306000c343402f892212847fb8bc2805b18943118a7f1502046c05a815902ce071453b8aab01c2050c86b808915462994009802d14da42240a383e3154e2a64250900a803f04947048fa5003d004e133801300b610041fe8de8802700bc0728e9c801702a400080071f222d040e28b390236002c535804500220bcc0188f1705e22bec3bf8267227a004c0128e0916d500c642183eb20a1007e012913c802700bc002811f16ea13445af8339076a40ca005c0a91672046c00280070002076c02281fb0486084c4218ab903a62d040e2800b16c235a45b58f1715f6099c78a805b206a10041f6400b815200040e98b41038a084c55c884303f62ce408d804500122bec13380051e2a0cd419784e516e9002678b80078002076c054804505e600c40fd8243042600ec005815f003e385c00388430b3e40340e981d1005a01046038c49002604fc800800916c2010c5b583411fe1010e0948a4a801300b44f981b30cda002200fca6b1e1a3a02003c03b0016057c018824317a20004109824503f602a4603804500220bcc70b88431d8e167c0e98c490026071409f900100a201645b58b61038a00b402083330786012c3328006801700c41218bd100760004109824503f602a460381db008a00441798a7f003e2b4c70b802d10863b1c59c8081013a19b436486770cfe37445c9804319760144658805501fe002c02c8ca306661e8418e81c509be377c63b405998b2083c10a902711b22cc202aca7f07823cdc1a483e71bde409a028c35508c5010e02081d1193a31f465583bf196100ee5f980010062084c56380bb005a09140fd80a9180e01140088e17000a2c54040809d0cda19c433586c70d06060c248803b03122fe40e28042807702a40008031042a090c5e88e171d8e084c56381fb17e602ec58a8081013a301c335868303061244107801100762364245403b8152301c5f980010062084c56380bb03f6385c58a8081013a19ac3418183092219c4363866d000a00b41228045002200ec021c665065a042c17882af1f1e2e04094839305bd00ee0e881c5186e06dc5fc40319c2e02a4028805517f207140218bf300622b1c05d802d180e00ec74e849100b2447c6c28a89186e15f41a88345185a35c42f9850280b312447638b3717e6414c2518785186100ee00882f100a200c4563800100da00ec02c8c27185a447c1a08c3680db2cdc067824b20a60db41bd83cd1861016659b803b0e12309a02ac1d30001014600081d3015201440e28c49015201440e281d119ee2a0400081db018e0934898858b222101460288041006202a4603800103b6011402a8a331d6a093457a80b1019e016409f815f0b3e3b1c8299001005a01b40c184a304d101b660386850d0e327487b84e52019016614481d31891015605480010496015414481d3015a312202ac051008200c40548c07008a04fc02a884300b2284c0af859f200200b400b869116d614e41a0911f20190166028804500220b6411a883905a21b6c0af81631fc607a41174055849602b2028c0310152301c00082f3003e385c00080a900a207140e98c7680a32b4c016884300a232ac02080010152011409f8b9300aa32ec1b584d1194101566558ad3108600b400080a905e613dc19f829f0d223c6c131836b002e44f46508eb500520c5a028c0410002076c054804505e6033c88f824d1976074409f8b93002e32c478d8341053d00ee19f8337201a134461040318062000405482f3092e021c01d81d3002601443dc83ea80a302d40af8005180e2fe461381c500a2128c3ca8c3080a3309c827857d03062ff43428c210da2134461b833f0a020a146b8403b810e000424b8031015201147638149011205148929051209e377c265900120a6312425182670a1100c600082f317e6007c04385bf0002125c05480451726034c54281d1038a32ec63b85071bbd007e7c88f68800302a4022801105e601e400f8c7304ca072401d805500b20004569806d172600c40458bf301a641647b48dfd00424642018c01f05e6004405480790076015402c800115a6032c028804518e609940188a7f19621b2c19e83331956328c86983a900ae37e2045c0a9003e0bcc036801100f200ec02a805900022b4c065832d14fe04948668063033a078c655833f197501b6036801f05e6004405480790076015402c800115a6051403fc0871d8d01b600f82f3002202a403c803b00aa01640008ad301960144196804518e6099401890890242018c0f18cbb0d960cd41ed8ca2800331cc0e4804504ca081400086ad053a0a842f885e5055e0ac4556872a8077007c179803b00da09ec12c8f7f00fe3c5c7b4407f8076007c02282f300da09ec63982591efe31dc05481c904ca01fc14e8f17180d01fe35686890da500ee054801f05e600ec2f282af06ed00ee054801f18e6072402282650062) (ReplayFast.packedGroup 6 0x141400141fd898e000a0fbc5b3000507d62be855683df150c00141e3864a000a0edc3ef000507662be859a83af144c00141d5997e000a0e8c57d0779015e02b800280db01b400141c997d6000a0ddcc8f000506e63018002836f2a7400141b38dae000a0ceca690005066e1208002832f388400141938afa0e320c8c57d179506262be8390830b15f47b341838afa28ca0bdc57d1d6905b6646800282cb1c6400141578e82000a033c0670005052e82080028283455400140398072000a037c57d00dd04fe1b38002826b1ff400141298a16000a092c3c7000504863738002823f4514001411ba152000a08bced90005043e75180028213381400140ff9d82000a07ec343000503c62be851e81cb144400140e18a1a000a06fc58f000503762bb800281ab15d400140d38abe000a067c55b0005032e28d8002817715f42bd40b9870e000a05ac385000502ce2ce80028163001c17d40a987fe36b2053c2e71071027612f825d11ea1e5a04cc2ef20120be47ca8f2d1e3a20646628224812f049c06e409187fe07d2046c44f095d022e2dd81d6803705ec00d4089889a0b02040c43d012d01e622e87b480e7001c702406d800e2f4a033c0071f6d01960f2852880c3188c30a405986b215cc32187591c6610a42d385a3021d012e2aa83f8808711a40f940238c3a174a00eca2522c5000e00189a28017185c32c8fbd0e59000e001800b13b5000e00186a3003a116423a82e500462452016c0511e45008e2ee8fdc80170074248800b13ae0bf41778915005a00bc011895c805f0bf4000860f2472121472c8f1d02920bfc1c480d105ed008e351801d05fa0b640178459228e008c46e402f88b210743d486e30a463de2016c00b13ae245401682fd05de2572016c2fd05b21a8c00e8459004600b492388e6805b007410f86a280470bf40008ad4801713b4001c95d055e0074248800b000626f43b786a2803b008c48a804b003a016402140238d46117401189c7122a012c00e802f005a037c02186a300c214b41fa848f03e5018600b88e68047271c025891501fa00bc35180230652004c84c8c0a80470074021891504e200b4351804b004625fc07e8395005e037c4e382d110fe0a04194810914e215cc278405b85ca0e82016c0030059016618c89d6805b00bc00e8c79005a25d41ca8597008624542ee86a30c2e3ff43ad86e51a5e275c00b88b3139e2fdc4ad402d922a0074021802f005a1a944d882550bba03f41488051852a004a016c9c7122a00344eb801708c2007402185dd005e1a8c32c8051005a01567218f1702a1014635188dd059a06e2016c2550c2e0e5407e8a730e5900764e3801d12ba271c028812f00c200b44de4051805a26f44e3839d05b21a8c19884811ed60ad415b885b11822b948ad404b805e26c2016c9c7005e1a8c00e802d12ea00ec48a88dd001a005c4eb402d805a239448a40438d46010c521802f01be1dba021c0030086005c4a54043932623ec63c86a3059a00bc51583b9122900ee0998535059a094c293852505721afc8bb402f807600bc48a403b938e11e44de401380260bfa017c02f0d461fe44ed402f938e135c4eb8915001a00b64e3801d12b9008e1668d54803f0bf466b401795aa00040da4011815e01cc01184228017202c1e44009972207645d9849b1715001e008800b0166001c66b80090002005c17687851ac50046000851d001602cc0038cd70012000417683dd00a20fc2005c0b3000e335c0048245049600042c9858d0022002c05c862319fa073478b82ed09b635643c280c080170044059800719ae002400082ed08d9001e12480070022002a003c00105f2002431d80b30492130c00f8275213a0a0c01680911d2e15cc003402d848a00b443a401f88c200ba004c0b30002002423485c7003e0b24550401f801211a42e380b30002007c01d82f91ec2010619487ba8077119c221401f8082092413a84b50017007c0f74009801200ec0598cd70002444c02080430096002c0088b0f00aa1f0c3c28f0d1d2e43341954055873e0004223805187ae0302025c04b0166335c020804300020be488982450492092c1ee89e5086e3a5c7e58141179a464403281cc809702cc66b80410086188c0009113119a012c0e6846d05923a5a025c1470875010e311800122261e341228875002e2adc78b88868083000417c91130166335c233801708ca122c24a4017848a21d424f8017205213d201dc0010012444c122824904ea007c03381ef064212fc23080910ed61bac34b86950d660d642ac850f0e2500be1228875097e00b611680168013011412280b3000200b466b83f1005e18842e387c7006200ec24f8595119a002201dc78502d900262e381cd00020be4124824b00ca002413b81571cad00c666b886b0d3a0b3c035402f805a02cc66b8a0d07e2092c000848d015a11b45b48165195d00b60598001073a0be4016848f1ec20ca434c402d80020be4122824b08c202b42108875070a005c261401f80020be412281270ca9004e00082f88023000423282f88017092412580010a520be2004c5770c1a0be2003c79d0f3e2ea404c40058976362c2a5400382d604f41e6830a8003385c00080071f2202a4022801105e60014005802d00060bc400f81c1219a083c52f4003800e000400882f300063c5c178877f0012)) (q (ReplayFast.packedGroup 6 0x2672032cb371e3a063202bc09912be26fc8c789a48097026405b81f9009605440a0812921123b1c025c39d016e19240fc81290c42012c0a280e90025012e05b81f900ca012c0b680dd036e1f52025c39d016e1924310806d01ba07e403284bf01be19ec05a8b710102015c04a814301b60c5c58884cf0b9a0fcc0f3862b011e44940fd804b073a0b64094806d03c629041c18113023e1554051879b04ea077c4a983b504d6332208fc79d085a1c8c1d686a882272d3c42c80ef8146458a025c0b700ca01b45b881f9097e02043108057012a0e7432480dd01be19ec05a814301b60c5c2e68469076226741ac81e30706254c8b182cd0095023e05b862100da07e403284bf16e2020402b80952335019603280b703f2055403280b7073a19240fc806d0c42023c07340d1800e02ca047c5cd09621f04036812903b603bc857406580da051406d808f0f8202dc25880b301a2019400940b7825207cc08f8007016d01b60368481000e055c09481f3016f065c20f812b0025020e560839902c6059c557406d83c6335c04c8007010601b421b84850226037431080030c92004c24f80e90fae0672036c083090a05a4067806d016e43442d6416985f2020c24290991d8e050600380dd015a03240e4408381ba47e406e8141010605a41c085bd020e111c868853d043d05a608f8cd702263be44f24083a13605d408181708037006c04141418226047c66b814102d100c65868031164d05a632989e48283390c06e91f8822703748fc81e307e103be0f187770025035666b8553060d02de77c821e803705a400d8b0502ce2f9204ece431f2a37dc2b8825f013200ac04e830901763872041c1770655007666e809903e2020c1178281055e07ec0038141015a074c00e804501b20d2c62480b7038608f434f86c101de0b5a00ec0830226060472e811105b2075c2b380d5128e335c23a86430eb2196400e89a51e721c8a00ec7590cb21d6c38a8cd7003a3d04781834e8303044c66b8475010605040e981f1045e02b400384670c2a122c6788d0b044e2db2089c1130d3104e662089c30ede26a2089c0ef01f63bfc3a6871513be231c48d840f135103ee224816b07a903be0418233014607c41178281000e06cc124809f01560d2c32f400b8bae0944716800b0e75020e04180ef01f6044c119813d02d60c2c2248469051a1d4432d8cd701320df42538a211351044e07781130132270a089c113025e020c07780991e7e26a2089c0831b4a000404c828108aa10241a5848b031903ee04c89de81df020c2a780ef01f60b6472e8da5025e0bac49c847b08aa1bca07dc0fb1cba369409782cb125a2cd449c40fb8002017406c40ef85da020c27480898eb21964146844902d61602041c7230302022411982230532088c0cc81810112020c07784f704660a043a1825105d6158c274899d053e1d6c18c81390d4e1bbc14785ef035a13cc24e88f481df13f42e8856b092207ec23d921b071e1d6c35086a70e2a17e4330825105d63fd41478113043a101c07d86f101de1a3c0c3826e844706042e880830ad6022411985e1052e11ec1c786608333020c0c0856b011208cc0cc85e1052e11ec3a4921b0aa2130427c875d0e1e1c9c20191c90446160a0ccc233053213e40cc429985321d9c1758742833308cc3a486ed05d612ac32e40898112060604c86988113335c04182b1056606046d2876d025e1e9c38b87591c6602244ce418181060ac430a856b01060ac415985d105b2387c3ae86d90aa20df42f3804506e615ac2e88e1f0eb61a9c27f84fd055e07ec16b86c30eda1f140c08dc506e2066410e874a8567026435d870d139215ac1ac844d09c21c9c02e885e856302647ad813d1cba05ac18585b50b760b64224846919ae0ac435d86bd0aa20df42ee805d00310ac615886eb0db60df45108e3f1c590ac6274875d0e4e1c5c83c84f709f2158c71c865c8107026446180830cfa0acc36f82b1027a0c2c23487170c9d0ac604182b111850ace04188c304660ac2041c8c3010608cc15940839186026415781fb008a0b4c362866f056e0afc04182b8857f153c4618099027a05ac185844908d20a3466b8c110ea2162446a865b1442129a041c54f0b620a343a787470db2392c6cc84e911d61624479835900020dd4044808301b10ae672e8da50b621f0c6ac42b781320ad2159c09905660ad61768de0856702642c087471b3213a446342b1813219f42e8856b0ce611ec1c7864e853f16d42dd8e38853b00045f842998ad611ec2fb428989de123414481778a9a05da144c48d09de0caa143c4570f210a0e2e681c084ef021c84b42759852350c6768ccb157a2eea118cb03046109c678b880284d327ac23c899e84cf2f1c0594231a1422f8a0cec0b3033a362a0becb791ea905a600d816902fa2bf2105c6dd08de1a520d7c40d041d00f639385870d3608c434981e904161ca401e81af018629e41b1871a84cb00f439741c7838e2f5c5f78237001a20e212ec311170509361cf926d07d1092e6fa8488816316ac12785a50775000e0588002805f15f401742498cc6000a003c007000509162be8e6c848315f418141738afa05ca117c627000508962be84d680e701cc001421f8b0a000a10ac2990005024e0498002842715f4208400f801e000a107c57d0b95081e2be8498840b) (ReplayFast.packedGroup 6 0x2de204dc47308de26aa00ac09901360052045c0990116031404d8043002b005436c874f1e0100561be85510796255c00a88bc81a3026408940c5811612441be80c4818f41ac16688bc818b01ec87780970002385c83140978c4208645bd80d903a633ac1138b671eee05f2045c08b044a026402185510eca267a045c07b19ae38bc3e080851c2a2e1c009407b813218ec05a809900c32f843c1405f87fe3d32027c0991e02010a00cc0190025010646f8e610e6500a60098027803204ac8748027003243a40688019005204ac1a885b7083612c41028c6880530064095802900820d442db841b0962081486a87de8083006487480d08053006409590e9004f44e40684019a1d2006409585b7004e0fc4256846100663e84020829d074d009e09580190b6e00cc87486010c0e009c312812300aa00046f2804f1dca058c15e813d17e212b41254027825600642db90e9004e118401a84ad02c202d40148001018e1d52014c76917e1009e013812b0552372c52586070c02006401990e908ce188c09180290002017c21b80da80bf000415380970c4605340ba8217086610d443385c101160f1405d40298c02181c00c84670c46048c09585b721d2017c0148bf080bf04ac00c85b70c02181c2338623024643a432640278c0e180409580190b6e43a423386230246009c6f2804f0a6e00a63c28ee4804f372c12240198256006420f834d227243a432b802712e6021c8069053198a01ea013c12b06ae00661538019019a152a00cc05f054e0aa43038601003200cc8748c3f00c2058420a80c517fe2e84013802922f6054429d8a9f22660db40d580a115b9054628a82fb16120542062d0e91bca0dbc1b48add018a2d9c54f812302be013a030d0e9133e30d4030834d173a055a02fc2a7025643a402f854b186a24841a68bb4803300cc874849106fa0fc46e58c350312180430382a7065a1fac622846902ca08d46be837d0aa21e3422b80190bba19820b2cc4506fa12446f28c3f209a360422b861500c21efc5ce804f0832099a0b0c4150099055e6098266828b15b42a782371ae6357a081c5e90b8a004c3058517009902d60218698812b11a401087ba8087010c35c80430206007c04a803321de02d46bc41038086025401981450e3e1bbc23587430eea1c7c1be90ef090e3094721810318c632a40ac83a2828b010c04a81570d9a1ccc38e825505b605120abc0430aa2055c3a286e90e621be437e8e670ada16a20abc04302ae1b5439886f70dca107432041578bc60e6a021c6a9012a00cc0a08157031e010c7f58e7b06fd025604a8141044a044a0abc3591fd5053e30a84671af905160f68238812b025401780818d5202043914095819202520a1c6151d2101460288ff482831204010412d803a07c47ad80d3045e16ec0098dbd009904a62338e91023f04bc2ec411d800e2b52002c0050971044e01186a8820331d431f8ce881ef43bc24940dd8c7a396c2ee874881930df435c401f80da0df403686b90a9e0264034801f0892032463682130c5a1d1c6e487348193335c036802f0ccd007e036809900d2007c06e839f06ca1214220812f06fa032206ec06d013201a401980dd19ae1ae42a7898f247a31b200fc2d9003e03761be806c819331b412986b90426261a04ec08704e101f6009807d1e5a019203eccb9029a31bc043847680ab0bec00180c9013204f424580dd000e032400d90cd022602747c0400385f6000c07b801d047e090c03e805503b103de0648f0d0006044c75840dd9e1a032616285450a7e0b0c12f8da50c4a03240a6808715da04040388cfc81930b1478b8f7715d9029e16c800305b203246d28fcb0586097c04c82d901ba029c15a82d102c2040479580f681933c7416c80c91e5a0be2064c09905b2032408e801a8193047c064820f02520b6406483a682530b6406490cd0a39047e16c800282273cb476180f783060bd2064c2d900060324103801d05b20bec009818303c205ec0c28af50aba1eda064c2d905f207e415582d9019206d417d805f03ea0154120405f882a181c300805f0a95037e3b6820a81bb0bb417386da819307f40fb40ab8e7e07d203dc57f01b101d62418033009501560008f81002616d42dd82ab025a182a012c02108fe118402a802504663ac402582f0804b118400386310042021c23f802500f601d40cb8f0b0bfa018a012c205004211fc2588417004a385c0b2408f8042081c0b5848108fe023c4d484bf03a20d4c8948193029e032432f91ff1d8e0ecc09b900101ee005c22e872a811f13dc010847f08d202ac0478e490c6e2472047c551011d02ae2b58021040e13dc23f84690aa202ac1bf85db0c7a023e3ae8727011d02ae79c87471b32223431b816b1521023e047873c804b197c8038c50804311e42308025058e008405580c90975009659b82c7004a345c7b840db9e1a006a05bd089159502d68b183f706fd0256233861521de35f2047c37903e9008e01180570103458c006818e8047015c04080570046023c4cd85d507362432047c1330a9e003429784530e8e392c7ae890e8047015c04c8621011e04cc04a839d1c5e120c10782d90af201941fa82830046153c7a883828047458c35a89ef072e008a04ac08f00ae335c115846f0266458c1cb844b0856392c380837d1ded023e02b80819782))) (q (q (ReplayFast.packedGroup 6 0x40c424f40098012025206fc00901bd03de004828881eb00245f740f1801209a2076c0091f9103a600481a681cf00240e340e3801217d206dc0090989035e00483b681ab00242dc40d1801204ea067c00902b901e60048078818f002474b40c580122f5a060c0090f1902fe0048634817b002452b40bb80123b8a05bc00904d902c60048778815f00247e1409f8012214204ec0091251026e004894e813300243d8409780121eb2046c00905e1022e004897a810b0024470408380121ffa03dc0090ff501de004896280eb00244cb406f8012123a036c009091501ae004893280d3002450c40638012270a02fc0090dd5015e0048698809b0024463404b801222da024c009106d011e004886080870024441403f8012235201dc00910dd00de0048970805f00244d4402d8012006c016802f10c2007407d85551e021d4432d80311eb604b42da85bb0ada08a42058f63094d00c60048138805f002400d8e9708b6451c4b1402d80360bb47818f30805700240148220803f0024246401b99ae1ae400f800900560b8c018802f005a139c149801a805700bc2b181f105020154000821b1e4e0684050809f00560c54026801280630024018802f005a00dc0888e1d09ce02ea01bc00911e625144c581790067153c7074031801223cc0178031001228e41ac89450c2e267c1cb846709ce293c4e786f7023e10ba017c02f00122732018c00907a900be0048031005a00bc3c582e30e1500be018802d014e42ac3ac8659117e36c4017828c8063002401689451072038c4508031014e0122018c009005a25142b584d9120d00be224816b0ee500b600480cf0046244c4e688bf135a001c08489c50c360802011c10f0372001c07280b31e0e033c08482850a8217142f48117173a05340aa84d5086e093200fc6b9001200b4171802d023a008c2b58031002a267c153877d003e3bbc30880290ad223d41e983d1249a00ba018c1a304b22d1a00fc009005a0474011899f05c6007a017c87b126a3cf44be402d8046267c153811d0b9a18940538257003e3bbc016861080470054011402d87b200a2011c00911162514011800100aa262c12a82e324e9008e08e80d900122fb200fc45d0037153c5338e3d127d005615381a909a6069413d851701ea018c0858e068023034c09a811b02120d14868819a801702cc01b8ec68013002c004809903c60202005c0090096002c0f18cd6801700240f18099001201b40058015137e26944af901f00210056004806d0992002c00a901f003620e400688528037002410a401592a623fc004806d12ae175c004806d0aca00b2005c00900da154c025801b0706007c00a895311fe28841cb800a802b006c00a8382803f269401d895e8037002403684c8802b0b340464011801208540f6823b1071002602280110012017c1524011802a00244b9805f00222cdc0438f1d0299004600d8009002a25cc333803300be02640088381006233145f3401180220054004866712e6017c011401b801200544b986670066017c04c801b0022007c011ce17015a3c7477c806f0421007e01880b7161a2d440cf826101a9004600a800912e6199c019805f013215e42f58f8b0002027400890bb0061006e00a80090cce335c4b9803300be026413f827b0b7603dc00d8579002206a4018401b802a002413d805f03a6199c66b897300661124034801f04b63c74877801b165e040400083a3044e2fea004c05f002a173413180990c4217b40118141003e0e7c017851914a6091c66b8365249a3e1402190ef21ca04dc78e8149049e096418f8147064606f430b8abb017e015c3c08009007e04047968ec30232011c03b81c501e213ac3488e5520660a2c35886790f121ef415080ed0e9a17cc06b84e280af3f540e08fb5068e006c2228aff0576020c59780f100022fec6688b1306760772011c015002e005402f85cd0c42008c66b808503820192011c099002a008c02b80d10aa615944ab828d0e9a1c54370895311fe0ffc05883970bae1dc2034c099004601ac02b895b0e72044a02fc07b00be39bc1ce82fd00ae026404580231442254a02fc07b002a173404c86210c92192c02f8e2f097a07e403a897301ce03a431885be80bf000403d8469002a02640348379012e263c02b802319ae03444a9855300be0a3204bcad5165101a603d8487000200542e6806907ea0f4c1e78c4715aa022e04c80570046335c4ad80d10aa61ce2034c099131e015c0118cd712a60ffc0348d7880f700540a0801f090a04543338cd721de26cc6bc4015802a050400f808b013601ec0a490ef015e121404b9002815f00540a0808b013601ec8778149003e0c3204bd099002501ee00a808b028202bc242843700f600040609089039901ee00a807b028243bc00f8096815f026403d80150116010c2b681410892154400f80c5051a335c3a7840b0e4e13dc2c382350432074c1c191a1059a256c27c895e813701ec00a8621015e3ddc31c835f1ea9022e00a81410132010c877801f1afa116c04d40158c76026400a80b4809f113c2a78e9106fa1c0c1e581310952117c0bf80bc802b022c04c8015009e026e0c58958809f00cc15281f902e6004c84c80a30cbd00561be80150116026c2488487006601ec04c80c500ae43bc0278d750e8e0fec72580c712a9031617e8f090002) (ReplayFast.packedGroup 6 0xdc010402f806e00ac0018453007a00bc15780bb018e1722017c013052a00bc00d8001006a00ac2298037002a153c001800d016e02f402580c51e7633ec075818502a9003600085c50c4a00cc006403d805e006c00080350056114c01b80150a9e000c02488390b8a383c04f8625001a004c019c5e9081a3a9425b81f52236040a017c56d0f121d3c393885f002a000c0174031800200ac12e8bb4805f08dc023402b802a000c000802b0052104c2068045005e189402a80ef0026010c303816b0ac203b40c880c0805f00540018001011a06d405b402b802a000c000802b005e005c01a81f502d63be4063808d016e00c4155820c806300545ac8000805f0054001804701de0154063801b193243bc59e402b8006018a00ac001002a00f4017854f000600ac018801b03f600b405f8e0f00ed00c6001804c8057000c026803d005600cc01e8003006100ce0fd839f027a04442238469005900ae01e801b005e00ac0fd854f00060004042807b010600a4146874f0e8e1d4436c87271c96196c019808b01c615b41be840b0b0e13dc0e7804f00d23d6c2e28598806700ac001806b005e00ca01ec02f0056000c0008017006a004c01e8085001a009c84c808b0c5e0b343158b4e807b000400982ab002e10340fa85910a663cb40aa80a103260c4c1a285df1d4900be22e845b0056000c07880a28057000c015845d005d00ae0158037802e0002015c3c1000200ac00d8035001a004c01381f5018e023484c8ef9192900ae1e0854f0006000424886290e9a1b9401480370056119c7ad85b50b7615b426e860a806f0084063808d07ee10740588d2c804300fc01b8e0f0139000e02082d90042000c01e84750b422674020808d00820b640018e6b0eb21964010816b08920a32020c0030ad60bb4735875d0e4e0bec11a885e8043000c23a849121de03246bf80870f0a0342004c05d0d51000e00d800908f201041bf801b0012004c14a800300b6008423482e5008222343ad86a704a63fd40c7405b80820004028c01713dd0106000801b001211e401481f506f20084234800305ca005c02d888d0eba1d6c3ac87270d4e19646b084f70c260a5479c8079119209547fa40098036000c17282af0002005c01e856b00121364020805b111a20bc3ad875900261a9c32c8889113e0a542ee829100be0a32020c001003611a40d7847c801300f47f540038006014401480090082000400b808f0c260a540308c2b0e0e240a030c75b0eb21a9c32c8f391202259473b82ed1fe9000e0288009000200d400140518012010401e8479120a028c53340418002029c119800d054611a444687590cb21602004c03d001208cc7f5400d84660032004c001002e00f42b587110dfe11e4004871d05da1d1402082510eb61a9c028405d93de497c3c340598266050a01ecbcf08f6063c17491628033109430a8128801b00a4037820e800700a403784b8800300342b5803d0a9e02d4176805d00b208d4000875d0eb2000c39386590b0e0a341bc8449045a018400c8bcf00fe02ac0104061816a01740008061007a003417680590eb219642b5854f046a1d743938587051a060c224887506da160407984791c2e041413b84cc80c300f400682ed00b21d6432c8dcf00ba02d4000800300c10176057803d001a0bb40448059801a02d444684e908d211ec01089be801b02d40068003003a000402c80f501b1016605a800d0c4a01642e6803d0a9e01d429787471c96472c3b78f3f00ba05bc2e181c117e501d605a800d00060004119801d021a010a006c00d00ed017679c87471c961d34370874f0db211742138712801b003404c809701360abc01e854f016a1244063808d0ada017407380db107207ac0df8e29190e35cc0a281cb0b4a1cec061405d855e01642b6803d0032468c7158235015d00361578059016a0b7400680d7015e023400c82431ab2081c5e884710a39003612a803d00b221f416e82af016a003401d8019051a1d1c6e48e451fda04bc06784610bb1016605a805901aa01d402e8003014a004a06ac0e9016a035400e8049000603be000810c81d302d406a8233003a029c01e854f0c2e0114168803b1072010c2eb82510a5e114c1cb874d0e8e3fec3b886a71c9614c410e816f22ed035603b8059807a153c91e804c807b015c3d780d502d63fac23d80a7003a02d400184ab0aa20994274875b0e2a1d7439385d1000215ac30c84910c8e198411b877b007a016206ac56b016a170c1fa80d5014e00741328013052a317a06ac0b508c211242b580d5075e10b206ac7210dfe15bc32040b5803643bc1be814f01aa1fac0b580b508ea35fc043c01f153e006c24f83d720a6004c043815504fa195a068d0231e2e034465540d580360df487780c11e2e32ac0098f2d01a331940a68159010e2d9a060c0650f0a408a03fc957229a22f202fc05f0892054c07c807e80f3027402d889c80bf04bc07c8f1d00be117435484570036117403c84790012034400c80c113dd034622e80e881830b8435b8e670ec215cc020407988ba114403c80d508621d0a02fc0ef12a600640608479004211a402f88b90aaa0b341188f5080bf017c3278641109a1942060c29322c5006600b801d01a2030401280c108f2006404784d28183005400d91d101820a1c22b845b0f250256003811d0166)) (q (ReplayFast.packedGroup 5 0x4c00787d5024e002402991248013000c0fc801304c60022005c0030016004c00680710256049c18287d5001f0004007400d8026079413182ad0017000407240098c66054a001c001000e000c17d82af0119000e005800d12be0004001800d0012024c02288c305a200b2005c00b0006002400d8001000e116c2aa8e731821002e00080170012011400582cd0099002e00080130006003400380770eee2f3400880ad00da04f41c5800a802f001c00ac093015d000e022801b08ea002400a8047059e0b4403b800300990056000800d001f001c17d801d01190036004801b001a116c0078055018e3562007c0010026003400d809500120aac22d800f002e001c04685d902d614cc761912f02aa2d440dd819c801f0004155801701fa17fc09f84b722350036000800d0bd2004c15580fd08ce0e7c00780cb01c2182430289fb0ac209e480983270f0a2b9a007c001001a119c1cf80070bd2004c059814b001e1e1477c815b0002001c059806701fa023471a825f0b6a09cc30580cd0299003e000839f000e0052006c001000e119c007814b001a007c00ac447027a02ba007c01305560aa401384670c0a17fc00f8001020e006c4f2800f01ee0e0409e808c802301f478b80648013004400480df00ae006c0108015014e148437d8018802b015c00d82ed004600543888bdb0c9d008e02b82ed0e8a2f6c33040158036015c17685210df6037c322801480430084008800901be19cc00080570e860bac2ee80131ee60a543ad86a71f8a06b40d880ff0dd90086008800900ae006c010870d133a19cc05487428043004c14a805700361c8c3d99162802b016432040118002002400d80170126015c176842d0f56024414d81330e410036656802713f90026000800900a227bc04980808013000400881fb04c60034004813d20b6004c575803880130004006801b00ae11d4003801105da00243a2925f1cce1d8439b81210e91002602b81fb04c600543ac8db300110056000805700360c3c2b381b8801b0044000800703f6098c06c800d027a416c022801303fe080c5758c4d18e62b5c0ac90291675003600d805708ea0bb400687591b6641dc39087451b5a288432040118f0e00040108057003600442b9847501ba1d6c3538014804300843978057003620e46d68a210c8d008600e8080802b000406980730d6a098c0c782510f4a008c1bf400d80ae289c391400381260006000800300ad000601080370002005400d8035001a004a00ac015000600dc017803f05a208dc0f4856d0056113c7158dcf041213dc3a781950db200c200ac02f002a000c01d402180561154001854f005e) (ReplayFast.packedGroup 2 0x1000e0014004800b0006009445e88491135002e002804d000f001c00080148013001c0008015000a27ba003c001000d00160008003001600140ea802903dd001600080030016001c05980b904c600240f984b30026427409287d5000a054c81482708013000c000800b000e02cc0fc80b904c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27362 : (runProg 6 (evenMask 217) (s27362,get4 s27362 0) p27362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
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
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h38 h39 h58 h64 h78 h80 h87 h91 h94 h96 h102 h103 h106 h114 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s27362 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1088,(R Z5781 u106 106),Z1088,Z1088⟩,⟨Z2256,(R Z7238 u94 94),Z2256,Z2256⟩,Z3088⟩,⟨⟨(R u1 Z176 1),Z5170,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1338,(R (R Z6448 u64 64) u128 128),Z1338,Z1338⟩,⟨Z2430,(R Z7439 u80 80),Z2430,Z2430⟩,Z3469⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z5421 u91 91) u106 106),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u1 Z1663 1),Z6906,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2689 u50 50),Z7661,(R Z2689 u50 50),(R Z2689 u50 50)⟩,Z3758⟩,⟨⟨(R u15 Z767 15),Z5564,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z2046 38),(R (R Z7052 u64 64) u128 128),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z2880 u64 64),(R (R Z7842 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z4270 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4723,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1128 u94 94),Z5801,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2293,(R (R Z7271 u64 64) u128 128),Z2293,Z2293⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z268 78),(R Z5320 u91 91),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1420 u32 32),(R (R Z6685 u64 64) u128 128),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2467,(R (R (R Z7467 u64 64) u80 80) u128 128),Z2467,Z2467⟩,Z3566⟩,⟨⟨(R u68 Z574 68),(R (R Z5466 u91 91) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1799,Z6929,Z1799,Z1799⟩,⟨(R u53 Z2721 53),Z7723,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3826⟩,⟨⟨(R u114 Z897 114),(R (R (R Z5712 u39 39) u103 103) u106 106),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u121 Z2123 121),Z7124,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2920 57),(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5097 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1221,Z5833,Z1221,Z1221⟩,⟨Z2344,(R Z7301 u80 80),Z2344,Z2344⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z351 4),(R (R Z5369 u39 39) u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1495 u94 94),(R Z6749 u80 80),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7521 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3599⟩,⟨⟨Z645,(R Z5490 u91 91),Z645,Z645⟩,⟨(R u4 Z1838 4),(R (R Z6970 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2743 117),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3863⟩,⟨⟨(R u4 Z973 4),(R (R Z5730 u39 39) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2189,Z7167,Z2189,Z2189⟩,(R u121 (R Z2945 u113 113) 121),(R (R Z4518 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5147 u39 39) u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1282 u91 91),Z5871,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u78 Z2378 78),(R (R Z7369 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3351⟩,⟨⟨(R u65 Z424 65),Z5389,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u23 (R u15 Z1567 15) 23),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u23 (R u15 Z1567 15) 23),(R u23 (R u15 Z1567 15) 23)⟩,⟨Z2623,(R (R (R Z7596 u64 64) u94 94) u128 128),Z2623,Z2623⟩,Z3710⟩,⟨⟨(R u15 Z711 15),(R (R Z5540 u39 39) u103 103),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z7021 u64 64) u128 128),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7806,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩,Z3886⟩,⟨⟨(R u68 Z1013 68),(R (R Z5752 u39 39) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2230,(R Z7191 u80 80),Z2230,Z2230⟩,(R u57 Z3014 57),(R (R Z4552 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4640,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1098,(R Z5785 u106 106),Z1098,Z1098⟩,⟨Z2266,(R Z7252 u94 94),Z2266,Z2266⟩,Z3098⟩,⟨⟨(R u65 Z206 65),Z5176,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1349,(R (R Z6529 u64 64) u128 128),Z1349,Z1349⟩,⟨(R Z2450 u79 79),(R (R Z7445 u80 80) u94 94),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3489⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5429 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u65 Z1698 65),Z6910,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 Z2694 114),(R (R Z7681 u64 64) u128 128),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3784⟩,⟨⟨(R u65 Z840 65),Z5570,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z7074 u80 80),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨Z2891,(R (R Z7848 u64 64) u128 128),Z2891,Z2891⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5074,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u23 Z1137 23),Z5812,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z2316,Z7283,Z2316,Z2316⟩,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z5326 u91 91),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u96 Z1438 96),(R (R Z6705 u64 64) u128 128),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2478 u64 64),(R Z7476 u80 80),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3577⟩,⟨⟨(R u68 Z587 68),(R (R Z5472 u91 91) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1815,(R (R Z6936 u80 80) u94 94),Z1815,Z1815⟩,⟨(R u53 Z2726 53),(R (R Z7731 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3830⟩,⟨⟨(R u114 Z908 114),(R (R (R Z5716 u39 39) u103 103) u106 106),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z2131 u106 106),(R Z7133 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z2927 57),(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5105 u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1226 96),Z5837,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2348,(R Z7305 u80 80),Z2348,Z2348⟩,Z3256⟩,⟨⟨(R u68 Z367 68),(R Z5373 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1499,(R (R Z6778 u64 64) u128 128),Z1499,Z1499⟩,⟨(R u114 Z2598 114),Z7542,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3620⟩,⟨⟨(R u78 Z687 78),(R Z5501 u91 91),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u68 Z1854 68),Z6989,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),(R (R (R Z7765 u64 64) u94 94) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3874⟩,⟨⟨(R u4 Z984 4),(R (R Z5735 u39 39) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2212,(R Z7173 u80 80),Z2212,Z2212⟩,(R u121 (R u114 Z2977 114) 121),(R (R Z4526 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5153 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1302,(R (R Z6097 u64 64) u128 128),Z1302,Z1302⟩,⟨Z2401,Z7392,Z2401,Z2401⟩,Z3357⟩,⟨⟨(R u65 Z431 65),Z5395,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u23 Z1571 23),(R (R Z6877 u64 64) u128 128),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2646,Z7620,Z2646,Z2646⟩,Z3724⟩,⟨⟨(R u15 Z715 15),(R Z5544 u106 106),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u38 Z1935 38),Z7028,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u53 Z2807 53),(R (R Z7814 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R Z4146 u39 39) u103 103)⟩,⟨⟨(R u53 (R u23 Z1027 23) 53),(R Z5759 u106 106),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z2236,(R Z7196 u80 80),Z2236,Z2236⟩,(R u121 Z3028 121),(R Z4572 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4698,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,Z5789,Z1105,Z1105⟩,⟨Z2276,Z7258,Z2276,Z2276⟩,Z3102⟩,⟨⟨(R u65 Z213 65),Z5186,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1364,Z6581,Z1364,Z1364⟩,⟨Z2454,(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),Z2454,Z2454⟩,Z3505⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5456 u39 39) u91 91) u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1712,Z6914,Z1712,Z1712⟩,⟨(R u114 Z2703 114),(R Z7692 u94 94),(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3792⟩,⟨⟨(R u65 Z851 65),Z5582,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2081 u103 103),(R Z7079 u80 80),(R Z2081 u103 103),(R Z2081 u103 103)⟩,Z2898,Z4306⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5081,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u23 Z1154 23),Z5816,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2321,(R (R Z7289 u64 64) u128 128),Z2321,Z2321⟩,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z334,Z5333,Z334,Z334⟩,⟨Z1455,(R Z6716 u80 80),Z1455,Z1455⟩,⟨Z2485,(R (R (R Z7482 u64 64) u80 80) u128 128),Z2485,Z2485⟩,Z3585⟩,⟨⟨(R u15 Z614 15),(R Z5479 u91 91),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u4 Z1825 4),(R Z6941 u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2731 53),(R Z7738 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3839⟩,⟨⟨(R u23 Z935 23),(R (R Z5721 u39 39) u103 103),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z2147,(R (R Z7157 u64 64) u128 128),Z2147,Z2147⟩,(R u121 Z2931 121),(R Z4367 u91 91)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z5114,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u57 Z1239 57),Z5848,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u38 Z2353 38),Z7340,(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z384 u80 80),(R Z5378 u106 106),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1518,(R Z6790 u80 80),Z1518,Z1518⟩,⟨(R u114 Z2602 114),Z7567,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3645⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R Z5508 u91 91),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R u68 Z1862 68),(R Z6998 u94 94),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 (R u38 Z2756 38) 53),(R (R Z7781 u64 64) u128 128),(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩,Z3878⟩,⟨⟨(R u4 Z990 4),(R (R Z5744 u39 39) u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2217,Z7180,Z2217,Z2217⟩,(R u57 Z3000 57),(R (R Z4538 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5157,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1316,Z6217,Z1316,Z1316⟩,⟨Z2407,(R (R Z7397 u64 64) u128 128),Z2407,Z2407⟩,Z3378⟩,⟨⟨(R Z466 u14 14),Z5401,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),Z6884,(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R Z2661 u113 113),Z7627,(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3730⟩,⟨⟨(R u15 Z719 15),(R Z5550 u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u38 Z1945 38),Z7034,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R (R Z7831 u64 64) u128 128),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,Z4170⟩,⟨⟨(R u117 Z1058 117),(R Z5764 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2240,(R Z7200 u80 80),Z2240,Z2240⟩,Z3052,(R Z4581 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1123 u94 94),Z5795,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2289 u106 106),Z7262,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z225,Z5192,Z225,Z225⟩,⟨Z1403,(R (R Z6652 u64 64) u128 128),Z1403,Z1403⟩,⟨Z2459,(R (R (R Z7460 u64 64) u80 80) u128 128),Z2459,Z2459⟩,Z3539⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5462 u39 39) u91 91) u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1765,Z6923,Z1765,Z1765⟩,⟨(R u114 Z2707 114),(R (R Z7717 u64 64) u128 128),(R u114 Z2707 114),(R u114 Z2707 114)⟩,Z3803⟩,⟨⟨(R Z887 u50 50),Z5586,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u57 Z2091 57),(R (R Z7106 u64 64) u128 128),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R Z2907 u128 128),(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5091 u39 39) u91 91) u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u23 Z1189 23),Z5822,(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨Z2328,(R Z7295 u80 80),Z2328,Z2328⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5363 u39 39) u103 103) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1472,(R (R Z6730 u64 64) u128 128),Z1472,Z1472⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R (R Z7487 u64 64) u80 80) u128 128),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3593⟩,⟨⟨(R u78 Z633 78),(R Z5485 u91 91),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u4 Z1833 4),(R (R (R Z6945 u64 64) u80 80) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),(R Z7744 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3858⟩,⟨⟨(R Z967 u91 91),(R (R Z5725 u39 39) u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2157 u58 58),(R (R Z7162 u64 64) u128 128),(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R u121 Z2937 121),Z4404⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5141 u39 39) u103 103),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u121 Z1270 121),Z5865,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2360,(R Z7359 u94 94),Z2360,Z2360⟩,Z3331⟩,⟨⟨(R u65 Z415 65),Z5383,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,(R (R Z6817 u64 64) u128 128),Z1553,Z1553⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7586,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3675⟩,⟨⟨(R u15 Z707 15),(R (R Z5535 u39 39) u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u53 (R u38 Z1879 38) 53),Z7006,(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨(R u53 (R u38 Z2763 38) 53),(R (R Z7793 u64 64) u128 128),(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩,Z3882⟩,⟨⟨(R u68 Z1006 68),(R (R Z5748 u39 39) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2223,Z7185,Z2223,Z2223⟩,(R u57 Z3010 57),(R (R Z4544 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5164,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1330,(R Z6301 u80 80),Z1330,Z1330⟩,⟨(R u15 Z2414 15),(R Z7431 u80 80),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3417⟩,⟨⟨Z493,Z5413,Z493,Z493⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z6898,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2671,Z7641,Z2671,Z2671⟩,Z3738⟩,⟨⟨(R u15 Z723 15),Z5557,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z2030,(R Z7038 u80 80),Z2030,Z2030⟩,⟨(R u117 Z2843 117),(R (R Z7836 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4184⟩,⟨⟨(R Z1070 u87 87),(R Z5770 u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2245,(R (R Z7226 u64 64) u128 128),Z2245,Z2245⟩,(R (R Z3075 u58 58) u64 64),Z4603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4624,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1090,(R Z5782 u106 106),Z1090,Z1090⟩,⟨Z2258,Z7245,Z2258,Z2258⟩,Z3092⟩,⟨⟨(R u1 Z180 1),Z5171,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1339 u94 94),(R Z6453 u94 94),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2433,(R Z7441 u80 80),Z2433,Z2433⟩,Z3470⟩,⟨⟨(R Z541 u79 79),(R Z5422 u91 91),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u65 Z1689 65),(R Z6907 u94 94),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2691,(R (R Z7666 u64 64) u128 128),Z2691,Z2691⟩,Z3759⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5565,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z2055 u39 39),(R Z7053 u80 80),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2881 u64 64),Z7843,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4272 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4727,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1130 23),Z5807,(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨(R Z2294 u106 106),(R (R Z7277 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z277 u102 102),(R Z5322 u91 91),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u96 Z1431 96),(R (R Z6688 u64 64) u128 128),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2469,(R (R (R Z7473 u64 64) u80 80) u128 128),Z2469,Z2469⟩,Z3572⟩,⟨⟨(R u68 Z580 68),(R (R Z5469 u91 91) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1805,(R (R Z6931 u64 64) u128 128),Z1805,Z1805⟩,⟨(R u53 Z2722 53),Z7724,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3827⟩,⟨⟨(R u114 Z899 114),(R (R (R Z5713 u39 39) u103 103) u106 106),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u121 Z2125 121),(R (R Z7127 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2921 57),(R Z4342 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5099 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z1222 96),Z5834,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2345,(R Z7302 u80 80),Z2345,Z2345⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z352 4),(R (R Z5370 u39 39) u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1496 u94 94),Z6755,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3601⟩,⟨⟨(R Z651 u79 79),(R Z5492 u91 91),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u68 Z1848 68),(R (R Z6981 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),(R Z7759 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3866⟩,⟨⟨(R u4 Z976 4),(R (R Z5731 u39 39) u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2198,(R (R Z7169 u64 64) u128 128),Z2198,Z2198⟩,(R u121 Z2973 121),(R (R Z4520 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5148 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1288,Z5872,Z1288,Z1288⟩,⟨(R u78 Z2384 78),Z7385,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3352⟩,⟨⟨(R u65 Z427 65),Z5390,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u23 Z1568 23),(R (R Z6855 u64 64) u128 128),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2635,Z7600,Z2635,Z2635⟩,Z3718⟩,⟨⟨(R u15 Z712 15),(R (R Z5541 u39 39) u103 103),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u38 Z1926 38),Z7022,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R (R Z7807 u64 64) u128 128),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩,Z4126⟩,⟨⟨(R u68 Z1015 68),(R Z5753 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2233,(R (R Z7192 u80 80) u94 94),Z2233,Z2233⟩,(R u57 Z3015 57),(R Z4558 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4658,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1099,(R Z5786 u106 106),Z1099,Z1099⟩,⟨Z2273,(R Z7253 u94 94),Z2273,Z2273⟩,(R Z3099 u128 128)⟩,⟨⟨(R u65 Z207 65),Z5177,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1350,(R (R Z6532 u64 64) u128 128),Z1350,Z1350⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z7447 u80 80) u94 94),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3491⟩,⟨⟨Z546,(R Z5430 u91 91),Z546,Z546⟩,⟨(R u65 Z1700 65),Z6911,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2696 114),Z7682,(R u114 Z2696 114),(R u114 Z2696 114)⟩,Z3786⟩,⟨⟨(R u65 Z843 65),Z5571,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z2078 u102 102) u103 103),(R Z7076 u80 80),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨Z2892,(R (R Z7850 u64 64) u128 128),Z2892,Z2892⟩,Z4296⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5077 u39 39) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1146 23),Z5813,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2318,Z7284,Z2318,Z2318⟩,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z5329 u39 39) u103 103),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1439 96),(R (R Z6708 u64 64) u128 128),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2480 u64 64),(R (R (R Z7478 u64 64) u80 80) u128 128),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3579⟩,⟨⟨(R u68 Z592 68),(R Z5473 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1816 u103 103),(R Z6937 u80 80),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2727 53),(R (R Z7732 u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3833⟩,⟨⟨Z911,(R (R Z5717 u39 39) u103 103),Z911,Z911⟩,⟨Z2137,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2137,Z2137⟩,(R u57 Z2928 57),(R Z4363 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5106,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1228 96),Z5843,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2349,(R (R (R Z7306 u64 64) u80 80) u128 128),Z2349,Z2349⟩,Z3257⟩,⟨⟨(R u68 Z372 68),(R Z5374 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1505,(R (R Z6783 u80 80) u94 94),Z1505,Z1505⟩,⟨(R u114 Z2599 114),Z7557,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3633⟩,⟨⟨(R u78 Z696 78),(R Z5505 u91 91),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u68 Z1857 68),(R (R Z6991 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R (R (R Z7767 u64 64) u94 94) u128 128),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩,Z3875⟩,⟨⟨(R u4 Z986 4),(R (R Z5736 u39 39) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2213,Z7176,Z2213,Z2213⟩,(R u121 Z2979 121),(R (R Z4528 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5154 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1305,(R (R Z6100 u64 64) u128 128),Z1305,Z1305⟩,⟨Z2402,(R (R Z7394 u64 64) u128 128),Z2402,Z2402⟩,Z3373⟩,⟨⟨Z440,Z5396,Z440,Z440⟩,⟨(R u15 Z1572 15),Z6878,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2649,(R (R Z7622 u64 64) u128 128),Z2649,Z2649⟩,Z3726⟩,⟨⟨(R u15 Z716 15),(R Z5547 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u38 Z1937 38),(R (R Z7030 u64 64) u128 128),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u53 Z2808 53),(R (R Z7817 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R Z4148 u39 39) u103 103)⟩,⟨⟨(R u53 Z1032 53),(R Z5760 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2237,(R Z7197 u80 80),Z2237,Z2237⟩,(R u121 Z3036 121),(R Z4574 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4700,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,Z5791,Z1114,Z1114⟩,⟨Z2278,Z7259,Z2278,Z2278⟩,(R Z3103 u128 128)⟩,⟨⟨(R u65 Z214 65),Z5189,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1367,Z6585,Z1367,Z1367⟩,⟨Z2455,(R Z7456 u80 80),Z2455,Z2455⟩,Z3531⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5457 u39 39) u91 91) u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1736 u50 50),Z6915,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u114 Z2704 114),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u114 Z2704 114),(R u114 Z2704 114)⟩,Z3795⟩,⟨⟨(R Z859 u113 113),Z5583,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R Z2082 u102 102),(R (R (R Z7081 u64 64) u80 80) u128 128),(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z2901,Z4307⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5085,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u23 Z1155 23),Z5818,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2322,Z7290,Z2322,Z2322⟩,(R Z3205 u128 128)⟩,⟨⟨(R u4 Z335 4),Z5336,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1469,Z6722,Z1469,Z1469⟩,⟨Z2491,(R Z7483 u80 80),Z2491,Z2491⟩,Z3586⟩,⟨⟨(R u15 Z615 15),(R Z5480 u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u4 Z1827 4),(R Z6942 u80 80),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3840⟩,⟨⟨Z941,(R (R Z5722 u39 39) u103 103),Z941,Z941⟩,⟨Z2149,Z7158,Z2149,Z2149⟩,(R u121 Z2933 121),(R (R Z4378 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z5138 u39 39) u103 103) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u57 Z1242 57),Z5851,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2354,(R (R Z7342 u64 64) u128 128),Z2354,Z2354⟩,(R Z3261 u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z5380 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R (R Z6792 u64 64) u80 80) u128 128),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u114 Z2606 114),Z7576,(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3647⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R Z5532 u39 39) u103 103) u106 106),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R u68 Z1863 68),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2757 53),(R (R Z7786 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3879⟩,⟨⟨(R u68 Z999 68),(R (R Z5745 u39 39) u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2220,Z7182,Z2220,Z2220⟩,(R u57 Z3001 57),(R (R Z4540 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5158,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1317,(R (R Z6229 u64 64) u128 128),Z1317,Z1317⟩,⟨(R u15 Z2408 15),(R (R (R Z7410 u64 64) u80 80) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3412⟩,⟨⟨(R u78 Z472 78),Z5402,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u96 Z1637 96),Z6885,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2663 u113 113),(R (R Z7629 u64 64) u128 128),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3733⟩,⟨⟨(R u15 Z720 15),Z5552,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u38 Z1946 38),(R (R Z7035 u64 64) u128 128),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u53 (R u23 Z2821 23) 53),Z7833,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩,Z4172⟩,⟨⟨(R u117 Z1059 117),(R Z5765 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2241,(R (R (R Z7201 u64 64) u80 80) u128 128),Z2241,Z2241⟩,Z3072,(R Z4582 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4720,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1124 u94 94),Z5797,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2290 u106 106),Z7263,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z228,(R (R (R Z5316 u39 39) u91 91) u103 103),Z228,Z228⟩,⟨Z1404,Z6653,Z1404,Z1404⟩,⟨Z2461,(R Z7463 u80 80),Z2461,Z2461⟩,Z3540⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5463 u39 39) u91 91) u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1787 u39 39),Z6924,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2709,Z7718,Z2709,Z2709⟩,Z3806⟩,⟨⟨(R Z888 u50 50),(R (R (R Z5708 u39 39) u103 103) u106 106),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u57 Z2095 57),(R (R Z7117 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z2909 u128 128),(R (R (R Z4326 u39 39) u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5092 u91 91) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u23 Z1192 23),Z5828,(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨Z2334,(R (R Z7297 u80 80) u94 94),Z2334,Z2334⟩,Z3211⟩,⟨⟨(R u4 Z345 4),(R (R Z5364 u39 39) u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1473,Z6740,Z1473,Z1473⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R (R Z7488 u64 64) u80 80) u128 128),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3594⟩,⟨⟨(R u78 Z634 78),(R Z5486 u91 91),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u4 Z1834 4),(R (R Z6958 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2739 117),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3859⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R Z5727 u39 39) u103 103),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R Z2159 u58 58),Z7163,(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u121 Z2938 121),Z4406⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5144 u39 39) u103 103),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 Z1271 121),Z5866,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u38 Z2362 38),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3337⟩,⟨⟨(R u65 Z418 65),Z5385,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u23 Z1564 23),Z6823,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u114 (R Z2610 u113 113) 114),(R (R Z7587 u64 64) u128 128),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3691⟩,⟨⟨(R u15 Z708 15),(R (R Z5537 u39 39) u103 103),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u53 Z1888 53),(R (R Z7008 u64 64) u128 128),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 (R u114 Z2780 114) 117),(R (R Z7795 u64 64) u128 128),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩,Z3883⟩,⟨⟨(R u68 Z1008 68),(R (R Z5749 u39 39) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2224,Z7186,Z2224,Z2224⟩,(R u57 Z3011 57),(R (R Z4546 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5165,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1335 u94 94),(R (R Z6309 u80 80) u94 94),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u15 Z2417 15),(R (R (R Z7433 u64 64) u80 80) u128 128),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3418⟩,⟨⟨(R u15 Z505 15),Z5414,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R Z6900 u64 64) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2674,(R Z7648 u94 94),Z2674,Z2674⟩,Z3739⟩,⟨⟨(R u15 Z724 15),Z5558,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u38 Z2042 38),Z7042,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R (R Z2857 u87 87) u103 103),Z7837,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,Z4186⟩,⟨⟨Z1076,(R Z5772 u106 106),Z1076,Z1076⟩,⟨Z2248,Z7232,Z2248,Z2248⟩,(R Z3076 u58 58),Z4617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4630,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1093,(R Z5783 u106 106),Z1093,Z1093⟩,⟨Z2259,(R (R Z7247 u64 64) u128 128),Z2259,Z2259⟩,Z3093⟩,⟨⟨(R u1 Z186 1),Z5173,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1340 u94 94),Z6469,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2439,(R (R (R Z7443 u64 64) u80 80) u128 128),Z2439,Z2439⟩,Z3471⟩,⟨⟨(R Z543 u91 91),(R Z5423 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u65 Z1692 65),Z6908,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2692 u50 50),Z7675,(R Z2692 u50 50),(R Z2692 u50 50)⟩,Z3762⟩,⟨⟨Z811,Z5567,Z811,Z811⟩,⟨Z2073,(R (R Z7067 u64 64) u128 128),Z2073,Z2073⟩,⟨Z2882,(R (R Z7845 u64 64) u128 128),Z2882,Z2882⟩,(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4730,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1134 23),Z5809,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z2295,Z7280,Z2295,Z2295⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z281,(R Z5323 u91 91),Z281,Z281⟩,⟨(R u96 Z1432 96),(R (R Z6697 u64 64) u128 128),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2472,(R Z7474 u80 80),Z2472,Z2472⟩,Z3574⟩,⟨⟨(R u68 Z581 68),(R (R Z5470 u91 91) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1813 u103 103),(R Z6933 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2724 53),(R (R Z7726 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3828⟩,⟨⟨(R u114 Z903 114),(R (R (R Z5714 u39 39) u103 103) u106 106),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u121 Z2126 121),(R Z7129 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2922 57),(R Z4354 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5101 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 Z1223 96),Z5835,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2346,(R Z7303 u80 80),Z2346,Z2346⟩,Z3237⟩,⟨⟨(R u68 Z361 68),(R (R Z5371 u39 39) u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1497 u94 94),Z6761,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7538 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3602⟩,⟨⟨(R u78 Z683 78),(R Z5493 u91 91),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u68 Z1851 68),(R Z6982 u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2745 117),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3868⟩,⟨⟨(R u4 Z978 4),(R (R Z5733 u39 39) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2207,(R (R Z7171 u64 64) u128 128),Z2207,Z2207⟩,(R u121 (R u114 Z2974 114) 121),(R (R Z4522 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5149 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1299,(R (R Z6028 u64 64) u128 128),Z1299,Z1299⟩,⟨(R u78 Z2390 78),(R (R Z7387 u64 64) u128 128),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3353⟩,⟨⟨(R u65 Z428 65),Z5392,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u15 Z1569 15),(R (R Z6862 u64 64) u128 128),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2639,(R (R Z7604 u64 64) u128 128),Z2639,Z2639⟩,Z3719⟩,⟨⟨(R u15 Z713 15),(R Z5542 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u38 Z1928 38),Z7024,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u117 Z2788 117),Z7810,(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z4130 u91 91)⟩,⟨⟨(R u68 Z1016 68),(R Z5754 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2234,(R Z7193 u80 80),Z2234,Z2234⟩,(R u121 Z3026 121),(R Z4560 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4660,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1100,(R Z5787 u106 106),Z1100,Z1100⟩,⟨Z2274,(R Z7254 u94 94),Z2274,Z2274⟩,(R Z3100 u128 128)⟩,⟨⟨(R u65 Z208 65),Z5183,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1358,(R Z6533 u94 94),Z1358,Z1358⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z7449 u80 80) u94 94),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3493⟩,⟨⟨(R u4 Z548 4),(R (R (R (R Z5454 u39 39) u91 91) u103 103) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1703 65),Z6912,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2697,(R (R Z7684 u64 64) u128 128),Z2697,Z2697⟩,Z3787⟩,⟨⟨(R u65 Z845 65),Z5577,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z7077 u80 80),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨Z2895,(R (R Z7851 u64 64) u128 128),Z2895,Z2895⟩,Z4302⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5078 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u23 Z1151 23),Z5814,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2319,(R (R Z7286 u64 64) u128 128),Z2319,Z2319⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z5330 u106 106),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R Z1444 u91 91),(R (R Z6709 u64 64) u128 128),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2481,(R Z7479 u80 80),Z2481,Z2481⟩,Z3582⟩,⟨⟨(R Z595 u80 80),(R Z5474 u91 91),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1818,(R Z6938 u80 80),Z1818,Z1818⟩,⟨(R u53 Z2728 53),(R Z7736 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3835⟩,⟨⟨Z917,(R (R Z5718 u39 39) u103 103),Z917,Z917⟩,⟨Z2140,(R (R Z7144 u64 64) u128 128),Z2140,Z2140⟩,(R (R u57 Z2929 57) u58 58),(R Z4365 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5108,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1231 u87 87),Z5845,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u38 Z2350 38),(R (R Z7319 u64 64) u128 128),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u68 Z373 68),(R Z5375 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1507,(R Z6784 u80 80),Z1507,Z1507⟩,⟨(R u114 Z2600 114),(R (R Z7560 u64 64) u128 128),(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3637⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R Z5506 u91 91),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u68 Z1859 68),(R Z6992 u94 94),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,(R (R (R Z7768 u64 64) u94 94) u128 128),Z2753,Z2753⟩,Z3876⟩,⟨⟨(R u4 Z987 4),(R (R Z5737 u39 39) u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2215,(R Z7178 u94 94),Z2215,Z2215⟩,(R u121 (R u114 Z2981 114) 121),(R (R Z4534 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5155 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1311 u58 58),(R (R Z6168 u64 64) u128 128),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2404,Z7395,Z2404,Z2404⟩,Z3375⟩,⟨⟨(R Z461 u14 14),Z5398,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u23 (R u15 Z1573 15) 23),(R (R Z6880 u64 64) u128 128),(R u23 (R u15 Z1573 15) 23),(R u23 (R u15 Z1573 15) 23)⟩,⟨Z2659,Z7623,Z2659,Z2659⟩,Z3727⟩,⟨⟨(R u15 Z717 15),(R Z5548 u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u38 Z1939 38),Z7031,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u53 (R u23 Z2810 23) 53),(R (R Z7826 u64 64) u128 128),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩,(R Z4150 u106 106)⟩,⟨⟨(R u53 (R u23 Z1038 23) 53),(R Z5761 u106 106),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z2238,(R Z7198 u80 80),Z2238,Z2238⟩,(R u121 Z3037 121),(R Z4578 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4704,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1115,Z5792,Z1115,Z1115⟩,⟨Z2285,Z7260,Z2285,Z2285⟩,(R Z3104 u128 128)⟩,⟨⟨(R u65 Z218 65),Z5190,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1394,(R (R Z6597 u64 64) u128 128),Z1394,Z1394⟩,⟨Z2456,(R Z7457 u80 80),Z2456,Z2456⟩,Z3534⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5460 u39 39) u91 91) u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u114 Z1741 114),(R (R Z6916 u64 64) u128 128),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u114 Z2705 114),Z7707,(R u114 Z2705 114),(R u114 Z2705 114)⟩,Z3799⟩,⟨⟨Z864,Z5584,Z864,Z864⟩,⟨(R u57 Z2086 57),(R (R Z7094 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2904,Z4310⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5086,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1182,Z5819,Z1182,Z1182⟩,⟨Z2323,(R (R Z7291 u64 64) u128 128),Z2323,Z2323⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u4 Z339 4),Z5338,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1470,Z6725,Z1470,Z1470⟩,⟨(R Z2501 u128 128),(R (R (R Z7485 u64 64) u80 80) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3589⟩,⟨⟨(R u78 Z631 78),(R Z5481 u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u4 Z1828 4),(R Z6943 u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),(R Z7742 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3841⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R Z5723 u39 39) u103 103),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z2151,Z7160,Z2151,Z2151⟩,(R u121 Z2934 121),(R (R Z4380 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5139 u39 39) u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u57 Z1248 57),Z5852,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u38 Z2356 38),(R (R Z7352 u64 64) u128 128),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3263⟩,⟨⟨(R u1 Z392 1),(R Z5381 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1523 u14 14) u32 32),Z6800,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R (R Z7577 u64 64) u128 128),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3671⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R (R Z5533 u39 39) u103 103),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u68 Z1864 68),Z7004,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 (R u38 Z2761 38) 53),Z7787,(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩,Z3880⟩,⟨⟨(R u68 Z1002 68),(R (R Z5746 u39 39) u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2221,Z7183,Z2221,Z2221⟩,(R u57 Z3002 57),(R (R Z4542 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5161,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1322,(R (R Z6232 u64 64) u128 128),Z1322,Z1322⟩,⟨(R u15 Z2411 15),(R Z7417 u80 80),(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3413⟩,⟨⟨(R u78 Z478 78),Z5410,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z6886 u80 80),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨(R Z2665 u113 113),(R (R Z7631 u64 64) u128 128),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3735⟩,⟨⟨(R u15 Z721 15),Z5555,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u38 Z1948 38),(R (R Z7036 u64 64) u128 128),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u117 Z2833 117),Z7834,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4178⟩,⟨⟨(R u117 Z1067 117),(R Z5766 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2242,(R (R Z7214 u64 64) u128 128),Z2242,Z2242⟩,(R (R Z3073 u58 58) u64 64),(R Z4583 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4721,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1126 u94 94),Z5798,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2291 u106 106),(R (R Z7264 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z249 u14 14),(R (R Z5317 u91 91) u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1415 u32 32),(R (R Z6669 u64 64) u128 128),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2463,(R Z7464 u80 80),Z2463,Z2463⟩,Z3543⟩,⟨⟨(R u4 Z564 4),(R (R Z5464 u91 91) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1789,Z6927,Z1789,Z1789⟩,⟨Z2710,Z7720,Z2710,Z2710⟩,Z3808⟩,⟨⟨(R Z890 u50 50),(R (R (R Z5709 u39 39) u103 103) u106 106),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u57 Z2100 57),Z7120,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z2910 u128 128),(R (R (R Z4328 u39 39) u91 91) u103 103)⟩⟩,⟨⟨⟨Z88,(R Z5094 u91 91),Z88,Z88⟩,⟨(R Z1208 u32 32),Z5830,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2336,(R Z7298 u80 80),Z2336,Z2336⟩,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z346 4),(R (R Z5365 u39 39) u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1485,Z6742,Z1485,Z1485⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R Z7500 u64 64) u128 128),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3595⟩,⟨⟨(R u78 Z635 78),(R Z5487 u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u4 Z1836 4),Z6965,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3860⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z5728 u39 39) u103 103),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z2161 u58 58),Z7164,(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R u121 Z2940 121),Z4414⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5145 u39 39) u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1279 121),Z5868,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u38 Z2365 38),Z7365,(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3339⟩,⟨⟨(R u65 Z421 65),Z5386,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u15 Z1565 15),(R (R Z6828 u64 64) u128 128),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z7589 u94 94),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3692⟩,⟨⟨(R u15 Z709 15),(R (R Z5538 u39 39) u103 103),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u117 Z1914 117),Z7013,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2781 117),(R (R Z7796 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3884⟩,⟨⟨(R u68 Z1010 68),(R (R Z5750 u39 39) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2225,(R (R Z7187 u64 64) u128 128),Z2225,Z2225⟩,(R u57 Z3012 57),(R (R Z4548 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5167,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1336 u94 94),(R (R (R Z6345 u64 64) u80 80) u128 128),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u15 Z2420 15),(R (R Z7434 u80 80) u94 94),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3422⟩,⟨⟨(R u15 Z512 15),Z5417,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z6902 u80 80),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2683,(R (R (R Z7651 u64 64) u94 94) u128 128),Z2683,Z2683⟩,Z3741⟩,⟨⟨(R u15 Z725 15),Z5559,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u38 Z2044 38),Z7049,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2859,(R (R Z7839 u64 64) u128 128),Z2859,Z2859⟩,(R Z4254 u91 91)⟩,⟨⟨Z1081,(R Z5773 u106 106),Z1081,Z1081⟩,⟨Z2253,Z7235,Z2253,Z2253⟩,(R (R Z3078 u58 58) u64 64),Z4618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4632,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1094,(R Z5784 u106 106),Z1094,Z1094⟩,⟨Z2264,(R Z7248 u94 94),Z2264,Z2264⟩,Z3094⟩,⟨⟨(R u65 Z202 65),Z5174,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1346,(R (R Z6492 u64 64) u128 128),Z1346,Z1346⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z7444 u80 80) u94 94),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3472⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5424 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u65 Z1694 65),Z6909,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 Z2693 114),(R (R Z7677 u64 64) u128 128),(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3763⟩,⟨⟨(R u1 Z814 1),Z5568,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2076,(R Z7071 u80 80),Z2076,Z2076⟩,⟨(R Z2883 u64 64),(R (R Z7847 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5073 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1135 23),Z5811,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2308,(R (R Z7282 u64 64) u128 128),Z2308,Z2308⟩,Z3158⟩,⟨⟨(R u23 (R u15 Z289 15) 23),(R Z5325 u91 91),(R u23 (R u15 Z289 15) 23),(R u23 (R u15 Z289 15) 23)⟩,⟨(R u96 Z1433 96),(R (R Z6700 u64 64) u128 128),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2475 u64 64),(R Z7475 u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3575⟩,⟨⟨(R u68 Z586 68),(R (R Z5471 u91 91) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1814 u103 103),(R Z6935 u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2725 53),(R (R Z7729 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3829⟩,⟨⟨(R u114 Z905 114),(R (R (R Z5715 u39 39) u103 103) u106 106),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u121 Z2128 121),(R Z7132 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2926 57),(R Z4358 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5104 u39 39) u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1224,Z5836,Z1224,Z1224⟩,⟨Z2347,(R Z7304 u80 80),Z2347,Z2347⟩,Z3255⟩,⟨⟨(R u68 Z366 68),(R (R Z5372 u39 39) u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1498 u94 94),(R (R Z6763 u64 64) u128 128),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u114 Z2597 114),Z7540,(R u114 Z2597 114),(R u114 Z2597 114)⟩,Z3603⟩,⟨⟨(R u78 Z685 78),(R Z5500 u91 91),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u68 Z1853 68),Z6986,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),(R Z7763 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3873⟩,⟨⟨(R u4 Z980 4),(R (R Z5734 u39 39) u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2210,(R (R Z7172 u64 64) u128 128),Z2210,Z2210⟩,(R u121 Z2976 121),(R (R Z4524 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5150 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1300,Z6077,Z1300,Z1300⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z7391 u64 64) u128 128),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3355⟩,⟨⟨(R u65 Z430 65),Z5393,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u23 (R u15 Z1570 15) 23),(R (R Z6873 u64 64) u128 128),(R u23 (R u15 Z1570 15) 23),(R u23 (R u15 Z1570 15) 23)⟩,⟨Z2645,Z7618,Z2645,Z2645⟩,Z3722⟩,⟨⟨(R u15 Z714 15),(R Z5543 u106 106),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u38 Z1931 38),(R (R Z7026 u64 64) u128 128),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2806,Z7812,Z2806,Z2806⟩,Z4134⟩,⟨⟨Z1023,(R Z5757 u106 106),Z1023,Z1023⟩,⟨Z2235,(R Z7194 u80 80),Z2235,Z2235⟩,(R u121 Z3027 121),(R Z4562 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4668,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1103,(R Z5788 u106 106),Z1103,Z1103⟩,⟨Z2275,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2275,Z2275⟩,(R Z3101 u128 128)⟩,⟨⟨(R u65 Z212 65),Z5184,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1363,(R (R (R Z6565 u64 64) u94 94) u128 128),Z1363,Z1363⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z7450 u80 80) u94 94),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3495⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5455 u39 39) u91 91) u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1706 u113 113),Z6913,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2698,(R (R Z7686 u64 64) u128 128),Z2698,Z2698⟩,Z3789⟩,⟨⟨(R u65 Z849 65),Z5581,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z7078 u80 80),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨Z2897,(R (R Z7852 u64 64) u128 128),Z2897,Z2897⟩,Z4303⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5080,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u23 Z1153 23),Z5815,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2320,Z7287,Z2320,Z2320⟩,(R Z3183 u58 58)⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z5332,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1447,Z6714,Z1447,Z1447⟩,⟨Z2482,(R Z7480 u80 80),Z2482,Z2482⟩,Z3583⟩,⟨⟨Z599,(R Z5476 u91 91),Z599,Z599⟩,⟨(R u4 Z1822 4),(R Z6940 u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),(R Z7737 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3837⟩,⟨⟨(R u23 Z922 23),(R (R Z5720 u39 39) u103 103),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨Z2145,Z7146,Z2145,Z2145⟩,(R u121 Z2930 121),(R Z4366 u91 91)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z5112,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1235,Z5846,Z1235,Z1235⟩,⟨Z2351,(R (R Z7331 u64 64) u128 128),Z2351,Z2351⟩,(R Z3259 u128 128)⟩,⟨⟨(R u68 Z379 68),(R Z5377 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1509,(R Z6787 u80 80),Z1509,Z1509⟩,⟨(R u114 Z2601 114),(R (R Z7565 u64 64) u128 128),(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3642⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z5507 u91 91),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u68 Z1860 68),(R Z6997 u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2755 53),(R (R Z7775 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3877⟩,⟨⟨(R u4 Z989 4),(R (R Z5743 u39 39) u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2216,Z7179,Z2216,Z2216⟩,Z2999,(R (R Z4536 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5156 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1312 u58 58),(R Z6193 u94 94),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u15 Z2405 15),(R (R Z7396 u64 64) u128 128),(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3376⟩,⟨⟨(R Z462 u14 14),Z5399,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u96 Z1583 96),(R (R Z6883 u64 64) u128 128),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2660 u113 113),(R (R Z7626 u64 64) u128 128),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3729⟩,⟨⟨(R u15 Z718 15),(R Z5549 u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u38 Z1942 38),(R (R Z7033 u64 64) u128 128),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u53 Z2817 53),Z7827,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4155⟩,⟨⟨(R u117 Z1056 117),(R Z5763 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2239,(R Z7199 u80 80),Z2239,Z2239⟩,(R u121 Z3039 121),(R Z4579 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4706,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1118,Z5794,Z1118,Z1118⟩,⟨Z2287,Z7261,Z2287,Z2287⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z219 65),Z5191,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1398,(R (R Z6600 u64 64) u128 128),Z1398,Z1398⟩,⟨Z2458,(R Z7458 u80 80),Z2458,Z2458⟩,Z3538⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5461 u39 39) u91 91) u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6917 u80 80),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u114 Z2706 114),Z7708,(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3801⟩,⟨⟨Z885,Z5585,Z885,Z885⟩,⟨(R u57 Z2089 57),(R Z7097 u94 94),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z2906 u128 128),(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5087,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u23 Z1186 23),Z5821,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z2325,(R (R Z7292 u64 64) u128 128),Z2325,Z2325⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u4 Z340 4),Z5339,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1471,Z6728,Z1471,Z1471⟩,⟨(R Z2502 u80 80),(R Z7486 u80 80),(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3591⟩,⟨⟨(R u78 Z632 78),(R Z5483 u91 91),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u4 Z1831 4),(R Z6944 u80 80),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),(R Z7743 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3854⟩,⟨⟨(R Z966 u87 87),(R (R Z5724 u39 39) u103 103),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2154,Z7161,Z2154,Z2154⟩,(R u121 Z2935 121),(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5140 u39 39) u103 103),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 Z1268 121),Z5863,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u38 Z2359 38),(R Z7353 u94 94),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3317⟩,⟨⟨(R u1 Z396 1),Z5382,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R Z6805 u64 64) u128 128),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u114 (R Z2608 u113 113) 114),(R Z7578 u94 94),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3674⟩,⟨⟨(R u15 Z706 15),(R (R Z5534 u39 39) u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1871,Z7005,Z1871,Z1871⟩,⟨(R u53 Z2762 53),(R (R Z7790 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3881⟩,⟨⟨(R u68 Z1004 68),(R (R Z5747 u39 39) u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2222,Z7184,Z2222,Z2222⟩,(R u57 Z3003 57),(R (R Z4543 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5162,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1328,(R (R Z6292 u64 64) u128 128),Z1328,Z1328⟩,⟨Z2413,(R (R (R Z7422 u64 64) u80 80) u128 128),Z2413,Z2413⟩,Z3415⟩,⟨⟨(R Z490 u106 106),Z5411,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6897,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2666,(R (R Z7632 u64 64) u128 128),Z2666,Z2666⟩,Z3737⟩,⟨⟨(R u15 Z722 15),Z5556,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u38 Z1950 38),Z7037,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u117 Z2834 117),Z7835,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z4182⟩,⟨⟨(R u117 Z1069 117),(R Z5767 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2243,Z7218,Z2243,Z2243⟩,(R (R Z3074 u58 58) u64 64),(R Z4584 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1127 u94 94),Z5800,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2292 u106 106),Z7269,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z262 78),(R Z5319 u91 91),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1419 u32 32),(R (R Z6672 u64 64) u128 128),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2465,(R Z7465 u80 80),Z2465,Z2465⟩,Z3546⟩,⟨⟨(R u4 Z566 4),(R (R Z5465 u91 91) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1793,Z6928,Z1793,Z1793⟩,⟨Z2717,(R (R Z7722 u64 64) u128 128),Z2717,Z2717⟩,Z3823⟩,⟨⟨Z895,(R (R (R Z5710 u39 39) u103 103) u106 106),Z895,Z895⟩,⟨(R u121 Z2121 121),Z7123,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z2911 u128 128),(R (R Z4330 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5095 u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 Z1219 96),Z5831,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2342,(R Z7299 u80 80),Z2342,Z2342⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z347 4),(R (R Z5366 u39 39) u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1487,(R (R Z6747 u64 64) u128 128),Z1487,Z1487⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z7511 u64 64) u128 128),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3596⟩,⟨⟨Z644,(R Z5489 u91 91),Z644,Z644⟩,⟨(R u4 Z1837 4),Z6966,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2741 117),(R Z7756 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3861⟩,⟨⟨Z970,(R (R Z5729 u39 39) u103 103),Z970,Z970⟩,⟨(R Z2162 u58 58),(R (R Z7166 u64 64) u128 128),(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u121 Z2944 121),(R (R (R Z4516 u39 39) u103 103) u106 106)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5146 u39 39) u103 103),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u121 Z1280 121),Z5870,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2377,Z7367,Z2377,Z2377⟩,Z3341⟩,⟨⟨(R u65 Z422 65),Z5388,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1566,(R (R Z6838 u64 64) u128 128),Z1566,Z1566⟩,⟨Z2613,(R Z7592 u94 94),Z2613,Z2613⟩,Z3707⟩,⟨⟨(R u15 Z710 15),(R (R Z5539 u39 39) u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u117 Z1917 117),(R (R Z7015 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2783 117),Z7803,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3885⟩,⟨⟨(R u68 Z1012 68),(R (R Z5751 u39 39) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2228,(R Z7190 u80 80),Z2228,Z2228⟩,(R u57 Z3013 57),(R (R Z4550 u39 39) u103 103)⟩⟩,⟨⟨⟨Z175,Z5168,Z175,Z175⟩,⟨(R Z1337 u94 94),(R (R (R Z6348 u64 64) u80 80) u128 128),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2428,(R Z7438 u80 80),Z2428,Z2428⟩,Z3425⟩,⟨⟨Z517,(R (R (R Z5420 u39 39) u91 91) u103 103),Z517,Z517⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z6904,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2684,(R (R Z7659 u64 64) u128 128),Z2684,Z2684⟩,Z3756⟩,⟨⟨(R u15 Z765 15),Z5562,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z2045 38),Z7050,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2878,(R (R Z7841 u64 64) u128 128),Z2878,Z2878⟩,Z4258⟩,⟨⟨Z1087,(R Z5780 u106 106),Z1087,Z1087⟩,⟨Z2254,(R (R Z7237 u64 64) u128 128),Z2254,Z2254⟩,Z3087,Z4619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27362 ok27362)
